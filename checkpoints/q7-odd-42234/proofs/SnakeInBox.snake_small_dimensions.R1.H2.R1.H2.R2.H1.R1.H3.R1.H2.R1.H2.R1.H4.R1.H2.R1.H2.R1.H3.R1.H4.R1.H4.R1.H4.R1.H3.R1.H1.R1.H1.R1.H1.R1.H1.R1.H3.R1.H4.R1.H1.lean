import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2470574 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 2072701) (lf 155655) (lf 155655)) (node (lf 792726454291169416) (lf 15033171975) (lf 792726454291169416) (lf 792726454291169416)) (lf 114912455598217) (lf 123710025195735)) (node (node (lf 1433745) (lf 3211535) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 12483625018) (lf 132503030849709) (lf 132503030849709)) (lf 16040730831) (lf 15772475619)) (node (node (lf 119307817394325) (lf 3490133) (lf 119307817394325) (lf 119307817394325)) (node (lf 68723570860061) (lf 131955757547606) (lf 68723570860061) (lf 68723570860061)) (lf 990910679573217476) (lf 136905372803273)) (node (node (lf 1318945) (lf 3408255) (lf 1318945) (lf 1318945)) (lf 55531042054213) (lf 122610245066955) (lf 132507192090831))) (node (node (node (lf 873787397950718084) (lf 141304358887647) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361732267) (lf 1245201) (lf 129204361732267) (lf 129204361732267)) (lf 58829979607107) (lf 9371954918371161194702)) (node (node (lf 1450129) (lf 3178789) (lf 1450129) (lf 1450129)) (node (lf 12550824099) (lf 14362771542) (lf 12550824099) (lf 12550824099)) (lf 114912858317001) (lf 127558718603428)) (node (node (lf 120407194837147) (lf 3473761) (lf 120407194837147) (lf 120407194837147)) (node (lf 516155) (lf 16644833376) (lf 516155) (lf 516155)) (lf 122610110881943) (lf 61030076801099)) (node (node (lf 3422904355) (lf 1474565) (lf 3422904355) (lf 3422904355)) (lf 8412670172896167501956) (lf 51133398294557) (lf 8855513644349823500462))) (node (node (node (lf 1237127) (lf 141304224751841) (lf 1237127) (lf 1237127)) (node (lf 401453) (lf 15033171985) (lf 401453) (lf 401453)) (lf 1053962173398212802) (lf 141302345490653)) (node (node (lf 14161207443) (lf 3522875) (lf 14161207443) (lf 14161207443)) (node (lf 3422871575) (lf 126456320278586) (lf 3422871575) (lf 3422871575)) (lf 5839167571) (lf 131407277777063)) (node (node (lf 6241394717) (lf 3441003) (lf 6241394717) (lf 6241394717)) (node (lf 1144019321196232862) (lf 138554169589866) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 136903762043033) (lf 7181475917)) (node (node (lf 99517145063587) (lf 15435874309) (lf 99517145063587) (lf 99517145063587)) (lf 118211393167559) (lf 139103053766861) (lf 1085498367650955440))) (node (node (node (lf 1679505) (lf 3416479) (lf 1679505) (lf 1679505)) (node (lf 11879702699) (lf 1376408) (lf 11879702699) (lf 11879702699)) (lf 14832738501) (lf 9445746397715736690848)) (node (node (lf 7822122132367603810436) (lf 3424585) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103916399648923) (lf 139651399532616) (lf 103916399648923) (lf 103916399648923)) (lf 14698569923) (lf 132506789404901)) (node (node (lf 2080595991) (lf 3473779) (lf 2080595991) (lf 2080595991)) (lf 13356277955) (lf 9150593986187708924056) (lf 62129856929895)) (node (node (lf 6912532515) (lf 1245191) (lf 6912532515) (lf 6912532515)) (lf 12101424440460528091144) (lf 53332690034775) (lf 140754200363224)))) (node (node (node (node (lf 548883) (lf 17181941948) (lf 548883) (lf 548883)) (node (lf 1044931881915957384) (lf 15435874311) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 119311039013001) (lf 123710025162959)) (node (node (lf 1695879) (lf 3326223) (lf 1695879) (lf 1695879)) (node (lf 1080961229026328720) (lf 14631108698) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14966972615) (lf 15772442787)) (node (node (lf 972865490711134356) (lf 3473751) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 103916399665309) (lf 123159932829786) (lf 103916399665309) (lf 103916399665309)) (lf 990909030104334484) (lf 9150666052579048063176)) (node (node (lf 123705863954585) (lf 3539327) (lf 123705863954585) (lf 123705863954585)) (lf 125907571876035) (lf 999920078253867210) (lf 132507192058031))) (node (node (node (lf 303109) (lf 140754603065566) (lf 303109) (lf 303109)) (node (lf 102816082649251) (lf 1474577) (lf 102816082649251) (lf 102816082649251)) (lf 120410416455883) (lf 9371954918370892693662)) (node (node (lf 1812111379) (lf 3244331) (lf 1812111379) (lf 1812111379)) (node (lf 103915996995733) (lf 15436513382) (lf 103915996995733) (lf 103915996995733)) (lf 132505178595529) (lf 1892455)) (node (node (lf 102815008776339) (lf 3391845) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341871) (lf 128658162139236) (lf 8523341871) (lf 8523341871)) (lf 972895731106496662) (lf 131407411765419)) (node (node (lf 11476967587) (lf 13422362629) (lf 11476967587) (lf 11476967587)) (lf 56629748359235) (lf 68725987057741) (lf 1974385))) (node (node (node (lf 1188959098322862084) (lf 1157564759124410592) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611234469) (lf 15435874321) (lf 11611234469) (lf 11611234469)) (lf 630859) (lf 141302345490593)) (node (node (lf 1220629) (lf 3522881) (lf 1220629) (lf 1220629)) (node (lf 33539064422427) (lf 138550948364346) (lf 33539064422427) (lf 33539064422427)) (lf 6107619411) (lf 1071984270166999238)) (node (node (lf 10537361557) (lf 3309933) (lf 10537361557) (lf 10537361557)) (node (lf 499745) (lf 139654083887216) (lf 499745) (lf 499745)) (lf 136903762026697) (lf 8389533797)) (node (node (lf 125906229436579) (lf 16107044869) (lf 125906229436579) (lf 125906229436579)) (lf 127007486173379) (lf 123709890928797) (lf 1007715))) (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (node (lf 11745452199) (lf 14228324436) (lf 11745452199) (lf 11745452199)) (lf 5436465223) (lf 7181475939)) (node (node (lf 5838659603) (lf 3195211) (lf 5838659603) (lf 5838659603)) (node (lf 105015911211163) (lf 125358553464916) (lf 105015911211163) (lf 105015911211163)) (lf 46734814781461) (lf 136905372803303)) (node (node (lf 6375596055) (lf 3449251) (lf 6375596055) (lf 6375596055)) (lf 13624729795) (lf 104576584825608357357961290) (lf 62129856897071)) (node (node (lf 127005338443943) (lf 1474567) (lf 127005338443943) (lf 127005338443943)) (lf 12101532530700077006856) (lf 53332690001999) (lf 140754200363224)))) (node (node (node (node (lf 1335429) (lf 2089087) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 16107044871) (lf 58827831877675) (lf 58827831877675)) (lf 8560226109437932765320) (lf 140202833862815)) (node (node (lf 927837191354318982) (lf 3277077) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 483379) (lf 15704850538) (lf 483379) (lf 483379)) (lf 1712209) (lf 7047258181)) (node (node (lf 1269787) (lf 3440987) (lf 1269787) (lf 1269787)) (node (lf 139100905971885) (lf 131956025983066) (lf 139100905971885) (lf 139100905971885)) (lf 1540282755446358086) (lf 9150666052579047833768)) (node (node (lf 1008894837821472912) (lf 1106053) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 117111747322053) (lf 999919527894007962) (lf 131407411994831))) (node (node (node (lf 1351813) (lf 140203706269886) (lf 1351813) (lf 1351813)) (node (lf 837765199746654370) (lf 13422362641) (lf 837765199746654370) (lf 837765199746654370)) (lf 129207314784459) (lf 53332555735073)) (node (node (lf 3422740499) (lf 3309873) (lf 3422740499) (lf 3422740499)) (node (lf 103366241173652) (lf 16912908412) (lf 103366241173652) (lf 103366241173652)) (lf 132506252353741) (lf 13208364209916567371814)) (node (node (lf 837756402579759250) (lf 3359079) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 69823216705567) (lf 139653278580836) (lf 69823216705567) (lf 69823216705567)) (lf 119311441764553) (lf 130857655943338)) (node (node (lf 12013854883) (lf 14362001413) (lf 12013854883) (lf 12013854883)) (lf 47834057990211) (lf 105181121531399715726917660) (lf 141303419363561))) (node (node (node (lf 7379454313395251101828) (lf 3162371) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992677) (lf 16107044881) (lf 12684992677) (lf 12684992677)) (lf 6241755205) (lf 141302345474209)) (node (node (lf 99516339626131) (lf 3195205) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 119860189937736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 6107586579) (lf 1071984270166769830)) (node (node (lf 12684894365) (lf 3375473) (lf 12684894365) (lf 12684894365)) (lf 1597507) (lf 123709622395033) (lf 8389533741)) (node (node (lf 125906229502117) (lf 16912449541) (lf 125906229502117) (lf 125906229502117)) (lf 8486430125394151096454) (lf 139103053717661) (lf 811059))) (node (node (node (lf 253969) (lf 3227913) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 15302066276) (lf 16040452263) (lf 16040452263)) (lf 6375989323) (lf 6913024067)) (node (node (lf 118207768879251) (lf 3178833) (lf 118207768879251) (lf 118207768879251)) (node (lf 855787295844155546) (lf 16644735060) (lf 855787295844155546) (lf 855787295844155546)) (lf 12544200348022960848916) (lf 136904835915945)) (node (node (lf 14966595743) (lf 3391869) (lf 14966595743) (lf 14966595743)) (lf 15235375299) (lf 104576584816600607743361050) (lf 61030076833839)) (node (node (lf 1035923583082487942) (lf 13422362631) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 119311039013063) (lf 69825498701855) (lf 8389615707)))) (node (node (node (node (lf 1597575) (lf 1720444884831944766) (lf 1597575) (lf 1597575)) (node (lf 10994520702001000833058) (lf 16912449543) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1663051) (lf 140202699612367)) (node (node (lf 401425) (lf 3244315) (lf 401425) (lf 401425)) (node (lf 3959840787) (lf 17047027838) (lf 3959840787) (lf 3959840787)) (lf 62128917192781) (lf 128108474425509)) (node (node (lf 50031738707987) (lf 3342687) (lf 50031738707987) (lf 50031738707987)) (node (lf 1135011022429913244) (lf 125359358771296) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 1540282755446259734) (lf 7449960491)) (node (node (lf 2885984291) (lf 1245189) (lf 2885984291) (lf 2885984291)) (lf 7822338331541218279556) (lf 68725987057755) (lf 140203773452495))) (node (node (node (lf 188423) (lf 141304358969585) (lf 188423) (lf 188423)) (node (lf 1053944579064422562) (lf 14362001425) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 129207314768067) (lf 1585320401457250336)) (node (node (lf 12013707411) (lf 3359035) (lf 12013707411) (lf 12013707411)) (node (lf 417831) (lf 117660227125306) (lf 417831) (lf 417831)) (lf 8855446076609906966672) (lf 131407277777123)) (node (node (lf 1946378261) (lf 3506535) (lf 1946378261) (lf 1946378261)) (node (lf 140200551866527) (lf 138553901154406) (lf 140200551866527) (lf 140200551866527)) (lf 136904298930391) (lf 8389533803)) (node (node (lf 8338730055520019054755) (lf 15033171973) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 98531217785703672605851654) (lf 123709890977949) (lf 141303419314353))) (node (node (node (lf 630813) (lf 3227907) (lf 630813) (lf 630813)) (node (lf 7449468971) (lf 16912449553) (lf 7449468971) (lf 7449468971)) (lf 13758980293) (lf 9445746397716005191888)) (node (node (lf 117108525703317) (lf 3227975) (lf 117108525703317) (lf 117108525703317)) (node (lf 105016045559987) (lf 128656283091016) (lf 105016045559987) (lf 105016045559987)) (lf 14295916691) (lf 57731273498697)) (node (node (lf 14832607389) (lf 3482023) (lf 14832607389) (lf 14832607389)) (lf 5033746499) (lf 8265118743802991411352) (lf 13429788193594112835628)) (node (node (lf 8412526040113556504708) (lf 139271) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1646665) (lf 9298167940976811278492) (lf 1859763))) (node (node (node (lf 385055) (lf 3260685) (lf 385055) (lf 385055)) (node (lf 7583703087) (lf 2031768) (lf 7583703087) (lf 7583703087)) (lf 7449862223) (lf 15504023779)) (node (node (lf 963853893275631750) (lf 3375445) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094124077) (lf 123159664394326) (lf 4094124077) (lf 4094124077)) (lf 121510599237829) (lf 132506789388457)) (node (node (lf 12819095703) (lf 3506557) (lf 12819095703) (lf 12819095703)) (lf 55530236715075) (lf 122610379350171) (lf 69826438291503)) (node (node (lf 97318121824393) (lf 14362001415) (lf 97318121824393) (lf 97318121824393)) (lf 119310502125705) (lf 69825364451359) (lf 8523833403))))) (node (node (node (node (node (lf 286727) (lf 1711436586065559612) (lf 286727) (lf 286727)) (node (lf 1044931881915957412) (lf 15033491552) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 128107668906181) (lf 123710025195727)) (node (node (lf 1695889) (lf 3244303) (lf 1695889) (lf 1695889)) (node (lf 132503030849705) (lf 13423149128) (lf 132503030849705) (lf 132503030849705)) (lf 13893198023) (lf 15504007363)) (node (node (lf 119307280490633) (lf 3359063) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107757) (lf 16644751446) (lf 8389107757) (lf 8389107757)) (lf 8117540287063797563540) (lf 136905372803241)) (node (node (lf 6509830175) (lf 3441023) (lf 6509830175) (lf 6509830175)) (lf 55531042086981) (lf 122610245066907) (lf 132507192090799))) (node (node (node (lf 1089541) (lf 141304358887615) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 1245329) (lf 102815948431523) (lf 102815948431523)) (lf 12175256455500821782594) (lf 8265145767599913156766)) (node (node (lf 1712273) (lf 3227941) (lf 1712273) (lf 1712273)) (node (lf 12550824083) (lf 14631207002) (lf 12550824083) (lf 12550824083)) (lf 123709085573325) (lf 1044961022799544484)) (node (node (lf 102814874558611) (lf 3490145) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341807) (lf 138553498501216) (lf 4228341807) (lf 4228341807)) (lf 122609976533143) (lf 109412288176132714901618730)) (node (node (lf 6644129827) (lf 1474693) (lf 6644129827) (lf 6644129827)) (lf 1630279) (lf 53332555767885) (lf 9372026984762365821102))) (node (node (node (lf 1368199) (lf 141304224686305) (lf 1368199) (lf 1368199)) (node (lf 368677) (lf 15033573472) (lf 368677) (lf 368677)) (lf 1679437) (lf 123710025179345)) (node (node (lf 12013756563) (lf 3350935) (lf 12013756563) (lf 12013756563)) (node (lf 4228177943) (lf 128655343566906) (lf 4228177943) (lf 4228177943)) (lf 6107603027) (lf 128108608413863)) (node (node (lf 4093878293) (lf 3457387) (lf 4093878293) (lf 4093878293)) (node (lf 139650795946142) (lf 139653681234026) (lf 139650795946142) (lf 139650795946142)) (lf 123709622493385) (lf 7181475885)) (node (node (lf 125905424130211) (lf 15436128358) (lf 125905424130211) (lf 125905424130211)) (lf 127007486189767) (lf 139103053766813) (lf 1153054011731607728))) (node (node (node (lf 1286277) (lf 3449251) (lf 1286277) (lf 1286277)) (node (lf 11879702695) (lf 1474712) (lf 11879702695) (lf 11879702695)) (lf 990906280989769924) (lf 9445746396616225063072)) (node (node (lf 7822230220957683957892) (lf 3457353) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916399583387) (lf 117661971955796) (lf 103916399583387) (lf 103916399583387)) (lf 14698569875) (lf 136904835916005)) (node (node (lf 4228112411) (lf 3506547) (lf 4228112411) (lf 4228112411)) (lf 13624713411) (lf 1794139) (lf 69826572574827)) (node (node (lf 6912598055) (lf 1245319) (lf 6912598055) (lf 6912598055)) (lf 99135754491495030974873608) (lf 53332690034767) (lf 17181909224)))) (node (node (node (node (lf 548899) (lf 140754468700348) (lf 548899) (lf 548899)) (node (lf 1044931881915941000) (lf 15436144742) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 128107132035209) (lf 140202833862871)) (node (node (lf 1433759) (lf 3178773) (lf 1433759) (lf 1433759)) (node (lf 1080961229026295952) (lf 15033761888) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 16040714439) (lf 8634112179769926238370)) (node (node (lf 972861642219094152) (lf 3490135) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139100906021045) (lf 125358956118106) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573102740) (lf 9150666052579048063144)) (node (node (lf 123705863938201) (lf 57349) (lf 123705863938201) (lf 123705863938201)) (lf 117111747289283) (lf 999920078253867162) (lf 140203907735759))) (node (node (node (lf 565253) (lf 140754603065534) (lf 565253) (lf 565253)) (node (lf 129204361715875) (lf 1474705) (lf 129204361715875) (lf 129204361715875)) (lf 129206509478091) (lf 1843297)) (node (node (lf 3422724115) (lf 3309867) (lf 3422724115) (lf 3422724115)) (node (lf 99517816152213) (lf 15704948842) (lf 99517816152213) (lf 99517816152213)) (lf 132506252353743) (lf 61029808365607)) (node (node (lf 120407194820755) (lf 3424613) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341855) (lf 131956697071716) (lf 8523341855) (lf 8523341855)) (lf 999917878962077846) (lf 129207851638955)) (node (node (lf 12013838499) (lf 13422862408) (lf 12013838499) (lf 12013838499)) (lf 47834058006599) (lf 68725987057693) (lf 7584211049))) (node (node (node (lf 110512261243017) (lf 1157564759124345056) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992683) (lf 15436226662) (lf 12684992683) (lf 12684992683)) (lf 5436448837) (lf 141302345474265)) (node (node (lf 1243008891726479364) (lf 3547567) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 32439015923739) (lf 139650460008506) (lf 32439015923739) (lf 32439015923739)) (lf 5839151171) (lf 1071984270166999206)) (node (node (lf 12684861595) (lf 3342701) (lf 12684861595) (lf 12684861595)) (node (lf 4094042145) (lf 16913465468) (lf 4094042145) (lf 4094042145)) (lf 119311307448473) (lf 7584129101)) (node (node (lf 99517413531813) (lf 16107217008) (lf 99517413531813) (lf 99517413531813)) (lf 127008023044291) (lf 139103322218701) (lf 1007699))) (node (node (node (lf 1679517) (lf 3383707) (lf 1679517) (lf 1679517)) (node (lf 12819226795) (lf 14362542166) (lf 12819226795) (lf 12819226795)) (lf 6376005711) (lf 6778806339)) (node (node (lf 5838725143) (lf 3244363) (lf 5838725143) (lf 5838725143)) (node (lf 102816351084699) (lf 126458065109076) (lf 102816351084699) (lf 102816351084699)) (lf 1531274456545771588) (lf 132506789404873)) (node (node (lf 10805829787) (lf 3187075) (lf 10805829787) (lf 10805829787)) (lf 14161600707) (lf 104575551798932480008470554) (lf 69826572574799)) (node (node (lf 127005338427555) (lf 1474695) (lf 127005338427555) (lf 127005338427555)) (lf 114912455614661) (lf 69825498701911) (lf 140754200363224)))) (node (node (node (node (lf 1597573) (lf 69826438225983) (lf 1597573) (lf 1597573)) (node (lf 58827026554915) (lf 16107233392) (lf 58827026554915) (lf 58827026554915)) (lf 8560262138234951729288) (lf 122610245099727)) (node (node (lf 1187857) (lf 3227927) (lf 1187857) (lf 1187857)) (node (lf 417827) (lf 16107503728) (lf 417827) (lf 417827)) (lf 53331750412361) (lf 7047258149)) (node (node (lf 32437673631771) (lf 3490139) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100905971869) (lf 16644784218) (lf 139100905971869) (lf 139100905971869)) (lf 12617996332616565440534) (lf 9150666052578913616040)) (node (node (lf 1008894837687255184) (lf 1187845) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 125907840344261) (lf 1810525) (lf 131407411994799))) (node (node (node (lf 1613957) (lf 141304359002361) (lf 1613957) (lf 1613957)) (node (lf 1053937981860438178) (lf 13422960712) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 120410416439491) (lf 1585320401457348688)) (node (node (lf 3422773267) (lf 3359031) (lf 3422773267) (lf 3422773267)) (node (lf 99517749035156) (lf 17047126142) (lf 99517749035156) (lf 99517749035156)) (lf 132506252353737) (lf 13208337187768711561254)) (node (node (lf 981871590655615122) (lf 3408231) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8523341871) (lf 128658296356966) (lf 8523341871) (lf 8523341871)) (lf 136903762043093) (lf 129207784521898)) (node (node (lf 15235080355) (lf 14362386518) (lf 15235080355) (lf 15235080355)) (lf 56630687883331) (lf 123709890978005) (lf 132507192074449))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (node (lf 846773498580123812) (lf 16107315312) (lf 846773498580123812) (lf 846773498580123812)) (lf 630853) (lf 123709622460577)) (node (node (lf 117108525670547) (lf 3342661) (lf 117108525670547) (lf 117108525670547)) (node (lf 94905178124558541550600218) (lf 123158724870216) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 14430150867) (lf 1071983720075411622)) (node (node (lf 14832378013) (lf 3408241) (lf 14832378013) (lf 14832378013)) (lf 4765294659) (lf 136904298930329) (lf 8389435469)) (node (node (lf 6641602578041397330052) (lf 16912523388) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8486466154191170060422) (lf 9298167940976811344076) (lf 679987))) (node (node (node (lf 385041) (lf 3178765) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 15436284006) (lf 16040583343) (lf 16040583343)) (lf 7449731147) (lf 6913024035)) (node (node (lf 118208171548823) (lf 3211601) (lf 118208171548823) (lf 118208171548823)) (node (lf 846779546229620890) (lf 138552693194836) (lf 846779546229620890) (lf 846779546229620890)) (lf 1531274456545656852) (lf 128108608430249)) (node (node (lf 10671579287) (lf 3416479) (lf 10671579287) (lf 10671579287)) (lf 8338874188302428700867) (lf 104576584825607806998102042) (lf 69826438324303)) (node (node (lf 1035923583015338118) (lf 13422878792) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 128107132035271) (lf 52232909938767) (lf 8389615675)))) (node (node (node (node (lf 1335443) (lf 14093884496544365527102) (lf 1335443) (lf 1335443)) (node (lf 10994736874783114616866) (lf 16912539772) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 58829979623499) (lf 140202699612319)) (node (node (lf 663569) (lf 3277083) (lf 663569) (lf 663569)) (node (lf 12550840499) (lf 12483723322) (lf 12550840499) (lf 12550840499)) (lf 62128917192777) (lf 125909316706469)) (node (node (lf 10404224882845128286226) (lf 3375457) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1135011022429847708) (lf 126458870415456) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 12617996332616565440534) (lf 7181459531)) (node (node (lf 3422855203) (lf 1245317) (lf 3422855203) (lf 3422855203)) (lf 8412634141899923931268) (lf 53332555816989) (lf 140203773452463))) (node (node (node (lf 319495) (lf 141304358969569) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 14362484822) (lf 1417261) (lf 1417261)) (lf 981897982156300482) (lf 1585320401323032608)) (node (node (lf 14161191059) (lf 3391803) (lf 14161191059) (lf 14161191059)) (node (lf 417815) (lf 119859250413626) (lf 417815) (lf 417815)) (lf 8855446076609906933904) (lf 128108608643271)) (node (node (lf 4093878299) (lf 3539303) (lf 4093878299) (lf 4093878299)) (node (lf 105015844126878) (lf 139653412798566) (lf 105015844126878) (lf 105015844126878)) (lf 123709622509721) (lf 7584178253)) (node (node (lf 1351717) (lf 15033475168) (lf 1351717) (lf 1351717)) (lf 113812943986883) (lf 121510733455565) (lf 132506789224625))) (node (node (node (lf 9887797121271134814212) (lf 3260675) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7449468967) (lf 16912621692) (lf 7449468967) (lf 7449468967)) (lf 14832738507) (lf 8302034753247350751392)) (node (node (lf 117110136316053) (lf 3342663) (lf 117110136316053) (lf 117110136316053)) (node (lf 105016045559979) (lf 131954818023496) (lf 105016045559979) (lf 105016045559979)) (lf 14698602707) (lf 62129454243913)) (node (node (lf 8117414157133615939732) (lf 3359091) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 6644359235) (lf 9150593986187843240088) (lf 13429788190295175299116)) (node (node (lf 8412526040113757855876) (lf 1187847) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 44535120453701) (lf 9298154428528259072156) (lf 1728691))) (node (node (node (lf 647199) (lf 3293453) (lf 647199) (lf 647199)) (node (lf 7583703085) (lf 16912679036) (lf 7583703085) (lf 7583703085)) (lf 14027448523) (lf 15772459235)) (node (node (lf 963857191877664902) (lf 3391829) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 4094124061) (lf 125358687682646) (lf 4094124061) (lf 4094124061)) (lf 121510599237781) (lf 136904835899593)) (node (node (lf 14966579351) (lf 3539325) (lf 14966579351) (lf 14966579351)) (lf 46734412128323) (lf 121510733439179) (lf 110620845065368920025317422)) (node (node (lf 97318121808009) (lf 14362402902) (lf 97318121808009) (lf 97318121808009)) (lf 128106595147913) (lf 69825364418639) (lf 8255266907))))) (node (node (node (node (node (lf 548871) (lf 141304224522429) (lf 548871) (lf 548871)) (node (lf 8560081976655523119240) (lf 15301640199) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119310502109321) (lf 140202833862875)) (node (node (lf 1302663) (lf 3260687) (lf 1302663) (lf 1302663)) (node (lf 132503030833321) (lf 14228455508) (lf 132503030833321) (lf 132503030833321)) (lf 14966972619) (lf 15504007331)) (node (node (lf 720660063086346376) (lf 3408215) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8389107741) (lf 138552827412566) (lf 8389107741) (lf 8389107741)) (lf 990910679573217428) (lf 132506789159081)) (node (node (lf 6509830173) (lf 3473791) (lf 6509830173) (lf 6509830173)) (lf 97926681079912863791333380) (lf 122610245001371) (lf 140203907735783))) (node (node (node (lf 73733) (lf 141304358756543) (lf 73733) (lf 73733)) (node (lf 129204227498147) (lf 1376273) (lf 129204227498147) (lf 129204227498147)) (lf 12175328513094859710530) (lf 9371954918371161194654)) (node (node (lf 1204243) (lf 3309861) (lf 1204243) (lf 1204243)) (node (lf 837768498751226002) (lf 15033860192) (lf 837768498751226002) (lf 837768498751226002)) (lf 132505178595533) (lf 125909249589412)) (node (node (lf 120407060603027) (lf 3514795) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341883) (lf 139653010145376) (lf 8523341883) (lf 8523341883)) (lf 999917878962176198) (lf 131407411962059)) (node (node (lf 87650737709102135901454371) (lf 12482723845) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 43435608825923) (lf 68725987057749) (lf 9372026984762097385646))) (node (node (node (lf 1630343) (lf 141303956250849) (lf 1630343) (lf 1630343)) (node (lf 499757) (lf 15301640209) (lf 499757) (lf 499757)) (lf 5436448843) (lf 141302345490649)) (node (node (lf 14161240211) (lf 3408193) (lf 14161240211) (lf 14161240211)) (node (lf 1396149972701069334) (lf 131953878499386) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 5704933443) (lf 131407143526567)) (node (node (lf 6241361941) (lf 3539307) (lf 6241361941) (lf 6241361941)) (node (lf 1144019321196232862) (lf 16644964464) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 136904298930389) (lf 8389484621)) (node (node (lf 99517413499043) (lf 15704342533) (lf 99517413499043) (lf 99517413499043)) (lf 127008023060679) (lf 123709890928845) (lf 9445818464106941382832))) (node (node (node (lf 1417349) (lf 3482023) (lf 1417349) (lf 1417349)) (node (lf 12819243183) (lf 12483493946) (lf 12819243183) (lf 12819243183)) (lf 1695823) (lf 1859683)) (node (node (lf 7822230220957885309060) (lf 3490121) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015911276715) (lf 119860995244116) (lf 105015911276715) (lf 105015911276715)) (lf 8043744303020015894674) (lf 128108608659657)) (node (node (lf 6375596059) (lf 3539315) (lf 6375596059) (lf 6375596059)) (lf 14161584323) (lf 51133398212635) (lf 69826572574823)) (node (node (lf 96218610196643) (lf 1376263) (lf 96218610196643) (lf 96218610196643)) (lf 12101532526851584983048) (lf 69825498701915) (lf 17181909208)))) (node (node (node (node (lf 9518817198302440767492) (lf 140754468700348) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1400875) (lf 15704342535) (lf 1400875) (lf 1400875)) (lf 8560262142083443769540) (lf 123710025162911)) (node (node (lf 1695903) (lf 3195157) (lf 1695903) (lf 1695903)) (node (lf 1080961228892078224) (lf 15302197348) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 16040845519) (lf 1876069)) (node (node (lf 972865490711134344) (lf 3359067) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 139100906021037) (lf 126458467762266) (lf 139100906021037) (lf 139100906021037)) (lf 1761367) (lf 8855486620552901755048)) (node (node (lf 725166411895472272) (lf 1105925) (lf 725166411895472272) (lf 725166411895472272)) (lf 125907840311491) (lf 999920078253801626) (lf 140203907735727))) (node (node (node (lf 1122437) (lf 140754602934462) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 12482723857) (lf 129205167055019) (lf 129205167055019)) (lf 120410282221763) (lf 53332690051105)) (node (node (lf 5570207763) (lf 3457327) (lf 5570207763) (lf 5570207763)) (node (lf 103915996881045) (lf 16107602032) (lf 103915996881045) (lf 103915996881045)) (lf 123709085556937) (lf 56631493189671)) (node (node (lf 120409073901723) (lf 3457381) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341883) (lf 16644866148) (lf 8523341883) (lf 8523341883)) (lf 999917328870719638) (lf 130857656139978)) (node (node (lf 15235063971) (lf 14227767301) (lf 15235063971) (lf 15235063971)) (lf 56630151028807) (lf 68725718556749) (lf 7584210993))) (node (node (node (lf 6198790635083801870468) (lf 1157564758855909600) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686309) (lf 15704342545) (lf 11879686309) (lf 11879686309)) (lf 6241787981) (lf 123709890961569)) (node (node (lf 99516071190675) (lf 3424579) (lf 99516071190675) (lf 99516071190675)) (node (lf 94902964506261946789871642) (lf 116561655005256) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 5839151123) (lf 8781695141208057757862)) (node (node (lf 14832345243) (lf 3285391) (lf 14832345243) (lf 14832345243)) (node (lf 401441) (lf 17047683198) (lf 401441) (lf 401441)) (lf 136903762026649) (lf 7584129069)) (node (node (lf 125905692598437) (lf 2031621) (lf 125905692598437) (lf 125905692598437)) (lf 127008023109831) (lf 139103322218653) (lf 1007667))) (node (node (node (lf 1679533) (lf 3178761) (lf 1679533) (lf 1679533)) (node (lf 16040452267) (lf 14630977626) (lf 16040452267) (lf 16040452267)) (lf 7449747535) (lf 6778806307)) (node (node (lf 10256777031044682629126) (lf 3260747) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221098) (lf 128657088397396) (lf 855787295844221098) (lf 855787295844221098)) (lf 1531274456545771540) (lf 132506789404841)) (node (node (lf 10805829783) (lf 3219847) (lf 10805829783) (lf 10805829783)) (lf 15235342531) (lf 104576584825608357357961242) (lf 69826572574767)) (node (node (lf 783718705347707014) (lf 12482723847) (lf 783718705347707014) (lf 783718705347707014)) (lf 119310502125765) (lf 53332690001951) (lf 8523849851)))) (node (node (node (node (lf 1204359) (lf 1720444884832075870) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 2031623) (lf 58827831894059) (lf 58827831894059)) (lf 8560262142083443769480) (lf 140202699612375)) (node (node (lf 139273) (lf 3162395) (lf 139273) (lf 139273)) (node (lf 417811) (lf 2031784) (lf 417811) (lf 417811)) (lf 62128917192783) (lf 13134550210374361710628)) (node (node (lf 50031738724379) (lf 3342685) (lf 50031738724379) (lf 50031738724379)) (node (lf 851282596235411612) (lf 138553095848026) (lf 851282596235411612) (lf 851282596235411612)) (lf 1540282755446358038) (lf 1925227)) (node (node (lf 1335331) (lf 1089553) (lf 1335331) (lf 1335331)) (lf 125908377215173) (lf 53332555817045) (lf 140203773485263))) (node (node (node (lf 1105927) (lf 141304359002353) (lf 1105927) (lf 1105927)) (node (lf 1053944579064430763) (lf 14227767313) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 129206509461699) (lf 1585320401457348640)) (node (node (lf 10134659219) (lf 3424567) (lf 10134659219) (lf 10134659219)) (node (lf 846776247694688404) (lf 109963645616186) (lf 846776247694688404) (lf 846776247694688404)) (lf 8265082710607389065360) (lf 13208364209916567142438)) (node (node (lf 981886983818403986) (lf 3424615) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341855) (lf 131956831289446) (lf 8523341855) (lf 8523341855)) (lf 119311441764505) (lf 1071985919098699946)) (node (node (lf 12013887651) (lf 14630469637) (lf 12013887651) (lf 12013887651)) (lf 56630687948871) (lf 123709890977997) (lf 132507192074417))) (node (node (node (lf 368657) (lf 3195139) (lf 368657) (lf 368657)) (node (lf 1433647) (lf 2031633) (lf 1433647) (lf 1433647)) (lf 761933) (lf 141302345441441)) (node (node (lf 117110136283283) (lf 3162439) (lf 117110136283283) (lf 117110136283283)) (node (lf 94905178115550791936065562) (lf 125357748158536) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14698586323) (lf 1908841)) (node (node (lf 12684861589) (lf 3441009) (lf 12684861589) (lf 12684861589)) (lf 5033730115) (lf 136903761928345) (lf 8389435437)) (node (node (lf 8412490009117514285188) (lf 17046683653) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8486466157489772093574) (lf 8265136760400524181660) (lf 1666398938913718322))) (node (node (node (lf 647185) (lf 3195149) (lf 647185) (lf 647185)) (node (lf 8781505959783715651750) (lf 15704719466) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6375989319) (lf 7181459523)) (node (node (lf 118208171532435) (lf 3260753) (lf 118208171532435) (lf 118208171532435)) (node (lf 855786745484361882) (lf 139652204838996) (lf 855786745484361882) (lf 855786745484361882)) (lf 119311307530389) (lf 136905372803301)) (node (node (lf 12819095707) (lf 3441021) (lf 12819095707) (lf 12819095707)) (lf 1613893) (lf 122610379350227) (lf 69826438324271)) (node (node (lf 92919941079177) (lf 14227767303) (lf 92919941079177) (lf 92919941079177)) (lf 114912455614601) (lf 69825364451415) (lf 8523833451)))) (node (node (node (node (lf 1597587) (lf 1720444884026638398) (lf 1597587) (lf 1597587)) (node (lf 10994736881380318609451) (lf 17046683655) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 58829174300739) (lf 140202699579599)) (node (node (lf 1187977) (lf 3424547) (lf 1187977) (lf 1187977)) (node (lf 12148170915) (lf 13423247432) (lf 12148170915) (lf 12148170915)) (lf 101553901283135817486237712) (lf 128108474179749)) (node (node (lf 10404368998033204142098) (lf 3408225) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1135011022027194524) (lf 128657893703776) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 119311441748167) (lf 7181459499)) (node (node (lf 2886000675) (lf 1376261) (lf 2886000675) (lf 2886000675)) (lf 8412670170696942895236) (lf 51133398294605) (lf 9372026984762366017742))) (node (node (node (lf 581639) (lf 141304358904033) (lf 581639) (lf 581639)) (node (lf 4094009387) (lf 14630469649) (lf 4094009387) (lf 4094009387)) (lf 1053955576194228418) (lf 123710025212121)) (node (node (lf 10403111059) (lf 3440955) (lf 10403111059) (lf 10403111059)) (node (lf 516119) (lf 123157785346106) (lf 516119) (lf 516119)) (lf 8855446076609772716176) (lf 128108608643239)) (node (node (lf 2214830101) (lf 3211625) (lf 2214830101) (lf 2214830101)) (node (lf 139650796044462) (lf 131957099724906) (lf 139650796044462) (lf 139650796044462)) (lf 136903762043081) (lf 7584178221)) (node (node (lf 1315075282931302404) (lf 15301640197) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 118210990497987) (lf 139103053766869) (lf 1153054011731804368))) (node (node (node (lf 1286289) (lf 3326211) (lf 1286289) (lf 1286289)) (node (lf 7449600047) (lf 17046683665) (lf 7449600047) (lf 7449600047)) (lf 14027432133) (lf 9445746397716005191840)) (node (node (lf 117110136348821) (lf 3375433) (lf 117110136348821) (lf 117110136348821)) (node (lf 105016045559963) (lf 16644636744) (lf 105016045559963) (lf 105016045559963)) (lf 14430134467) (lf 62129454227529)) (node (node (lf 1302559) (lf 3391859) (lf 1302559) (lf 1302559)) (lf 6644392003) (lf 9150562459341049888920) (lf 13429788193593710182444)) (node (node (lf 1368103) (lf 1105937) (lf 1368103) (lf 1368103)) (lf 57729796874309) (lf 9298167940976408625308) (lf 15168323762))) (node (node (node (lf 9961593105864873607174) (lf 3326221) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11216124826914795126800) (lf 17046896766) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14027448519) (lf 15369789635)) (node (node (lf 963857191810515078) (lf 3424597) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107771) (lf 126458199326806) (lf 8389107771) (lf 8389107771)) (lf 119311307415701) (lf 136904835899561)) (node (node (lf 14966841503) (lf 3359103) (lf 14966841503) (lf 14966841503)) (lf 55531042021443) (lf 121510733439131) (lf 132507192090855)) (node (node (lf 128104984289445) (lf 14630469639) (lf 128104984289445) (lf 128104984289445)) (lf 119311039013061) (lf 69825364418591) (lf 8255266875))))) (node (node (node (node (node (lf 286739) (lf 17181941980) (lf 286739) (lf 286739)) (node (lf 1044928033423917192) (lf 15301927012) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 128106595131529) (lf 123710025195679)) (node (node (lf 1433735) (lf 3293455) (lf 1433735) (lf 1433735)) (node (lf 797232803100295312) (lf 14362673238) (lf 797232803100295312) (lf 797232803100295312)) (lf 16040714443) (lf 15772442819)) (node (node (lf 7969714099905612644488) (lf 3424599) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103916399665325) (lf 139652339056726) (lf 103916399665325) (lf 103916399665325)) (lf 972894631594852500) (lf 136904835670185)) (node (node (lf 123705863954589) (lf 3506559) (lf 123705863954589) (lf 123705863954589)) (lf 117111478853827) (lf 120410684874907) (lf 132507192058063))) (node (node (node (lf 172037) (lf 140203773386943) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 1376401) (lf 129205167038635) (lf 129205167038635)) (lf 113813212455107) (lf 9371954918371161129118)) (node (node (lf 1543675923) (lf 3162411) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995749) (lf 15302295652) (lf 103915996995749) (lf 103915996995749)) (lf 123709085573321) (lf 127558718357668)) (node (node (lf 120409073885339) (lf 3375461) (lf 120409073885339) (lf 120409073885339)) (node (lf 1040447) (lf 126459138850916) (lf 1040447) (lf 1040447)) (lf 999917878962176150) (lf 131407411962027)) (node (node (lf 11208532131) (lf 12483338298) (lf 11208532131) (lf 11208532131)) (lf 47833655337027) (lf 53332555767837) (lf 9372022478413690945710))) (node (node (node (lf 1122313) (lf 1157564759124410608) (lf 1122313) (lf 1122313)) (node (lf 11879686315) (lf 15302008932) (lf 11879686315) (lf 11879686315)) (lf 5167996997) (lf 141302345490641)) (node (node (lf 7748434236364146507923) (lf 3440961) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 16644522042) (lf 1531963) (lf 1531963)) (lf 5704933395) (lf 131407143297191)) (node (node (lf 10805813403) (lf 3178861) (lf 10805813403) (lf 10805813403)) (node (lf 4228259873) (lf 138554572243056) (lf 4228259873) (lf 4228259873)) (lf 123709622493337) (lf 8389484589)) (node (node (lf 125905692565667) (lf 15704563818) (lf 125905692565667) (lf 125905692565667)) (lf 118211393151171) (lf 139103322218709) (lf 1153054011328954544))) (node (node (node (lf 1679493) (lf 3514795) (lf 1679493) (lf 1679493)) (node (lf 16040468655) (lf 13423018056) (lf 16040468655) (lf 16040468655)) (lf 5436465227) (lf 6913040483)) (node (node (lf 1237015) (lf 3162443) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 123159530176596) (lf 105015911276699) (lf 105015911276699)) (lf 1744981) (lf 128108608659625)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (lf 15235326147) (lf 50033349713947) (lf 62129856897103)) (node (node (lf 127004935774371) (lf 1376391) (lf 127004935774371) (lf 127004935774371)) (lf 12101532530700077023240) (lf 53332690034719) (lf 16712007896)))) (node (node (node (node (lf 1204357) (lf 16980345020) (lf 1204357) (lf 1204357)) (node (lf 32438747504683) (lf 15704580202) (lf 32438747504683) (lf 32438747504683)) (lf 7969930299079227113608) (lf 140202833862863)) (node (node (lf 1695919) (lf 3227925) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 15436415078) (lf 1466419) (lf 1466419)) (lf 8781650092566125297862) (lf 6778806341)) (node (node (lf 972865490711117960) (lf 3391835) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 139100906021021) (lf 128657491050586) (lf 139100906021021) (lf 139100906021021)) (lf 52232641372183) (lf 9150634525732254580904)) (node (node (lf 1008894837821505680) (lf 1089543) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 125908377182403) (lf 990912328639266970) (lf 140203773485287))) (node (node (node (lf 1220741) (lf 1153061708313116862) (lf 1220741) (lf 1220741)) (node (lf 129205167022243) (lf 12483436602) (lf 129205167022243) (lf 129205167022243)) (lf 129206375243971) (lf 53332689952801)) (node (node (lf 1812127763) (lf 3178801) (lf 1812127763) (lf 1812127763)) (node (lf 103366241173668) (lf 2031796) (lf 103366241173668) (lf 103366241173668)) (lf 132505178579145) (lf 13208364209916567371846)) (node (node (lf 120409073868947) (lf 3506533) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705583) (lf 138553766936676) (lf 69823216705583) (lf 69823216705583)) (lf 123709622509781) (lf 130857656139946)) (node (node (lf 11476983971) (lf 14228168788) (lf 11476983971) (lf 11476983971)) (lf 56630687899719) (lf 68725718556701) (lf 13577312605488242360368))) (node (node (node (lf 7379382255801213173892) (lf 1157563659344281824) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12685025453) (lf 15704662122) (lf 12685025453) (lf 12685025453)) (lf 663629) (lf 141302345474257)) (node (node (lf 117108257235091) (lf 3178821) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124558541550665770) (lf 117661166649416) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6107586627) (lf 1044962122311188646)) (node (node (lf 10805813397) (lf 3342703) (lf 10805813397) (lf 10805813397)) (node (lf 1441185969645944864) (lf 139654889193596) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 136904298930377) (lf 8389533773)) (node (node (lf 125906229469349) (lf 2031749) (lf 125906229469349) (lf 125906229469349)) (lf 7896134315035445444742) (lf 139103053717709) (lf 811091))) (node (node (node (lf 918828892453732484) (lf 3211529) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819226791) (lf 15033630816) (lf 12819226791) (lf 12819226791)) (lf 5302214727) (lf 7181492323)) (node (node (lf 87421443301523) (lf 3342667) (lf 87421443301523) (lf 87421443301523)) (node (lf 855787295844221082) (lf 131955623329876) (lf 855787295844221082) (lf 855787295844221082)) (lf 1531270608053633044) (lf 136904835915977)) (node (node (lf 12819112095) (lf 3375485) (lf 12819112095) (lf 12819112095)) (lf 14161633475) (lf 104576584825608357357895706) (lf 69826438324327)) (node (node (lf 1035920284480454790) (lf 12483354682) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 128106595147973) (lf 69825498701903) (lf 8389615723)))) (node (node (node (node (lf 1335431) (lf 1720444884832075838) (lf 1335431) (lf 1335431)) (node (lf 58827831861283) (lf 2031751) (lf 58827831861283) (lf 58827831861283)) (lf 8560262142083443753096) (lf 122610245099679)) (node (node (lf 270353) (lf 3195163) (lf 270353) (lf 270353)) (node (lf 3959840803) (lf 16912810108) (lf 3959840803) (lf 3959840803)) (lf 53331750395977) (lf 128108474425541)) (node (node (lf 50031738740763) (lf 3318163) (lf 50031738740763) (lf 50031738740763)) (node (lf 1135011022429913260) (lf 139652607492186) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1540278906820018198) (lf 7449960523)) (node (node (lf 2617548835) (lf 1187973) (lf 2617548835) (lf 2617548835)) (lf 125908377247941) (lf 53332555817037) (lf 140203773485231))) (node (node (node (lf 73735) (lf 141304359002337) (lf 73735) (lf 73735)) (node (lf 1053944578930204834) (lf 14228267092) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129207314800843) (lf 12986944728738600452128)) (node (node (lf 10403094675) (lf 3522871) (lf 10403094675) (lf 10403094675)) (node (lf 103366241058964) (lf 116560715481146) (lf 103366241058964) (lf 103366241058964)) (lf 8855378520966094717072) (lf 13208364209366475784230)) (node (node (lf 1286173) (lf 3457383) (lf 1286173) (lf 1286173)) (node (lf 140200551866543) (lf 16644882534) (lf 140200551866543) (lf 140200551866543)) (lf 123709622509769) (lf 7584178277)) (node (node (lf 15235113123) (lf 14630821978) (lf 15235113123) (lf 15235113123)) (lf 98530627489893313900199942) (lf 139103322218715) (lf 141303419314385))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (node (lf 3154468903) (lf 2031761) (lf 3154468903) (lf 3154468903)) (lf 14027432139) (lf 141302345375905)) (node (node (lf 99516339658901) (lf 3211591) (lf 99516339658901) (lf 99516339658901)) (node (lf 94905178124557991190806554) (lf 126457259802696) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14295916739) (lf 62129454243941)) (node (node (lf 14832345237) (lf 3457393) (lf 14832345237) (lf 14832345237)) (lf 6644342851) (lf 9150593986187843240136) (lf 13429734147099646853164)) (node (node (lf 8412526037914533249156) (lf 17046741118) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8486466157489704943750) (lf 9298167940976811344028) (lf 1859795))) (node (node (node (lf 647175) (lf 3244301) (lf 647175) (lf 647175)) (node (lf 1450033) (lf 16107372656) (lf 1450033) (lf 1450033)) (lf 7449731143) (lf 7181459491)) (node (node (lf 711652314142883974) (lf 3342673) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1548349) (lf 119861129461846) (lf 1548349) (lf 1548349)) (lf 121510330785941) (lf 132506789388489)) (node (node (lf 14966579355) (lf 3473789) (lf 14966579355) (lf 14966579355)) (lf 46734143692867) (lf 122610379350219) (lf 69826438291535)) (node (node (lf 128104447402149) (lf 14228185172) (lf 128104447402149) (lf 128104447402149)) (lf 128107668906183) (lf 69825364451407) (lf 8523833435)))) (node (node (node (node (lf 1597603) (lf 14093884496544365527102) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 17046757502) (lf 102816082665643) (lf 102816082665643)) (lf 58829979639883) (lf 140202699579551)) (node (node (lf 1319057) (lf 3522851) (lf 1319057) (lf 1319057)) (node (lf 12148170899) (lf 14228553812) (lf 12148170899) (lf 12148170899)) (lf 101553901350691461298487312) (lf 127558718603460)) (node (node (lf 102815008792731) (lf 3440993) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 131956428636256) (lf 1564735) (lf 1564735)) (lf 122610110881991) (lf 7181262891)) (node (node (lf 3422871587) (lf 1376389) (lf 3422871587) (lf 3422871587)) (lf 8412670172895966150788) (lf 68725718605909) (lf 9372026984762366017710))) (node (node (node (lf 1122439) (lf 141304224751857) (lf 1122439) (lf 1122439)) (node (lf 368683) (lf 14630920282) (lf 368683) (lf 368683)) (lf 1053962173398221003) (lf 123710025212113)) (node (node (lf 12013723795) (lf 3506491) (lf 12013723795) (lf 12013723795)) (node (lf 319511) (lf 125356808634426) (lf 319511) (lf 319511)) (lf 1728595) (lf 131407277777095)) (node (node (lf 4093911069) (lf 3391851) (lf 4093911069) (lf 4093911069)) (node (lf 139650796044446) (lf 16644915306) (lf 139650796044446) (lf 139650796044446)) (lf 119311441666201) (lf 8389484645)) (node (node (lf 95119098552483) (lf 15301910628) (lf 95119098552483) (lf 95119098552483)) (lf 127007083520195) (lf 121510733455517) (lf 1153054011731804336))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 91277957943850287122169894) (lf 17046839422) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14832771277) (lf 9445746397716005126304)) (node (node (lf 6641530511650192507012) (lf 3408201) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916399648939) (lf 138551887888456) (lf 103916399648939) (lf 103916399648939)) (lf 14430134419) (lf 1621357445551784008)) (node (node (lf 2214846491) (lf 3424627) (lf 2214846491) (lf 2214846491)) (lf 97322144410151951708749891) (lf 9150593986187843141784) (lf 1957999)) (node (node (lf 56628003266595) (lf 1187975) (lf 56628003266595) (lf 56628003266595)) (lf 12101532530700077023300) (lf 1826911) (lf 141303956185305))) (node (node (node (lf 1302673) (lf 3162383) (lf 1302673) (lf 1302673)) (node (lf 97318524526761) (lf 1474728) (lf 97318524526761) (lf 97318524526761)) (lf 14966989007) (lf 15369789603)) (node (node (lf 119307280507017) (lf 3473749) (lf 119307280507017) (lf 119307280507017)) (node (lf 68723570860077) (lf 128657222615126) (lf 68723570860077) (lf 68723570860077)) (lf 121510330671253) (lf 128108474212521)) (node (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 46734412161093) (lf 121510733373595) (lf 140203907735787)) (node (node (lf 128104447385737) (lf 14630838362) (lf 128104447385737) (lf 128104447385737)) (lf 128107132035269) (lf 105784551419033653416149022) (lf 8255135803))))))
set_option maxRecDepth 524288 in
private def p2470574 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2404401886712f12eae5d5897c98eb166431a4c738dd21f82236c46d102931c624d89c898df18042934c6d92e624a2635c7010fc131a63b786b6912b25ac44a4c678e0e1f9a632c17d0685318e40c8479102d318614d82ee910301f408e8881112f25b444b4c5f8872163a62ec51108ee205262dc30b05dd316615686a498a300ac0138c5098af073c37f86a098ab210c4034c53872e01ba628c4c109dd313e17e8802989b20dc4034c4b8c26312621b8590988f16942794c458f0a20aa621c97312e1310629987e6987f14cc3f243f38a7220ec30586610a4e14ac26e847d0fc20fcc1e84bf18056009c5f84c3d8bbe206261dc4d30a5130e629e87e0986f21844994c1f8cce307a61ac67d0d4930ce30b852c98630c2c4044c2f8cf230b60e786a0985313546144c2b88721642614c5b30b15309e37c86a0984b187c3c680909847219c4804c2190821f9260fc02b0052009434a8927125221ac430895b11be1f541f284bf074614a260ec4ef183724b460cc95911fd305e46f8c1592e623ea609c3950d4d30464bf897c981f1f641574c0d8c2a14b2605c599100530263338694980f20ec42089d50fda274245cc86b11712fbe1e28bee980b0e5420b4c038dc61f82600c86711c92ffe2e3880697fb0ed428884790d5d2fee4838969130523664b388d897f319bc3ea4bf7875e0f925fac4c90be60ed42884bf38cf22d625f8c4c309dd2fbe26985310a512fb642287e097d70f14377853d0d9e1f5c2944be992fe24c25f3c46100dd2f961c0869497c705642ec845b0e652f8641d8bdf8aa61f925eec7fb09861f525edc45b100d2f6626985330a4d2f3e2458bce97af1e6c245809097ab08bc39a4bd383ce1bc43674bd18efa1cd25e7c27301212f3641c882897971a140104b9f8cd21c8a5cec22905e92e365c68b1d0fde2c8c3fa8b25173e2e744034bc98ec22c6a5e3c7db05c2162a5e2c21f05e12f0e19c833701212e7e5c68b1d0fde2c8c3fd8b090b82290c4dd85c300de0c343fa8b9f16492f0639b8b1e977f1e2c5dec83510512eee07580e916e524de4ac8936976303242764b8d971a2eec5924b93817e1f725c7c3390c3e20c25c6cbb116462e345c7822d045e089c5218a0313761fdc5c98b09087210dc2188b9100420244037812f0546170c5dc4bbb97622c8c5c78b8d0e5208b45218a0317760ce40488485173a20a25ddcb8f171a2ec45918729173a20aa5cdc87317352ec65c68b8f045a08bc1138a43140626ec3f687f1164a2c2421c843708622e44010809100de2ec409782a3067205641774bb985de05f42c54bb1971a2e3c116822f1486280c4dd87ed0fe22c945848439176200845dbc12f0b152ed6432892c97671f2c5d1c38109d52e8628a84ed172f2eac4814b8d9376280c5c7822f171a2e4458487f116461fdc5cb8b2497371d3402d4b8d971e08b41138a43140626ec5cd8b8d164a1fb43fb8b23161204b4097812701222e14037872d0b8212342c44b8d9736290c50189bb172e2c8c3f88b09025a04bc5c68b850e592e5e5cb8b9e97372e5c5cd859117412e6e5cb8b8f045a08bc1138b9b16121fdc3f88b2516462e8c396882110112e8e3ec8809104a0bba5cdca43140626ec2c78bb1164a1fb45918b9b0b8601ba5cbcb8f045a08bc5218a0313760b8c5d18b25172e2c8c3f88b09172216445d8c61b0c3202425d7c6810fb92eb62758bab90d623e25d4c6a50d3e1bf40e94ba790d6240c2884ba3971e0b8c11782271486280c4dd87ed0fee2c8c584830f00de2e6e2e0858f1723138c2708020971f290c4dd8b9117361f5c3ec82f317462e3c59287ed0fee2c8c584830f061a163c5d2c5c100dd2e3e5d18b9117361f6417a8a4314060ce45c74ba397222e6c3ec82f305ea290c50189bb17262c9419c8337012210ac21b8ba29737280c5218b9b164a2e945c6872e974b2e6c5928b91140626ec19c82f105ea0a8415180210e66290c4dd8439085e2e8e58487f116460c3c186806e97372e4450189bb0fee2c24399843917260bcc5ccc2a1054600825c9c7ed16460c3c5c94b919486280c4dd8b9b02962e64096812f170a1cbc5c68b2517262e425cccb9917372e6c0978ba196121fdc3f88b2516462e7e4048b9d90662c825cdcb211376280c5cd82a105ce00845c38b09173a1fdc3f88177164a2e545914b9b9376280c5c282ed17361cba5cecb0902661fdc3f8814d164a2c8c419880a973705d45218a0304e602442438b9097332c243f88b23172f0c2c5524b95906620b25c9ca4313761fb43fb8b2316120c34218806e9723290c50189bb0e661cc43438689004204bc0948b090fee2e345924b8f8e622e363cb8795012121d6440885780b6215c43a4b8b8ec21ac25c4c73716392146428800c970f1a1c21c8732970b1a1c34480209707003402d885112d621ca459c97f11652e0643f896b11e12dfe186880e96fb10dc30c858896f70cb440b4b79878a14925bbc38115a50eee1dd8b7588660dca5b9c1e103c62dc6006807d10aa25b44404b6f910201f25b6c749163d2dae431897496d30d9c1b1872c96cf137426f802096cb079c3674b63871e1a925b0c0d50a0d2d7e0e4829f055600845aec38f0a0d2d6e0e082b296b30e5434f4b5781b6141a5aac1cf0d452d4e5968b370dae2d125a8c02f016e0524098807f00dd) (ReplayFast.packedGroup 6 0x359e31e8ba1813a2e8404f810d1445359617b88029987330c6a34d63920621ac48d8634974328dc2ef8593013e027403f89df1742043c07d4ba181ce28ec06484c1174135762ba806100ba175431e85df0b2635745114d618d3e291a6afc4151465357651b8a3b013e027403f89df1abe130404f809d0192351c47c810d10d6039c6ae4d5f820e030407e4d5d920614526a5c08100fe345e185833a9a2b028c0508d0f8efe1f0a496ca4f10ca24a639b8d4a90cb293c6878a4f1a2e3454527866910ca1cdc529870114662f946908a3690cb249c43588650e0233945194865925a219447f87df100e164c4948a430a9e15145198a37070234a626084ea92531f7c403859314a624a4430891d0c5634a451b85490b7a28cc51f8d5b893635662f086329a53164c496886511fe249c435895b0fbe352452786690d1a020c040806100be01744cb84e7098213ac2ea838114661bbc38387a1145620a469482b30aea07540d687dc9aaf1d7c3574d558ec620526a9c4e3026135461d184109a1f1cdc6878a529a9f16f42c44d218a9a288a687ca4f0146028404180811a421f7c3748d0e99cb20e44988ce49a9b1d7c4144d4b94a6348639f8d21107e296a6a4cd15149e19a40648a230e7e296c6a48a3714ae15042aa8a3b146613041c084ef11fe21944968be50e6e1b54529883f1a4135262a68a569a8f13042764ce5949e19a405180a119ca1f0c374875f1962292a6a2c43d0b21350e41a8808919320d4403486990d223226a0c43d0b1d34fe1d78d3d8ede1aba69dc5eb102934e61d786b29a6f1dbc3584d159a2a289a69ac4cb10a134ce2c9880e9a630a7414f80209a5f1ba4696c83f0fc534ae41f88069a530a3c14d87d50ffa28ba693c2f7055d349641988069a4716f44034d219a1a342a68fc53d0a6628cc1c08a3690ab25b442a4d1d830a21d643a807c9a2b293c68a8d0a9a33328c1ef4d158376346468a4d1b8e4611242114d198142027410587df14ad345e39f8a5a9a2b028c05087c70e06295a689cd0b149d344637986c890e721cc02d4d0f8f4e1f0a686c0a301421f1a685c73714a5214e2ef85e50b1228fa428c85310a134261d785109a0f25e461184ec9a0b10445194c4b89b6312a681c7dd06de33c42bd88068423084410b856d0ad2045408c842108362e0a680c3251035239e4b588e686330d8c22c839e862f0c64034831699ff13542c54cfd8cce19a459b877d167d33ee3f6880312de21ac4be8b7a99f302fc07b4cf788ba1a7a67ac1eb0d9d33ce3c481eb0d9533c65ed843a996f0f3465b4cef88c20e62676c461073d33ae3c487c499d32bec36b8afc99cf0104022852d13f5339605187c699c719e43514ce1951e1b645414ba58b862e9266fc5510cc133761e186c8987714d461d4cdb8dd61b2a66cc3890d45335e3fb8cca99ab1f1c13387bc99a7070c668c67f0d41333e3eb86a0997f07941034c1991c630642774cb992b2238a65bc7870d9132ae33c869e98e307243504c1f865a3202603c25100dd2676193881687c326644e68ccf134227341f087df133a32e44d8499d939a307c1f087df133a26a436a8c0713721f2c0158027004a32ac4d68c7109dd2676633899c9957307c4e6899901ce264c65b84d3195627521f0c9cd183e1f2c4cc802b004e1f9c2a685550aa615044d689a9137226c427788f910d6240c4be83e113aa0c9c3fa85eb138a144440e83a3075e1d7c4e0850f8d021b221f0cc1f0f9600ac0138999139a15344d684ef11f6218446f85411362154c4dc855513520094419883913a2272465f849b0a1e0f8260fc9cd183e2664667c7e30fca1b5401580250a9a15542a98541135a26a44dc89b118e2314265dcc1112dd307e4e68c1f19761f7c65cc6d5057e267437e86f118ce26f44e089a90cce0ebc6048cb90d65307e4d889cd19761f7c36a80e70576267437e86f118ce26f44e08c1f135132ee4cc87e70a8232ec4d84c7191f623fc430886511be24b463883e8999b1dfc5e64cb58bd6332a638ccb518e1332e1938818999317ac6408cc797f61442662c969120d330e5cb8510998325fc4814cbf8a9a15544d689a918a2169465ec49b11fa218e4318632997726640158025197627545f08833107226e44e889c90fce15342aa89ad135231442d2849b11f6218446f891d07c2143c3194cbb93320c9c3f3854d0aa626b44dc8c511756320265ccbe9124d32d636a86e90dea32d44e04cb797c2150406d84d317b20424282861f02a6063a65acc091379309e0e78c2699670c444044cb1875e1aba657c67b0e5d32b633d87dc901b16dc4064cab931a008c3fc87f70fea26944da89c505361f745c28ca981aa04bc0634ca78b7a203a623c1cf0df211b633d86a088d711ac23649198056009c62348899232217e03e885f1111329624d8638994724c44bf88dc99431f643974c9f825e1642637c4db18dd327647d89731239326e1b083d099331ddc40a4c97883215c264ac30b101d324e09782f4992330444934c8f92fa21ac4938694983b30745f24c8d80de0e5c3524c09805600a46044b6b96d623f2645c4050d4d32263b28c878cce1aba642c6670d65320e33387650dae1ac2640c5eb103131fe30e8c7d8f3220a263dc3c50d9131e640a8c779822246a612c82b184a20b2480c26f0121218e431891e90cf)) (q (ReplayFast.packedGroup 6 0x392a728c96911c1355e1d18d569c9f1ec43964e4d827e18d2725cd4b149d22de46588b69c9319ec34f4d4b8fba1cb43978439036a352a723c9370d5d391600e80bd1a89390e33d8e41839e1a9271fc7f5102d38f63ec899713be38e440b87f90fea28bc5278b85025e164471dc72b05e938e63b2876314961a045274e3780fe0174705c0c30261355e6ab872c9bc31cfc5274d8d817a0bba2edc8610146027c02e80611bc236342ea85db1c16295a6c6cd8d14ad38d641a8785105138ce1d78e318a221abc717c937121138a6051809d13be020c20a8417070e0f5a713c3d1003a007c1b68e09854a1f726c6cde11b1a1f926dac6d71912361440c4d8d9c4e171c5218a3f1066297c2f287f7107e294c7048a471bc221842c98db5147638a46c68a33093618cc716c923124a261c65a4d8d814602746c64e29948e0e8c7148a4b0dae1d946448e2b9b0a2052714c7e70de2289a6dac4d3064e14943f386d5074628fc2f287f70106018440c898312d224d46448a4b07961afc35d843b0e5a36d2713ce09148e378443080a3013e01740308a5b0bb219846e1884514ad38960838a229c47028c050873f0f821df45274e2183ce1b2a70fc29b1959387637186ca9c371b8c3f34e19902a0e8c6634e1792d2241c2884c058df63012704ce0914ad38562648d089c2706ac3524c05814602746024e1187461442707c4190e5938266bc8e089c1b26143d7895792b2255a705c8410cc138266f087e69c0f1b6c6584e0586ea0e545198e038db638061d78dff89360f7a6a5cb990461340e02f805d010620cc404882d1a960c5416d82d91a061cca6fec081010619ec33c87a09bf70ebc6fccd8b1bef371c2884df5853e1f726f9c6f716b1362605180a1107e36226f8c4d30a4937be33c81cf0dce1a8a6f6c8290ebe37b452583af1ad6321a6f6c7850f1e344a6f5c765075e37a666388149bc3295c6f08de78aa6288a272c01b003e13926f2cc31145d220e441807c9bc719e4370869e9bc3017403085d51a42295a6efc6e310ca291a6eecc770c69375631d8dcb924a248a6dbc07f13be036c06a80f697ab018402e8bd51bae17625eaca5b1baa208c6ee883d14a6372c52d89df132e377c2bd8b9117aa36da6efc86113be265c3ee8b9905ce164421c8db69bbb018402e85dd09aa37743ee829b145537766ea882310c237745e68a569bbb296c5298dcb9b9636da6edc01d025e3512207c40f14653756430806100ba375452b8833107220ec52d8a53106217642ee8db709aa21844ef89971bba376c1764ddd93be265c39387dd1bb737645cc4bcb8afa04bc5e587dc9bb31f6c21c859105d62e1a6eac05f00ba20146ea829b063937566ea8dd79076295a6eac80510c2020c030805d0bba176426a8a57107220c43ee8bcb003a04bc2c882f50e5210f25e5c0830102277c4cb8bcb170a1e82430c8611ba7295c6e8ca2b1b9f288c04f809d0a9a36ea6e6c7d90e59372e33d8db090c7126c43189069b931b8c33c86a0989f1fcc6274dc79982246a687cd0f149d37163b288149b871d245294dc192fa25fc4a84dbf94a6020c04087490e72291c52786e30cf636f63d2872c90d7297c3f6808100fe0d0c665897d10d625bc40182f705fa28ac6308a2e9b77036c0874db99976200a6dbc739149d36d639b8a4e9b67294c6d8c749148d36be31a88031b5b310c48e4dab8ec236a633786ae9b4f1a245ea4da5906630fa6d0cd4b1011359e06a82b4974335fc3ee486180c201745d088610c1618542ea48619ace21845298da11b35368e39382f49b43295c6cfc703144d36762a087e49b37028c05087c7107e295a6cac3271039364605180a10f81362637a87c690c3018402e8d890baa15e42bb8ba109b6290c2c988609aab1fd46aa486194be1ea451b85df010602046c887cb0fea293c52b8d951466362c48e886111f613ac1ba8381148e19ec34f872d1b331b8c3d24d9594be1fe451787f5149e1f2c3e48a371b2a292c3b28d95149614f4051809d1b3236366c684149b33277c4cb83a30a460ef45cc87dd170a19ec0638a4701921b5c27686af17d223e26c8ca571b22292c6ca8a331b16365e6ae891a9b2b028c04e8d93878a1bbc29e84149b231d9440a897d10d6246c6c58a3314ae36346c7c53d0fcd36363838a269b17126c3194d898c7a19046c3c7e514ad30de61b895c916b25a445a4d859306360e4b489349aef261c61184ea9aeb1a043964d679742018402e85dd0c02176a5d0c08300fe2e846b386289abb21ac4be8cca9743018402e8ba10bba18142ed4ba180fe020c6b386230aee2e846ae85df1aee295c51b8a431aea0a745154d7590661f8c51d84c10b26360c52388651b0a1e3c6ba8a4a9b0b1f64040805f10561cd417282309b071b543ec8a3b0106277c02f89970dc61bec37a8a4b07aa28cc52983af09361444481886b11ba0f7c1ba837300420a7c5d44ba787462e9a6c0c05f132e06ac0e94d779aba2e842ef85931aed35fe00d801d0d1535f6482897312b935de3ee8a3b14ae20cc6bb8baf0cf2291c3f188658daa21926bbcd771af71f8c6bcc6fd144d35de5258a371476291c6bacd6f1ae728cc6b8c555144535be26083af172f0e042888b9709d535b6051809d0106277c030899707ae0e7c2084d6b906635a636a87e29797277c4cb86831795) (ReplayFast.packedGroup 6 0x18452f87a50bd6241c3ef8b5f1a0a2da46b8839896bf2194525886b14a61d942ed82c30b6e290c4b889db8bd63652483c907145525f63b28d94920f25c44328a4b0586176c2de8a3714be21ac2db8a430bd6294c3b2859311fa20543fc8de491fb130404f809d130625a447e890709da145406480e7020a288a472ca53149602040418a4f0f421d844708a5f0fea17ac40a897d12fe246c6858d7291c320cc414486b858625c46c4883f148e238468a886b1ad624b2470c5db058616f451b8d89148e20fc4b885b714862194525859314be34342f587011ade28ca435ca4f0bb60b0c2de8a371b12291c4b884c10b26357c36a870114660e045d68ce485870b0c69088e114a6176c16185b3148621944b888610b2621ac37a88e514be24c641c87e091cb2384529859310c2176c4b88865058616cc521886b0dea292c286893514660ebc52d80a30142027c04e8081010620442f587c10ebe1e9c491867b13061a7c4b484ff120e14640738e2490d7296c2868a4711ca292c333893514660ebc43589310d5d24d63808e28926324d44b489831246297c5e6877f1bc1248e3f68d3a91cb292c36a86d911c921ae3af8a4b014602843e0875f179a297c3b78a4f0bd61354040805f132e277c6a58701179a13544cb89df00c22e14343839b0a0e02dc43548e190ca292c430808100fe23843af876512462f5452f48e38b26313a470c97110ca0b0c5cc8a5b0bb616cc52184d51496265c4ef8e4b148e2384498897f11ba1ce44718a4f0cf62d7c34f48e190ca292c4b88bcb14660ebc7258a470b26296c16185db0b66290c5cc850d13b613544cb89df0d5e19944708b9116bf1bf43ee86a516be36025e5ca5b0586397c6d849db94961b5436d88e59c5228ca207c0a3013a0e8c1d7840e91c738146d848e193b6024c4c98749148e30147028a3311ca238447183af0db624944b489591272247c48486af0d6a362c3e786710bd22eec28b4b999a420b0a5c8c6650cce3582161ca5b10c2028c04f805d00c228dc2ee82c31bcd248e3af87651052297a161c97110ca1434051809d13be020c325883b108a294c1618a331b62240e37d8417082a0e241eb42c390ca292c52f8a530eca1fb44b884c10bb6164c1d786db0e92291c161897f11f225bc2758739189e0dd45278a2b145e19ec34f8dbf053615ec3ee42c3920624c44be85170d6a0b0c40b486590ca21845cc8ddf10ca176c3408b991796265c4ef8b910af634c451789230b7a0184270839f1cb2290c4b88a37098238f42c98a5f0bd6366c52987f9183e3416051809d130625f44b4897f120e246c2888d8b07463412698c22f0e652f2e2ed88650d0221843ee8bcb1456265c4ef8d309733396452188650d02176c4b8886100ba265c4ef80610b26296c2ee84d50fba2f2c5cc8e371cc6297c2f5886a979710e42c88dd91c6d248e4328e3d1cca396452186810bb625c4040805f132e277c2c9892314b616f451b869f0d4213041ba84eb11f223ec4bf8973120625f448e8d870ebe1e3c52f8d0b0bd628cc288881507120e8c3fc86cf145e069c5cc8bca9b0f1a043658d871a95248e4328e3d1cca294c72c8a430d02176c4b88861010201fc02f805d132e277c03085931002177426a8e5f1466248c7308a5e9ccb028c050877d0f81398e4328861010201fc730c78f10522f565ea883092471fb42f58d8b124624944c388150ebe352a72fc549180939762a787e69cb725a447e84ea9cb3218471e8e590c961f9a72cc0a3013e379e6f386609caf2dac2754e5592d223f2729c4390e5938f637186e9148e294c71e8e4b8e92296a71ec6ef14661b8c52386e910ca25c42ed88610b2616dc2de8a43146e13041c084eb11f625cc48e8d0b1bbf20cc6e8c78f1051342e5298a5f0bd6362a432ca4f10ca1b8c3748d0b148d21964328a4f00ba01846af87e11bbe21146e885dc9bbf293c4328d5f1c79361e0d38b909abf25c42ed80a3013a164c2db85bd148628dc3f084c1106620fc52f8a530ec61fd42f58815130625f44b4897f120e246c2888d8b0746357a432c8651b0e19e452389299252293a432cd870cf2291c43289709b0f25c46ef8d8700ba0184725864b1a421772725cd87149e343471eca531c331ce452d492b92d224aa6c3c9711bbe361c41f8d0c9b0f25c42ed85bd146e377c26085b71486293c040808314a6361c4198a5f0f4617ac3b187f51c321b226c3c9711bbe1f8a5e5cb910fb925c651d8a5712e22d462a08a2292e3295c4b885db1476136c430808100fe265c4ef852516a220cc416833b17961f741738e4b17312f2e040897114ae2d4441985db1476218441684db00fe020c4ef8829067614943f086bf0fb20db41e8870117961e84392859096a3297c43085db1476295c4b884db0a4a0e8c29385bd013e0274040807f00be01744cb89df00c20d0c1938d87107e294c3f386d516a21f7433286bb1c7a38e45258e479c8e26125a8c0bf19f2043c071829b053a2d440108e4b86d216424b8c97114ae28ec02e80610a6614e42ee4971945625c46e78a5697ab2f5419d4e1f8e5616424b8c8611476295c2ed84db14b6028c04f805d00c2164c2ee8661108a20ec5298a5f0fda0c9c5158e4b102e26044b989710e72313c5278749145e387c5234e4b94a6136c040805f132e277c3af87631c72))) (q (q (ReplayFast.packedGroup 6 0xec5b94ce7808a339a5d0c0c3174139162718e449bb7138c6ed4eb18cf63ac249ac549126934063fc8d00983f1fe460f4c698cde31a262dc29b18b533ce3428cf299eb1a1467a4bd7808a2f5a076c03901d92f463408bd084fb026413e4b7b8ff22dea0dec02903790ede01e83b6877300f41dc438580560e125e9c68517a501260128048893f026c24f449d81361272065c02701953b4637d8d8e9cff092473f4cef81423b4264dc045193500ce0198cee99db00cc6764cf9808233e225dc0a309750f5e02283d6879f01141e743d3808a0f4a1eac04507a90f4602283d0873b00cc1ce4051807e014225ec0a3097912d605184b48973028c25c44b7814612da06fc02f01bd038601780e081c700bc071428781420a1a145c0a105150a36050828c831b027c0c64191813e0642026c03f0099064e04f8192809f00fc0274bcf808a2f3a07bc04101ed03ee02080fa81f3010407c41f1808607c20f6c04303d903f602080fc873300cc1cc40e5805e0392144c0a10511076e01881da831f027c0c741ef808607ba0f9c04303e50e7e019839e873700cc1cd43a180660e820ecc03103b1075601881d483af00c40eb41d38062074a740c02f1d01241e22c8906863300cc18c4ed58dfa1f9a769c5390fc93b4612382889d9f05642ee8ecd80da0c72765c4370b113b2621b87329d8f0f343694bf98f223b124aec97312ba2fe2762c4370e593b0e3df84810f8d3b0621b86810f221cb275fc437091d3af663b8638928725644a14ebb9bfa2bba75cc333102d3ade025810e9d6b17d45724eb3839a1a8249fc973127d3ac63968eaf88b21a7a756c17705dd3aae11382ec90ff21fc03e4ea988c21a92753c60b105936a61d78da89d4b11643524335866a3a8e2f888189d43120c396487b80b6245c43d4e9f8bea3a7626485109d371f6c1774e998b322b9274bc37507bd3a560238e9384ee082a748cd8715d13a3e4018c4312093a361b4872c9d17199c5744e898e722bca42ac8550019328665082ec9d0f08b417648d191e625b44684e858e0e1f8a741c7070fd315543f44e81816e05240714e7f8352076273ec04b020939ee0c08d330c6939e60d881af05d939de3af83a30d9139d60258555021939ce02584169ce315543f34e6f84920bb2736c73f15d939ae0f086730d6130e63838c389cd31dbc40a4b81970201f2733c22705e1399611782ec9cc70a6c1764e6187121a7a72fc27703ba08226c6c2a31b1939662ef85249c9b0ef42924e3d8c2a20c2714c4db0fb938167028aee9c4f1cdc5764ddf9bbe1aba712c6fd0fc538163a48af29bfb1ce45764df78e0e363a6f6caef1b122bca6f3c43506e5379625487c09bc313245724ddf8f9e145a6dfc4af0f8136c61c9869e90db01f443f886c9b431a043974d9b84d21cba5d0c0c5174123564b588d49b131d245744d878e922bba6c0c291065a0b4219fc17902fa2f6219ec33f01160cf26bec975123e16ac72688029ac30cd42fe88189a2b1f343e88e47102d339e1e7847d09161f022e8c5d10b9e01ba639c5cb0b9a01ba61bc06b00da0c52612c2b3055e05540704c0585fa2b0a4b8c0330d450a9e153883916ce279a153cd6112e220e461282a704ca1e3441c89711052182c6b08d21180a1f0a5eec95d0fa90fce1ed8632854f25c46b08c7310723484048861f02f20a9c26e83d10a5615041f98bc30dea29c25e1c8390fc52eb60e186a087e720e41f98b678e061f8a1f9cd6112e2024430f8c7302f220e469082a709ba0f44295854117b205bc1f98bc314d225c441c8d2118e6339c6b080910c3e33344648bad19c207c45af87db097e1f5c6a181590baa019c0368b67046a06e40dd886507022a0a5d6c59311910a9e41c861f10521d7c0bc8bd9199a25c46b08bc319ce31cc6908bad0a4e14b42a083a319360f441b687dd051e350c1538d0b0fc61b543818a7116be29cc5448a91150a1abc61b8bdc99cf35844b888390a1a185426d882d10523334673878d012205d40bc858b0b2214b42e08d1498e735844b888390f0a38d463986e91056187c28f86d11203010c4804d7b8f1a35ae19b882a9ac318745df4d5f85061e343e24d4b805e00cc2834d3b89862e8a690c53d18d534561b4843c9a1b0e044324d0b8dea1a9a682c24f0629340e13287be99cb09943e14c1b89a614cc2824c05896a117c40349718a1a25c44644bd5942e02425e5c1790a592eb6713852c973300745c8c01f1c112e162c5858d06de10f25afc6670cd22cca43fc96b10fd241e1b1843c92072c4c2a48ad091fb1f546be851091cb00bc019850890d7213c414486589d6306c34a42c390d6294c4328a4b1206291c36b866711ca25c42ed82c30b7a28dc26085b7148621840408997010601842c98a2b120e297c3d285eb0eca38c447e840f1aaa0e7c5b48a4e920f20cc6d0882c9207239443589710bb60b0c2de8a37098216dc521886514961434051809d13be020c2c9890314660ebc4838a5f1a1617ac6fb490790d60b0c43288610102020c47087a11bfa340a47dc6d707020f7c60b84ea91cb0b0c47285db0b2625c42de8a3709822d7c499897311f6241c52384eb070235ca5afc2c311ca20cc4308971120e291c6f68d72920f20cc6bd48e58b2621844b888650586176c2db8a430b7a28dc43588e514a6130404089970106) (ReplayFast.packedGroup 6 0x3fb6336866b10a93fae2f58fca9fd319e433d8b1b0ede2c727f3cb1f0ec62c727f2c4c5098e21526e2c5eb1b893f8e0d782309fa315547e84fe189822c1a7efc53f078a14a27eec1110b153f6e17b811105a10dee262837b09d511ae23586329fb324746c54fd78a7a3d427eac6f50f7d3f4e595876316513f4637d87e09f9f15547a84675898a19d444e4fcd8d1208943974fcb898214527e4c4c111393f1e00c801500853f1622487229f87265c3974fc18cf61a927dfc6790dc21a82440c13904b222027dec485120d3eee7da82d09e73167479c4fb98efa1b227dbc6e30d3d3ed646089889f671b8c37a8fb196361d9458f4faf9caa0dd42774fad8b4e168c42b44e98f9e13a434a4fab8eca2dea72dc3811cb53ea626284c710a13e9e2d184969747130c2ca8ba29f4b134442c4fa38eb2016c4a54fa18e6e2a4a7cfc5330fc13e765248a0910e93e6e39b8b489f331dbc5bd4f97892218ca7cac597092f125c3194f9386ea1a7a7c8ccf709693e3e46a88ce9f1b24dc4c28b7a9f0f3e1c2e888069f171344267811716e13e2659e849b15b13e1e33d880904a2092c352872f0e660e3c2438cf09f0b32742754f839b9618ca7bdc80917b63dea108c8bd122208441674f818eca3dfe63c8d8a9efb19ec40388090d3e11847bdc1590ba93de60f68f77834e1a827bac4c11bd53dce5fd88149ee337ac56f4f6f8cde38ca7b6c6e30df62b5a7b5c66f0ede3da6486898110293d9e24583ce9ecb12443af87bc9ec719e437186c89ec31b9434f4f5f89ae0e3c1b9432f86620cbc43a4f5d90b622427adc6e90fc53d664c18f57852222727aac11917053d4e24d83e69ea31bbc3f04f4f8136025c31c4f4d96322bec2f08b0a947f28fc00c8015002e245a7a5c385001a234a7a4c29112193d1e39b8b469e8b199c3368f3c9e871fe43ff8b169e8324344c04f3f8b26201a79ec03d08de0ee400688da9e77168c79cc38309d53cde333890c9e6b2a8c2f08aa09e672b9c57285e115c522365b7888d01953cc65b788e908493cbe26485149e5b332c795c7f90fee2aea794c7f919953c967928f27161217d457c4f278bca17ac57b4f25964a2c1c2f08b169e4708843984f21964216645894f1f8c3a187c00c4f1d88fe122420a4f1b9e020db42944f198932125443a4f1787fa100c3e04f1592b21cfc4b24f1382ee04ca788cb250b322c5a787c26d04e206e2786c1eb0da53c2e39f8b3e9e1308bc3974f07890a1cb2782c6eb0d913c0e3f987ef15853c0602280410a513bfe39c8a769dfb05ec07d4eef9dde299277dc47f09753be624483d69def1fc43f78b0e9a6f19bc69b4ef582ee04c2779cd49148d3bc65a1873f166133be6778b3d0e7e2caa4b8c03112e13bbe19688189ddb18842468627011605ec3d286bf0a513bae24687a51dd3022c3144ee7806200bc1594ee58d12189614e87dc8c43189404686209dc7022404286289dc31fcc3f68aca9dbf135c76ec6870fb93b6e0bd80fc9db31a0c3644bc997922c7276bc29d0fba06b41574e7f85620adc14e81d480a302740284cef8e721d245944c898cf6394a5eec7491659287e58c85991615286e00f81b508761cd250bc6870d120082509ca0f0bb21402507c50702ae1402505c29f09b21f72503c7f10fe62aea501c2470e5d27fe48b859912d5279e00d829f13cd27ee3a48aa693ef01ac09849f3806200bc15b49ef808a010c36949978352265a4f5c5770e59279e06a89e385660ac412881d493bf135421c84310aee0e6c28049dd8a92274e37787e6939f19ec26a838f139710e41b949c78a9226de37d87e6932f09240e949958dae3222010c9cb004125fe4d9897e92e726bc4b9496d93a625b24b5c9bb12d525a64e7896892cf275c4b34965938e25924b1c9ab12c525864d1896092bf266c4af495b9386256a4acc9bf12b125364cf894c924b269c4924917936e245a048c9970121244e4cb8912921f2654487403f805a00fa01ac98f0069230e01188c2932300c473f498d84c233ba028c02d00a10136016804c809f00b40274049812a00dc02440919322024200cc0190121005e00b8090802b00540484021942600824bfc9fb004125ce4fb802092db286c010496b940600824b4ca170041259e50f802092cb283c010496393e600824b0c9eb0041257e4f1802092b7282c0104959940e00824a6c9e7004124964f78020922f27fc010491393be0082487c9dd0041021e0438020810b02140104045808a0082021c043004100fe01f8020806b00d401048c3931a0082044c08900410106020802080b7230c02d400d9186003203ec91700f921e64a6887890bb253442e485b929a216a47ac94d11e923b64a688ec90b3259c42c48a392ce228a449c9671125223e4b3888e90e3259c43848e992da23a2446c96d1119229e4b588a6913b25a444e435f92d20d7a0d2c969034924364b98bdc921725cc48748bb92e622ea443c97f110d232e4bf890c90fb232c43e48c191962302466c925122522b6492890a84bf256412f47d592ca1f5244fc9630fa922764af87d4910f256c3ea488592c21f521afc8cd06bd097e456825e834b22740d2487d913e069203ec88700f921e6442807c80b721f402d487790ee016a42ec87900b5003642e800c90b7216c006485990b20032108c7fd04212eee01c8bba96e7)) (q (ReplayFast.packedGroup 6 0x275c4d387f9002600440078021005e43dc4d7828f131e008c4cf802d0de21b5437e870712b626fc4d586670eca270e1c08b7b13061d344958d83113a1a5473589bb9f5222840de49b3821e042c079818e806319ac3368850805b01940168031040e082c13182888123197c3ef865a805f00bc03280632206268a033c3af1b5500be017800f0026004442087e50aa6257a017c0130022003c017806712da02443f2880513e625824b8c10f021605b40c74091936644044eb89bb001e0044009806712da024401785930fb2442c4d784c1222e008488c89c3223626ac6c5891f1caa331428883a312e2441c88889be92e31f644b88f7f176626fa88dc0130022003c4e9895ea23326ec0098011001e00844d780911bf6258c2aa895e9bf713046fd5117935e02443ec883f0fc6441c38089bf222226aa7bfc0910fb2004c008800f0fc61b2441f875f1efe008288acc771b15444e39b8020a22313040098011001e35bc1c089c309d61ba460a8fd90041440600780110026440400780110026019c877896ca21f023c19d510d8d961b4c6a5c6ef079d02463ed80130022003c2ef85eb0bc2275c48b883311c220b413990ef06720b9c04884870b21019e017806300ce20043ed85dd1a96442e009800f002215344af51098e0644163a48020a2070a6c18d89f291cb0e0c1be8b82805f26ec0078011002600bc4b689b30fb623944d785a509820a3c3ec806500ce44144ba896f1caa30442759103196a22744eb9109137e0e04333866912c6270c4b286ef0f1e1b2c396872f0d9209a42418091046210ec19c861b106144263ec91078026019c0189064a207003c0088013005e25b43f99102a20b004c008800f189e440e4929101853625824cdc88712dd00be69289d71366004c008800f12c226ec3ed88e5135e17ac4cd8063005e00b40098011001e0a6c4d38f291306261c6628dcb1f96039c0828181220218d42ca8916a2031f6c0c7816b21e2162a87fc66f1c6143f63c88dcca1f712142c750ef80c6004c008800f21de257a87cc175067543de3ed85331a9543be41987e5005e00b40078be121de150487acedb21e70414878c171031d43be470882d04e60cec0bc816f0209427e297909ea1db036c1584e2f8a2e38bc35950eb99460f9a874c701082d439e1d983b516e14396188831300dd2f9e404880706220c4c5f34c079012201c3508159180d438e2598414a1c30d841eb50dd87460ebc86e50df86422b2a86ec41315c1436e177824b05e943660b5865aa1af095c0ce8218a1ab05c40c650d38fe62e3455e50d19486005c00a896a9f731a047dc50cf8f3220c2866c17301ed432e341868512c9314e282850702b2314a864c6ff0096104a5c5c66f1715431e34e8462a0e30e4483850c5802e00640204c138dee304a64cc5f71931430e2948489193543062458c9aa17f0f944f850bd8bea2bea85dc4c30ad942e6421909c9bd31dac1d58de8a16b1fe445e8983216942de39c8b3ea16b0b3c38c8816a16723044bd50b19846227a857c4c1150942b660d85070b8a42ae1f78361073542a626a85b30a09222639b8afe8bff22242ff50a786d2120c1e750a5902a35543b28b32a14718343048fc6a1431cdc548509b813602643d74861a136027c05188610cc5427e2698504a13b16dc403509b813e028c3305099807a00e428b509780b623da7b0c6791ec140a633c9028a12b10c425b509398223ca25bcc53716f142461d7908f8d5e1f3c288508d8dd21f9a845c74f10e542262d583011005421e33d8b58a10b0d8c841c459073542063a68856a0ff162c816850897e71b945f9421b84360b3a83ec87110ed41ee24d83af0a2241e682d83de9d5319ec754867b0d4a1a843d886f716d20e6283bc4c309d541d61d39060a0e706140a28634a0e3134c2988500a0df13542de85048e3b068c38e506d8aaa26da835c749163141a622c858ea0cf1d2454650658d421a9437d8398a0c7134c26a8f249c8f1ddc1d68e47193141862658510a0bf1d24538505d998a146a78cc09b1e31416e66088dca0b31d2456a50578e922c9a82ac7490eca2c9a829c10b021a053c0c750518a821f9a827c1dd190541361d1904b89821442824c6ef18f5274e2aa89d2a08f14f45bc50458bca3ca2821cef50b1d41062a49006a05f40bc2c4503f8d4a40f64cb8732929302bc168475b90f625243ad50358b3640d281dcb3f0cd22cb281cc737167d050624d8d8b028218e281bc6890fb940d608a856ca067242c2b9503182ee031a817c1770b1d40b60a480b701bd40ae0a485089ea700f401b8f5313e140a63728c7aa0431d7c81050279f5a2dba812d021059d408e02483e6a0430834397501f85fe08fc167501d88ae12d280dca2b002a006400b8960a03316946274e998b4a3a6270bc983075e385a80bc4d30a0d40560a9810e93b31094477805b13b20032057c161015e0472809c0171299404600b8968892f16a424b500f814e133428a500d8ede2cda805c4930c714026299854d14d51c7638e821aa00f0e542805005899a02bc28a5003871e1402800c89b02393ffe44a88729ffb24dc4424ffb8fca1bec2ac4c5d8bf631727fcc5fb198e32627fbc74914ed11ae2f7846a86f721fc1bd8b6e9feb0a644284ff3955a1d945544ff187020f927f7c6eb18f50dee439837b10a9) (ReplayFast.packedGroup 6 0x291c33c867b0d2e478a49acdb3107e296c3eb82c3081e28dc280836700c21a341cd87011c4601843eb82c3081e28dc28083670d1a0e6c3808db3108a20e441f8a5b0a0a24d43eb80a3014201fc041873f0f82293c3928689122602dc05a858f21d3189c293440f9b660b0c3eb80a3013a020c03084e71af2291c8f4840f14a620fc41c884521d2296c52f8a43146616948e391ed149635bc51d873f149e1a24343891307a247928f6ca4712531a043748928a3d7210472551e986ce0e7a8f3ce391aaa205452787f923ce28ba8e3c7d70146027c040807f010601842ef91c70cb628ec52185250a4e1794429836d147e10f42c58689017a244a207cd79148e139c6d982c30fae020403f808300c21d2439b8a5b149e210441986810d121a1c5218a5f1496244c1cf8e39081e265449b898516f628bc8f385df0bca2edc51f51e78d121a1c48987d90fae020403f8083102a20743fb831f147e04bc71d858e881f1f5c1d1840f1476479629480f11445214e3eb8852a3c71e9c3e04e19825e163a6bccd790fcd36ce16187e11b6619ec37a8a4f14a6201c70c4db3858647846d98d9f0fc147864038a5a9a1f028c050873f1a1d477e1b3839aa3bb1b6c71951db8bea28fa8ecc4c91e8245128ebce7903d947560608b92a3a713543ee51d1813e027403f91c4a39f1f2c40a51cd83ba1b3a8e5c6791f2547265b4839aa38f028c04f85df0bd6196c52151c5821a043c05a80fca387036c28251c1882a438420b4e8d87ae0db47464dc39b86296a8dfc38d0e5a122c1b94e638616398a841cb69210546f60ab8033003a03828ddc29b055e46e6183830900dd46de19b87971061423e5f48cc1211d46d62ac804d082146ce4668986a35b134c8d651b18cfe1a928d7c4e30c2e04ac2c551ad8a6614027d2c4cf1f493fb614d90ec88e7242c3fb8569217620642398163015204e412e887911062dbc44d88591fda046c14b890ca357201c63991a9861a20228d3c4b30a8619628d2c6ed234707a4365413f892e18cc31a8493027e21d28d0c17b01ed467e2d9909ea33b0a7414f9176a33744bc1498858a333016c4a58756a1f7135487d8cfe91db1094476889aa32f136426b895ea32b288c00b8019002a257a8c9c4990b46459a8c8c1850b4e18d28c7c15501bd463654e8aad15421b6c1d78e3123171d845555061880600ca13dc27b10e92f9e1a99060801f003c5f350e5801e4392851c00f2145431600790c4980f003c6034c53801e314a7e3c00f1f8d32360078c8c9f0f003c7c34087801e021a771c00f1dc5021600780848083003c0204089801e0222021c00f00853c060078f00808b003c02249ef801e27ba78dc00f1e35174600785d098e7003c6394c25801e30925d2c00f17492ea60078ba880df003c037518982b2053417851878ec23dba8bfc7f70bea20528bad17512d145f62a58106a2eb45dc8ba897ea2ef003c3ed9176a2eb003c8be85c70b9e02248ba84b9008a00fc8bf89630a9210548c2c707129945fe007917d0b7a245c2e3896b0bc213242c9917500421f6402180451b16247c6628d0912b61b3c378894ca2fb003c8ba80210fb61f640208045100e203c8be891712d220cc420896722fe25ac8b683270fee14b42f2881b12fe260c4c384c9198a372c8c38963230a14428c3c7db0a9214141548960a30b003c3ec80430082011401f83af0936256c31c86cf03021f7c086895ea307116421d499f8496267a8c0c24f051145f6403917d108225a28bec00f010a203c8be880722ea45fc4198968a2ff003c3ed80850112213431491778a663c028bad17722ea201a8bec7db0b162f1c8bdc14b026145e6337889ca2ef258400789130ba20c444049175907e25a28b9c23904a531562e38c54a2e30924118516d801e45b28b7c14d026545b63af876513de256a8b5c6810da545a62fe832b1039459e2f586328d9b1a043be86cca2cb153c7a851638d021e4c4c751618f1e20aa8afc835105545761d7915b899245662f08510a2af185c293515587a214b28a6c4c92299454e3b78e3ea2a31244208514f83ba081a8a6c5f50a29452e25587bca293060c43a5147865621d28a2c7f70bea20628a1c8351059450626485e10a2944fe2d28d28a27b130428b513b8b1244e6246872ca26f1e5430c8830a26b0994144513390621ec441651318fde200a897c295098e2432773c30b0569268e3f7895c801f268c0078ee6a25b167c3f88802a257130c2cf84eca253126c3d75127866e0bb2892c8331011405e29a9016a2471bb4365507da0fa0122890c2730685447e116833705e94476420909c875717ec1d58510a23720dc84e51198ec638fa88bc16d01f9444637887e6a2170df442c500b8bd2402a883c26d05e9440e4208806a2031c0488250f783da1b2a877c1ed0da53fbe3b9887e9eff16f4751c4d50a1137a61aa842293e7359417749d78e7200824dfc0eb0a2926be30d858886631fe41988ea29357130c276444d8896113469449a78a7e149a4cfc2df0461008e2fd8de880271814416401184b6090c43a400f80260044007802312d1263e116872e80cb1df47f74063982a243434784ea805f05f40bb82f0805b039c0c081048047268c14d89f3004600b40328063107e0c6a016c023002600440078b671299008e4d189f30536018c032831b21de)))) (q (q (q (ReplayFast.packedGroup 6 0x46fe3a48b00a33709c452bc05d14ad1e7e8f18b2e884f1a1c213479d80ba052403745d78f3a023c3cf45d38ba601ac2eb50e78fa2466a844c03d21cd407e3f9901e9ed71fd47b54d718ec235c2213c427237d286e3ec8a1a9f3b27047ce50358fe642227a2c7ff20693cf61ac8f3c86bb0d747a251f3891a3c1a69ec66f1a793c6e3eb8f1a80cf1b6c03351a58f12469264cc7f719313c363428f0c9b031fe46c04d318d1234c28f8c78f22d51c7611f871c9ebf19f47af4fe384d23f8a030c48300c1267e0da899ea2e306a48b850cd817a4332865c681219547be59991ed8e722cd28f5c05d002e005400c895aa3cf27ec55651e58e922a4a8f1cf471681337666e91e180ba005400c801713dd3f1e06780c6920301744804a57802e3f1a513c7c91029020e18f8816810316947c98d2880ff006c0e48c2480bb020403f80832036295c02e8a26a3b707b436751d186ca134c1cc51c7864e38fa84bc34d0c7142062f583af07be423c46e4f6f85421f7268ec1831a3931de63b91669de7134c3ee4dcf8bca16643194dc3982a34a26dbc9070b1135e63a288749a930dbc21d4a4b8a322fec6404a478036037a050c769204d02763f68cb480bb017452386fd014202745254d0f81b60aca52fc3cf16c9292e0e7820a858706c40f6405d94ae0b0c02e8a4b23c1017652b805d14be20cc41c8dc299b706a40ea4cd790da0122606c54b0a092d4606482b694b7036c15a4a5389b63032527c54b01b63ada525c05d14be1d246878a5294871c1c20b4a3b803e0f3a51bc0c905ee0ac2519c78519b528ae00e80de9447361440e45db9b72205a207c54d2119028e33386b0813f076c0dc405f834e075202eca270146028402e8a5300be1d7c52b87030f81024e2f28cd680c30da41e8405f94ae017452983270586017c40b87ed1a56296a02fc05d14a61c0c050809d0102260c0498a2b041608240e081f300be28ec6e78061146d024e2ed8a43010201fc04185df0bd6179451d8a3f2036136c1618d7880c33314381809f013a1304288851514460e8c07387e71f723524082405f8e062d443f3405d94ae1ea42ed88110d1a103c050809f013a020402f8083058601840498a230a82043c02e87e50fce212c37887a50e6e293c397880f055a0c2c7f182008127024c5114993998a21be4c18cb481271a340308a370bb6290c51d84c1064e024c4c991d10aaa28cc24d86dd0702292c47c88dd09d60fa4024874d1f5a21ba525c5db148617ac2078c111982207468485110ebe292c1d186f10d9101866e98061144615348e840618586028404e808100be01848d684d30a66306c1cd801f06c214a46db87e703b21bc44944dd38a92319a2edc5db1ba628da725c4c90bea34226ebc7a50e5d28be18285af100521862d6837f09d5176e52b886114be0c9c04f8a230aa602742ed8a5b10c2297c16180a30cb6177c08680e70fda20644c18981198a28bc7e58a3a945f242c6218a2e80bb027c04e805d021e043405a80e2945f027c16180a31446154c32d85df10c2297c2ed8a5b0fda020403f80830c020d0c51f859f225a313c85d82f7145628bc0888c6090c3375c430427b84f209ea430ca2310c2154c52b4e0f9c1e15a271cc063070938de1a181af05e9388e27087dc98bb33046088c5c976f138c5db4db383920ad26cfcccb1b23260c72a8f9309d535e6207858b0fba0a6c71b45db8bb6210452b4d73887216226b8c6db1edd176e40385b70bb535b68408b6e9a3f0db41e847ad8f5a0d3a689c36d07ad103e2078a56926b04bc179492983e60802489c5690e2e2052479c0cf0abd214e84b849c8d8b23cc24e440f8d8a28cc6b8840e8d8b214c52f891314a61b14523867b149e0b0c39c8d7890a7244c529892914861b145238679149619ec52787610db60184041867d087a103c16187f510a620544c18d8300ce2d4451d49298d8a291c33c8a4b0cf6293c4898a530ec21b6c03080830cfa10f420782c30fae1994040807f0a8a14e451b8a3b098235b41d78e310c8a20ec2c491db14bd244e3628a470cf619e437a80a30142020404187c10f8e20e43d346c5881e0b0c040807f0106018434686c5126a3bcc34486871226035480d46c59252344c529868d081e028c04e8061146e47a43628a330a7a1c0468f46c59a26294c6cf86c49adb0b0c051809f0a72197c51d85df125b130471946c59252292c3628d1314a6103c33280a3014235b451d892d09820ebc6c8875f0efe38c452f87c70bd621145214d6d96a2103a494cd131252294a362c40f1ada152451986d90d8a292a6b6c6d50d1a103c051809d00c247a43628a4b0db228cc29e8d1e8d8b1b546898a53014202746c886c50412289a689c40f1a261b746b94d139a26392a68fcd6d06da1042689c2c3100e347c51d8d1314961a3420782c30146027403087df23d620cc5218a5f1c7217ac8f38983198a360c4ca9091074628cc2a491e90821344e68f8a3b1a26103a6bccd2514b5347e5158d1f124e3044161874914b6201c40788330616297c5178e3916f5347e2078d1f05861994050809d0d2a1d240dd8a5b100e1f7c1058a269a271a0449649358fae15248ef8508881f1f5c161840f146e14041b38505126a1a2448980cf144524d66bc8a471a261f5c161840f146e14046d980a3014202040418839126a) (ReplayFast.packedGroup 6 0x1ff43fd8abaa63b15243808930a637202440385cf21c93e162ca83811f0a3562180c73916010bfe16b82d3052e0a6418082ff17054c663b78e2b1a6d4c5e0e082ae97ff21045ff4f678d963d9c36753158e7e2bea115c22b002d4c4e2e8880ea6231f6c0e2831105694c3e0d78235011e3c3c986c6d30d961b941e752fd8f3620aa27bc4f706220c4c97e44f78fb60ad427b880ea6171edc32e530985e605d409953078e722bfa982c80f26070c3c980c30d00dd4bfe20d8874a5fb1f5c64652fb8e922c1297cc7d70e5d4bde404830d0ba14bd639f8b04a5e71cdc58052f18e7e2bfa977c8432355433e30790cea5cf152c28083910a0a1e74973838712c203640888a9b026a04c477a8807011a16244838689044a203c39782f70ebe2abc4198ab316f64bb64c092eb91763602974c22305d94b9e0628c0ca5cb20ac416826d091a0052971c7810f060052970c6870d12253296fc7812025302e2b18a07181530360678c0ca3772c842ca8b1280bb01748dd51b580ba46d28d5c05d2355003e02e800ea1cb017487250a380ba428a603c05d180d314e02e8c52991b01746464f8780ba3e1a00bc05d002d005602e80148033017400c4f1f80ba3c7a2e8c05d0ba131ce02e8c72974b01745d24bd780ba2f5a026c05d0099013e02e804e979f01745e7406f80ba01ba8b7c2f305da05d48b74b73898a131c5b952dd87861b4296dc05d14ae005400c8017008a1b4296cc05d0b7e16ec03752d78fb6135c26c82b30382010296ac0db02a2054c87687db0a094b1e06d92c6822721dc0898882a5a709440ec52d18cfa19fc4b4528980ba4a22808c05d003240425eac05d0c32186c5ea52cf8bbe20b2966c32716914b2e26f80f6a593211469051b980ba46e2963d0ed05664b1612892c382b20c6a960c63320e6214a95fc05d0dde1044206855500994af6292852d0a7e03da95dc05d061e0c3416e806f174a10c42c6501380ba006480952b9839e0aca95bc73916654ad624392b389b6164452985892563053491252afa55a149c26984df01c14ab605a80f69d5b05f475652ab8fb21b3c76c92a984e207b283cd0790a2d150e28285090a860e6a953c05d0b8a172403752a590ee439e3e690e6a5472074950cd850145288e3b28a2319054a7e2dd858ea5374a5c27184e112da1fb44b35297a5262d3c3f88b16a5271fb43fb8b14a51b2d1c3f68b48933f01744cf88072516202418890e50616116c7958acb251a4a4c94c8687105a20ac492848d0f2e005494b9030a5331ccc396826d04614a4e02e928d133e2024185880725163cac56590e508b60c442e886890e661cb41368795252a20b4772861f09c94a3602e899f10120c2c403928b1e562b2c18885d1156e439422d800f0b264a44949875f04e61e543c78827251a2b0494a817902ea4a6400d8689053a3b9439984e522e21a9455f86d725361f2c276929d81920aca94dc7c911f22fa435783a3158e14ac2a08c24a5334a3c39987d70fb21a1c49280c7252f0334532529580ba005c00a80191249267e403928b0ffe267c58952918e5a4a44398499f80ba201c94582c71e861ffc404831121ca116c6398b090ba22b942c99293251a267c41691611056177c2468b0d0f2e28fc30f8af71bf62b445448e8314d9267e1639135252a1ccc396826d133e3f8c947917100362a2410082b30fca040c612529580ba0b1c3eb87d90d121a1c3408917251e1cc41398795002a05e40ba81f3018e0ab40668a890fc60804383804ea5271dfc396873110564a46344928f84d608c2946cac50ffe2c42945c05d0b824a268728808a50f055c15851cf926e261449c88ad0eca17ac8e78d08a50b17ac6f550318fb21f5c0bd9030a507120c1b4843aa503007c21a8232a4ff0174218806f0b7204842c5527d8de21b2a93dc2a30542258293cc79b106148960b99224a4d305f493452778dc21b2a93ac6e50d9549ce09382f2a4e3089c397526f8782149291dd23b155949b63b78aaaa4d7033c0788108a47748ec553526982ea162a933c2fd22593d767ae80caa4cb1cdc55352638e722aaa930c78b1051497e14087c2a4bb0774051525b92ea496672a8d28a4af05e406352558b4a17ac6b784c10fda260c4c089871caa33146218dcb1a52351c288880322ce0e0c0a183b50eaa214a929c7bd24a311ec80e524f865a0a44162524d81de0212925c61b203549261238286a48f02cc08d52458a7a0182921c1e7040d490629c8524a47f24344c0881ea47b0294428523b8e922ac20b3c5fd1032059c28d523999763ca291bc439079d48d6380854f081948ce39f8aaaa4630a4454d522f88b610f2916c179067548ae2c88589029a04c2914c0690bb9489e5628749157d489605e8130a3f7017441691fb1051488e36e8dff870237fa910c6d90dae2b6a90fc7491559431602e80152189462e556918b15513a6674c8ae70b3e2c2290ec22905d9486e90c85910b12053422f85dca43311ec22b84b8a42f0c642c88589029a11842ee5215830239d2909cffd1b5548460c78191029e012c085520f82aa0c72906c26b0e5d482e30e92098f2a20a2903c4c10dae0ebc1c0849b20f23422902c2730f41480e02e8017003200544b652018826105422e839ea3ff1cb467751fd84ca08228fdc179179d47e641c91bea3ef0dd420951f595f6)) (q (ReplayFast.packedGroup 6 0x34fca35c08f011a0cea744caed1d122bba983d307160951a659f94678e722d2aa32c10b021a053c07154638cde1ac2a30caef09822c02a2fcaed0cde2baaa2ec7391639516e26d8524a8b31ce42608afea8af2ae42608ab6a89b100c1f78524a817342457f5403a8162ba2995c6190b1934fe04782a12656500c87d82e91a7e19fc34e86f90dc2507269fd40321f60b7440784d52656007c18f83750daa513438086e90736116469893fb0b12177c3098d3f037650fca27945716be24ac6c1869528a534fe26a85890c26177c69890fb05ba203c1508d3ea8af260c40c54559b0648cca294d3f8dd22d7c380831f0daa0abca1f944f1032260c6c1945324662b7c5828b411a7e2ce2a29cb2915f62c9c56a83af1a795136a0190fb05ba203ca26848528a334c4a24544f8fda1fd45a0544da80643ec16e84d50b1210dca25c80f28932cfc596873f1695510e5af9443201b403459f544796521dbc5935445907a1962a01d32b011e0234a2294030685504e2d284eaa8071bdc30c878b2826500aa22d32b003e0c649fd9420a887205c4c1892b28831a54596543f9de22d3a9fdc6190f164feaa1ec73f165950ee14388490f8550e637e941ca86f33bca15cadf28562d1aa1acb4f160a17ac591540da81a2beaa19cb1b0bd62bf2a18cb49160217ac58f542f8d0a1f72995d32b284150b61d78afe9ae335c4583542b969e2c145a08b231672473c03350ff96022d2459a8b3d284e1dbc87f542996922cd498c8b3c9dff3bfc53a5427966a0ebc56d4d7195c22d245a18d71167550963fa9318a8471cdc5994b5f96be2ca43378b26a843023ca0fc08d068550760f881b8a82f505c583541b8fda1fbc5a15419969642de85b8b44a82f2c9489f8af4a82b34c42eb848ea82719fc1508e28a8232c0c2f58b20a81f2134403540d8bd62c62a05c5a5163150265748aed0e6e2bba444cafb11122c029ffca7527f31cdc538532b8542023c00f861928124fe4995867f0df61a7437186fd0fba07c426a81b907320ba422c858ca6571864a0493f905424ffc87d84d505d20b7409385890fba10a424381ad23be20a4383932aa7ff18649ff9409a80a10a498254058b1a500616e880ea3a7007c384839d0d0a474a9fcc2a127f219fc8e993f90d3a19fc30c82a1011e501463e94090dfe07c40dc82e928021632a04c69d0542007c1cc84591a62163416e82af1562501e9318aaca80b1a7433f86190542023c411884f0fba136ca01840307fe1b9437f83930cb607c40dc82db044601bc0a7818b056a298aa01c69d0cfe0a8400f839908b211742c6848f05d20f4c36181b8a7f34fe49ff861909aa1624a00c48710514ffe18c93fd9a624fda9fcc619003e208c9fc93fb8b1213541cf839d08ba0fbc24753f9886e4fde677879ea7eb2d0439b8b2ea7e72ab49328aaaa7e32cb49f7cb4527db1d245a553eb861e01ba1fec3fd08ba0e628b6d16d0eca1d8c865895aa7d3022480853e7853640b29f2c73924054f8e00a9010a20b44144ac53e180de4f7e218872ca4e746e493953dd84de0d0a9edc173017a03f29eccb390b3e2c329ebc3af09820f7c600889ea7ab043c76a80509ae713846b953d38fae19e429485270912347a9b8c01726e1484e33792129dcf0a6c77353d189aa43ec483858ea79f1f0c3de8261048e1be414353cda1061cb29e5cd2909d6130c57b52438382490a9e4c12d19fd4f1e112873299bf12cc66f53c58532221a9e1c78f10614f063ee829d053e01129dfc0c9021d4ef63ec82b2a77719e436486d30dce07b29dcc4df01ea14b29dbc6790dce2eb29dac1cf0dce1a829d9c53523854ec629a93ad01b6141423085d121ca4ebe0e582b6a0fb061483e53ad81b6405a9d5c6d30da219e438953a981e214b29d3c6790dce1b2a7aac1151ea94e9613781eca74720d498d4e578702395a9d0d31515fd4e7e561873915894e7643988950235457e3c6915ea7370e3c9ccc67d0d3d49be298926ea72f141c50780dea72b19143208500a727222457d539195e639b67368ae8a5bb1e6496e51238f0a448a9c7cb01271b4bec57d538b879601129c4c959270f444c4b25373a6de4dca9c2d19b0d9d4e0e39c8b4ea7032cc49bfc749169d4df61e586d2a6f74db45a45379883215a29bbc6450c861f0a9bac63d100d4dce0be848d04e64dc600a801912cd4dbe246817d04e6005a9b6cb4326d71cdc598536989be13744b353678f261e448625365914621da9b1c73915214d8639f8b26a6bf10e494c535d93ae25929adc3cb079a005402253598032005400b897ea6af4b6c8f086bb0fae14b29aac84f10593f7662782d10b263f729a9c74916714d461048207049a0a229a7c6850d0601029a6c73f15b14d2e56c873915b54bce9798afaa6930c04582534788fa0f3a9a2c547254e14129a1c1c905650c061808afea68301442ab810aa67f0144086533d83a21a9232ac10b020a051c0c78655105149fe303927ea6771e0c99cc2830f8118de63c8636a66f06c40d58204a66b0a7c14e8966a667130447e53318e621cb40db82309fdf1dd47f7532f81ae0ac2996c59f0ae14cae047806f26520a2c12953298f72094a992d3250b154c9e26a8cff264b1624093843100dd4c8e27084e312b54c863f187e50aaa1c3286ac5331be13aae1868eaa8cc7198c86a8658a63f) (ReplayFast.packedGroup 6 0x209c841910112d1420e84195170735546e26a85890b164214a569470aa0b027c82194ef292e1354139910f16d2420c218808708061414a568cff067a0354132826b104a201ca8281d70e0e2abaa77c31928fa443ca7794c10b1247cc24691e92a2f01b494854ef863227dc00c858f073e1f5ca02c06d2531443e1398f232521410e04f90430d3a53bc887951b2a2e201c407830d061e01bc22c9405104a0d0aa8bc09f2086443ca8b838f27a204bc4b495238dfa2532a8bc09f20861a74887951b29de545c37a86fb2a12548c1a155259b0a454aa91ce1929860064a90d35d2405545e04f90430d3a443ca8d9516aa3f2edca8ed4a70b11545ea8b94ef0685546e047826b04ca52944838e190b1e021c16e8127071a540aa8cc015090a38662718e18aa2f0cdc5ea833729de2edca5394c32021359e14f8d66a8b35164a305515aa1e20644c08c4315162a5ca89c8030b4a3aeaa54d4a9169d544629685250a824332a87d4eb169d543615b94ad0b1d542e3d191e0aa1311641b18398aa0f42c4694510fa21e0cf2a82c0d501a60c5ca81c25300dd54065a18ae116922c1c59d83af098219bc3b08e30a9ff1ce45a254fd969a2cfc56e8b03166e53ee8a983af1b0a34f2a79c0870675443ea7790430d3a1a5c04f910f104a1864403890729e61bd4a7b87dd0b1e030ca568ef5029653e615b82a4a9ef138427194f5a6ba25b2a79d10f20861a5ca778619120e027ca7887dd0b1e030ca568ef502960a9434e82b6a9e313842718968a9df0234483947ca9d72d0ca54c7391691443e04f910f09c2138ca5280850675443e2c5858902ea443c483549f8fba162c2c480c3294d410ea5484d52086027c9e8812f294e16242ef82dd101e049c1749497063e0dd4a75834322424f74132808706c20e1c1c5836700de094ca2486d329de1c340e5949ea9df06eca0d86d50e0650fc5af8819191e2a32a76c8490f861c22a75c33729860064a5c54e98a663c02a53c90706c60222821d4a9292e135482193d1100e52b48378403210a529c2c454e7a386141495680d5271614a2a72c6f1286d49b69368aa8a9c752b49e854e187de5372a6fd361166553761b083cea087410c19e54db96821dbc59c54d9a99e1f0c3ef8848a08752a404f93d102ea410c30c8827104a1814a6794bd29af09943e193f6a99f0ffc22e84b4a08752a49e88175295a13542c4845906c6410aa57c7b90e0a075c18b8252a95352a418c94cf280a201c41294af28fa0d0aa05cc11198220643e587f515b2502c59954cfa99e4fdaa6ac6f121dd534e27194d1a20a25b2a67d4a928920c64380839d09c20d9c2c794cd85ce1f72a65c015271153268898958a97f3c544b654afa9520c6404f94a50b1e04bc173808706ce1f72a54c31928fa027ca5494bf295e0d12a63cac3298b2afc39b8ac4a95f0c64a3e94c313ee52bc2c654bf863251f41a28319298627dca5f54c38c321624a60c4e109c60222a5fd32b297b0064a5dc01529733c5490154b78e7e25624fbc019002a27dc1cf54a98632027ca528589295252bc19e54b5a2f6203aa59d4b30ff21fd456154b395961ff45a154b1a44a052c40754af904a201aa54c319013e52942c494a927ed52b605b9478a9573c0c56487fd168152a6132827328f61f0ca53c8250679529627084e3010d528e2948628a9272cb43a48b44a8f70ffc22e83a0a89701ac036831a9a7f0fbc1b0839c813f34fc04f9497002e51eca5094932895528633f869d2901512ea3d809f27a20b7440784d528963b5ca4fd49d0e064fdaa4eca97293348cc5465491838a094aa25d47b013e4f4416e944aa8f734fc04f9497002e09ac139890109aa524433f869d072a0e5c39781b9120e0a749e8858928f6052c4079477002e09ac33f82730e5e526419e549b8a3e0f3aa4cc26504e6209430284b50f865062a4bc17d02ea33faa4ac84b0fc95246a4894938d125222a48c08b013e135400f801b27a204c4a3c806b208751c41cd409f9a7e007c821809f0cfe1a74a279481002e04b40be858d120e10c411783990e5e1b9437b87a4a9030a84137947f845206e2a27c3370672005a04fd043054234fc00f8375073e0c641ce806d1a620fbca27817d002e240411494810e0e1c048f18c9528fe027a8f1ca8d19de478aa40c17d002e08a44808d310542514464a947f0372076c38293f2a8ff1f5c40782dd0b1d51ce5a290391659513e69882a1063e1b54a02858d0b1204b417487d7002e2404139833703723c340dd94490e0e1c04a1f8b5f151a1a54a278927168251cc59c544f8d2a249c60894230e92454c59e5423a8462cd2a0dd41b289d410e00f801b28fe1f5c34b839f063201ac8218588a8ff34fca3f94810dfe1bec54a548f9dc21fe4564548d9032205ca1887652865522e8728a7ea91309cc90654819a7e51fc1ff801f073e0c64a3e806b002e09cc39694810679521e5a79483a9062cc2a27d44f169d52165a794838e922d22a40c01b0262163400b826504e620943e1880727ed51fe00f839d073219fc34e806b08b251eea3d947d82fa05d42c6547b8036005c480813104d6163c3ed81b8a8f3052409854778dfa29faa3acaa915422a945598aad153a473ca3754739822454a69ccb07167634e4570547188061412a37caa915422aac0338a9ca8db1b4c0d887dc9a7f))) (q (q (ReplayFast.packedGroup 6 0x15dc413872caaaf0abc15b829f01c13b265578035295e08f4764809f09aa1a5ca449555aa9e0cea11ec4e10479554e1258808aaa30a7c4b4554f8fba3b9414f8084847b007421c823caa9b00cc83083ef28b5552e5668ae71b162bbaaa4c6030c8218fc6728018aa8f2d3456e8b451642445440c54afa95e0cf2aa2c5b900dd54fe0be86131202006413986d2a95f027ca9f838f003e0074a5780350aea1a7434b84610c0a20943ee82a5001e17740ab8159056d54fe19e80352a7e16f427c85b3295e209430c94cf0fca2094a0c817d19ca0ceaa9fd4af006a027c34e869708c200cc83286ff0dee54fc19e554395e613045825541853a0a7c780553f904a50640078a7eaa0b021c9f154af806a52bc00e84e12a0954f6576953d15e94a3e72a928eaa7b454c575553b82ae056415a546fa8de2ab2a9ccb4115be2c1459c8067168d54d61398828a95f00d404f86971d921a7496c85bd0b7e1354a74833b011e09ac132890704a6164418b8a0b02613b2604f869d0d2e00d401986ff1d91443e0dc80869d9311848328a949b33522c1294341891a006204fc09f006a0d042bb910f02fa0cea1a0c34106790d1611280170d123b221a0c035013e0d046cc838709fe101c2018345295e54d2a9bc0172a6154d6a9a87072a6e208c3f25537a5b216fc2d984d51f9a54dc04289e714fd54de0c7833b021e5224887808701f61f642bf80c6aa6b16f42d984d5109e20a4139833b02ea16443928aaf14163b940425533818e0212a98d203002a4412a57c035013e0d041ff8407080611843bf8b69073e13fc2de92d90e0a52bc19d922d02de54be0838a60a95f1c143bf826b04ca52243e18689010e279ca57552d989e2afa1a0c46106820e821a2c03508c242ac26d83450c2a54b21a2c09f006a54bc0be8577221e0d12a97c4db006a1184855952daa5a100c292552d89b611841d090850b7e13e48214ce584e633921a0c4d5210a0d041cd54d7a0d62c8a04fc09f0679410e29592250b21027e01a809f0b7a16cc8218619299e1864413882502fa535ca95d2032a53006400b80151e29410e04f84d5006a410c00e950586c608f2821c09f09aa53a401a84610736410c19d54e9811a05d4a4bc9070b21410e01a809f0b7a16fc2d984d5011e022c13989070b2204c44148ba10dde1bac427409f806a118418c8ced23d20074270809f2086164419e84e1003e0074412880927d343947045373925e308c947caf11a522c0a821c03508c20e848219448a117508c59350438e024fda6cccced09c20c641a0c01d047b164404fc14d02ea04c201ac09f208600d41a08697291208f41c784d5292e422c6cc95190112058437a86e322031e94947872ea11713546cc88270e5e3b2e17287dc9b33135467f82e7195908f682183410d2e522401a809f047a05f4a8c8d990df60e244b44d99847a05f401a904306821a5ca449101013e5424765848d003236640b0423da0860d0434b94890d3a00d404f8d73176e08f4a77908aa2030d0434b8035208644044138ecb0e5e1604947c2e51959440601a833920860d0434b94890d3a027c6b98bb7047a422e044843120ca4042834d1b905690d0601a908b09aa0d04407830d061e0b74834806e86834a3c8459497006a54141a095192086027c36a9373070e25644b6910127d14dcea4b95190bbe135418f90851d96163c3af848d26e60ba400c92030fda1ccc4b181610cca1a048f5881f1306360c65894e926b14a3e8459497006a54141a095192086027c41288270c322da47659085100e4a3c4ac4341a116135401a9043013e09cc135948906823b2c3ec812f08624214179840323721414069806f061a2abc38087072a4f2a5c4fd8a92aa0b422ca4b84d5006a410c04f8d73176e33fc2c4808712b2022416e9085101e4a3e901874900421c04808508b806a410c04f831928fa386411e83411d96209c2468019073a02244b490838e021bbc3d24ecb8e5a1cc43eb82e90b1d0d061398b69010d08f62c4858d0fae0ba43994035a086027c1ba90830d2e5224a82838f292e0e541cb823d0682420ca82838f013e0e54a4b90430d2e52241ba8397047a47cc00a896d006a0d120b0c01512d100d6a8294972086420c34b9489013e0dd41c78395072e08f48f992950fe600544b18045006a243c46189010bbe135418f86d5104a209c30a860523e21cbc4bf87dd299e43448f5820d04620ebc147823b048e1f0c010849b07be237c46e8cb911763304847892105ae14643b38769092e05040b08874847b1354a4486d519fe3b2c0888131124a04dc034814b028e4a3c407872f12da08f41a24d998dea366211ec7f30ebe3b2c4b180410086011401a890f1186162421b831f14a6208c8f8877f12fe47ac25b80210fba0ebc32f828f21a2126c1ef88df11ba22ec5f4908f05ae0b4435a85e90bda095c11e887f2115541682190830d2e522404f950502fa47cc00c94050df6549a1a0c341100d549e0be8015003225a2a82d04321061a5ca44809f1ae6501437f94ef129a3b2e2718ecb002953be0ba808509c6162aa02d509280a0e62841d043013e53bca4b95052106201ca8d8341904a0d02841d505013e410ca77949721060d12a8bd1df2531420ea82809f208653bca4b84d516fa480c04f904329de525ca8284d516fa006400a89592a36) (ReplayFast.packedGroup 6 0x566ea2495732b2a42141cd839d0b1e01ac4078ef5186e279c3768ba0ab33361440f559795f64bc45825117821e279c88b810aab2b162435e8318ab2707bc11b8274ab2322ec17e8d80ab1f14bc637558d864a2afaabfd085073611842c45579864a2b22abbc325158555ce2de8ceca99b186430d952aa3c700540984c9f8b6633b235ec5892a36023448343458d1606dc00b81b30f1a20ac3dc827485bb08dc13a86bd0fb9027ea9688030e7e301201ac03508c2027c16e834509c20d8c1b3834129d2478c34e86f50dfa327ca669573068555d6aba87650ec62ccaabacb350ede2cf2aadcd8328dd53365d2806f02ae41a4a4bd407152d478e04f8345068200d48f185bd27ee027c16e834509c20d9c01a91e325b20d04a74836106c6525c1a1870304ca1f74ab3955aa92f0cdca4b9583179a120400c51e3813e0d141a084e129d20d9c1b182dd006a11841d087010e0e138464f91e3299a4fdaab8c603091d533618683432a92559c3ee51e3974a478a64fc4e12b0653321a2c2dd013e00d42308ecb2aea0d1434b869d0dc61bf483284d525b255c4ab04345aaea00d423082dd1d96027c2c9831f21560e7c1cd84d50b6616f496c83ff0e0e1bbc11383452ac21f643448c9f0aee15fc86a82f305ee2a5ca4187ed1b72523264fc73104e6420c2468c9f01110d1619b83391d7e0d12abac03508c20b74765809f2aea1a5c34e86fd20ca135496c94e92ae255dc1a154a189aa4354a508528aaef0b7401a84612aea1a5c34e906509aa55e496c5571866e0a2cab85575806a118416e8ecb2b0e0e7aab3c29b2aed3b2e37a870107350b7604f803508c23b2c270836306c20d04a74957f0d3a0e2416e8ba50b6e0c3440495490032559c25e884d2b06208c24755679d96027c270834129d255fc34e803505ba2e9418695491a860d0a16ececb013e0d0416e9418aa9309ac13282528f770abc55742ddaafe1a7404f8ecb09c20d04a74836106c600d423095750b7201bcaa484e10b220ba416e82530f76559aabad57f006a118404f8ecb06c60d84270834129d20e3caba84e1066e525c00c847f095656162c8814d0bb955fe04f8ecb068200d4abf95852b0f16f49fb434186ce0d8c270873329122da4174859102fa0d02ac2c03528f655fc765836106c6138404f94e92b0a2e9418695872b172e9418695898b6e5562ac3c33700321864247882310115616abf93f6ab070cdc30c8018aaff3b2c1b38363013e00d4abf92d92b02560aa66d4cd0b21560e01a957f0b7a027c765836306c216cc96c838709c253a4ac19575909255d41a1558389c20cdca4b80190f761edc23f8c7d0b221c3c17482dd04a6072c5575581844e1ccaabfc03508c255f61d0957b8e0a2a52ab3d32904a633943da9533891e0062a4bc3370672006430c878b091d3b2e04f803508c23b2c2de92d92ace525cab795330d2e1b9cab09418aaf31a7434b809f2ae70994ab8d55b0fb954ce01a8ecb2ace1184a4b956f09fe418404f90ab07361bcc2de85b325b216fc26a93f72ac21a243ec95712ae60d0c0bc812d2a6555ce9fb808b04e63c8c043818f0afe031c75b80faaae34b64ab882731e4615dc6f8556f8df21c141cd4345868a54c2a50c6132189525ea4b9567006a3b2c96c85b309aa418404f84612ade1a5c34e83950e2255cca5091630516556c65654a1a9420d0ca74c17d29d15286047808b294218a46ed8086aae71f7415182a11e0155be01a809f1d96559c2de949709aa1c2c9fb868122c60d0c3ee82a305420212a4bc0351d9616f404f956f0d3a1a5c2d9956725b21354424957506860234096817d2ae6525aabac08f299e3392ab7c03508c20e6c1ff95671d964b642de84ff0b66135404f884919ca55bc1a18179025a05f4a7495750fba55ccabbc2a103ad55d63ec86892a6555ce11387dd0e5e1ed4aad5571868605e40be852aaadf4b6414d91b920d209240e282f32ad704bc4b45567806a3b2c2de84ff0b66418404f8461066e0ce4ab3869d072a41a4ab586e70df212f4427956d07a6506475f901aaadb18548808bcf105155ae04f803520c23b2c19c9567072a01442d985bf031e13fcaaf5567806a3b2c2d9809f0b7e0ce40c783370b7a13fc830846121560e6c20383ff2ace4fdc08791951d7f18643ca8ebeaad325643a48a16aacf1c14aafc10f14c1516e3bf872ea2031854a2d5069853641a2765c035013e118467680330d2e1b9437b8ecb220216e4037955f2ac35224113872f0e6610dc3d2510199da4404271857b2ac25224698872d01121e92880d561291252bc88084370e6655961748590a2035224880556382f24312ab0d419174a0c34aacc84d10115556426800ea35346a45d24ecb806a33b401986f70dfe101c34e869720c2027c23083370516555476595590b7201bc113955b0e6615ec6565559866e0a2caac95632ac215ec69894f0aac72e9495d822704a5558619c83370bba049c2c8843727c53b2e765955f8b6e5062aadc2e505b2094a765c33705160ce42308ecb09c6556c5d2830d04a6557611189689d970cdc145833908c2556c5d2830d1d96094aaadc5dd14c2054c8e255558c2a5532a57c5770e5a12343d2506189f2418204fc09f06793b264918ab8813f52bc04f869729121a7401a84612ab208f476486fd20ca1354aaa8a7eaab3)) (q (ReplayFast.packedGroup 6 0x8d426a839717de181467f90d916fa4d94afac015024a5746ae3806ea1b318142c494190c0a20f486c877f105d4d96ae8901097df2fbc9b28035109e20b4415879717a94d96a0c82dd046a0e5426a93d1295a141434b803526ca1854afa855eabef051c08255f58df20144a5687dd1c16051c9ed8104a6cb1354ace423585ba00d49b284e3046a44dc808879725be529211ac4db097e08d4a0c86f70dc2177ca558ac7167e2b7459b8b03075e19bcaf9c29111f957c65758ae31a122b3211ac4e30fb61a7434b88312266528c2c6813100d601a41cc86e50dfe57bc3d08235283a530aaf7c7db1e1e52929b2c2dd0d2e4d945be95b72bdb1bfc54a55e980d204940438230ab7f3d3c52055bd95f2169457155b7aa125014af08016a6cb2fbca0c50d9920e528c30c882e97df0b744d7c6f915290b764d795bf2ae60b7426a84e3100e0e7c1ce947b063201ac20190d92bce213486c808b2b7e0b743eb84d506322fbc399917109c602140d79573073a101c4078d3f135e00d4add870b23020802973d3650379436616e84d5073e01b4035831909c61f5cadf957317de1cb439995e325312fbe4d7947287df478478689ee85bb56fcab989af05ba40bc842840307fe201c1f7884d0c0e43642c543efab7e55cc16e902f06324214201906f011a241c218880f21ca186c2c592e720590b76adf957305ba0fbc5f7880f100e546c32290a92b6a10c4aca4e278d12474a5f7c3ef2b7e55cc1cf839d063201ac20184070b12163cada9225100e19245f743efab7e55cc4d783ef0e12100c2038e27101e0e44acad0e5155d474e05a80409c4f55cc1cf831900d6163cada9225031e2fbe0838a7887df0b74adf9573135e00d476095b72b7a1c4ca8d840307de2fbcadd862885bb56fcab9959505ba180c483858f2b6a57a41cf91d300d6389aaf5c4c1111157a6acf8645100d474e1cf839d00d601b43798e0b0262006c40789e306290b76adf95732b2a26bc16e87090806567c1cf831900d6163c713cba1026127de7138ae885bb0b74adf9573135e503a16ed5bf2ae656544d780350c321854483858f2b6a0b74407906f100e052c20188211c16478c1cd871323a61f740f4806d186e08dc13a81fd27790b76a70839f073a27dc035806d0de61e6c705828d1e1a0b72af3c6072b5557962d28b1aabc704c4115848d0b1956e6af0843125be1cbc11095b8abc31cb41368732abbf2dec55f55dd93023ca2aedd5d90eca3ca456255d99e522b02aebcced073e0c64035806d0b1e40bc9128ef5003614a477586292bab1cc40478230aba71e5c79155d18f2e4b7c04352e5909e4b92ae7c1bf0371573604587a52b21572e04587a4ab93200c3f99226ab8f1e5c110872eab8b04ac04255c3a406570600b9104ab7f26bc9f855bd8de63b0434095b7210a0e6cabf872d253e01ac3c9817723c556ee9e186811d82458430d882123e21cbc13491e097df1a04760852517de185c86293670e5e1b4c1108fe2ab6f1a047608ced073e0c640368733205e08ac94c55ab8b1a196c0b58130ab4f1e6c0f486d2ab3b20c4a518588ab37072c1574df18c0237c2ab7cb6d16311af635e93d12b3a1412a51c487120d4cc612582b4935f566c4d795731192528c998956f0e0a01ac22c957f0b1e40bc40785df02223bd417b92e30e6208345a68ac71f6b0cb479487f91f6a0b4aa51c7d709aa201c18c8e4ea663566cad983ef080626bcab988c9100e203c3d8884326620e44a455331aae60e7c18c806b00da16242c7902f26623bd405e808f294526beacd89af0fae1f6c26a839f073a0c6403687050e664a640d495a594fe4ddea2582aea5bf1a24115872e935f26bcacd92df08c233b427f92d9193e0e6cab783ff26ee569cad293c7010a04ac2c8817b14fe0a7c06353c78d124f1aad3c8490f86091c126824f0e5e1f64a6cc2b514fd4dde42493770f064b8c3c0801712994dde3e1824705021cc421b95aca5bf26bcacd92df2ade1c14035806d08b20e74abf858f2b6a40bc77a801b25c61cc41188505011e0a0c9bb94d8ab23048409595ab00dd4b7eacd92df2b2240bcad2c7252a9e29faac8d2df2b3656cc1ff8403135e56441c895b70a095646045839f063201b42c4860728754b7eacd95910f064b8c96f5591ab3656cc37589af07de100c01a959107221414ada84372b761a2439595a52b5a07bc037828104e956465a58ee1073e0c6403585890b1e1cb42ef81111c16489433286890a52569c5a692311996260c4c0889d2b22515aadbd5b714fd56ee397822b2b720884ad655b980de08c40698086ab6f037406a806f1f9a2532adac5892b3a163aad9d0850e1e56c63be8d74935f566c4d7846121560e6c1ff8ebf0efe33b496c956f2b5e186c2bb8f232b5956be01a9132ab5b005480955ab9f9a02124d7c9af08061c1401a959b0efe20acad587d91c9e1cbc18c81b50a0a02e44a655ab806a566c899861b135e1c1420187dd0d122abcad395a98a0a470c06a895eab4f0e7c18c806d2896163c0ea94ad05695696035839f0a0a036453049afab361dfc842839b0e5a163c4d787d9295a512c1588aaeab472c1459c8d0915bd566eacd84d52af60e72ad0caff163a55dc640559ba89255ccaca959b0806567c1cf83190b1e01ac77a86eb1afe030c3ee559fa7a241bcacec1772959) (q (ReplayFast.packedGroup 6 0x135437e963f120e1214a4f964389aa590634b87dcac7f13545058ee5129958be8c382aea6ef08d401a962f26ee1b8c377908507360e74035846109aa461cada87dd0a0a1ae4b20562f846a20cc6918807101211846768ba504a21a5c8325377806a08d49bb962f2c7e1354842839b2afe01ac230929f0c361864ada8ef523c614145d087972c831f7c415563f846a1c1c54b8235006a4ddcb1787072c7213543808ecb107244cc842806b253e20ac30d86190f1a478ab1ec707152e1c1cb1c563ba0ae2cd2b1cd067152558de0d689e2ac6b1d7c6e6562f846a4ddc26a86970dfa1f74b178a7eac63005400b82a4ac5f282c14e894ca6ef00d411a83752b4a33b41cf839d063234fc20187010e0e4404b179377153637b4b188a96ac67130443256318fe656e44ba8e551a5247d2a6bd4d7163d58be0098ded2c06535c2d28a96a6ef512c035918726ee1f5cada82b0a6ef01b49bb962d83aa06a439993f6982f2ad45648abd15822adc5628c17157158aeaf28aeaab4b08d437d86970066542434e906500d6461c37e95a4ac5356f45825603968e169458f55e5abca2ce28c3c7db0b1e40bc70540139076004a16ecaaf0b6e555211ac2dd046a461c2de95ed0065461e16e960305ba26bc8c34e1796422b745a68b032bf2385c6405239a472313ab13cee11005461e8c38235166e2d345a2876516962b1c2c9942cac4b2b1ca16cc4f19762dea8cfcee12b71461e01a823520c20b748c3919f072a56541e984ff09aa118434e869706ea2c0c4d78b3715ba0ebc59086d5097a2d1424d83df11ba2fa45578067167e3afca1682b2ab7355344015595a20238f424583d0aaa32ce45828b471646380456f554d85fa2a6a8cfc4610d3a1774557953b053a55428c3c23506ea16cc302954d0b662bc45818b4b158e164c840d25b189d1ed64018c050e72313c562423585ba580c11a918705ba1ed440796250daa467c5909595169a2cfc1ba9509135e2cdc3b78add158e0bdc36a8b450936420458184db0b1e162408885df25da35528cfcb4d2b7258644839509011a467a8c3c2dd2c060b7411a87b5101e589434b91870df25414acac3972b29461e403880f2c4a1a5c38891871c9d58961c995948f6b0b744d787b4ac472c6c7cc8abcac43151c8e1561f966e2cfc56e8af116061dbc337892cac3b2064abb876f2c15586e29394e389120f428cfd4e3233d586626d86010b11585e5bd8ac4a93f0a74a4f4c8d9e523234561561585ee032415a5613a44a162ab08cc1116f62a02b07c0bd008130ce26d8c32ac1b2b2455e85a5156d582e1928ac08f6b1ed4a0c5609ab722d32a81c17b2a0557e6a088b4cabd305cc29655b9958e0cb4a7e550382e616327f0cfe115e95016aed8814991b355456247b58f6a0b7434b940509aa44ec11a95f90df21a7464694cf2b711ed616e8697280a135489d8397046a57e434e9607299e1be4370808b03e2581c26a902f0dee1b54424960b0ebe1ed4394950319fe177c30b9608aa0704aca818085062e0a740dc55b9ac1a2124b054c8d89aa44ecb06872f25be323467f95e90a0a56e40b055e98c8a190cb054c8dabd2323411091e2ac1b1e0c9719012ac174f3c3975609969a3b244c18cc51b062b7459b909116053b265bd8ac91d922af2b03c60719fe56440b596058f621ecc32f540585ba57e437c86f70d3a1a5ca848399280a1ccc0da95a4abf30b74afc96038dce2a52a81d59102421ca4a8155fb8c0e16340b5865eabf308d416e86972bf6541426a913b2bf158060a38e0aabff099c12955f989aa57e2afec535219a14b289dc437227557eeaf682dc8f7708ac3dd55f98fba50b45575139886e44e2ae6c5eb15715416a848399280a1cb439995e100d6006caf1808d0f4953860a58e0aa85b0a7414f954f2a09443e06a82b2a1b32eac30395cd0b152eae21b86030b111eee397919b221e1e92166cbab227d08d616e8697006a08d440788c9059a1eec86c907b0296382c3ee536596662b647c4942d07bd41ee2c5858f0c32241a3ddc2cd05ba08d440782f7100e31344648697006a0dd436a8b7d2bf2177c30a882129c21f74396872f2b760a3c22c820d21ca1eec83d87cb168a2b1c56e8b21166e2c0c24d83af06420f7c9b282cea0f72d1456e8b21166e41ec58155f9859a08d44078589230f1164aca47bb8dfe29fa166c2dd046a201c464880f0d2e00d436a84bf09b6138c16687bb22f650742ef8619104253841f795ed167e2b7459b8b03230e2d12adbc7611c65507641894a30b191eee26a82dd0d3a1a5c01a91372b6e1bfc3dd872d0b0220c23ddc4e32bde404a166c2dd046a313426d84d509c6203c17b88c90d2e00d41ba86d50c364364042883127861eeca8487330b1a08340888ac715ba2c8459b8b03168a0a4424d83af06420f7c1669365917223723ddc08b0fb61a7434b941c848309043d7423585ba1a7434b8035046a022c30d8bef21b24f0c9b287db09aa138c4188085283a0b7434e839928961eeaa0ec6ff0726507439482250b1a04840374c1789360ebc89f8c1707bd56be56e8b21166e2c0c5a2849b075e346435a5365846a00d416e8bef21b21a5c987d54f155d436630d808b011a1a7434b89070b121f6c26a84db09c620c404287a10dca1b041cc81b900da4c3a5f7c61b2b5d08d616e8697006a) (ReplayFast.packedGroup 6 0x433e14d91b900de0bb41118227297d2fbe14d8bef05360e5c8dc806f05da089c11194f4a02308d426a850501aa08c464a8035108e404486786eb210a55fc81793fd12d1433e01a8231046a325480884d50a0a211c06a90cf210a1c4cabf902f0c0625a414d86850382079ca1d50cf89aa141442380d501ba0a6c1c891b900de0bb411382232711404626a8505108e03548e19011219e4214387804f2afe40bc301896921b3070400b81e505060802867c4d50a0a035406e829b072246e4037955d05d9404642380d501ba0a6c5f7c70907222e868dc806f05da088ca6848478d3a0e5c02e4235846200d411a846119da00cc8dc86fb18c204bc5d04235806a08c411a829b192a38645f7840307fa0e7434b8e29219e1b8c37086e70aae15748e390d92022211ca7a829b2656197c9fec6032b294cae0809342a1b3386476090d8a19f08c414d8035046a2fbc201839d0d2e38a434e8c952656155c37a86fd055e58bc3ee82f729ee433ca0e532b97de100c1ce869d046200d411a8e1905364cac2a98c24a65700d4118823517de100c1ce83990d3a01b434b86d5265657ec9fe961929fa2d329fec60522654caeb0c855d192a386414d87110566040ca0c8d312bc2010c144820097df08c401a82351c3232545f7839d27fa1c0499556378b4a2bb2acac29b0d0a005c11482f50b061f729fecbef046200d411a8e1912d23254a28532ba7fa53428e3c12d0c0e16325f7c231006a08d470c8c9505361a5c34e8bef0dea1b8c37e86fb20ca01b422e82af05ee471c99595050fba507626d942b060250aca87957528362a2c4918cbb2a254cae64a829b2b2a1f74b1794f7219f433cb1b81b8a19f0b8c114941d2656433ab1bc1f1035e3c3c17a8583106158be70c8d310e6625cc4b1895b004225b44b5897f05c616942c685df1bf5471e70c8c950536004cb0c9505238e58bc2c751c7ac320f4c00985d72ae20a6cb1b86070b060bd48e381dd28765916a528232ac6f004cb0c8e1905361634b17c2e3238e07740dc894ca38f1b54a879575152247b48e3547f9b062e2a8f6c9831b0654e469b91ec97df1a741188035046a325414d8bef1f7e506469894f1195950eea3f8016a1b3578480950cf8c36005a808ce190c0a433c2c693c324f204b400b952097df1a7434b8231006a08d470c8c9505361b5486c86f70df20e64036845d17de4044afd963709b61624309943b0f4e3c3c043543b90924f3ca1d87c32c5e021ab1bcb4d2bf2587aafdce191a6225a2808c231053600d411a90d90dee0e640358bef08ba01b437c86972022586436a8a9929fb0c9ca7e50119c324f8472795e10f0257ec8094bef97de1a5c1188e19006a40443ee562f84c606e2808d4f1226618642c18b9d202151163029444a1b308c464a8697006a08d470c90d928325416698808929171cb4af087a4a1b308c401a82351c3232545d0839908ba1a5caca83d328323afcaf08d311a7f02148084ba18d3a0a6c1c991b920d20bb4630955d0f3908d614d8459063246e434e82ed18c241a4097879d044e088ca534231846a46741189573101e2e8461b948b07352e8611a8231233a55cc40387df101e439422c8ba109aa56d48374ba184624674ab98235101e0c4c8728459230e0c444038841107e4ddc1ce870717421f74ada963727792e86377870715321f5c25f84db2a0a52cc5af8ba1191a260c44e829115012e865d08a8a8463467411a8d3f04621bc453f86ef210a0e6c0358461230e1bc426a963d09fa50bc4f14ba1a86217ac9c94231a1b208d469f84d5233a4ddcb1787011d964214035806d08c258f429985890b1e40bc77a862900362e84047878104613ba60478ee8ac5f436411a8d3f233a4ddcb179085073601ac036846109aa58f429985890b1e40bc7758ef50c52006caea8ba0846308c4398563d89aa56d4282562f846a4674b1e562dac722a5ab08ca972bcf2a44af1c73f1519436611a8d3f09aa467464f85452152436437795d6a1b308d469f85452152467464f84d521b21c04aeb50d9846a34fc2a290a9233a327c26a90d92baf4214ada50d9846a1c1c53f82351a7e151485480d509aa467464f839126ee4fdc86c8bab1dca021ca9b55058dde1c04af08dbd0e5a4a6439984e321060234af14d3f9a7e08d48ce839d29171c1c53f4d3f846a46741ce86ef0e0e1c04201839f00d634fc18c8ced26ee522ca8287d70b12163caeb8ba11de9541618c9504ab5758444b7550580da01aca25962d2c5d522e11a919d073a1bbc383870108060e7c036806b063251ec6769377006a512ca45962f035a0752a45cced06320e7c036806b28960a34b1781d50352069c00d87332bce56ac2eb860304ea54da8cec2350dfa4674a8285bd101e0e5ca455505a33a08d437d86fd0dc61bd434e869726ee0dd436a9065006654240359505100e461c4208e29153258fe540957516f654064c18a8f26cb39446c18a8b26ca540469e55a5a84e2c02a80ca83075e2a1aa4fd50115e9467611a86fb0dfa1b8c37a869726ee5694a4f94770b66164c26a963f2c8a46743ee5645a95650ac54c95751d92260462187b4a93f527ca3b8234ac871354ada93d1120e0234a56549fab4a135411a86e30dea1a5c9bb949f1b7a135434e93d1205e56d4b2194e1056d36f6af0913b1b79527e11a86972b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49c36a869d07120e3c370838d00de587c00c821f0502094c8dc8aae9f37205459f8add166e275e58189830cde360c658484789c240bc89d95e100311eee42390ff04621eec4eb8f9b0b12162ca8f962f178e116448382e3285e0c341288ecb011e4fdc34b94389f37275c3dd884721fe08c411a80350daa177c7de8e190b1e40bc09382e105c647b4186880710661f7c41f88410fba590487886652cbe50bc0d985d72816184c00b827504ee0a343839501171a37043fa8f9a9b832d0c7c48b3d2aea1ebc6e08d94aa0354047cd95012aea20544c28957155a1ebc39b8ad509362c62a80cb43163a3e2459e95751c1b383440a540b861a01bc36a940b073a1c1c5478a992aea2a345428a872a021fd45555501898220544c18cc51b0622747e582c10145502e1ba906f0722463c8e280472852502ca8087cb0fea2b8458395b71691514e57d8ad516562cc4a2991cf1631502e59a8b3b16362b5c193849b281623741f45501aa023e6e7cd8b30aa0355d440a89831b06514c69e87372b4950a65998b4315b22bfc58e8b3d2aea4ba68e78cb0a43b20e46bd51ed846243fc4eb87bb1f7a163c170921d2c824fda852d41b2852543c85291ed152148763dd8231046a43fc42389d71f7a163c0938ecd1d95275e3dd884721fe08c411a8035101e275ca8f962f05424ba24ebcfbd1c3240bca80861913ae0a8490e801693af25944b689d70dea52daa80cfbd205e177caca964d054239e41768229036e005c244848d0c26180c36993f728360dd436a86fd0df6543caba9501102959367de8e1929e9565637a8703293950569198aa68f77211c87f8231006a5974b268bb70b12162c9929595178e04b417182510f7620c439287dc8f77116476584370462596c34494150f75596e22c8ecb086e021cb31872f0d2e5342b26d65d108e43fc11880352cb65934187830d100e01bc41987df1082116470c965f9e023b8ab26c0350462596cb30965d108e593401a82312cb659a4b2f9669006a08c4b2d884721fe121471d90850dde59643ee5669806a08c4b2d884721fe1a5c371913b2cb232b2b2ec231046a00d4732880f2cba2edc4b056638f4a420c3719084acbb598c01a82311cca211cb2e964dac9a548ca68566585d61ccab2ed663006a08c473296652cba597ab33c73305d61f72b2ec5852cb95996b3180350462399442390ff046a1a5c371913b1b7a161417782f1054608b4042901aacc700d41188e652cc3211c37a82310e02421470c82350112021c87f902f2035597e70c94d0acbb0bbc15194d0acb734c42c283449c771f642c28e3a9ccb0a84732564faca616141a2913b2cb20bd4113822d00de05544b4964f2a31596615182df1baf021c6eb5657a916161493d82eeacab055406356538b1e59461718732868b0a841a2564f82f6031ab26c61b054604bc88f9518ac971dfc418564989823daab23d5751029587e2ef86132c3e2d32b17c5890b161164093806eabf755d44ce55bb825a0bd2ad9c6eb0dda56caacad0ff04622dfc992555d85461f72a94c2a312d1539e70c8968a9932edc4b454bf8d0a3dbaa28c489091a1b4aa0ec2a1282b1a14a1d81eb002d4ff611181b8a6570a845f750ff846208d426a84e321fe0c649958d3112c14cae87f84d5046a211c1ce87070e022aac54693198e6e2ab287fc4d5108e138c11886fd0df6542487f8d31129943fe42384d509b6442437d86f5046a43fc4038833108251d287fc7d7108e135434e906508ba01b403584db22121bec1e995090dea08c411a80350daa4cac9fe85d72836136c25f941d2a1e50ac9a491ef250a4c6409690ff0b194a1656c8b3d250a2c7298cc4bf09b650ac8f7950f28361f6c3eb931921ff177c39c90fea6335054a1d81dd26321ce4a18541d8fb61f5c8e3957128760c7473c53fd8df61bf437a84db06ea1b5400993fb15221bf437a873915254feeaa88ca32a714cae2718960a2131b8c377839ca19f07dc13a4e6f8e6e25925f7c08701120214a854ba1ac062bba423c235155d0d1611782f4846b08c401a829b046a0d1423084ff25b246e47379068868b08d426a8231053632545f78847068a100c27e908507360acc3ee8e1900da06b40ea8959221225b21a2c231046a13545f78847192a0a6c28280d5068a1ba4a1794d0868b08d426a850501aa470c867823117de211c64a8035174242141cd957f253e0d149fd932b1dc54fee30983d1219a14a2995cbef046208d464a84d5108e470c01a85051742421469893f70e062a3453a873f152d0d1626a902f0a0a03548e1829b0c321f744af8c951a620d149fb4ba181aa03744238ba0a1b3532486550cf846a2fbc2a290a901aa037401a84d52c4208c44238c95174242141cd845d219e53444228662a19f32546988663108a4fda5d0c29b07221c045d04bef8462325411a84d505362fbc20184fd219e421470c90d9175e52fc26a829b285d436614d870f16b625a2867c69d20230e5c8344bef846a135428280dd202200d41188c9517de211c06a90cf2afe42148179451008a021c4b6808929ce18a4add9528a19f0a6c1c891b900de0bb46308223044e087c096896d011254a25f7c23509aa141406a8969046208d426a8035192a470c28280dd01aa211c86784590b120e44027870f205e2fbc86c8d3127f6184ca1f86d529f9) (ReplayFast.packedGroup 6 0x7c00c95e129f21b549fd4f6d9f36327c7b6823725b2186c30c80350af215dca9193770032574c9fb5523a1b61f64a4fd58127ed3db611b92d9006a08d42bc85752c820e3c118966b0546548a64fcf9b046a08dc2bc84610b2600d41ba86d5193e2e942db85bd2ab23ba400f83671eda0e8438386ef295e527ca8ac239051629fc872825303762d7c5468a852c662a1aa4fc5df21b6316c1478a8f15322a1454384c11ed62aaa7b6c237193e16dc5d2955906ce3ba42de8f9b046a177c1ba86d50dc61bf437d94af293e58fc11b8c9f0b7a3e6c11a86e30bbe1bec36a85b7174a55641b38ee9295e527c37e8579006a0dd462d8a8f155a4d944c196471aaa1f24a144c9f9f3608d411b85df08c2545464f8ee92ce20e7c8f483a10dde3baca578f6cace354547cd93f7193e08dc96c9559070e08d4b3886f12a2a3e6c2ef859316d22e1c3af82272cfb2a6476489871b965274b3e8adf1b162d1ab3ed239244d4bee97d8b00ace3327c11b92d92ab20e1ca8a8f9b0daa3bacb388b5f285650a439f9453164d556611b8579006a5562b38c2370aee2da439882270461327ea8a8f9b046e15dc64f83672cee557eaf093f6aa2b3e6c11a82370aee177c23086970dc61beca8a8eeb1dd21cb4aaf8f6d0731557e11b8579006a0e3c96c9559846259ac86d82a31dc5545611a86fb0dc61a5c7cd82370aee177c23085b30c060e64a4586fd2ce13e6e11b82350dea118438083a10b7a1c0cb088237046a1bd4230870107423b2e96c84ff0e063b2c5c3824b04923e6aa4ecb23251f48e455e4235846a1854a4e4b8996322e2458f514984da09a4369463f8c32186c97e8018846b45249479473229208dc31f85b7174a545411a836706c2177c2c980350d3a0e24a4e86190c360064a67879b25fa1b4c40282692c3d533e5908af116062cdc5a28dfb15b9527611b863f0b6e55548a4c2372a2a1184abe928f299e00d411b85790c7e2e9411a949d2cf62f14a598255047616dca8a85df0b261b541c486e1139a285452a8b21167e2bc45a68b3715ba58743378e47130e372c7d39191229218d25e2c30d17895276a6782370c7e16dc2e18ba52a2a4a3c11a857908c200d4a4e54cf846e18fc2db8ba5046a186430d8835299e00643c6925ea93b55f400e86d507121be4370855721e25824028830d18c2038caaf4f9b856e29fa31fc23708c2545431f85dd02b2055c94794490d3a0adc557463f8c7e4a3ca0c463f846e11842dc806f0c7e190411a9677251e164c14087c30ebe3e6ca4e86052836177c5a5943f102a2604621809ea93b545411b84611f360e8438282352cee190431f85b900de0a043e1826d251e15e401a82f1060e52727cdc23708c216e403782352cee0a04320863f0f861be41c487890ebe4a3c302941b0c02177c36a8f9b1531545611b85bd046a0e3ca24928f846a0d9c00f82370aee11841ba8b69170e44e4af0875f2cee59ec00c861b2a2a4a3c94c806904961774b1b9558aaab555455756379c9e2022947c61b0bbe164c1138ba5169a2d2c3f68815251e260aa8ac235046e15dc1b395e12272006430d85bd170e4b64124824b044e13fc5b4875f0bbe164c15b906196963b848cf896f182220545a64235846e15e42ba8035046208d48309573174a5904b359528a0c311842ba9061073e1eeeb2082a30f7541862bc90610aea4b642d9966b21b60a8ca8a9636acd70a8411182f4ac6f021ca66965eaa2b59043ddc2a112d108d611b8035046208d493d85790aea0bd4b20822725b233b211bc7bb003a13841b1836721fe08dc2c4550d95922b7c59c8b0516462bcc1d785eb05224ccaa5ac73f163945ee2a691c2a1ff203c2c7902f0fba0b848bd4237a96a1eec1b18367108e58dc11b93f70c36138483d801d22f60d8c00f869d2c8254341524237ac6e52d43dd836306ce211c87f8035046d540607089e29deb543ca558a9715020cb417e9514846f4fdcb35836309c2007c00e86fd0dc6175c2c78ef500d208dc1469500acd7177cb3b96792cd63db4b3dc6130c2e0062a50c6170a665282b3cc48d0f4559de3018607003159d6a03967385361f729fdc29b27f62a4439c8aacac6f1eec1b184e1296a0d9c42390ff27ee1bf4b20829b292d4d369a68ad4a9cb58dc58e4f6d9eda1c1c37e94e49edb0d9c1b0801f29aa543ca0d96471306261c6e593f70daa2a2c1ba838926ca2cd47b68aeb2bca362ab38d41b0daa0e24371949f1996260c6c195392cdf4d8c549566b871e4fdaa5ad0ff1a5643fc3dd836306ce211c38186f52c2143fe3dd836309c243fc2c4530ba616196a87fc7bb06c6138400e90ff2cd6163c81794b4acdb3044660961d15c22c1c59d8fe11a1159ae3dd836706c6211ca0c87bb06c60d9c42389af289159a61908abeacc32c84b2ec5a524715876b0e8814acb72bc44968b02a603203c1c59300a1ff43fcb26cc95155d56dead38712a1ff1eec27083630b1e049c1b3884721fe40bc30c95b700315656aca9328ab6f51241c6806f2b6e5062b0fc26304a556de10f869d0502094c1709640ab4b46e41765595aace0bb287fc7bb06c60d9c42390ff283154060f78274a87313046845233954e48cc558540b843e433c12951ed8e7e500a89dc47f091a1f0a87fc7bb06c613842c7902f06ce211c87f87bb06c60d9c4239448a1ff)) (q (ReplayFast.packedGroup 6 0xc341d0947b215600d438288090f6254ccaca4d99846e11841ff87bb073e138411a80351b323aa400992169d533aa41ff823708c21eec1d08d990e0e327c1cf84e1003a47a418c82350b26485c2c885b902620234a4594b3287e2a5caba95ab013d3aa61ff823708c21eec6cc8c9f073e13848f48319046a485c2dc949f00dd36661ff87bb046e11841cf84e1003a0e84201947b063208d490b85910b723aa46cc813102d6198441e93f0a20b1e344174ea9846e11841ff87bb073e138411a92170b720c642c8801d0742100ca3d91e91b3204c4046816b0cc25124727948a9b3308dc23083ff0f7647a418c839f09c208d490b85b92ab201ba3ddc235006a3aa48828b95046e44141ff87bb233a08d42708ea90b860d8c2c88461193e1bf400e813101160a2c00f808d174a1a7434b948b04723662a67c5eb15c5441675487bb233a0d8c27083ff046a08dc2308035220a004cac25105846e118411a83ff0f76467427083631d52327c37e801d0d2e164c2c8814d02620234a4594b315322a5c3da95752b553aa63dd919d07120d841b1835107fe08d411b8593006a0dd436a91050b6e3aa495989af10621d7c5a289cd14aa2cdc5788add16062c84ad783af093613046fd90790bd22eea754c7bb233a08dc88285b707120ffc2c996091d5257e4a674ea987fe08dc88287bb233a1a7400f8363174a00742e184e1046a1644098808b2c4a3aa4aa98b86ac4b1a7434b823908c238249f49329001d582611b87bb233a0d8c88285c309c208d42c8922506c214b2ac5c32d21bd55a60288104aabf439415751058f7646741b0836307fe08d411b8593220a4acc1ba908196962bc45639081160544163dd919d06c6138411a823707fe0e241b085930daa44145b4875f286f2d2cb128b4ca20b1644b048461029a1774912852b0a7629e23ddc69d0d2e0ffc11a823708c200d43dd91050df64194009882d2a1213844199584a6ef1f6c2be90daa6cb021c3d051b795ce126c56651058d3a08dc230805d155d1eee651869d0d2e0ffc11a823708c20dd436a87bb0dfa1bec83280512a1213841b08591029a04b4037958100ba525c2db830d031e20243ef9511238a2a3c5358a99220a1f243fa9428a20b2a2c9b2886e9a7f0a6c15747bb994608dcac58235046e118401a87bb00de049c0ac918905de1f6c15082a30b22529c21c8437045a34fa3ddc035046e1a5c65187bb0712557a765d58128311eee11b83ff08c2542465186972b021eeca038b4a99471bd44d747bb8d3a01721ffc235046e118401a83750daa13542df84ff25b216f42d987bb1d9644cc418875f286e42ac86a83ff26ee00741b183870b2204c4046808b0f422e1c1258249056e479c5828adf16722cbcb138ca32aa10ffe3dd8235046e1184a1b90ab1d9600d489985bd25b21354b1983ff070e1c1c882857f27ee04b409791b71d7e599c9e3956924054416b3590db0546441454b5633a10a477c2c8947facce4fdaa1bc7bb09aa1bf41c7964104624ba615082a3129942960e582b29d971eec11a823708c2429485590d50b663b2c2de85bf09aa4ba4118801d06c60d9c1c3859102620234a459436a5d308dc8528ecb0b7a00d49fb92d92c66089c5c350a58f7608dc2d98ecb0b7a4b6427c84d5046a11842c980350daa1a5c34e86fd0df60e3c25e823120c2175ca0d9523025e15fc096963f07a650ac974848f010e087c150943b05da077417b8a8f214a200ca18897528fe2a42b1fd4a105425902974c5d707a6123c9b8801723d643449ac95750042258c4b2866f25d13b2e3dd82370dea1c0c2de8ecb2c215696834829b04925692765c7bb046e118476556278cce32c2a94cec92a510b56770962712de304445c8ec905aa2b2a9aad4b516311eee3dd8237046a00d4b1f85b30b7a4d52b1fc0350f7608d489956338b7a4b6483087d90d12436c09794d0aabf5064830d581044e15fc21b966b21b6596417847bb846e13e426a823508c241843dd90ab0a495566ac09448aa67087ca9954a1808a01042955061846e16f43dd85b325b213fc2c994a128920d9c1b18b69170e56043af824b04920adc830552985fa2b2a830d5f920c1528611b85bd0f7600d411894a12891548e2c8966b21b60a8ca5354a1a5b2089c7cd87d90d1255ac86d47bb89aa0e3c3dd82309f374b64399857f2cd654a486d4f6d8dc61bbc1d04c9f8dea1c041d0457584961cca11ac235046e15dc2308f9b193e18543098f6d0aea1bec38386ef23d2522c77aca9321422a322bacf6d193e185c30986150c0208d47cd82370af215dc2ba85df08c2164c01a83a107321a5c37186fd0032522c77a8ba5178a2a64a598a931996261c6e58a831b162a2a77ac6fd1dea59d454b4f6d993e185430082370af215d401a84f925b23db41c3823121b659ac151965e9edb08dc2de8235193e3e6c2bb84611eda42ac8ef955f29413db611b92d90c2608d42bc8575006a1b8cb20838f193608c4a50966b0546021a64fc235046e15d42308c9f1eda2e944198809061a4ddc00e801f06ce4fa2a7ccad9163a2ccc6fd8aeca7f72ad455e8ab71bf62b027b6cc9f0c3618647cd82370aee11847b693fb23d20e7caaf8018a7f708dc2308035046a327c0098f6d0bba05640ab861b0c323e6c2bb857506ea1a5c34e86e30dfa1becb209065003a) (ReplayFast.packedGroup 6 0x59d62578462a7d759d475593eaacff4394407432fa06a0cbab3ed1b9053659d617782ed024e599ab38c0352cb5272e34389caacd71fb42f785f116de215c2d583051005599e113806eacb710c42da8462acb300f401d86b2acaf2e94992564f8862118a66dc24919b5451e5179146ac8f3eb40c2863aac7f05acb1bc1470319469e2d991a6ac6714bc28049d793ae2d32a78c0d51d4551a6b1b963293af51a411c89af13ae53c433d95590d4a2cdc5a28ac70eca2a5437f81c3039a2b744b49299174a138c218880f100e01bc426815502962dec751858b13062bc42ef8601198a50e4581563784a219ec0e490e508624a62b19c1d12c4b2e94407560996f62a6aa78c9af2aea275ca59946904721b5459b8b45158e2a5459f8291065a1bfc3378b7b15ba260c4c08d83117608c43588e6b0e760ea41d681e3155e073c5a28a55142a273435292d1014a216439e811305a20bdca7855b3811a181c5c2494392862612a34c9af168a08e454a8aaf039e3f04a3455af8a962d5aad5c6710d5d2d5e26a8b5687ef14b41fb8526ab2b070c352502390e2408aa99c4d501ba54caac4c1250b1555f642f88f72af9408645e8983059e408440b5585a5be0102abec3e507ce112c24f497d99964a343f6897d1671551eaba8816aa330c9c5a6547ba5b233faa07cadf28172b342d28ad2a6e754645db51a9a8160bd26cccd992985431e30c92609f872b7c1d78b0493af00d49b989d70cf61a94a4f8d551f8655648308ba5101e0c3c03784311c325412830c67b04a25584830880e9f8719ec37c87b11f8535568d4880693af2d344d793730daa55d486386650fae1f6459b8b45167e4b443fa812f152a1bfc56e89d7281e164c5d2830d21b624d418f820d1c7e551c4c085df127e164420c872293af16dc5db85df0c02275c6aa50c7935e55d49b980350daa1a9459b8b3f0cde2a5437f81c3039a2b745d28807281e203c187806f218e25a42718bb7272a177c300965aa18f1384a3d842d0c8e431aa78d589101d24d61518934a93f32540e88ba4a6e700d44d7949f0cf653c49b9555989c255529b9d3732272522c2188585087225a4151957d2ab246e4177557da91205f49f154f18cf60a84698822f2aa610c421b872f038e01bc3d2812729120d129b9d4f12aaa4dcc4b45559a272522c21c85810aee10c4b279656a6e70a8c0979441176e1644ab09489086210dc03793730029555621c83730e5a122ca4555539a6208bc0dc84370e5e551613887a4aa674b642844697853604bc34b8bb6aa530ef41b95515a3a6141aa4fc9af283151fe270947b8b161624093842d00dd51060978bb721b60bbc2c892d9233a056422d85dca817049c16a43bb8776022211bc6a5132e08dc0e9537382f2055c06352298fb60bd24c7c783131d47a6a448e86a33b16d4aa251739d9e0bc28aac0610a59420600c90c522a9410e21b87810e593e6e280850901b6157a7b6c77910fd3b2e14d84d5003604bc5db80d50d2e16ec0e890689d53436c96c4d99886602225cac433003124a603692288f7708d429646978b22116c8dc840398c20bcc135823285ab094418e428b83a2017211bc25105e108d633e867f008108c659b8d3d167d00d611b8461047208c437182351eda16f4374803505164f0c9fb428b847208c437786f1046e11847b684d50dc6421411a859105160e6c8ef87dd051e044485590d50b6616f4374859308062da45c3875f041a59f4a18943505aa54a44c08c430e9254b2201c6e907ff1b8c9fb428b847208c411b84611eda135437186ef23be421411a85910b7a1ba4a3f4231847208d401a8231278644cca398231046a00d411c882d07fe08dc40285bd174a4f0c41894a30f3244cc93c869d0dca1b9c019828b003e0b748b943ff806a08e411a8231278644cca0c42dd89c200640968590846308e411b82310b7a11841ff83a10dd60b721ffc237046216dc11c86e12aa90e7e5708b2522522d22118c23904625124ad993f0846308d411b80350d2e0e7c26a92d9071e08c41ff857f2a46089c7cd43ff846e0e7c11c838f0462135434b92d90dc208d42c89581025e4cacb20439f84721b843728697046a08dc230859306ea54241cc801d09c20d842c8814d073e48940988c3321010e7e765806e847308d401a8d9904722e546cc8239046a0ffc11b84610f760e841cf84e1289a1c1c64f83190b22170c5d2801f003a47a42c983750daa100c098808d0116522ca8a4403846a0ffc11b84610f760e841cf84e1047251346cc870706322e948f4859306ea56045af87dd051e0a6c54c8a85150e13046948aab11f21fd4443423987fe1eec18c823708c20e7c27082351b3216445d285c3003e00741d0840723d208e42018131011655f43859473170e091c124892888070c34ac08d4328e508e61ff87bb063208dc230839f09c208d46cc85910b8600748f48ea90262023411c948b28e508e61ff87bb063208dc230839f09c208d46cc8591003a170c7548131011642ac1d0840320862e948f4859304722e1c125963684730e7c00f83750daa2d7c11c9373155e003c872932903765102754c3ff0f760c6411b8461073e138411a8d990b222e94a3d91e9215600d41869581025a3aa438585d7091e006413f940a9d530ffc3dd8319046e11841cf84e1046a36642c8812d174a))) (q (q (ReplayFast.packedGroup 6 0x38644b94fc78862118c3db8806914b0c3411395810fb20bca43cc807045e1ec439740ad810602b485c94109027227481040ad93ae2cb459b80830bbe2a5438284db015a35cc2c585890862018440387b12b225aac4b480bd0a5902b63828add0bbe1e74578838114aa28544e686d50ac6164c5d285b704762c842f785f1037e2b1c056832d0eb31fe43338817130626044958e551b0622ec34a900109d502b62ef8ba5037e2b1c3fc879d15e21c1456e85b7164217c42f7823b0b82164c1c08a55142a1c5440087a90ebe204c3bc8fcd10f2217c44d88911296229445e8e5509e613ac3ac80ad00b2032a452caaf037e2b1c26d856321ca32cc0e59329041a088414882d7059e044417d8c4b0b2204749f18439014a02120dfc2852d2e0c340df479d806a13542de8cff0b12203c6b988071d4610c43d8879d2b220c34a56455d959e17ac56941fd84863e8a0b0c09b012e18ea041c9d72892058456386d5152a020c5a58b3713ae2cb433381fd09aa157479489831b0608e45578ea329e20374ada8d57086201bc4b482250d120a7492e455d958e164c91c41618aba1b5454a870516961fb459b89d7165a199c0fe84d51f8e260c4c08d83188608e4452958902c2323e7cd8aae82c31b540fe8b3713ae2cb43338fc71306360c11c88a502c25a34647896882c32a544eb81fd16961fb47e3898118861b5459b8b2d0cce260c6c18239114a56240b087810f064f8c0be93c882c32a544eb81fd16961fb47e3898118861b5459b8b2d0cce260c6c18239114a56242ae87052d1225a409791af1c32312c0b08431096a0a0ca7655898b264b64401828505ee06fa7e3c55d16961fb40fe84d501062a54382881510321d7c18f9691025e0a8cb43968d21b63ba496c9373047205ec7e3855f2d59157654a870515ba2cdc4eb81fd0aba2c0c1d786d501062d2c3f68b2d0cce391c52a89cd2b12260c6628d83190a41d45dd8518ab132d2c3f695191031451e3e78bbb0d653db67948a9a8abb16ccb0c90850ab9323e1a2812d2d552d4625a8ce4914b13546ab455d8b661354b1940958136025451c83af07cd07f604189d7152a2cdc59681fd155d0cbe7948ac683fb2d2c57881fd158e57745788667158e1c1456e8c431e52260c66294391606598430088a5065d07f65a587ed0e0a2b740fe89051302205440c875f063e5a44a1c968d160507f6b4986d50e0a2b743f686671c8e0e046368c1518862f943a981bb048615744c18cc528722c0c0fe8b210b4a200c27982f716a107f630081fc8abb1fb452a8a15139a205440c8779228d150e25896708107275c5968b4b1e162abc04184d50bbe2a5438289d70a864b646b985892afe10c4b414543952a177c041855d13ae150c01a95f9275a29e2471c1e301451576b49932681072abc2b186d5152a275c4e68a1514aa2cdc596870515ba2d2c5788083158e0bfc59085df11c60cbe9af855c85ff0e0433387530b4a1d54647832f12ea25bc4958e551b0622e417f4c8f8702199c4c18981125639546c188bb05ff2f9417f84ea8abb00d48ce855c91c7020c5a585df152a1c1403488e32bf224a426d858b0b1248948aa48e384762b1c54a870515ba275c5968af107021fb459b866714aa28544e685df0daa158c452897512de24ac72a8d8311721d4c5f282ff09d622742d7829725cd0bfe3f689bb098a065c0cc80a3102611e417f81652001229611d8ac70e0a2b7457883810fda29544e686d511c635ccb538a2f12d21d4c43d81951f9a22943af81bd191e2dea041c083155d07f6b4b80352cb646740379325176e049c3eb8969068a08bcb55816f2c0a1cba041c29b152a1c1456e89d7165a2bc41c08b4b0fda2cdc33385df0daa07f459087530b4a1d540418983130224ac72a8c4317ca13cc40181bb2c290cbe3f685ef0be240d419788731eda205a0dfc227126a06fc4b4455dacb601bc2ae958912d1020e2ef969703fa2c84afc85ef0be2136c0418431299353242c856ad89aa140269fc307039634fa985c0890879157638281c1053a5aac0c381212616162c26d855ca0031f4c26389bb032e066405188130ef20b5c167887902764002b55c6892086581eb038016ad5306ec5a8535f803e1a1c9af558989c656222aec55d01ae0acab03c78325bd355e34384391aae0dca2a1c4d500da16cc6148d732c0e52b42a141bf837e089412956a78396138c2c58bab016e04ac00a92e304424ef439756a5819a0acab51cc4f15815a866278ab4ad3f313c492569d886234c2b4dc43102ae01baa20c9730b4a25aa92bc2a32882495c00a5699a4e610c439956978d0e10e4821898f05b9573e943806ea4e70a6c939806ea4bb3f34ae7875f24b95a563eb857b2b0107f601a81fd2cb712c4b2d41fdad2a07f402e5693860e0a14b495695853659f48dc969300de46740938d7305e608bc13594ef06855a4e11381cb04a55a46b4489692d1f1a1c7295565aaca1cc2b46c4db025e0a8ca208c4b05ea5a2e30b822d00295a263448f08ad0f0a8ca2056858652451aab5c49d0c655326698956a81072d2c3f6967d0106295450a89cd0ebe1de45b78857026e01bc2ee8fcd29914c9e96c9326a9230894a4855298d0e10e4a945471a5b21354a9980dd28e15a0ea99806ead0310c425783910b76118aa3cccff1ae653c4751959128f1) (ReplayFast.packedGroup 6 0x4b7cafa80869e173c2c41856fd8cf63b12b7dc1c901095b5e96c8fc104921cbab66c7951d895b2e1da9682ad931e549fb56c582de05e408656c190060bf49135687a8c23d226a2c3f7220248941de8d44ac9710c4ac8551baa365b3aae0c019002a57020ebc9af03ad55ee41a8d22a9930ce4042947989c65a1aa38c67b2085497657595e52d45478e0b5814723c544ce0e892d91f35443e22d8590a19f33fc751817529593c2e33d94890f6f1cbc8b886a483af020c0eb96e90106075c3db8bd5289208b43c68337131e5b043984d5785463aa23dbc0832266020c0eb833706724f8c5a58b2d1e16410c3eb84372d2e53220ebc7b703ad1ee613587310aee201a3dbc083106a23245d28cb3155d0c5e41a96c483af020c0eb883d0c0a2d2c59696c51e15075e5908ac716960bf43f98b37165a199c04181d715e21694401896f062e5b6c3db431796962bc43338ac70fe60bf459085a5100625bc3d883171c7a1edeb6b8b02862f1b545a58af1158e0bf45908a55142a273418f83170333199c3f985a5100625d4495875312de22e472a838117ca13ac27987550fa6131416882cf0272066492e41d796962cb439f81d6862f55ec56e41d781062cfc3bf81d72d8a0c5c415470f85fa1fcc45d9024862f020c5ea86190efe09941358a950e0a40720ebc083167e1dfc26a8b37165a199c36a803528f224cc3db861b0c2a20945ea96ab0f721c3cb4081d728e2355cae980870aee53c20ebc61b2d5600d418b81d72d96211cb6647b996061ee436a870515ba0ebc64281dd04ea088496c935f219d1ede0418b3f2c962cfc04180350f6e1dfcb648a95167e08f496c8fcd12d22abc0e5829f221d5b26423964f2d915be60e589e2a8f300d43db877f158e2d2c6218c4f0b26211cb2794792df2186c4128bd52d562a54867c7b7006a593c26a87051f360c5c86756f9908e00d43bf96c9ad9233faa3cc61528f22aba952c3b325490256524809514615bde5d28c94adeb42142c456f3802e00644ac56e991922e941868d42adb71854b7496daadcf5b9c56a4ea98af23aa2b78c01d08795bbe5db96ed92521a5ab75d4e516815ba626d96bd07ee431c899878d2ac55b9e5938ae928722beab72cac115722ad4a2b8d08adc72bac571962715995b86046808f0f160cec41756df803a007c1b88e08adbb478c00c8d44adb7136c30a96bd218e44cc3c690812db318540bc81752da61642b6bc4c10522221ab6ad4ab013e500c39f94e4ada70fdc8aa56d1ad12021ab67c4d52653162ca568508a19f021c867806f01a63a8a867c7b926520884867569f802a0064b4f56cdad021354043932900de0494069850302b6152c0c8532984424ca2b65c61b0c324b642bb95d32b595b26ac894ad1d455b1e11396c2ad8b1dfc41448478d0e10e44234e1f8fae04bc70f8934ad871cbc3ec82f4ad8338ec899553380d254caa38d47100dd5a7eb4f896cad432b7ca0796a0ad7f18d44eb56bd8c2a20a24e5c4e113955aee5829629189e2ae2b5cc61b29dd5ade4b694412d3d5ad641a9506ad670ce4a278019002a25cab58c0f10081275e6278abc8107275c5968083155d5abe39b8a74ad4f089c49a569184d206bc0f9568387662eeab38c12f0111598639b8ac2acb71354b26c54b0a0158ce98196238b82201ab0ac439010d5816128824f040155062189302a9db263413f872f0e66121c3d2408393ae020c3848b4529da40e4a8395411099555e0e59556ab9b5734b1155dd80d659faac4c429085a0f5aaa0c5b7006a5504407418b8aa2035c0c58eb6aa8316dc87284ad2c9d541e9458806922b4b6428045b180b624542d854fd845e06e2a76c08313ae4fc29a9cb3526a62c9a7d5cb471f562b22a21c14f02a20ac2726ce4d2a8150465328fab14ed4ff65328c4f14f540763e1901d0e6142e6309861721714f262a591c2a4bb497443953c595ea2c1c7f09506a4bb3ea49e28850835b07540d681a92d31020e0418b4ca1a30a849fe50b9ad564dc44b38ff5845a24d27e3c2a105e53e8e13582ee9aa716246a9858c9f3303246a3479d843e0bb2118c01921a102b63c18f228107275c36a8a950e0a020c0568b5f166e2b7459f876f046216f43ce85df027a260c6c18cb1160608e426a85011cd314d453c48a19afe55723cec083046216f426a80ad167e2cdc54a870513ae1b5467f85890222421440782f70f3a2b1c9768e688f3b16f467f8ea309aa140464a902d0a6a53f2118c6d513ae2a5438280ad15ba2cb45788b3f0fea2cdc50a89cd16be1e745638e69130626044958d8317ca08c469b81970e860ea40de89bb11423fd44864e699f322b1a3cec6d513ae2a543828083015a59345788b3f15ba2cb459b8a15139a164c5d2823b2a320e043fa91532886260c72a8d8309d634dc197c197137506fe86b8d1a827b1fd473440ad81062a5438289d7015a2cb456e81bf065e2b1c09e8aaf006a3f1cb3f413d8b7a04f4578432f806a408419784312c9e38643d99690865f408498241bf952a1c1456e89d7165a2cdc05680830f3a2bc40df8ac7027a0cbc4c18cc528722c0c26d858910f310c4b3f8aae827b0e0452a89cd0e2a20043d48593174a16dc11d8b211e52260c4c38e551b9613cc7d38635027a3e8a0dfd697037e2e94b2b8bb70fae21e44b45021974a15dc2bc88a4a003)) (q (ReplayFast.packedGroup 6 0xef41e08e4d07ee513477287dd0e1203d40f791d30e4a1cac19e8275051a093412782b482cf42bc1fd86d50ac65544315816713a229645a38b2f15e62c145c0883b10521d7c3854b81965e42bc5a38a5913a218ac1fd86d50ac62d3c3b2870b893e2b7c3838a96893f13041c0962712661d343a5870a82cf55441fd816715d2127c5f08a70893f2bec26090af16560fec36a8b310eca2a343838ad5075e577c4c18cc51b06145c15f86b482cf55441fd90af02ce2f847fb416787f6479438386672aa218ac85786d51dc2489c3a48b01169228445288aef28c22b6ca1383811ff25a1c1488905126626049eb962702ce1d4c24f8779170149fe035806d086216d493f8d52aaa342bc1fd86d52eae2cbc57980a10e0e5d6a050cb23160a13043338b4714b228644e88adf07020ebc24d92072aa223ec2f485ed11be23746368be917ca589c12180a0aeb72a5cbabd0af07f61b54bab87072eb22adc55a8abf0702305abacd75915aa2cac5748b1928062bec1d784c1093654b44ba89791caa39446628dcb09da0f9c28b863b0192011c0738181020a29c2b79c0152de55d663f991bf1b0e1d2492dcadb17420e0492d96c0aeaf2a348f2d0af23c938167028ad516562ba458c9403281a37ec57d4e0590224bec70287492c062b6ca188d6eae931d2439f8b3cae8b5d1440892fb1c0a1d244e48a51163e50c4ba450af87f61c0c8578a8eabc734a45b596a290271fe440950af87f6578c66690af2eab1c0c54c50afa15e0fecba9c703152d42be1fd8701215e5d4438186f50e02014453f8a61222f036c2a69116aea314ccaca50af87f61c0c857884517be2982ba7c8ad113d5aa61c08c1d051e221c49388f917ca5aa42774c1d87020ac415780c903763072ba5c1a700855d16a019743a81a48e2857c3fb0e025d0cba2973b2bc63334a4787030daa502c1968a8b05fa5d34857974aa817502c2ae9238ae9b0bf41928cc92e9726c451c89f903322b8a664c3af19915cee55c8ab7156a2af4b06973aae9349547945747a15e2a1aba2c3fb0dea578c381870114fe136c772974500c216442c4814d12520c6c0ea8c0f2531565626d95950a4d5d1626d8ee5242e14b4a8889cb0e12162c8e98431125217740ac8e7eae870fec37a97418e062a32af1c3fb0e06578c54b4ec9ab421dbc76455e387f61c0c54883fb0dea1c0caf1573f8e7e2a42b9ecb5f2e7a2cc457d9365281a24b2b9ecef10e7e2bfc58e96eb2e7717ac6b7573989aa16cc2a29735806a1402385cc150e1634a2b8ac01d01ed5c361968ab68e171c2c27756fd8a72136c63795958a4a0184384544796be32c449b8985102e3bc29f7cad90ede2b829b2d44716614d86576876f15e93eb66c18faca5632ccc9b08b38a04f221449b8fad99622a0a78ac01500323c52722c7952df9102e414840b105939065df93e29b5352d45914d45ae1a20ba385c1450b61102e95a920487f7075c5a2840b167e0feca3347098b124ac42c843fb88162cfc1fd823903ae2d1404186d522362c8454a86ff15ba1c24b87972f15e21c2c43c92b50f4248141368267105a39145d28805039a094a43cc49b166e1d843378a55142a27345818da9075e130449c8d831c6230046e589550bda17a41f387af0e76090483e8279204e18ea385c7d72b2a4d92384c08303ae102c88d8b21168a0fec54a86ff15ba126c59b8b3f0ec208e452a8a15139a1b543848d45160636a41d789391b0630046e5895507ce1ebc39d824120fa09e4805863b0c72164c2f68b6f1f5a2abc7cd8af08e130fec54a82392e6a2aba205c3fb04722a5433d8e41155d0fee0eb947310f2075c384870b01061e5c9f783fb0fae1f6c27084e312d25c2c55781c1055e00d4b3f91810862593c399840b035e0802b85cba50af64f1a1fdd3ef10f2020c3cb879527c6075c384870b155e3b941fd8e8d9ae657142c543fb810600d43ca87971dca4f8c5d281cb2e1607cc4e58b8707f626341004879965a075c5a2903927de21e43eb97192e3e2aba43cce8d0b1221e49f74e8da7de075c55780830e121c2cb8a8e8ca7df2cb40eb93ee9f933f245815737838e1a92b9ac7d71c815cce99e8ba4ae63121c21e4c5998b2203aac9c01f2b262e52b96c80f0d4a094418a56d3803e19f47044d459a8a39162c5858929625b4a6a2c0832e5a38f42e085c31c8a1c44a358d449c8b20a44028ba5039a3912b97c5bd2d9d4d9627184e129824d92b8bcab728ae13b2722cba51c7a5cb4b8b4d4587ee351429f8e4501ed5cb6b6c8e3cae57023400e843302621642b94d319154d5c9e407858b2e4b09440a5806eae4759fc18997218862354ab85d54f0e4a5c2a07ac3f72e4203d48625721aa5201041fb571fa7be59fab8ecaa70cce2aa2b8cc7d70af61cb2746d50701062e9440281cb006a3f34b8c808d1d1a272c042971b853e0abab8cc1cb10625c5eaa4833aae2b541ca26952907ee38f4772922d008202f42c58ba5100a072caa45713a89610f2b88c48b090e0dcc044570f811a022c3d0570d8b66433ab85c591278e571293fd19d24fe1622785c2391e154ad624592b4a57b0ef495e5709817a39142c8845b0b155c1e3ee954f035602140e9812b1252162ab82cd732e0724a49af570184922e1a34cc7d90d320abab7fcba1281e58a4b1580672dd51ede33d87b6abeb) (q (ReplayFast.packedGroup 6 0x5d8e33383812aad5436bae975f0522523c1969761165e199ca865761a8165d0c33383810db2555c17e84c1136228e44fc8198aebf2bcc57a91e515c55d5e4d28a2d2eae2ae2baecac116722ceca199238aeaf2b2c5648abf2e77495404e5735989e199c999c291133547962f5923887f75cec55f416787f6059c07a84d51a4616f43ef973481eb059c1fd80f51a4a0fec8f286f501ea059c419880904722e941288fc12a2547960b380f522364ccc0b383fb01ea5d5c383870323ca34942c98aa9155a2a7c5538aa1153a2a94badc4c111f70ebc24d88faaeaf4ccc53f575190661f92ba4c0e30fca04142ac55cd803a138cb988590a667059c1fd80f5212320cc9458d2481eb0fec0b3911d02ce0fec07a86fd0df641e4aca87df2a0e29fa83cc6fd14fe1bec37a86fd04721b543db8a99151e3eb6aba94b3212219bc7d6898319962decae64699aa0e5ccc402869881eb0fec0b3911d01ea059c1fd933320f21c1c38196b72b2a2e943ef8541155a2a9c554974915654cce07a83fb0daa41e4383870315520fde91883f7158a2d2459a8aef16561fe43339332ae93013c3b288092c0a07746418937130a5822016ce551ca233146e584ef005a0fa2b71c7652d965b8c55096fd15395b8e4dc8a4115a6127c57c56cb959a2b8c57391cf2dc54cce5809431284e4ccaaabd0b109d541e653f80f582ce0fec36a911d20f203d438395571eea2b045758b3b164e2c6c56b8afd0ff250cc1968381093613046408983130e39547288cc51b9613bc1f48a73005b3fac31c80c9008e00b207ac0f5151d41e61fd8167215e2b1459a8b2b01ea199c38395572e922b6a7bad7512a0e21041fbc3f7157e2b54598940d15d22bec3fc8f7487ef199c1fb8b0715c23f8457a8b2507020ebc24d8dff20f223745f482bf1a710fde3b2819715722ad41fb8abc832f1d9433387f916f6260c4958e51198a360c04a96592dc61abc3588c09032e157456796cb1f95065e4958be50486065c14889bb11395d468578ac516562b6c3339748aaaf0fec38381672d6e56542e085c3174a15048729556ae9342bc5a487f915de5a1c5808905287250c4b89c8412a0d5c1e3fc84c119915bf62f59206ac27593cb3f43f7a39e589a07ac3fb02ce42bc38680f515265bf426d83f70a7a1c242928369090610f403585c12c255986b308abe81eb0fec0b390af01ea2a4cb7eca8128ef2a6454697470ff21d945bd86671eb142be41f950682cf0fec0b390af0dfa2a3a857c167215e4d4a90fd4ab24262d020b3c16707f651dc90f56fb9ffa32c290fc167243e2ac2975c11125d5479626d91e507f5487e0b38aa702ce42bc90f56d9802a256292dc749158a1fcc92d56b789b6162c2c480612a215a7e4e88a59168e2cbc56f8b05093e577e5a38765169d575659587651661572e2c8872d018604c4a99c08d2b9550a68f38a7aa14b1a2426d87090a5a347c24595d4986b07c4138872e82cf0fec0b384d504725a7ca14816725b2429411c81d11f8216ec26a86252a66577c06a8c3528a53eb67d68a86ad3f42940b3823909aa1894b4f94f11d465b3c042867d0fba0aac352569f87f6059c85290af0472102c96c95df09f65252312c67f0c49577e0e893bd0d4950a628090cf0fbe20b2852d0af02ce577ca148035214a4fdaa29c0850112021cb6e544d853a3b5c3ee81b32c0942961fd84d51dca513438390af2a664294b4f94d0a8530fecaef870702ce42bc36a96b7006a102cba88b5f28a650a439f942aad6f00d41fd87072ea2135485795332d3e429477294d0a14b53c414f80d5214a4b62b4fc9cb2e560f52aefd0af2c59544ea89882caab355d43b08b42881713542d985450a01059e1fd81670dfa102c54b4f0b829a382a602c1c923612e0637e8a9688172e041fd81670df642bc785840b180a004c41d9513905251ac902440b87f656543ef840a980b0fec37e86fb215e3012785cb8107f6059c37d82390cf63c2cb7e8013107620a43cb879507aa272c19d954f0d4a138cb7d4f0b82ce19ec5c083fb0df63c2c26d95952e0a1f742a093c12a9e33e45294f0b970242bc0b38f0b0f2a1e5c3af83fb04721bf454986fb0daa2a145408a8b15060f544e587f30cf6169435281c90522544c4ba8e551ca233146c18095150e0ebc2608dfb204e17a43388c510a2e2eec35a5513ad6e5a7c2719706980b0144549873929562b645768aff180a5bac58e84c1075e544c7c4897512f239546628dcb1a8e145c31d80c901ce06040828a7497030fec0b386fd152e2e041fd81670dfa42bcb3750eba1d61abaaa8c73915b14246a148aff0f9e4a125c0c167047242bc3db49c3853a01fa3dbc67b0d4a55640e881c9253210dc3db94a51bea021a3dbc7a50f6d0a366c18cc515ce2b8c2f5909082cf059c1468af317020fec3838adf165e199c8578b47289a2d3c3b2948f1432274456486d50522270a5c0d0af2aa2059a146c167289a42bc913828d16562cc43b283fb17021c1ca268b312dfa500ca165551a89a03d49fb544d89b60fec8578b810e0e4796aca87df105a102c41496d9241609cc8404b8189b60fec857870d0a7a0fdc2928e4d0e120f041de87dd17021a24b898ed69703474c4f1428d87f60a3438390af02ce56542a08ff68e170e04570428da15e059cba480f58e1a136c1fd853d0a4a) (ReplayFast.packedGroup 6 0x5de2bbec67b0d3e1a84a8481d103924a62baed77d0cf65d72bbfc0cd056142d603f8c1705fe059c85a5779964a3b847648b1d1346260285acee1216a2af455c945715962ad4b54c327199142d653f8f93216a3eee33d869f0d4254240e681c325313e4e7708ae715c62bd45668321199212fc7dd4dfd8cf65de260bc07f05fe059c6fe8ab517862b1439c86db1586305c33d8f929bfb5dfc6fe807f05fe059c3f988132d522be45698b1f1516130414883af0db6484c58e97818cf630b2b54c1672f021f5c3ec867b2da65aa4b3794ad25715e060b3977daefa30b4543577d8b4a5df4627577f953637f417f81671026501c33d8aa515421fcc2d295b92efb25d472a8080aef722743378a909bfb0bfc54f81671bfa5dae33d976aaef31a8434f95092eef5784bbad1710e6537f66fe8bc315dd01fe17f816707b201fc77097752eee2af4b068acb2e2f2ae42f59457145a269466589831302261c6c88e55198a310c6e5867b2e2e34a4288880322ce2b0c22583b506061ce4960577782ce39c4bbb56a9ad52162abbbc07f02ce5d64bba575d8b4a3b8462782912eb95dd67388a68aed730b454257618bd635766ae896ea16b48c417e8ee12eba56e4b5d85a529ca130459283210cde227485a575d92ea25bc6088ec91fc245e45a14fbb95ce2b8cbaf85931f755d665378a6b14fa47962d291e4a43741b4532407f85fe01fc4db5013a7ae0a9275fd46b106101fe17f881302ce15545318ebf0fae1f6c27184e100fe30b44a64ebf82ce189490d92c30cf65c147d587dd27820a7c75f803f0086021c9a89012a58718940b396d32586502c3ec829f1c160534bab8588a587162c2c8892908b61774961815705621f6414f9757a94e1a7ab69c08d2e1e20c49ccc17529d2162c2c8845b273210f2a86c7dd27af06ac3504ff7a0da29a27d5c67b2e0a553a7c6c58b0b22116c21e95cd2da50bfe17f8ff71f564f5c26d9241074614e45978b391592059c5f68b4f168e577c7c689949f573fdc5798b0509822ce4597866715920bfc0b3950d169e523cbab8f591f555d5e5828b2f16722114ba68adf05222496260866712495d3642296f98a9e1faaa86c2ff02ce20ec3f153d789b614e42939241107647ea7fbcff705fe14e4ba64ff785fe54347fb8afb27ae154c53853d789822c9c55f82fd27ae2cac3f98a45137a0bfc2b196f910762cc4aea958d102e50b44c189810e9e1d442d788bb10ba21ec44d88ab2e7b22d41488d81113a0b3c057871d03c6493a7fbd3d705fe059c7fb97358aa61f9ab92c5530fd55be60b387eaaa1b4f5c7484ffd82da0632492cffd12494f5e17f816724b721143f151bf908a1fac2a98a6285ff46fc5978af305fe059c3f38a7b01432ce45a386d70a82155405051bf85fe059c3f391bf164e2cac55f8a710a82155456a86db2eb146fe0b387e705fe54342a0855527ae496c8df56a98b2224a422d92c3250e1772a86c2ff1fed4f5e17f8d86a2ab1b6c56a42ff85fe204e41c976887f7136c29e908102ea05e48aa859085ff0bfc425976885ff0bfc9eb83fb154a0fec0b38a6f0fce0fec59189b91402290458c8ae7157a2c6c59290d315f25434260866705fe155456986d92e7a5aa46b988130b16052c18d8ee528820a7c06696f90565204e58d866716462b9c57c84c1157a0c9417e87d70522204aa86c4c10cce313ca16923912ea1ddc3bc85fd1caa227444184eb052e0a64885549dac565d721fdc2ff07f62ce459d962b2c165a8c770896f182232049eb8afc87f70bfc9eb83fa992332445f2540b88f20ac4159944b2e494fbe128806ea7af059c3f3853d2d6d0fee1fd8ac915e62cbc5a78b05286a199ca4784c10b533d6479443fb82ce158c77083fb2c1a500c2d285ab0b520bf43aa89490fcd3eee2c581111ec925264d68a3510e6225457a96290bd63ca44c088bb1306331419289490aaa29a24a4d629281e57c41d787d3129214621fdc7a902ce1f9cbab855507f65cd456543fb9dc20fecbb087d328153d9677085a515ea0c84148809d05fa3eea492c66707021b64b138f6527ad11e605b814901c10bfe2c98563124a0bfc5918a0114822c645738abd164a434ca4e89d70cce0bf4192942d08f225d44b7877911720a44852c2d1113a059426085fe924b059c2c9975d0fce150453942ff82ce1f9ca868929258614f417f8ac9157e1cfc5618a9b26be136c7728925053e0ac43ee91d322aa429217fd50d0a8214f42c9856327de2a9c5348a9d15662ac44d089e914521b6417f9238a7df543429e976b27de2d3c4ea8a1d14ba2cc486f8ae12ee70bf40cc53efaa1a1504538950d0a8229ec49492c32a1a14f4196948f2ed6136c2c982fd189e50b44ba896f0ede395445c89192ee20b4408893ef1dca164403084390a5a474c020829f05614fbe9f78a0d149a066636c8198aee30a3c3e9976f97620ac2bb5d50d2ecf15045345757aeca5d5cbb39734aa1b1ea4a86974d82ce1f9aa86c5932eca5434bab574395424794558550d8b265432a05d40b2e861b64ba65765aebe2adabb0d75f2eca5d7ca47976b165e5634bb0576baebe5dac58294352edb35bc56f576b864a5d82bb4c1670fc55436bae97352a1a1554bb35735969e2cc47f08ee12e695d9e53d92390bd629aaa86d75f2eba0a44a869765969e2cc47f08ae11dc2))))) (q (q (q (ReplayFast.packedGroup 6 0xfde0b38e7114c50046bbc8c0f081201fc0b38b0715ea2cec4ea8a1d14ba2c945a483f71f762cc433386d71f5a23ec57085a70b460ebc9038dff0bd217b446f88dd18da2fa45f28d390022589a7d6c1671ce23eb27ddc67b28d21a827d6d77914f90fdebbc8c0f02ce29fc53e8e711f765de42048b4902ce29f47388ae116761b6c1fb4c0f82ce49148288c0e9d2b2c7c562946116022b6c1928cc8981f5de49228c0f00fe4a2442094b30812059c8a78e952aea3eb456089c1141229245758b1b15fa2cd4b05943316662dec2608291130626044c38cc51176372c7f585112326464407580e922aa5d94991858b02220b4416b82f9042a085c43b8f9d076221628aacb5f12193eb6922915520da45540b3807f2ef210249448841248a453c74a8c0f26da073c7d58faca6db333c2c495090d4d4a161468e71159945560b3807f08125de4a599289108249148a78e952aea45545628b3d2c2e19bc8bcd68713013a565838b3b16862c945a487610cde4db48bc89551532073c8368ae10db60ebc24d839f1d2a43aa8bccd8300ce41b4570514f80fe4a24420977924622acc8a78aa915424a2403f8841248a5de42048ab32aea2dec4c19231153e57aca5984c122f241b49425245981e01fca2c84db0b161624a588527248a14b2a2cca6514d65de403f9289108229f453484c10522516453952c380da59fa8a7cac1157a2ae4a2b96369eaf203c0a58314981f01fc944884108125de40b38593174a2014961978920a2303ca63978b2f1e55d45af94b316f6260c6c1914f2d962bf42608f56ad975e2cbc791559ce23dd436b9154a29f2bac57496cb150a320c0e5804b229d5e3eaba8ac5166a2bbca308b3d28622dec7b5978d93063954bb8578b9ce223eabc4d2c3251201fc4028ba502ce5e24607c1d1181e1a82bc4c4092f0f4ffc53b5785990626540ee83a30a4a14f40278a830396081ab41ca7314e21b5cb4180a291f72bd447d8b48a58701fc5d285c108125de40b392c32f0a29fc0e686a10d4e19f48368398af0b41449bd8a9b2bd755d45af923129662dec4c1889d2aea2dec5af89812d0e57ac4fb52c3aef24a2403f8ba5108252cc20481672f0e5e1496181cd14fd4b0e26d86a10d4e19f4019853d0a4e14941e092c2af0b29fc0e686a10cca5e12944c07f213a01fc40397792966102403f81670b822e9494488092a0e094460386a70cca19f43f080330a7a1554bc248fb96622c1c59d8b251fc223ec57056cb95d62bd49b08ae924425b2a944c07f0b824a24bc3caa708122ab439b8aaaaf0b48c45328a9f2b162a84260890d1302523453e440980fe059c41f880710122e9485785b72f06093c1288a7f0f8e1fac204820a87fb20fc4049609100e19f45d28251049e342c1fe87c6af0717045d28809049e5df63e38ec309695de603f81672c4720cc3f15609ac46301a17fc895023901fe0b3807f05fe14e43f352c3a5861c221fdc829105a431c3c683faa5875c2448382350d3d3eae54186db15250bfe7d5960900fe0bfc0b387e30fce1504768804f10964b0c90f8a96a587059c17f807f1da258247d587e310961f9c2a0804f2586487c54552c382ce0bfc03f87e70a823b4402787e32c123eac42592c32e0b487c54052c382ce01fc3f38541258629ca749ce93069d4b0e0b382ff00fe1f9c2a08ed10fc658247d5884b2efa29a42d292c3009e487c548876f28594b0e0b3807f0fce150453e8fabac1201fc17f81670fce15043f184db10724b0c33d8fab2e0a1f7467c93c114a55d9ea2e8b1eac1301fc17f81670fce150476897672ef2305c53d8aa914de2acc2d2919f12de304453a876f2c115de6558807f05fe059c3f188391da2501c26d81670cf65c143ee86a103560a9406180bf18965dd61e88a52aecf01fc0b38d35aece1f9a266c4cd1a695d960e48cd0851b1d9436d828cae6b118434f54e58e725392a2cca6f28b229d24d1c76f1346260471f5637958651662f58f6a9027241c34f407f82ce01fc40991bfae6a29ea60bcfbb237d204e17f807f182e58dc0b38813273f4e7cbc08a809027059c17f807f182e204cb1b94592f025cd453054599d765164b36d1ef1dc2543caba8b7b13060a4444e977b0cca30b2b1bc167108a48f6ba69725009e298490fc1cf19a2082c103828303e5204e409921e982f305cb1b82ff2cda2a6c5548aa10cf648c47708167153e130455689a113d228a4559876516f650b453f89830e9e1d442c985af113a1a846b988730ce219cc0e1923d12c159b660b9406ac6f305c03f921f05fd578e32f96370b19487e0b3883b0fc2153c009882904e6544c33d869f0d425424bba4c17982e01fa8dfc67b0d3e1a84a84903ca16b3454b7d4c1782ce46fa03fc2ff00fe2ce45798b23160a130460b8b4f291e55e46648ec915bd305e0b382ff00fe305c4098ec9168e2ce456f86db160a0ebc57984c115920a4490f9781152d3e4e0dd82b69d9341b453d4c17956201fe17f816700fe2b04575962b15fa1304af196a306ea25d455487f305222274547866516a901fe85a8c171dc201fc17f81672efa3e4c55e8ab9159617ac7648bfb2dc93e4e0b382ff00fe42d460b8f9292933b845738ae315ea2b3417e83250bd63b24664966d13021f4c4b7891b11765d9481a8497203e25227c9d77d1f265d7457c84c10522) (ReplayFast.packedGroup 6 0x351c84c8be705320a5c8c88f5c899b222c06543e7899a2c145918a591432480c5a384c104aa2a5c80c95a315be242466283af09361b6c65c891f1c620f9c31c87670092060c436501998ce155453d44cd899a406457c9629159e2c04b5d8dad1b1540663f984c10522221c47e896f075e5a82266d019150e2a4c266906d20cd406680c8c67203b1554535501998ce1554266c4c10fe60a444438a6f12de406203fc0110bbe133480e90af15662a843fc8f6d098201fa80ec5df1b0e3d94738c7011ce13d96a318f65160a2c8c5a7970715bd3d963f9961705225bf26c3d75914f533565598aa515621694ba144cd899a252685788abac6e29fa266c8390022186c30c8b67099a20e45b38bc30dea2a32266c839099a2a5cb9f877f10560cec43dc26504d64072266c8390e021f8a146c0110bbe2a7c66a8af51e52260c0ce90af15de0a34574907909990a3657a8aef0bbe1a347948983051a2b346ff96cb1509067657a80110bbe3ca44c1819d15de37b41468acd0df613369428a68833b00442b1819d15d21bd4bb58af314d22a14b6589491da906765798af50022177c5718f29130222ec6218983135a2b9c51a85630eaa5d7c81a845510f621cc455889505fa22d457a83250ff227d44d68ae71eca0a44af780af059e13340ce924e99ab33548488af299ab004430d86192d0e33546c38ae92e7b3aec3cb867b15de2b8c1908a852e7a0a4437e81cf159a46dc38786a3075e1b6c46f8e96ae7b29a4542915f8aaa319a66ac83916ce2a123dcc7b922bd305e66a8c16aaef542437e869e8e3b21ec455871c982f5cf4bc286f5182e55dc57f978315b15e16ac68afb15aa5e0e40c977997f650e2b9ecb3116861bd460b57378c924712b8dc7030fd501fe03f8982adfb130444f890d115a2604a1c96fc99ab211438084b319a95bf67948ae0ac170a0cb054f718f9e1f245a78f71168d5b8e8b8872eadc31e5ca44882aadaf0c84836870f15a62414a1c4f198ea23c62b43c01500325a1ab68c8390f1a20aab65c55500961c1c78e862902f605c473a56ad802a006400b8962ad0f005c4b956858ec22bb2b41c67b2911598e4dd8806ac87093c3e143fd907e1bd41fe87e0ac6f20fc5b356278e0215544985617900258a491c8b06ac171c0c3df44cb89960ecc47e4e8d9ae625a42718e8cac03226c05755ef865a5cf2239c4c308e53d3e0138f4e8d7b135435e548d902252328ecc7f723b14cae151932aaa6f16f4a9b4025812e0092af5c6d92c4d53be1e594eea65b130c996549b8f52526a7c3cd231f0d4b063c7868122c231fc414861f2581210e42195cb996631cc40355a58f1e20ec41486810c1e20ac0be92c1a9124782239c02708e53d3e7a792c0827f3d3c09f449f8dba127a9f4c7ed2d0908463fd82108cab52b432a46bd8d7a140292bd30327d142e630a90b8a26713548994f85825e495a781c4c11f091ed678187b4813f3c0c04f4ff9876a3fe24ddc5b72f0500a601489baa6571f64995559f890e598a201c29b080554deacf9432a0fb0064a9b4025804a41f2a36c68528d94d5e8629356ab1708bc97c53d5a0da4f52ac1c67b2dad556641a96e0877753041dd553f80da5692a94c4ff2c8553be341953ea9c305f4a77543b854250ea9d8c4d327614cb63f8932ca557007c9554d598b2a3562959c61525653df67c38f7c9c9b1f6c72654b18f2e5b42a4dc6a92ab137c627095288f771f5c3dd452f8a5e37c211ec23d1ae5523e0be9582a62f0a7498b4c0d89b23032937c4d324dd49d633c9274a53f135494f526b8a6a49aa91ac4b32469518e163958aa8b319fcb9b54338b7a5ab29b6c7d72bdd4d0e244949aa5130a749a15281811e4a026f4c4471bd146f627f91bca4f70b84a7052459022523a8c1c16b2c01455614d927aa29f0d8c8c141df90ae21cc5b781df10a13eb62f68e95830618d20efc76903be1ac2607c76716dd1d661948779103910263b881e328c50fde2f5813c865f09f41a7407fa4622272008c16700fe44740088d8f2b2a1504532807f2ef2303c0b38409223a0cbc7dd801109b63b94a838d8f2b2a5adc5d288051d2a3eb48a783f70a82562c3ac8a68a29f2a2c4b581cb2e351d66b5b85932b2a15045398a710eca2dec4c38dcb130a255c4c18d83125608ec26d81670ac6199c36b8c092f0a2654b2c909b0702362c1d685f10eb13eb603f8167081244740088d8f2b2a150453b432f82ce01fc88e80111b1e56542a0832f14c93a5626d86871ae610e471485c32b950cbe204807f181e059c88e80111b1e0fdc5568dfd154e5adc5d2823b155248c43fc87650cce1b5c5bd89831256360c44e8c091906596454f8a9d065e2f921fbd77902ce01fc88e80111b1e56542a08a7c805b06ac1524011aef2303c204816700220fdc6fe8e951f5a2b045758b1b15fa582ca198ad7164e1fe48aa849b0982523436e8381130600b44c34fad881201fc607977900220fdc2b18167100237f47d68e95229e065c36d8f74832f2b549108196a2ab1024607801107ee3a540b38dfd1bfd453e55b8abd15722ad4b7e8abe9d2b2b1459a87f91d293eb65568aa9154e4884b7143f782ce39c40b3807f181e0fdc7dd8011081229dc5328dff94e634e65348a6b0eca2dec4c38dcb130629bc66284c11b061d942f58feb1e9e14441f083b52d05)) (q (ReplayFast.packedGroup 6 0x177c4d08a2915522a7c80d8ab304aa1fe419281df0fa2199c3378673223a305c5588aad1fe60bf491c8d010ea216b42d7898110e622ec453821a83bf00443028ab31542177c54f80f5898216a2040cc15010101fe03f8ac701ea2abc5818b4d010657e459b8af109821fe41928e171e5226043fc8af109822cdc1488a9514f2012c0ce8f37165906760e7976504fd03d603f8aaf166e2c0c0ce86650cce19bc5968b3f01ea51a47dd82390d4903d659b8667165a19945908ac715e22d2c2d2844d189e177c4ba80f51caa44fc1ba8b551529067603f8aaf15e206745a596b503be2c845a2828d0daa059c11c8a950dfe2b7477d869910f2584c59f428d9f762cfc54a8a79166e073cbb2827f00962b7436d887884ff082c103826303e5077e03f8aaf15e22b1c0ce8b4b2d6a2c845818b2d051a1ff459f899f03be177c07a8a95168a130459b83e7019229e413f804b15ba0ebc1c08c19244509fe3168ba5100a072c157820b040e0a7413f81f283bf01fc5788b2d16062abc563819d16965ad45a28b21166e481c56e828d0ffa2cfc4cf8b5314f22a540ef86190c362f544108cd51a72033496f884712d134e60258d39101e0acc18990e5038243c421894a51cfa4f6c2c74d398fb60a7c14e8edb12d2041421c91830b1d33562bb95d31749077e5788b3701ea29e45a2920715ba285452a89cd07ce012c06481df0b2618b640782ad2e46082c045918083bf130427688f9182a2fa4660891d1f9614445fe91911f5a18cc07483b30932077a146c07f155e2bc40ce8b4b2d6a2cb45a28b2116060a342ef80f50bbe130456382910642227c3ea8c2310d22a5453c8737167e0f9c06484ed09de164c3168381101e2b7417b82ad00963a4a1f3d50707ce0a7c14e89691ae62e943f4c805275d0f9ea8382b1100a0f9a146c07f155e2bc4563819d16965ad45a98b2d168a2c8459b8a1514aa27341468b0287cf0acc15881c1062643947469720851b1304148889f110a132c47e8c23115a372c49b83b51e763f2c8c880eb01d2077e3a681de833b01fc5788ac716421fcc2d28c4f12ea0a447e4419795823d64aec407f8022177c2b1807f0f9e065c5048b1b15d627045248afd15822aa40ce8b35051a2cec79489831302261c66288bb1b963fac288919323220d6c07480af164e4a1454740af8cda00c442c887311320be40578d80851b2aa42ef86190c3647ac12a90911636292450495e516725a8c4ba89791caa33146e58d471f9646447d68633014e1254446419da15e527441c8b67151d065e03f87cf0cca1f2400885df0cce19bc0ce8ab915362adc55f8ac3032e2b141468acb0eca37ac40a8ab50df63eecb068d90851b2b1400885df051a164c692960c833b01fc33786670fa21f3c3e480110bbe0f9c66a8e43033a1fa483c8fbb168658744c192852ef51fa657d8b2b1662563458c8cc915aa34e4546419d80223bac2ef819d1eea199c6ff884b0cde1f4433294630fd22c9458e8b231e521c3c4c047e9889a3dc437d87e914f5390e0088a7f2e3a2aac83c8dfd2d96298a66ac3e70022177c30c861b1eca4244008861b0c32199c2ef8cd515f22c0457d96292d7625e46e58a871b163b5480e8ace99ab33547ea866f0fa219947218b1d04622c8c3cb96d714dd390e33787cf089a2d1c5a08a7b20da568c56f8909075e126c36d8cb907be0dd47218a96889b19cc33886670f9e1f2417e85a5100625d44bc8e55198a372c89f8c511a8e50e484c8fcb0c66029c2268f4a9fab5a1cb9e8af299ab199c5748b2f148a26f458c8cd504aa5bca7b2c66f0cca26845148aa1153e2a94555901b04aa335455888332dc1335633987cf0f920bf42d2880312ea25e472a8cc51b96351c7e585111f5a029c84443e78022177c1f38cd5215e3d940ce4f75ac2e2c127b2c6671bfe1bd43328c2d15161bd4bae8a969bff2cbc598965d1631335654f8cd507fa5c721f3c83916ce0f9c6c3c83919d31bd43f143e78cce2a3203fc0110bbe01fc5758afd158213041f38b3b0b531fe42d443e795d62c6c56080110bbe2bf4554886d21222ce203fc07f153600442ef8197158a0f9c5658765064e20744c18cc52dca2994b658a8087cf065c5628ab90022177c1f38abf051a4244b0643e7a1221d24564428da4364fea0cbcab9156e2af451689a528ae00442ef87a9215e2b24b068a65032e2b2c7708ccb064e49546648abf0dea5c5a0cbc5df0c32186c41c92952da21e3413296271faa2ad46b78abe80ff0a3403f83e70022361c0cb8aa1160e2c04543928519d237fcb658f74832f065c545819700220a341f38f650982361ca31947720f23eeca598a9919925c1e54196fda0da2982a3bc19700220a3403f83e70bbe51dc8bc419780220a3403f83e71eca065c942c0111dd241e40e7976503e6080c8c082af0fb230b20cbc011051a01fc1f38f651b0e177c8bc8d391eea1b6c0cb8ae09a735b2c69c8a7ca2f32d243fc917919953d9626085df156648c43fc8f411ed9361e03f83e70022177c4258d871eca5b2c2aa8a990fd61becba28a9687cf01fc00883e70bbe20cc942950715414a16942950715494a16a838aad14fe298c7418e25153a481c55343e78022186c30c807f0bbe0f9a6b2cc15188624346b2977090db169426087f3189e25d44bc8e55198a22746e58c51227e) (ReplayFast.packedGroup 6 0x4a142d28981166a2cf43378d64a50b17ac2d2873929f10d0603f81df237e0a6c33d92850dea51c490d898f0d4207240e892fb2cfa46e4037834106863ab404284e301a23e1297dc39308620e342308e1912da25cc4b5896712c6256c3f684c12d514a160ef807f053646fc9259284884f19ec21895e1291636f4a5784270b2204bca825295853646e402e82b103a2035c03752858cf632b446184bf09c64c8c94d897312d625b44b39441004202742f58deb1b221bec4b1524b8cf60a6c0e49552a37f0a6c185949f055d44a633d949f21931a9401a86a0a0c3487441c90c723064d627f9c67b1c463fcc19c96cd26b13fce71191371e2a4d620efc1df15413ece5d282272b0255844edc57f05e10ff636d912883bf2aa40ef807f13b61d7c1fe8ff31f662c947f48b1f243a20e45e690c70c3608c27f4d29516453ece3af87651f661dbc7f48b1f163a51c4350898f0e5a1cbc1188249025a0a349f084e3054616b4756817b2ca93fce03f81df13b63fcc8df807f0ebe1d84555867b1c46418430c924aa0c3388c41883391d8a406a811ccb92046220a7f9ca9f03be276c8308ab30b4a13042f587ed24da3fcc33d86f51b3d418603f81df13b62ac41fec75f07fa42248648b4920c255d2864d08907fa1d7ca4d90618cf64184396872f2a12089c1178ba8a0c319ec84486fb08da1a7c1c4839320c24c0cb1249dba192260c0ef89db00fe4bec592908916464a5494252fb80fe2e344ce4fd5a1b608ca4edc07f03be276c84491bf15621ea4a03867b1c465b347ea49dba192260c4ed8ab2a423126c13d87aea40f2d3ca1a8d94a1932a7c0ef920725f62acc3d48a7f0982331455285eb1a122a7437d851107463fac0738a630096155473a90c9082a48441c9808d09714e7e1d995aaa6c3372c8b352fba40e2a7c0ef807f14fe39548448ab1154a44fc1ba87a90dfa3924a0352958e722c7433d8e232d9a3cdc1185285963e487441c90c7230608c291eca77243a20e486391832329486e37a8e48a40f331454f84c103be481c5528ab30bd6342454e906d14c5481e03f91bf955a487441c90c72036460e30d901d867220b26b6caf30e722bb433d8e232d9a35b478a96869eeb260c04e4d39a43a20e48638d6d2d0e186c41641df83be407451489e913422aa45508a9f154a2a9cb8e8aad15661b5c2608ff30bd638c47ba891f232234e27bac3b3076a26845148cc51b063dd47f55179923e25543d78279068e17c42f78b6f2c8e09ea1a3c98312aa247c1a38638a2d3060c31c4347903a0d1c3d7501da03a01fc844c8331aa941e601e8039007638ba80ec1df24753f5679b901a9eeb2eec6414f659bfe388c9018f3786723c52711ce23054604bc88f4f15825a0d147464e93866e513c19c80192db13a36045861b2992390e21c82dc9c471e5c11694b10d0e385e21c87349bff186489b84370f2a369ca6095649adb0cdcb594d398cce130436b8e31076a247c4c191930eb245a46b641df80fe077c4e0c83f1aa9077e3d481df1381335621b87811186369c0444c1785463ab486d920f018d270651489a115522a8454f8aa5154e2ac4b9d8ab2921f20543af968891871a1c71141df80fe487441c90c7249620e490e882d0672077c901471d95c62bac5749361159a0c9c36c94468d5b480c00a91eb2d0e006400b823126b22564461890f2e7516b6045812d0b16164422d8ecf1252177417981571f0a0a3421e801f04650a3621c822f0109077e41c921d105a3334a2783391e2903d6008860501ea2b0454d8ab71596077cb898ac9248a0a342ef8ab9158a1d9440a8983198a50e455a86fb273d0a360ef88450dea065cb92804f2e09077e0088605156e177c88e8ac1157e199c5658a2d134a2ae44f68ac9248a489c0cb8ab5287235bc36c8905198a16b47238c4313061d549f48818832f1c04ba640f58022181430185df03be065cb8980f516762ce491c8593138247bc33d8847291610c483281cf151d03d607a89c10022177c14686051e52260445d8c430fa20f9c301860728c6305c3568a3913622c149ac8c4f05fa28bc80f82550b5a1c7416746ad8bbe18147948983198a19bc3e783e70c0650e466a8d39237e518c2ef8f291302260c66288b50d5934e637d86fd15051ab645d8c430fa21f3c33285df189e0bf4387859305a21e94423948b0d4204442c0843103a20724037808701a20a7c06380e70a361ab49274cd595b22d0437d966c81eb270400885df051a305c07a8b0516021ce457f8c1990f22a1a60bca69150a2d562a98ed49383211437a923c851b0044302828d138129262a789b69383543c54c88798cf618b637e8c2c851b211437a821bae4a29f20cbc21b032e447459c419795d62c9c008860516761fe457e84c10c0e180c8f58a49138228242ef92390b2616b42d787490e7e1d544398b3516665aac4238087014a00c40cb421ba23a0044301860704362c1457d935925f61cfc4228aff0f06582c543421b802218141f3821b0bbe158c260828d0fa2199c5978b31148a26f417e9239064a3ca42d685af1306260445d901f10e6225445395ee87cf1fcc3fc8b4e851b086c26080110c0a177c14691790b524e02146c21b002218142ef80f5108a29f4baa97248437447400886070c065a1c9c88ded108a1e0cb058a8483bf004430286030c0e))) (q (q (ReplayFast.packedGroup 6 0xcd466587792cd62dbc03e897b10ae22c44348185060a0cba356c0a11832077a1a0d0af22520d0485a868723690d0689490af0d12527a050c1df0682028435690af2722077c35690af0682028403f8923243a20e486391832a5538ee41c8b6692470d040ef86ad215e028495881df0d5a42bc0508341124636a66d48b189247248ca0d84c116be38ec77885a525f538eea0d84c113a22d3ca1a8a5914322d0465a8f6b0e861d044c18981130e33146e5851123224a92491d41b09822d7c58c8b31165e4d942d2928512451ab61a080a100fe077c3568d6d9ada4fda702c29510b135b618591248d5b02841a093f70d5a01fc0ef829b0616325469ccba5038a0aba356c0a106821ab49fb4b8d855a0bca47dc249055d1ab603f81df061602841a0829b0d5a2a141578cdb1cc60c7c64a859315160a6c4f180c911f617ac54c48fb9a8e23e46088a9910cf55d440e46ad80fe07ee185829b1ada0aba050c34100fe077c14d80a10f5242bc25281fb1c4634e441c8ccd0efe230c863882b0bbe186c7498015240647aca208d6f12c6589c91e44a585361a24117898f0e5e1e0400b812d05e611deb4e91b883f7077c05090af068201fc14d88fb0d5a101477480a100fe077c14d8341215e23ec0fd86ad0f5211dc97184050bbe04bc1a1801526e6436c177847f0b260a1c17b87c129621c045c689e301922a646a387ed10cd11de20285df025e1f5c14d815d01de3ab40be903105ee46e471d80c9088638642c994b108ee330c1d78a72880b04bc3eb8e1f293a16420fdc8fb0fae077c05090af068201fc14d96930d5a04bc0fd8ee9045a1644218927283f701fc0ef829b0682028485788fb0d5a04bc38187e70d0e1f5c3d4840525c60d0c00a93732cfa51e4177859319da110c25285df1df20bdc3e094b103f609fc9de9477009e03241ec8d4708ee23e466080eb1f9507ee3eb8665055a07ec063841101ce13047e58905171a35943f68b3b166235bc5704b8d96725db459748f1902a1fb4903440580fe077c14d8341014242bc47d86ad025e1c0c3f396930fae1ea4046815d01de44e477e8559055e09fc02e80c907b212bc20282f7088610c4b2785910b26177c5348477a95e330c6a3803d08ee305472a891d12ea29f4adf8a730ef221fc478849d22ce2e344018b2291f7077c05090af068201fca648e0511f60a6c4c79325011a138c09780ef1dfa0344064805d055e01b421882f727c238643af8593295e2a12661c4c11985532603f81df0142263c14d90af2d263814271812f264a023407791391dfa0abc02e80c902aa0bdc21893e12ca61d7c2c994af29632b9c57a8af30fda36e465a54af9a8e23e472a8c1112ea481c53e87ed10054c968218014a27304bc271829b011a03bc77e82ad126a3ab49924efd825e138c0638efd1f0903be06680ef018d381603f81df01420a6c85783410d5b1ea44618cd512ce021c04286ac814301fc0ef80a1212237fc7028f659c46005ca278f149c0b02840ef807f068242446ff8f651c463a34ae040a1868201fc0ef91390d0e1a248da94d7109653446f6812f01424c8454b88fb0b4a1f5c9de805d019210c46a3859111f2177c608897d14f923ee66d81d504a224d2050cded29ae3a143f285590142169447d8e052c7546d614d830b2dee5a9c7558087236944e61a0807f03be0a6c89c94af2aa502860508b2ea95f01fc0ef8341227207040e281aca93f08bc14d830b1cc64c5c1579561035944e603f81df053642d4a4f82af237210c4a2394d109c604bc2c891392915527e03f829b293e075466d82512ac20bb2a4fc07f0536072ca2394d12d324c9489c862929163ab4a4ec43123714c9609784e305364c94a3c859105b610c4ae75477819a03fc063544789c210e46de95552bc252bc90b50b585360c2c85a82aea85752948dac085068542d614d8d6d03aa55847554d6d83965bda1a0c3411b0e35b27fdcb6714c13fa630d94c89adb0d0403f81df237e3fec85a8d6d281e4ef40668eff14f535b603f81df068246fc7f48d6d15dd3fa685a867f0fae01fc0ef83411ff646fca0791b51fd22c7aa07c67f0cfa53d28dac1d100fe0a6c09786970806177c30d82f7055a031c07380fb1f9641b44828909198a310c49b891f2a725bfc31991311f1142d603f81df06823fec8df829b0fba53dc0e486a1200308e48d84ffb853619ec7118cad118618b427181f1129a3aee33d829b039253f2685c1d10d4125ae8dc806f024e100a1a0cffb03be0d0475d86f500fe46fca0d9765281e01b44b587d70cfa1f9c2ac8d0b072612bc0e791b51df21a5c022496b8d3e42d44b59000a81f0a6c8dc805d0562074423c84029ff7077c75d86f500fe4a54bb28ffb20021a9c0e78a84a00311641c6846120013fee75d807f03be4a5437a97651ff642d435393fb839e2a6285ac459071a118470c89669ff73aec03f81df252a1bd4bb28341237e506c14d896b0cca1f9c8368ffb1516130485a8b392c564bee65a92859aca260285ac4c1064e32d46648981281e359456f4ffb8dea073c90f8103056525ae260869f08b20e342308e1912da25aca208d911969342e02e83931a153aee1a0807f03be46fc4258ebb1ff61f8a75dc84b28363f44a15950f1d7655d4260928516362c7c58e8ad30cde0c9c1d786db21694a1626095751246) (ReplayFast.packedGroup 6 0x332c4c18981130e090c845475b83b200442ef802910ce07f4027807909b6298c77295070fbe09fc0dd8a7d14e229a43ad8ac5166a2b6c7948667244232423adca7324421d6a0fec04f0dfa07f46e08a6f14fa36d453a4dc18dfa06726dacc8d130a255caba804f155a29cc54e86db07fa397ca124867805201e40ec80110c2e177c26d88671daa40c41d1852901ee33e46bf8e2890cf07640fe80290022177c3f38a7d14d229cc53b86d50eb71d94532941113c229c453383211b6907f637e8dfc805307640088efb0bbe01e42a090511daa1b540fe937b211650245c4957510ce260c6c18e6b16be5964495898129661d6c5628b2b15b62cf41488be5121a1d0c014475baaea219c4c38dcb130a255c3ad873715aa126c84b83fc8eb73e2484b8dc083fb1b5440084db22163b940fe8af5164a2d245708b310eb6247c728823924460e8c29489cb01e2259a3adcd8b0b2600d4b0941fd8daa07f455e8b1b15ce280458c8b1f15a63ca4192866714460e043ad4db587024a8c333875b930607843a685a9125600a434a41fd8daa07f45758b272bb22cd456b8983130e0e0424d8e511b9618e41a3c3e91f4e1d3401241fd89b607f4b868ae915de2adc3fc8db5006a0e8c29489cb01e225ca0fec7150daa0d1c5628b2b14a2272456d8f290cce260c4c3892b1b962f947d3919103f90d1e38a86d509b61d941a387f91e520c944c2898712ae372c3ad8db517830e8c29480f1008208e44e5475ba13626f456a849b1f4e4644120875a868f1d9455a8abf0702126c6ca8347130e39443a5874d1b962f041f4510b95662a9454f8aa9155a1d9454d8f29130626144c38e5112ae372c54e8aa70702126c7d383e904822f06012863883f7295c9a841d980f207640fd8bc10a82442c8dfceff152d44e67d58a8ea24b01e426d96ed2d6d442e0ec81fb0d5a4fda87fc23305e142d686690918b2248bc2c54bc183f65252121c92b1b06372caba8b5f14e2488435796591cd629d453487f52b7e44bc5e092210e8230248c8873715b62f941d48243170541861939020936f55d45938b2b15aa0c9c36d89b6897b162424785c1097940c69bd957510ce260c6c187e716be1b54357908a86cf104c1b39200a043549469e49b7964e2ca469e8d851c7d07ee0ec89b703f63bd27d0cfa1152107ee0fd81d9136e4fca7fac80f08c64c0a4dbcff5136e19fc33e87d9237e076403c85410a7a257c81085c1174a00cc9818809126a1f7c12486a6a04304bc26d8bb71c32184c290843d018e01ac0724ff5936e01e476a8a610cfa136c33f8f0101e23b449e94e9382aa0392433c32710cd387e2418590936f01e426d87dd05460a848df81d91c3e26dc29e8e9322aa59ec2ef8f650b262e942bc8bc5063e3fd27d9cb1b166a362c56b4e938a7a136cb5b85c124ae20243ef869f294e0e642c883612a2126de70f807909b61f7415182a1237e07647808e930bbe59ec7d98593174a15e45e2831f136e3fd65598867130e372c5458aad1fe7362c5414fb389b61f7415182a11e023d9687f8efd901e3be621693029d27136c78085250a4e224c1b480f30b1216442e18e81031e4f5270fc07909b61f7437e915512f636f634f880f071a4c0a4bdceb31749248e1b0869e9127136c292852706d20d06866859083b301e426d81d905363b9465687dd118646d4a68968d025e10146258617002a44841168935237210c439841d980f20d044498ded12f607645424893868201e4449880129ae169449186870d125344a418dbd1c3e3b3c5db4dbd825e312c2ef86171832005417b8ff49adb136c29280610b11306640087ed1b7225f2491c8930682200403c84db12463dbc60c4c1d84ce082260cc4db2aba5342491c801288d224e03c8923152e224c6aa87d925c204bc60c8c4b05e65a2c70f489389b61f7444992e892f735542a084db116238a446186891e0203c40978c190a4e312cb458934924701e44918ab103b3355403c834109b607643ec86870d1225ec29e8f01025e306449a8e1f05de08b430b83429833201498184311c3125ee03c834103b21a1c027839d0d121a1c3ec84db12f604bc62584bb183224d470f82ef1322263430b93dd04013066402964f260525ee7808043010e1f7c9a841d989b61f7415088b10fbe14f4027827f13220764ac094ed0e5e10dcaa2820892472ac42a084db0fce1c1c4588e2911861a2478080f1025e14a462583d09163136c15082a31e02224e42390211bb10d0653f83410d5b212c71244278cf636f21a0c0a10cf64c0c7d9880e843b276cac041df99b60bb2076c6670db23072050d69d0cf610c421394c1291501e603f81df014201e483080ed1ada388c8488dff1eca3a349ac40ed814201fc03c81df237e3fcc9a44079814201e457f80ed160a4c5405080ed160a58a4583807915fe1fd457e807f03be0a6c19391531302310c40182f7150e06960e782ae81db028403c8aff00fe077c85791bf25e501e60508b0703be01fc1a09629160a1ab457e8afb15c61c5457c89f9147226c414d82c700f101f672a889d09d60a54149910a80f31d2433387ed0ea61d5403e898313023954621912f100628bc17b887710e60ac415788a7019206ec03c84f1113a0df48734079912622d419387d3098a21640f082c5034a087403c80ec80fb0c9c3f6881718c6)) (q (ReplayFast.packedGroup 6 0xfec85a86a31d4a5c642da85b9233a2f0411394d1126a3e148dc80e49d4b0fec096858b2b165382351c07903a642d41fd85630c56061c6f6864d011a022c3d285530d465c645e094d11f0a03348f346a382de0234a3e90950cb5193659c8b2f24425a7c59c418780f2074c096808d2112061c85c941b0c9a0c7c0b786a3153255d440b89831302360c62195391d4a51f4ad990af08ae0242351c12d011a1bf485785b5233a073466786a28c9b04b4a3c80f902fe19348e3858b2b66542421687db010a0bd4885c1a9236142e6046808b0f4a0fec85c808509c644061518caca17319ec78450b587f604b4a3c834501090fee045808d1c85061e03c81d3211204b404683fb283642d454c9575030e0c7c0b78817130626046c18c432a723a9484b947c9d4b164c2da85b9233a200c6ed80e128de0bdc14d81d10569061e0e9812d28f2503c07c817f030e42e43ed84e105ea436c042919d00de06a475291c6a173162c32887e4a16b04b404686fd0fc242bc32885b5233a376c0e680f9199e05fc351c59129d210f433e86a2a15f04b48e3858b2a121f5c34f43fb811a022c3d2812d01420fec0c3816f2d8e01ba844c0790aa606241fd8ed500a25b1403c8553031204b40e9947902fe503c84487db21b64674a8190978cb6115cad950898aa63b54028858b0fba16e414d80e3021d0fee046808b0f4a04b433d80a1096e196c8ce82272ac25b0a0e9c8411aa901e603c84db0052185400881d30a7a440429383c1077a47ec41988391e2a431419b8e2328f226ec72f93f683a701e4014861503a620e4b6d83fb0fc1074e0e98079005218540089089212e01e401486150022422478a81d309b6420484dce2327ed3c560468b8f06723c54b8750979bfe4fda3ddc08d0b59074e03c80290c2a004426d90891cbe5adc49490972136074c8578e8d2101074e03c80290c2a004484496b71252426c11981d3281e1eec7678934a15f136c656913705ce312a84dd0890c2a0cdc7119479281e074a84bc0790052185400884db1cbe422437e9051009e425c84d808f03e64d4284dc61509b6420419b8e3d183b466c60e50979cbe023474696d29f4f27145068a4d10e93e8e4de8a05148a21d20e9c4db1cbe1f7414d81d30d4208e45d449bb808a0104296452187321a7a014c5210022177c0148079137642bc7d18fa70dea40de8288a609f4f425c38080511f4e2a0c81b8541248a332c4c38dcb1302310c4c18e55152e2a2c54285a52a5a5afc1c08181277e13ca84bd0511b1e3e9c81bca69248a332c4c08c43152e2a2c818c5a527f93e8e01489bb215e01e429080110c2e184c2ef84db0e061f9c845853d009e06747d3924519963e8c4c08c432daa29ea7d3cacb21be2cec57a8b2513aa287452e8ae1169e5dcc5984fa394d2013c0ce92451996260462196a1130624ac772827f03763e8c92e8fa71632199c81b4fa79996261c6e58fa69f472ce45978667206126ee03c85210022177c0148fa3107e348440389bb0e0629fa7d1cfa314fe422e38190509f472acc53d924514de332c4c08c430eb6467a290c0290a421c046c780789cbf19fc7b74df19f460bca66ac5270a4a03c41de82351ede3c025c6c4db242e149c6f896b091431f1c3de8267050d1eee33f867d00f2449402287ba8a4322842908a60914301e429088a1005227042a087e70dea584414d84db1782230c66a89e3019a597a4bece3f1b0a34da450ca7f0a4301e401487031b1e14823adc5a514d114863ad80290e0601e426d897d114250fc5c6829b0fce3b948288cd5118614840278967217209fc09782ad018d2e3655988a180521c0c4be875b00f2136c72f829b0fce41443ee8b8d2836228461281cb038225ac345806b06e20db407082b105ee29ec76885df1aba413e40191ed2dd53b4626d95110b212e3602784db05361f7477288c304fe06ec7688cd50bbe184c30b85212116413c4b98b8d2d0d422e14d895b171a47aa827c665206d2e3609780c7045a2e3281bc7ed1996260c4c3892b1b963e9c58c8ad320631b645f24fa78b4a18cc248933b2329335614d88c309b63b943ee840519aa021c04290809da325b4b46812f080a312c30b890124060a0c1044e5f805201e46dac703192341445314bc1854240da4bec83f2cc5224e53a873f14e11d6e03c8ed10eb5219e26d85250a4e224c1e090b48f6f136c292852700c20d023adc02900f21c0c828804f243e298a356c92300891a668a98aaa83b31054209845d097100a60ec802914c1090e9b18a9683b300a454c80790a8200a40ec80110bbe1a6453f87e71526090c4c18d83151e2a3485084db1dca136c5468bc113291a668368029153200a403c86990e1a414234cc1d9005200442ef8243150626144ab913900a23bec03c8541067a185c26d86ad0fca212c3f382390c4a1edc34c8a930bae55d4545849b0f5e09dc407967f06260c44231818f2b26043c8e9810c8d5b29fc014c0791bee00a2121d5db1b2907f63839050805300a43569487005201e40ec80110bbe07f402786ad27ee184c30b907d1bda212c26d897d130626044958e551b06310cb508a7114c63b943f287e30a3e4d4c36a83810cce2f9411c81bb1396021c14f82af0566512c0aa80c900de13ccb02904f2c0507f64258d9c8053076400885df005207f43ad94b326f6) (q (ReplayFast.packedGroup 6 0x16048ce4653a81e194c34f86a10712265c8aa82ec8ca71a7c1c491550c931a842a1c997235112de303812d216a0624a3c8ea5281e46749bb95230d3d128e37d80790a9e012cb9288410476022c8e2864928f203f4a32423ba6a207cc0e18e792302082a072c07901ca03d20c6cce11519061e11482e32c8a163a072c18700f24bbc42284b71666039404587b3053608ec3c1826d04e6099c5af941b05da46e425885b5031a177c2a186d50945150e42287c6847701e40c38845096e2ccc3d980e504aa4bbc329831f04ca09ac3df86d50a86506c34c84b1237249cc11d954903762a5c54c8b5f151a2a0c38e8be5124e24bc5da8c111982308c600897710322a1c63184c10bfa28bc84c8c51012a218443a4699830e01e497780e50f6612dc599884519ca194a2a1c98f094a150c34391b9126a021a329c08f07aa01e474091b909621a642ef8d710daa194c5af941b09473a6c7788a8d150e332c39f84a313053a6e5828af316722d3c56f94db125935c603c8e81237212c46b84e81853619841764d7180f221143de4c9f908a1efa329c22d0a86327cb61812f0ca51ece5998a7e8d33022c422818d24be4672329d6891396021a0efc2630f7d039659984b7030e01e497788451d363a04072829b0ca61ecc34c8343031a16d48dc81df00b91a6601a87b3011a35c41ea87a702de12942a189cb012246e404296a72339194e03c8187096e2ccc0728e9b1d021b5432984b109561a641a180150032005c9ac96ad23d64dc4b3e832729f6259234cd1b9053604b4179866199b60aba329c29b108a194c33083430d31198614d8845011a41840b780910cc216d42dc919d0aa6376c02e81c52a01418614d86999bae1f0a329c4a50a8646e4b3e87c32d2e0d0c14396a70109039603c818725de2ccc74d8e81108a194c34c87b3068602340b787a7012219841fd85b9233a154c072969517823e1404246998ca601e40c38b331d3621141a1816f0d3219842a98a608d332ccc25b818700f24bbc74d8e81152e2acc3298343025a0c7c36a84b12002164c8ce906128aa2aa44c18698a0c32a5c113872f0fb20bcc17b8a9f153a2a9c1c087ed100625d492c8aa0a00304b45db91c72b66162c14692f88ca701e40c392ef096e2ccc74d86531ae22a5cad687812931194e03c818725de12dc5998a970ca64004143824f048e3284a4c4653966604b43298287049e091c178500180f24004255901aa00301e442287c2831b06342a986588ca72ccc0c3807925de3a6ca3c8845025a400407c817f0fca194c3e1500180f221145ef4e9b8c06181cad64e81830e496c03c45db8fda176a6ebc287048e093c1764d71811a42d43d34bab8c9a48a42c54b3380f2061c4bfc84516cd1f1613287c492c719ec4c7418d8cbe58fc0c6858b02a23a6a25bc079096e061a4adc5b505164672326cbb70452087ca3f8086896f1bd492d418780f2061c07a44a3998a12da213c26704c21cba0c3c079030e181c30185df0c56158c21385930af216dc251907d1bda1934a418c1923ce0bdc14d8df0894701e421385b7233a061c2bb84a30b0319ecac04427884e16040c3842700f2074c2b1862b1bda19348f386a30aa60a6c30388c3073a1f9432386490fce471438681ff2c9e01722c0d3f70b0201e225bcaed166650e456c442780f216040c386070bbe256c0278427283629a44b184b71b822a4c54384c114e637ac54144b7896e258e7f08d70884f0284213829b249659f465694a50685256e03c81870c0e154c76a80512e6e1f922c0c8412c66202a213c581195a2f0421382a3087225822c0c4e109c6160c2c089611b4e44841a246a3a0be29da2ebcd73176e19eca8244a3894601e42da919d0516501a25bd41b0bae57ea251cb0516722d3c5a38adf17562d02202c4391ae656048ce4187830e01e40e984a327ee101427084e329a212dc890958a896f138c27084b6880b158c3158ded0c9a2f0435182a30fba10148f346a3a9a21a1c21c8d730b6a0e8439689cb2e220f5225bc7d71bae0d12251c18700f2128c8ce84b706861a8c3eb94a5038e5202351c079094616d43518187096e0d0c0478ddb063e074c72f895b0cfa1f7414d82e7292e55dc2c845d7aab6260a25bc0790946467435181d328f24ddc72f90610cfa1f7414d94970dfa3aca251c07903a61a8c0c38bb7096e1f5c251831f0bae0d0ca4081c90386525a2ebc4e1097e4c8c4b28963004225fc4b689672936268c1d786db1a29128e25b84e107a61f6c5db86a30bae061c03c81d320c23a04093858720020bb4111822900de005c2519570a00313843eb9001063a0b540369064a00307248008cce9d03163417a95092215256e4b289630042256c4bf8967075e1b6c81044b78d46397ca8f858b024e16245db818700f203f4830867d086610b43ee84b70d3e0a6c37e80911d0201440c68553021541864b289630042256c4bf896717570ebc36d90608d4701e40e9867b0d464674b4a9581044e558472f84370afe10e4b619479010e1e92351c67b00f22edc6b986a31756375e2c39504975701e435187db014235cc1cc867b030e2eaca448342975719ec1a2967d21b62ea2351cd73176e19ec5d5858b1cbe32b41758dd6830f01e40e9862b0ac6061c6f6864d0d4633ba752c12d212e471a351c187011a022c3d2807903a6) (ReplayFast.packedGroup 6 0x1f745d5857d220e1e8a7e8d479216a458c00c8017008a3a6a778c4b701ea4fdca3c84b7002242d48b180191d253b4636786c904e21e8a757c0f5096e4fdca3c84b7002242d46b98e930dde3a6c0228ea5ad121e4c00b4e9ba70a0fba749c3cf07de1e4cae140f5896e004407a8b338d02161c2e08ddb131d161e0088bb7131d03d607a80110b0e2e9410e93770fba4cac59986ef077e4aaa599c587043a00445d293770fba4cac15085c30b82376c25b80f526063a04071805107422ccc6b8836905ba164404593db031e2024730c7df2a5d35c65d29377043a0dcc2bf8bc519c31e8ca6a4b338b0e08740088ba526ee1f7499584b701ea559c2e0930316660b7410f8ce12bfe1b2a670c21f2c3d2ed63b18aec92b73f9c592458781ea12dc0088bb7178e161c377895b0fb613845f78bab0f4619349b682ed061a398c0ed4bab8d9607ac0d795bb25b5161e0088bc7176e12dc25d8bb50fb613841e7839d17de324c3d18bab0b0e3fd2649c6d307de06bcadd40f5896e004437880f519261f5c34186850d0233842e095730972376c022803f082133865db85892a3e011401f92190821324e07a80110de2324c5d293770fba087499583bf16661b3c0f482dc843b17049818ba5044e0872649c01101ea1bc45db8bc712b613845f78bd303ce1b2c3d1826718d71f9c1fc820892b71f742c4858b12b64caa5e3cbb50fb64fac218880f2ca216325dac7dd178e203a07ac4b7002203d4340898f1bb617045db498f8d0a1a0c86c40f580221bc425b898f174a4ddc3ee82a105460a6c07a8dd927e52cce5d283690afe1b245e287a293b7488c56c498f8de22edc40584e10b12162c4adc369025a21d6367919b0d91202e37883cf17a603d225bc0110cf21b8c25b84db1cbe1f7415189bb27161b3c3648ed1255607a424384390f451f1637187e2896f004437184b70cb3212c3f146538dc619e435081c917dd193e33c83cf0c9e1a8225bc0110dc619e425b86570e3a023c32986990cb11c7624384830d911a662e0930323ad19665db858909c25d2c66746578d96122c36746538cf24edc4bd94c1176e162421b9756896f00443718679096e195c32991290cb1194e37186790ca62e9434f937707124cac3ee46599aaa11b43298805132e276c39946578cf225ec329c80f0d3e0e4c98144b780221b8c25b865300221b8c33c85c1174a4ddc3ee869f0732537495546538cf22edc350869f1b7a5374327d74b0d9d175e2c68eaf170912de00886e30cf24edc4bd8bb71b7a03d61e780430d9d004607a8079107600442a787e4802301e407a86050022074c41d801306720cdc25b85d7218e3334a2794bc8baf01e407a86050022074c25b883b1052004cb648339066e513c00c9530896f12dc07a80790c0a00440098339066e20ec4148be1232a121c240895b2bc512de03c80f50c0a00440098339107620a42eb8553096e121c24095e3233a192427094c100665162324c591025e0b9c3d987dc8baf18140098337107620a43f086fd047207c425b84810cb246742eb87d72982071c86845d7890e397c2c8812f0f665c4225bc339066e406a256c8450e065c9207ac0790142180400884db0a72149c92081d3095a03d414d87dd06da12dc1e08c672c5a1f746569709281d12de03c860100220a6c26d92410a7235b403085b5233a16448dc812f055e071402244ad8a7208d642287e481eb01e405086010022074c91d84db0c02490429c8e5f01ea33541de88672202011207ac4db1cbe18040e992410a72149c6b68061233a16042c8812f294208d41b0869f0dfa525a050c079014203d2072c6a314f5028603c80e50a9e02844228c6a894744843e28342814301e405084a3095a58b442085b70616202a256c0e5149201e2251c079096e03920c3c1d327ed028603c80e5030e128c25680a103a6549a251c4a3014301e40e98ab1280e061c33d94890141150e6f889350542021a050c0a10cf601e40c38343011a1e943039561233a4002256c54f00965b141a1808f0a85101600a935c830f061c20284a380f203942569428880b1014045808f030e039403c84a32a4e150e2a7870700965c948e086572389128e0e98078880b061c072807903a6175c0f893f7094641f43019479080a0a84732822f0d12150c0dc44058c06534434384048baf01e425bc54f18cd12b62a788410b6e202c1879303095a198a0c3c07901ca153c37d81d3030e1a6402687eb096e023c045871d2382193c3238bb70c9112de34c818700f2074c07286fb096e175c8ca860328f2194a25bc18700f2074c25b4699830e039437d8699011603ec43a84e3054604bc0638e931be121d643a89778cfa19fc04348758116023c730808703ca070ca1d469981ca01e40c381d30df612dc2eb91950c0651e434c87b38cfa19fc0444699975a0eec1c480888baf074c37d854f0c0e04b4a3c80f902fe1f8432886572b66471c1c99589081912de25191950c06175a251c6072169061e03c81d301ca1bec2a784a3096e1a64047871d0c920074151812f1be2436c17a831d00d6467421e81868c93503c43a82a104521924176471d811e19ec11687b304e21c7443a89278546324a38ec71d1cc921d634f8389010d1ece1168cae8e3b0a842a1943a8d333f4437d854f108212dc80d860328f2194c2ebc4370bae))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c1f741ad8022038c07a830f297e136c37786e30de2074c11782a1003e006c09682f32b161b0461281b9060e06b2187c01101c6074c07a85dd045e0a8418784db166604b4179857b08ee007c00d8e5d184b004440595268af700440e985dd166605bc26d801f0036193c2a78d310d421a7c2bd81a70cb60fac36745dda16a3a92187c7bb01eb038c0e9801101ea1b8c18784e129a50c3e00880f50dc6038c0e9830f0bba458c00a45dd8b5a1e4c83e45ad9ca627ba07ac0e303a6004407a801119c20c3e1fd955d010903d65998fd081c7004407189c101ea1f5c3428681200204bc5db81db0b2224a404784291b19076e09781db176d03d600880e30dd203d41878cf3283e3a4c00880e30dd20c3c67982a1003e270407a831f166604b42d684db1e8e425c1e78c250bba42bc8dc8307095e0a1c84a86c70f81425617b86cb0ebe425485cc9d314f942be15082f303520aba2eecdb10bae07242ee815720d1309600d81c11849425e15086e90d922f4c367875f034e06bc17982f70d4250fc84ad41b102e2604621904f152d3d1e18780f501c6270415080110dd22ccc2d684db097e04b4749801f170a0bcc0d481af0d9e0e8c1e78f47287e506ca0a89929e8f007c3748db120c92e167678b851d9b01ac7664e93861e038c008877d2d110c3e00880e30dd2338418787870e3a1b242c883c92ce10c3e07189c101ea00443748b3302f204b4187941b063e59cc2d694e90b22162c14782a30b2602141b486c918661d7c54f8e61287e205cacb8aa7130213040314e618dd21a7a187c9c100221ba48218011061e2cca6edc9291b1b177411981591269339e26093928b0f10dc2c347bb854250bc00845878f22369a1ddc22305e5038e07a94210022038c3eb86811b1a161c09781dba21e376a071c0e300221eec37193f700221eec37786e30de20eec150801f0036038c1178ce709b63a4c09682f32b161b040dc82512d32076a673c2a1002216b475247bb81c619622d6d6730b590eee07180110f761b8c9fb80e319ce138427184db010a0eea673c0110dde1b8c07180f51cc204b409782e9170e339a730c0110dde1b8c07180f50b22162c22d84390bba52240ab8f85010a339e4dd8e928f77038c07a801116660c3c76887bb19c3138427180428f7704b400896730f7616441b4932a861f04b41fd808509c60c3a599c87512022f3c365430f802259cc2c585911d9e116c21c85dd0086055c1518df11f09038e00880e30cf22cca071c0f500223abc670801f054250bc7148ce721123d1c37886ef00a20f3c1f786d3025a05e40b781af05e60c3c185930301c617042c68e6117b53d1e07a801119c20a84a178ce721121b2c480812d1e8d422613987a29e8f004407a8ce10542079c0d782f3061629fa673d2bb2e16203a670ceaf19c21384a154ce19d5e339c3ee82e70b223d1c5f7836919c209cc13786d29e8f0b946ec872f010a4482757c4e32ab9339e02184e10fba0b9c2c88dd906d23b4207ac01101ea1ba44e0947919ce136c2be8cb7297e3aba673c0f5138251e400886e920023d1c046808f0f0e195c66e86c90792022415081e70dd2375c673506195c632d45734993a86a2c8c58289930a21400634186850cf23dbe86594b712d93d1e4e0947900221ba4757801f054233cc5d580170efa04b486d82ef05ea06a40d786cf079e3d1c035815917093d1e612831c9de303e40c9817e984b39c46124eaf938251e400886e91fa2010c2708e9b1cf20da416e85910f12049c36585dd04c6117c3e04043808601143674e9b8b12162c09688751d030da40224e79938224a400886e90d9e1b24021878923361384119812d2ce645ca4edcb1d167a276c5944b7587922dd26c6c0111ae319e44c746999e8e2cba2c3c0110cf2161a25bcdb100dd0eee2708011294a01144f78e9b21061b8c74940f5802212dc07a84db0d320eeca3c92170afa35c47608d8c9ae3004407a84db077651e42be84b7242e1a646b88d8d9ede24a45f7938b06e6116c2ee9189229208ca6b8d47909b642d48b184bd8032005c4dd43bb802203d434c84db096e170498183bb079a1494296853d1b1a15f425e43bb8b82136c1dd86811bb615f21ddcba50b82136c10e8e291bb60a8499583bb2716548c6b88ed08d33136c5db858b077615f6341868513750eee3ee82a12716544207ac01101ea0eec3ec86830d0a02240979479176e436c5d243bb81ea023c04684b7002215f437783c319ba120473c869928f20eec00f8bd319da4afa1ddd4c1242e0eea34cce79002203d4047808d0afa1bbc32b871d0b862e9434c818f26ee1f742c893db053639d45314e7981ea0044047808d0afa1bbc66e8791096e4fcc64a93f68afb03d425b80110afa3b049fb84bd80223b04047808d0b822e941d093770fba0a84151932b2e220f245ca84bc8afb03d47408e79096e004407a857d27ed3a06047808d09c22e542c44e7981ea12dc1ce8e79268e120c7fa4e79976e03d404484b700222f4c73c830b1d0139e607a84b7073a39e42438eae9cf303d40468bb70022022407e8ef117a601443698e79061e063c0718e61100d3f9e39b8a8c9de3004407a84b7073a1c743648eaf89023fd22becbb70f2235ccb44808881eb12dc00880f528f2263c07a947900223abc77886ef1fa23b441df932b17de) (ReplayFast.packedGroup 6 0x27044ed80149757007c00b83cf0f363c324e0c0e301ea004420286e30c3227044edc3371c464bf44e5c83327ed270600c8a572de6008402291f11cdd101607180f50c3200443568405002a0cdc71192fd124e20cc0c3867927ed1ab634282a1002e513c3cd8baa880b038c07a86190022101433c8043124621d2202c0e301ea186400886ad10661014458c33725f91ab607180f50c32004484d840580325bcc010804302a31cdc86540f582a2038c00886590d5a101437188b101ea005a4c7d443031d22c600886e302a21ab4071865911621a0c35c90cb0042022447093e491630544356801101c61964458801923c25bcc010878f1cdd22c607180110f3253040448b7511c2485a356c01101c6196400d84e3025e2edc00a85910f3210dc21488e11bb5196619b9278880b0044202868501c6005c3cc86570e3a20c40d38659199e192232cc405002e004407180f58f32238407a440581c6004420286830cf2432c0108087011211de39b96f2880b010c0e98b3324f200620e9c79907921b220a8c0e30022569441d8605002631f40e98337289e480c00c840481c7004407181510d061a143408477025a05f432144a3850e1f0223bc4770cb2270400886e902a21a0434287d901c6400409789cb011e1e2477489db0da2240435644778022038c32c86e908ee211430184a311620054493826119d522c632c801102a219e44e086850d063dba32cc0110cb2054433c88b1131e04bc34086850fb2038c4e58ee91be200440a88679131e1aec37886810fae4fdc1859303061a2ed470c8bdb0fbe14a40788a8d263229d24a1c9430e452ed65d28ece9163038c301801102a21f646b8812f002a37c400881510cf21a049fb88410b6e4c0c5ed8e188cb3038c4588659091218a44edc51f0fcd196600881510d021a1434187d901c619640478089025e272e1a185dc916300440a886810d0a1a0c07186010c0639741e786598cb2240484486d08cb3196496d86d1010e1ab613489268cb359e41368927010d190e0458085054617722c3c7ed1b7220521d0c4610741054607185df0022054437489c10af6161c00f82a119e6005c3038617025a05f475682f5068a2eac17b81a9035e1d7c36783a30c8612fc32c8af5160e2c945a7943f010224142884659a83623c44c08c4313263efc8274643ace63b3c7668d408b0f004407181510dd215ec4e08ce12ce619643be8fb924e24f8409385870c86394c02145879666161c96d4659802205443748ce12ce6270407186590116181c096864300861ab41b4902f12523b3c119802e8d5b004407181510cb204b40be89c10dd23384b3986430c0e15ec73c858f1f7a398491946598dd215ec5998659008600540c389268cb31ba42bd801d0032194c3c48263193d15ee244848d0d910546071801102a23abc2bd801f054250bc71485830d5a022c0be83450f462eac6a58c928af715ec75780e30cb2138426d81d31dc51966008857b1d5e054407185df2ce6196404586070c2e04b40be808513b61e8c4e594d50dc61bbc1d188b11565276e10e8c5e939715ec07181510cb2185c30380111d5e021404596730bbe1e8c76886cb07460efc1b481ed205e25ec2c988b1160e3f845928b491bf22b82458c9cb0f961fd457f88b120b614424e5cccb154e260c7288cc50f761cdc458c9db15d920365a48b310dba2b823ddcb0128c2144232cc0110fba3abc07186590f76074c6aa86290fbe22c23ddc01101c63abc3ee8bef2a162034314938b29de45244e58bc505e22e943dd930293973abc2bc8f64901b21042db880d260649ec3ddc42d0b1d1966021865310ea21042db8369101a49ec2c7457b82a2038c008857b0fb6138426d85830cb21ab4045817d05ea0d140d787a322191ab600b822905ea2ccc13986ef079e3c3232cc57b09b6138c270815101c60044a528ce11dc61b8c356457b802252fc008967302a2038c2bd86e30cb2458c83e812d0c86021421c86c18e5a00d435f89ca8d5b181c83e46598af60ffc00846538c524e2c43a457b8af61962321c17b02fa305a2eecfd505e915ee008815101c6181c43a8b330af6161c0c393f7124e1ab22c3c793045a1cd44938439008915ee3039677002a010a131c26704c61b2a23bc6430c8e1f820c3c26904da1b2a0a8c0e30022023ca288489091a1b24378815105861f720a8c08f011a1f6ca6085831c6d03d62c393f681c7004407180f502a2074c34086790d0a1a0c3eb847703b63dba0a8c01101ea1a0433c818681eb038c00880f502a211de37488450f0e452a0a8c01101c603d40e98bf907fe054400880e301ea2fe40e98657034e1a849fb42d5976a2bba0a8c01101ea2fe40a882d500210546071801101ea530404786570e3a16242c885b5233a04bc04483c906e607b472e8eb3074103d600880f50dd2496c07140f58022054407a82d581c6074c1ff415188ee0a8407a801102a20b54a0e808b025a1e8c17981af0d950b5615081a703521b2c84482ec82a315ec00880e309b611dc00f80f51da20f3c0e993f701c6153c00f801b03a6004432986a10d3e071c16a83eb233a054432d457b8f7611de07181d3002203d41ff80f50022338476881db008a0d8434f8187830e038a187cadb0ec62b620d6cfd3166103d600880f50036007c18786ef297e136c1e781ad002e)) (q (ReplayFast.packedGroup 6 0x3ef435694dd10ea1a0c33c8e8d1c32021c96d8821100e533231fc4d50c7e1964721878510620ce496d81d31dc63bc62c48bb71d5d3b8e96d84d525b252fc044812f0b2211ec24186d103da3b3e14287c083a71a0c0e94e439956390a759c2a30085390e31f865909aa4fdc2de858b0b122edc0968b951c863abe38e86851b31390e3568d6ba70e5bca31fc2670c32186c655863f0f0a35ac41a944893970a04413c4b50f8118fe413863f2865209e13386190c361ab4302884f1ad61e6c3db94ba8c7f099c302855f27ee16f430c861b0d5a181426a8509019e272c6b588270c7d272e77d882125b6021c3418b851fe9099e4e589dd04cd272e13384d5139618545ec90d5079a0f2c7218ea50f1e2ebc9e180bf22ee0cfc96f4ea58e1210f4848806b2449390e133861521aa0f2c1e6853309aa52fc72181db1e01272e13384d513961a043c78e431d5e186430d8ea523c253748a4872e9d5f1e3c34093c31afe08f41e791f10d9251b413794d49d4b272c721826709aa2ebc3c786810c32186c4f58bab23c21424ada80b92c29390e13384d5175e1e3c3408bc11c460a8c71b89ef0f6e390a749c6190c36305a746c5bb23be00d443a4e798f0a4fda737c1e90da118fe31f93889ad735ac96d4e61853641a4183824905e5272e13384d51cc2272c33c86e31c360e3c3ee84f927a2030c02181b10cae53743674e6184ce31244e54e53906205d484885911b6f0da476c49cb84ce33544e54d7f8f323afa689c683079d335641c8f5a9397272c6bf4ca98d061f72624c6791f6d24563c28bcc90cf43840ec47b78c32186c00c426784ce20e441989150f6e3124433853327ee3b5454b486784ce20cc48a87b710ce312626a8e231782344c71b920290cf099c41987b710724fdc6548ab08f6f245413388391066135462486150a662f6478a8e530f6e219c66a93f68f6f2454624861517b2099c41988391e2a394c2998db70f6d394e26a8e23178238dc8624c4989aa24547298e5f04ce20cc7308cad05363122730c2671072394c65494069cbb153476a4ca989aa245472f8267107220cc14d8b570fba19f47f4940f01f632a2729c91504ce20e441984d527ee388c5e08d132b8238de26a86190f2a10dc76285910d0e59c2624cd131c461354624901b0d0e5b326edc18f029e054c2824d13811a3a32624ce231fd2258480d812f1891245648a81671a2635562a687e69a2724540b38c4104ce20cc53d8d551bb6152448a816704ce20e441d84d520820e546898b590b76141c046946b0cf61ecca5695cd10613556027891502ce099c41c84d51bb635547298e5d10623984b87867b0fba38dc759947a9cc324541338167009e376c7298e5d1062355441c84d5280e19ec89b87972c621f7272ec4d528d6277c0ba947b039a11b49cc4e539aaa29fa71bc67b0256404a6aac2671072013c26a8dc10c4a37e433d8a0b1aaa44dc1ea89cf1299355633d8a0b09aa1894a3583d5139e35526fcd36314ed376e13388390d45307600e801f054a3b7a5a8cc1d03f5277ea35833b120247f248ac267107220cc41d86150c32186c4108b51122a2d5c55849158a9a245463396390df6344a48acb570a9a13546db89150cf61f744f58505019e4b7c15249158a9a277c48a4db9819e141a48ac54d09aa1f9cae080351e4624526dbd40716af15345ab80350fcd2d46133883909aa20cc30c861b10422d44072867b13d64104027872f131a465453082690dfa08225a8c26710662d4453d4d1389aa1524820839516b216ec68984b908192d46133883910662d44a034d8d90724fda5a8d3f7237e374c0278dc084cf2d441338e23230635c46c688290f2a4652657cdc70c712d46bb48d7104ce186430d8b5110561e5c8ca4b519ae2186c133882706762d441358cae96a3348c53d8b510d45363630c91949aab553ca794c9fa10a1cc25a8cb6704ce333430d90c716a24874ad64b5184ce3334302931d0efe20ac863887b16a1099e26a82670c32431c41688291a46121c64f864927ed327e1338619218e544a133c267193e1e84414861b0032005400b89650042350669193e4993f35c43d4923d193d33ce19d882702ea1644b6f9090993f099c8ca861b2ed12d465e6882b0c360cea133cc9f04ce4c746bd878d2da209945a887bf09aa1f0c01a84b50a12115cada4b518b762d4264fc4d50b66102c3028db684cf099c4158d7104ca0cdc26a8d410fba33cc64f8d231aaa46fa6a0cc9f1a463502133c2671ae315343f2426784ce33ce2a487e484cf33cc1338c9f09aa1f7469191bf1aaa0a840438d711aff348c9fb4d718dfa4e6a6aacd23009e4fdc37e8dc1266e0a92679cc9f1a4633ca6a0c97727ed33cea0793f6993f348c64f8a0b280e29ea675c4d520f63a8a64fcd7f1c4a348c8df4c938c3231f2624c61918911016374840498bf15ec38e8590984b1e4c8d14c17879e21d25fcc8410fc12e1638e836910e9276e34f93f686131e4c39a414d8b2216240a6972a81eb004407180f5011a186c19c812d23064f0c0098833107251e44e0801f0d0a0a84a1782ef05ea136c5c281af06123bc44e983cf07fe1b3a4e0c12d0672186c045808d1fd21774270829b0b162e1449490fe81eb038c00880f50dd220e490e90c7080b1e1496d40f581c6004407a86150c32101437186ef1756) (ReplayFast.packedGroup 6 0xb761f7867901be185426a82dd0f321e6c23b852f0c7e3f4434f870909f2149a31fc0df07de0b743cc879b08ee185429792d90cf2135401a86bf256615fc99e8f8c8a5f19e426a87dd0b12162ca518e1301865b3c9c595e888ef19e426a87dd0c2a397c15189bb071e32ac3738f5a85bb0fbc06f847704ce5af416e863f1c7a19e426a87dd0c2a16242c58f6f219e05d40619357006a3aba16ec4770c2a099c297886b0b7a0b721f7ce4307dd1ab6095909087df561c9fb80df0c2a13542c583ef0b124214b678173235e30cc1e580450afa38a414e86b887df037c23b83ef0c2a1354297879903b615f4ac3858b1d3604b4356452f8c2a196413384d5171e21ac96d85bd1de111de30a84d52b1e30a429780bd02e60f341e58bd7008a3a94a278e3c87df561c06f861509aa16242c5908505ba0fbc35f95e92a350fbe30a8d4085bb135430a858b0b12099c32c8bb7025a2e544dd8f0d002e1e6443540df89aa037c16e85b30c0a30a45be8d73278605d41e7890123e10b7606f878f0d0211dc1f782dd2b06140c82194dd13d50b7606f82dd07de4f0c11e878f0d0213545be90cf079e27ae01a86c887df037c26a8baf0f1e1a0430c861b13d633ac64483cf07de00d405c8ea288ef037c3c7868105ba135423b93c3047a55fc52f9043079e47c4364890104de1bb40ba872f28f608940f64a5fa786433c281c78f1052099c31f447781be1e3c34082dd04ce186430d8d5713d611dc8d285ad0a063a4a2d6c78f0d0216b421c83cf1b3647c22d6c6810612393c135916088ef186430d8bab01be1a043c78d5704ce11dc1e7801d0b5911deadb887481bf0b7426a847701be3b8c7058a5f0b663f442c44e0b8f0a3d5a52fcf651dc619e426a87dd01be11dc16e82671e8e3f442c485910b7e030c705869f011a0e3ca6e8a5f05861b3a7e8c6790e3a204a7b2cee30cf2037c23b82dd04ce13542de85891fa21c744834ee388ee0b7426a8ee30b662e442c49085219e20b441e93f69dc73b8c2de8e7901be11dc16e84d51eaf394c4188d7f1eae1a0c5994f5790620cec6bf826f079e1b42729c08d1ca53b8e133847705ba13542c490851f361ae48678e791061387e36e8b2c94bf382452f80849c131a0c34280848d7313542c490850b163dfcb978f57016e0234036843d003e1a0c70440df88ee0b7413384d50d7219e437086e70fba00d406f85bf0b7616f42d98e1f0f3216cc96c84d50fba1a9489981c71f1a030c1524e1f84ce3d1c26a88311eca0b0cb6e8e0b1c3e4eaa06fc6b9006a135433c87dd08ee0b7413385890b16030cb678ea30a0204847098085085a01bc7718547267a037a7e8c4d50b163e6cb6781212e593dbe26a8589011e022c48396ce8d73099c47986b89ecb02340ba90910b22007c341836921dd1ae6ac386b89e8f1e6c43546b98d722e449fb4d41a19e20c25c8c8371a451ae69fb826709aa11dc2c490851f36162c16e8f7f2a36433c05b8f57011a20c403686b9172210f223bc4771a821b846754e4384ce23ca281c05109aa00743418b851db256d42c783610a0604c49ed95f70abd3506133847711e755eca24447788ee33acac388f29a271e6c0f486cb1a261b42675c67919560e3c74948f388ee186430d8bab1a821a0c4798ceb27ed23ce30d861925b6005401088f312c933ae133860505ba54dc2af86191a821a0c1e784770c362eac3cd80870da2033c0f48ceb00a24f6c09290f29a8311dc30d861905ba13547498875170a0d84ada8f7f27ed11de13384770d7b16f4a0c44778c32186c5d586bd0f6e0054010896511e6355c33c847691e7186430d88211a811af630c861b1756181416e82671c861a0c33c80350d7a021c4798ea29c871e6c30c861b1756181416e826709aa390c3ee8f65079e3d1c1f74f6589aa3b8a721d3f70c32186c5d5860505ba099c26a95370fba390cad387131dc645d47a3c0b9018633aa771c01d071e3e6c1524e4389aa4d0c1b083692b6a3dfa16ec2dd0d021e3c7118d571d8a4f0c19c91e09aaf186430d91e085bb099c16e8e430dc2355c71a94489aaf0b7472186e109aa186430d8bab1dc64b642de85771e8e52ec19b8d57010d3d1e3c28683291e1edc10f828104ea00d436183729dc7390c46482dd0dc2099ca244e4385ba099c26a8e430cb23b8c33c8e5f0dce1f741518f470b7a16cc435879929ea3d6e26a87dd0536397c1c78019067204b411b4f4789aa1f7414d82a30cb2099ca8f858b1d4614046cc812d024e0b9c06f8019105a151c786884e9dc70b7401a82dd1c86196426a8ee30b6630a42c48bb7025a2e5478693f69dc73b8cac382671c86196416e84d50b162edc0968f0d10d61e645d594b89e1b3be43ee86b9280220c277cc2a122e93b8e721865904ce13543418b750032460c096863f0b15390e26a86190c362eac72186790fba0a8c77187b722ea5482771ce430cf213543ee82a304ce181430d861917563bec19b92fd010e18fc1c7884f1d67203c77c8ff49c870b7401a861b0c322eac72187b72995390e133861b0c322eac30284d5066e4bf431f8e43010e04bc6758e8d91e61402721c2670c0a0cdc97e863f05ba1c4c77d86832b4e0da47fa884e8c7f16f442742dd89aa18fc7468e4305b93a3633c838f1cbe3acc3ee42dd8cb255fc84281d305b9390e31f86190c36))) (q (q (ReplayFast.packedGroup 6 0x186430d801509aa4f2426592c68803099c53c8c8f0b7e43c44dd8bcf0036186430d8015003a4b6452f84ff00ce0e543c682671956135466b868b1726100266bca95050207a436883eb0f8132ae37581d688030e44037828122fa101c20087c0991f26ec30c861b179e00540338a5f07224f44092806f0502323c7de878d1e2e58f252fcbcf00ce099c26a8a5f14f1323e00e89bb2af604bc70c82a3066e0bbc766843c89970cdc26548f391e626ea614c9bb072a390a5e7c26717aa26ec03389cb0dee25dc5ac49cb9c8626ee133806713960e541f7839113764fc20c3c1870e5d272e033826713960fba5c8cb2f190e2ce252fc54b1b71273e3ce8066939756bc53c49bb8b7a59fa413c48306d242423cec4d52c9a26ea32fc3370f39193632691268cbb19e43ee4585a31e203a114d1b90451132e14d8ea888a31144225863285bb2d043348b2e84f330dc407414d802e35aa06fc6830d0a021a033c0df00ce132c3bf8279107a20a206fc06709961dfc06f82790cbe059c0a6867b28e23e4439786a10f8209848b8414d84ce019c13c84cb0efe197c06f8167029a2f3c557414d84ce019c13c84cb0efe197c06f816705ba4b642dd8585029a2aba2c2c9cb27c50b76133806704f2132c32f80df02ce13545be8d73104e0b749f144cb899616cc06f82790cbe059c033826709aa273c32e8584939f132c033827909aa197c93f85b316fa099c6148d7327c61e5c655858584ce132c5c893f08997099c32f80df04f2059c03384d50996161433d865d25b21a840e88aae8cbb35cc2c4858b08620484095806f08ee25a22c2c267168a2cb452f80df04ce132c046827900ce13546b989eb2afe323a265c067099619ecb668067099619ec13380df27c619741ea89cf0b0a037c13c865f02ce019c13393e30f2e3ac433d84d52bea162a52fc5bd27d9132e06f8267165a2d1432f827902ce019c26593ec8cbf09e40338267264e388c52f865f19a33cdc9f14cab8cf657d2644cab5157e57ac55c4bcf89aa023435e92d90b763f3425a87c1048e093c1268b871ace02120a6cfcd09aa023c21b814d01121cc46e680d5172b45c4998482780ce09e43bf8e3d01be135441390808d7b35cc35e482789aa08f4132957f219e16ec41342ddaafe0b725bfc1d11f81297e3ca84371b4e38da4f5cd730b160f440b98a529377135483f495595f257ac58c46bd8b12592c2c5465f8b7a2dfa32ec0df04f2019c71181670f2e022c13396bd0996213a2c2d5c725b1132e26a85bd2e5e35ccabf83972e4e11b21efc671099509e613380670c32181413c877f01be075c5ea85850c2a186c26a8aaf1f36211cb55896907be19ec50543dfa10a0e6c398845d07bd161696c85bb0aee12d4281c731048e1f0216ed6ab05ba021a1efc2610f810b7626a8e8d1d4509e613386150c0a037c2ef806709aa273452a8add17aa2c8459b8b03168a1e5c1d786db093609e41ef8375155e3e6c96c85771e4509e636d83af11ba2fa4660908f1a1241d428c8767228d019e26a82dd00ce16cc2c48c291722099c59f8b4b0e722d1441e82790a0612ac4838d450f1a478c32e854714f1140e614812d09aa16cc2c4883d04f212c4255843d172a0cdc8824279907a30a42d994450cbe151cb1f406784f2099c16e80df00ce39a4aca434183a21a9a033c27904ce019c06f82dd0682075c28192d90b761af4a24450381be13542c4858b1ada0184afe427981be099c033941903ae09e41f7850325b2512468581d10d4e1f64a9482b28a070b7413384d50b123e6c7b78907011a0cecace43ef84ce2aba13cc26701be019ca0c81d716962cfc16e827925b22abc39f8b2d1a163b2c968427984ce037c033941903ae0b7426a85890b0a140ca24406785ba037c13384d50b7a348c41a858b0b1201841f78add166e2d1436d8b3f0ec22c8424d866f14aa285458183af00ce1cf439d90eb1272360c6e5895507fa09e40128639201617b466b46bd89aa397c31f939b13750d0613384d5109e21ac78a882d240a2f3cab684870a5a14d41a046b9850a072c105463f825e076cae6859108f61f04123824f1269161626a90852a3e11dcb17452f80de203c12886a087df57f46b642dd8c0a186429785bb096a4b6416e826701be186c0eb93e30f1a0fba297c2dd2af6181430d86190c2a037c13384d503ae4f8ca24850327a20e3c1cb84b50f1a1f04140806f024a25dca8680868a07135475185010abe033c968869e87df0a043e042298542005c114944f05d90b7613386bd04ce50641f782dd04ce185430280df2a6e157c281837515ba2c0c59f8b21168a2cdc1d786db09363464033450389aa3e6c75195b501b2033cb96867d0cfe203c61b930a87df099c1f7941888ef071c66843ef85ba181477d861504ce135469188251cbe0fbc7de838f29cd0fbe26a8ea30a02157c0678eb31fea3be404385850bb90b76133947281bf037c16e92c108ee1a0426a9043107a18549e183ef047a1e3c28192d90b7612d43978fcd2912091c4dd93570f8205bc376926b14c1140e34084d520864f0c11e878f0b12162c21881752bea478223bc0df05ba0fbc30a84770b66140a23bd3c30d0213545be858b219e05d401a8b3287df1e3c34086150cb23b145c7935685bb037c30a84d507de19e416e87850dc238f465b8e531665) (ReplayFast.packedGroup 6 0x29e23fec79d07ea1ee4581479d827e0fd4581844d0caa155c03387971c7a08f4045808f2b2a0f442b08a5301e256122abc7970aae38f232ac44d027e10141fa8b0309b6022c04794730caa1e743db8ea50a4e1ee629f8a788f3b059c26d808f0f3a3a94bba479d8116023c00e867d102648aa32ac4db0116023c03392790f361e741378229274e3a9484880510a4e19542b047b7803a4af23cec4db0116023c93c879b078a09bc52982291d49197e62188bb0c35193634094888c370bf47ee46198cf249da30ac1cb0569155e340920c880b38d420243f5827e019c28683f50aae01fc711833728321e34418419d809606722f6c6a1039a01ba2d6c2c10d65160e2f689be8aaf0fd4286808b011e04fc93c8f470cb21e6c1378229028e512493c826f011e1a044798a330b5910163c681d708090fd628683f500ce01fc226c13f155e0a6c185844c8a631cec9084405906a340c202444d8c9a197c5d244058f1a20d441743f5811e14343cd813f24f209bc04586590452051c1358e35168a2cb46d0903885f339f454a427585f2215a114c01d0d061b4c27083692455051e33c930c827f186c30c813f002e1edc00a8045028e019c00882052de6295c8f88965080a444a102c6e30cf221d20a3cbd5027f04fc0a380670022099c30a8a8707ea019c2ef861504aa04fc7118797028e004411496d122c220cc13a820500ce00441338a9300ce00441338a8b0b4a313c4ba89791caa33146e5913f1b1618cc1ba8a830922413495f420593da2ae422683a3209624146628c15123e0812226cf63244d0fd609f814700ce0044133822922c220cc54b43418fbe4cfa13ac067028e004409f8a8504cf1a043788c248453019c00886810f2e186c30c861504de09ac59991f10e6a1bbc91b420598a22af45628ac92c1a46442c14147827e388c30a806700fe019c30a813f1c46177c102822916422c0c5788ac7169613042d28c4f028e25ba114c797106a1ee2102cb45027e2c840338af10c2a2c0c26086810f2e177c0a388dd152a569c1d18681184a07a49d386f3165a488c56e414799822c0c34085110746569c54a413f80ce099c3c6813f00225b4441c86e91a0504fe30a8067028e04fc03f418f889a21b209fc13f028e099c0eb818f167e2d2c557943d040a186c30c89771b62342c114896a827f099c55796b5028e185412a85df04ea273450a8b3f16422c0c59b8add16961694a1c87ef120a3314621891f10063eb4181813e84eb019c578418f866e0d04464414784ce1e3430d8619031e051c3ce8aae840b1e3419b812f124e31841308dbf2371063e133818f2d6a51220c7c267028e32ac53f878d050607a4298818f040a0fd43e0418f8f1a264413a88250f7d051e30a82670c3618645d594a50ffa2984028861500ce155c30d8619238a063c0a3814f00d6054c9a0858f2de23b6a3fec6ed1a25099e13389bb00ce03d4008861512c22bbca308b3d16562b1433487fd139e274c53b49cf95b60e0414895570b263494b0149bb80ce00443cd86190c2a1b8c33c8f630d3e53741f68e1a92c3019c1338011137625844e98a7492c3185403380110c32258454849bb84ce019c00886150c3226ec4e993f893773f9c4b0c6f11a25099e4b0861500ce01fc19b8267155e186ca39829b0fba26ec96849cb9a6613aa4ddc12f124e316c9724961955e51cc30a879b0c3618643ce8a950dce344a3cec67924ea1b940f58875294a0efc9e046bd8cfa36f22c1c6331f5a3c62298c6f31cdd140e56d83f30f7510068db8aee87df537434f4341974a15e45e242678fb6160c5ce94a4838f2c6c5738ad328722be2056cae71a8e2be2033c067137602b4302883d234d02b620092d91376071c3bf8fcd2d1e0d04033968109aa0fbc05680852b220a7c06a80c702f220c2056c1c704ce019c4dd8cab015a10043bf92d927c612a421b850289971a0466e440189aa071c1a089bb0efe1af40568b7d00ce10049e49194880313540e38b7d015a0d044dd877f0d7a406a056c34104ce019c4dd8cab038e5a043bf957b09aa022c71184010b7e4b64ae8968f015a0a04b5587d90afe1f0404384cb155e035406392c701f5132e29885250a4e0faca8a440180ce10044dd84d50682162c0e38d730efe388c04594ad2d02135428284cb024a1e72479c08b011e4f0c3408b328803071c711808b09aa4ca41a0c1c7137610041a092d90aee02b2200c26717a90d061a0861b038e019c4dd8387080230343ce434184ce26ec0e3834125b215dc0568bd48683099c1a08a788f3b5aac0434341acb6019a0e3c06718521e7496c81c704ce019c4dd8cab0682272a3cec1c709aa019c9e4840184ce29e2126c28504a5071e1338067038e0e5447941c7838e297c200826700ce26ec65584d5139e16fc96c85bb139611dc34f86a70cfa0934a29879d0f1637923cec6ad2db918fe4138590838f10044e582671376019c65584d50f3a1a9c5ac92d90b76071c33e863f12c1297e13389bb2af610040338cab09aa023c04589cf0b7e4b6452f8b93003a5c2484894ad179e512435381cd14c12f3e0c7854b02112e4e52f89cf0b76022c047840104ce019c4dd8cab09aa48ac21e83710d3e272a52fc9bb08021e3419b8830939f273c200c267080229e2265c06f05023c5a200cbcf08020a7c4dd957b00ce)) (q (ReplayFast.packedGroup 6 0x12f409541d78dc619e4b04412b829a04ac033802d002204fc4198c7d1c6a075c3ed84e109c602145e988070b820874ab984b9257e076a10ecba5062234e20edc067005a004409f8833105a05340eb84e309c202140958bd300a205bc0bc88070b865d220ebc13f005a20cc4168067002223843c78c7d01ea0664403928b19e505360958067005a004409f88e10f1e20cc63e8e3503320054102814c8257019c0168011027e23843c7883318fa20b45eb86bf097a05d43f0863f09c20f3c1f68f6100ce00b409f8833105a0044470878f17ae12f40ba863f18fa13841e78fcf1c6a5e1a03fc8ad0a2d00b603f81db005a04ac0eb84db00ce44dc3ca892683af06649f181d7025600b403f813f104e29e20ebc12b1642019c578802d169616940ed8ac70fe604fc9e1878f0d020c7c62782fd052225bc45c90248257076c03f813f12c201fc0cc93e303ae076c563829100fe04fc590806715e200b45a585a50fe6136c62782fd064225bc45c82d1022218fa016c1db027e00b436f802d03b62c8403f8199027e4f8c09581d794a603cc53c412b8256059c0eb8fbb155d075e1d1812b166e4f8c18b8b4500ce2bc426d8b2d16a6199c0eb875f0d5e24e4600922315ba17a453c41d782564f8c26d8e3d02f208f429387b907a104ae9f184db27861a0411e930e805b076c03f813f12c204fc03f819927c612f471e91430f422d1459f81db09b6019c39b8b2d0cf238a40168a530a4a075c959402d8cf212f471e84db0d7e0f2c84886a1278204ac01641db833204fc0ed823b043a21ac668421d8476076c03f82f9043a1e2c34b8e3c85f3076ca0c423b83b6066411d8dff19a108ee0ed9448843b01fc26d8199027e019c17c93e283b701fc26d8199027e08744bb89bb1cbe076c49e8a53047610a4219930b01e229e211dc4db1cbe213c49e852514a6164432487b3025e433471e87d901fe5c4401a823b1529076e03f84db1cbe04fc0cc8977043a019c9f181db12ca04b49c5859114a614940ebc90701e6075a4bbc83512ed26ee10e9472934f04b4848496998865b545584927886e249a435c79528e221aa34bc4db027e192472f84330d2d24d633c86e10d911a5e0cc813f00ce02245db892904661a5c5da893492c34ad4a358e3c927b136c24584830c9238f2427c3cd0f324eea413cf3709b6019c07985e914a627acb8183d08bd303cc4d344bd89b605e40ba863f14a5113600a84bc85f304b44e0801f2121075e7b0856080ff019c0eb844d00fe3b040eb844d027e019c03f93c3047a1e3c4148681158e2c0c5788b2103324f8c0bc816f0bd22d2c42785a5104e313c3648975079e29e472a8d4701920be22f4c68127864f8c11e878f0bd22aba493cb7d12524a42471c76911c5209e340878f0dd61bb41e7872f23e21dc60d781ec8dbf1e5475f45e9aa9e5c64b8f444d83ae066409f8067043a33443ca84371b4e5304a6185911252049c097806f0bd225a210ec44d27c60fec19c821d12c117a634393de889b1e54226421d825a0d1410e80850e4e249a10ec21d178d113621b8da72982595c113873088130a4456141d780ce209c578813f033211345908b0316ee241459b85e9167e01fc499891d1696169452a8a15139a2abca24868d081225d472a8d2906ea1ce45a281d70d3e019c3eb8a5f25a1102633787ef0b4a200c5178739139e0c0c3a2840903c61dc442b86b7127a0ebc36f4827827e019c2268b2116062d2c59f87ef15e216945c6831f104e2b1c17e8c4f12ea25bc72a88b91a8e28544e6829105a20b3c33a81390152085c7ae4827955e11344dd882728912e36418882d0f0a213a5bbcb4b167e1fbc0338af10b4a30546218d471a52200c627873901920dd455782f728922b1c5a2829b056a2ddc0e481d127c6530434b865d25a2075c34f4b77825a0ce41774a5f8cfe5bba4e7d1311f5a0c0c6bc48278dc219e44139672937f072467049bb889a213c09f8c7d0332460c9f147b38fba1ecc2c8496b849208ca226c44d00ce01fc4b596e9168925de8c18e4092d71134033807f033204fc3d48965155e29e454a829b06160ac406682af039607045d28d988f6704bc3d949658f4225849f145ad8b5a145a2f4c3b50bd10d2e1a5863a92c30ce4418486d807a00e489e89f8889b113455788131529209e6388ce0902719e49da45e98bd2412a3fec49b14cd1e760648ee68cab1a140f386568aaf1cdc56c444d827e38d4a394405968a387c56e43f595ba0e04596422995ce2ddc58c414d803205320ccc13f00ce066400892790c9a066409f83f509b6019c008904701161e6c07a927904de08a4414808f1d4a424429394ad0fbe1504599804f0fb219e434289df13c6298a1fac13f0116019c0cc80110f3603d493c826f0452023c1fa88f31a9647c21fac08f00ce0664008879b027e49e4137808b01ea08a40a388e1179a4fda0ccc067080a2bc45908b4b0b4a04fc1fa844d066e2b1c627896f11720bf43f9827310d62c0c18f8a55142a2734045829105a2044453c85570c9a5a0c59b8b2d03322b7429f96ab1719155e26d8591066e09bc139808b011e4244413822914a614940b380ff13be2a52226c82d10621e34427440587ea2c0c32a87971c7a5a0c3ce813f080a0fd4581844d0caa155c0b384db00ce1ff4293870924320c6420b8a950096) (ReplayFast.packedGroup 6 0x1f742718b7510724a6c06080bb097e18b45c68b9313a6263cab44b93924e3c9433c8a691b3e29f25c6cb75011a0f3c33c86e90d3e0fb61f687e696fb023c1434b77926a1e1c1024b758dd219e4021867909be37d252fc6790dd21a7c3c48c2d06c2476a077c9350dd219e461686cf0f1203ba529c7030fcd286e86d920f05dd0536299814d0fcd27be2f28d8a93bf134c294852502f6277a4e7c9eb255926de5628abf132a2b021ddcdf106850db629989ef1381053661f89cf0dfa1c1c3788a1b276214cc269814d0ba246b460d80d9019e01bc1c58f0127e62f0413c414d9066210429984d3029a14a429280f101e64fcc1b6803528650db60348f130c4e12144528a52829b01b441986d50a66134c1d18061215626eca19814d06da0eec9bd436da78e56041b68f0087772d7caba89b7077626743fa87f7161d0eee4c18d830d5e508a150c2a10775053603690ab235a14cca198061074620cc36a8ab31e56294caba8b5f029a260c6c186af1551053640a8b7b0299294e2698c1d278e3c0250dc6f1187e1c1c37e86d5108220cc4e7853309a6286c8d689c12866164c2e888051a7e566c3ec8a5f17b214a42ef8eed074601843968b5f29664decaba8a5294bf286c8d685d10de214cc38389c1187e2014acd87d90396134c027944d1a7e1b5441989cf19f2022c0bd81f321aa08041d194ed14fa29cc5328a7528c64082529cccb1306261c6c18dcb0d5e3eca50dc6f10e0e1bf44f7c9ef140714cc26990c317b127be29984d313be27ae046817b193643524efd2ad01ee141400e85cf0735273e381883f1f3d27062698507272e02d400e8bd929c614a24ddc54d09b236e24bbc74b1735259679f8d2892c3457458b493da3762bc2493ce99162a2c8c2ca8af2924b21048d546778cee2432435c3a323ed213e87680db100a43941c8850a904f158c2aa854d15b62bbc1c085952795208638e843c8f7305ec31147b38fb21f6c1b947a1962a1c3e585870b8e922c42311c623002618a2041c0130105192634b864909d91a5e26184c115ed193600f81c12eca32fc00b80fd07824802250c3c309421042324ce990b2a2c5231fc01d01f9186e06e854d25aa043a302c62b160e3c946fd45e9805219e43718ce32e66072467087dd1bea4cd4955836916ea16248178652804b23fc60a8cb9123a0fa4012863a8a6f2104ae545218b964392226c52701e6113225ed1110021051e33c86e30cae051a25cc67b1bfa12e424586bf0f4a0184af044b98cf61cb4397836900c2542437386a50352265c9c584df27810c5e6658cbb233d08f63ed900284772084411817e80831494294861d0c3e02fc02090c50f2e286a0ccc67b0d4a07440e4929908b601ba0a6c5bd0b8e2aec2f28abc81ff5c049af40efaeca07b2023c04707d1019e57a870b166100b61fa8af0802700b407780130c0a20ec033801105f203d487c8c932b4a447448a83ff27ee300c33c8fd10bae153c2c885b509c21482077c02d0c0a0534077879522362d2c414883d168a39145ee40ef81de00b4302814d1ba220a441687970efe4f8c19c823b02ce2d2c55780ff152903be016883d106e12e45a580ef152a18140b3814d155e03febc0949281df00b441b84b9029a1e3c54a80ff0c0a4f0c87c823d0d024f8c53c81990d96079c67089ef155e0a7c0774199805a20dc5a5883d168a1b9c5ee40ff805a20dc25c8ac705220c845a58067107a0534302808b0f2e20c418b890104ca237c54a84bd02ce14dc0cc89df14f2012c07f95948a6f2cdc5788b03155e29e410189df039e011c0258b5307ea2fdc56e44bd805a05343cb86050c9a20c225cc14d1c463342253ca030f7d10a62538e72862f1fcc25c87d70e1d0666016860518de294c29b864b1ae60f420a6c14d062e2d148638198862f10a459f4199862e00b430293e3029a066425e8ea6833318fc18b93e3029a460c5638291033252ac0338af11606130459f85e9166e19bc44e8975117a2d2c557802d0c0a059c1908a9514f2062466f8add124a2cb40e78ccf0c3518fe0a68199283117a60a6819916962cfc016860510521e14a7f44b9805a181432f44338e8a1d1c43b41bf915223ac0df44298476519a18bc02d0c0a053418b8b3f0e722d143c68828862f08ec5a542f98f3620a211dd11b0059066684e802c829b00b441e8837283104fe33c93c0825719a44cd402d805a04fc0338011029a1e3c4148681278604ac07a819921f248b411d84db0b16149c17c87df0d9508ee033802d01ea066409f8011029a4f0c3c7812b067608f4340823b0dde1b2c17c821d2d710be64948fe30e5d08ee033802d027e00440a6878f01ea4f0c11e8681033208ec1e791f10d92535410ec1af0e5d053609f802d00ce004407a814d0dc619e47e8821d09b61f742c4859105f23c2a10ec067005a0044095813f122a0534371821d033208ec18b82f90cf2338421486a10392525a214c67917590c5e33c86e319ba2f5c102421d827e00b411d8067005a00440a686790dc6066410e82f909c2138c32742f980ce00b4008812b029a1b8c7e88679027e16242c8892902425cd4037423b80ce03d46bf8010843b006460b414d805a04ac0338011027e053473c882883b71bc43f141d786d20f3a0a6c12b1b1a00b2095c067005a004409f883311c220b43c7814d03ae)))) (q (q (q (ReplayFast.packedGroup 6 0x1574828816114c91a3e26d86e913250586697875b248a1ba40608b8d0256423466a840f013e206c2f785f10aba414429e8a690ac6313c19282fd12ea25bc4bc8e55182222e46e5816113c229c4533838109d613cc5bd87d3098e0b4444082ce8abb03045c6812b211a3354697840f013e1d6c40d855d299e2bd22aeccd50eb634bc5c6809f286a3b84060812b211a103c40d868f13a62daca0685f10bde17ac2ae8a3913f25aec55c8bab070225d44b7832505fa1f4c2638e55182222e45bd82d1059e13cc09c825911191a3e3478a6a90372c9459190d315ce275c55e897512de0bf472a8c111172206c2b189dd15f234a411489d314dd277672a832515ce2904500853d175a1f3c3e98b7b18c60b3c12c90a490372b9c7928b090a7a130c5d6475b813e103c6978cd5211a2e3406080f51e4a2f543ad881b1645244e5a785e516291d6ea1f85e514bd027e20786e90eb6027c69a8ae2813f1d6c69786e919aa04ac5c68913013e2c9457c928f10372e340608b19211a2f54a5a409f8dd233543ad809f160e414453e409f8dd22e340958d2f081e1d6c489809f182a395448e89750c66113c40d96bb20a240c240dc6e901822e34095908d1a5e103c3ad89130fda39544ba8803048a0bdc60a891d2b7e23e44658c11053603d415889dd20a22f5452f8a75098615a420f873f0e2e28144de93e910352f563748fb90d021474b394b97a5061cb24eecafb14d64bd40668aff2002277204fc6e9018204ac697840f0eb6244c04f8afb172e03d49e58381159e2f1e4e98a6a972f48e455c409f8dd20304095908d1a5e1d6c48987ed20a214f45cb84f3199603244c08c4310060bdc158829b053a0a7c04f938b1f712e5e538895f8702299a489cbcf16091d6e0608d2f081e1ba466a812b0a1a1a3c4e9875b15e62d3caa189231a5223e46088cc111963ca48258ac9074603d47dc9297162a244c5a0475b8d1e274c28680c11a5e103c66a812b171a1d6c57a806717262dac69480f511f24a5c58b88cb0ad21064ad8943e8eb703045c6812b19aa103c34789d30eb61fb4bb086e9018204ac207868f13a6257c04f8fb9074648e45cb4ba79b8624125cbc50d157e2ad455b9457172d257e37487ed02560304697840f10060bdc5c68cd50d1e274c3ad829b05620324066900113ba257c73649dd9f721df4b448e810e59257e6a388f9182202723adc50d137228045208b19164a434c5738bb5045248e46948abd11f2395407a8c11119631744ba8b09103215a43aa844927d11a3e0608d2f081e33540958b8d14e229ec5378a7d0fda3dd404e8e5514d2260489f84c10d1e3592207cb8d081e29bc207908d19aa1d6c80485eb14f91d6e2078d2f19aa29ec53e86e90256103c4ee804f0eb6490c06087ed19962604621880305ee313c5328a7105361cfc1588a7501aa3b7c4af475b881e298232fc6851c12037c04492da85bb3c445a7412b971a03043748ba71c761f9c697812b20a214cc29e8927009e136c07a92432c1a0b7432f875b2daa264e7dc83cb17a91d6e4b78c111e521d6c592465f924e03d426d85930bbe162ca059511053e4e2a16ecd2f0dd22f3c095cba71a5e1ba43f38e3b171a030432f89d30a9a249c07a960d07ce010c0958b4f2a86264ca1a83a305b9010e3eb84e109c6010c0f38f6682571ba45d387e70cbe15340608b8d280634bc49380f52c1a0a4471d83e7178e2ed45eb8bd52dd604acb6a4bd7924e164c39f884716392f1e5d38e3b1a5e1ba43f3865f0a9a2e3449380f52c1a0f9c06085930b4a2bd4830898118862f5cb6a465f8dd22e345d38d2f14de2f7432f8bc701ea249a5e3cdd31a7e013c921859314f61664536947f176e257a32fcbdd0dd22e345d38e3b1a5e29bc5ba8bc71ba6197c02792428cbf34bc71d8a7d248a29ac53d8a65232e32d42cc82911302197c5364bdd971a2e9c5378b8d1c7618846978593018229c453d85a514d2135439f8a7517af211c5ea4ba7a11a2e9c2a68a609193164c00988c9124d2e9e2c98b8d174e004c41c8807124d2e9e3749037174d2f563748fb90d023b946fa8044979f414453d42dd9f720b742d44bc78eb629ea5d6cae7045213aa5d3cb8d01822eb407a8f25178a249c94b8ba715f22c945378ae713a6332c114925913052e9e5d680f501822f1494b8b8d124e03bc7928ba715f62b8c5358b0713a6332c5678e5b13052e9e5d680f5171a3c945e2929701de2f1c37480c1169e2bd453e89d300ce44fca1f88f9174e3ee25e3ccb514c2261c6e58983198a39545c68927018203bc37489d300a21454288863501ce0e8c0c08fb9020a032452f898f27212f1641f8c30975b34bcba38bad13a629a45e28a7d14ca29ac8f28a7a978b2e345454bb595f213045734bad971a03043748d2f175a2c945a78af50b4a2daa5d6cbab151649145ba85eb1902260c4c08cc5188614441d18fb92daa0b742d48ac897572c1457d95bd15c62b3c72b96ba973b17ac6408bfb20952dae0338acb282e2dac6274b9b8bea412a5c9cfe1002603ba34bc2f305da05d489040ef81de1a5c5714b8d8dd2496a5bac32721bd297e5858b150e7e2c3a4c7d12b09de248e56f8381165d030606081c91f7d030633c86e90182263c4918f62931f297c06040ef8d2e3782060c6e90fc603bc422883f0dd219e40218a0b053e) (ReplayFast.packedGroup 6 0x23ec41f80ad0616288c18f80a514f9256647d801d003630c441980e312b22edc70c94f1236a3ef2511c8fb05360c2c62d88d9816e0ac2052cf25014a0b1c5118a6f01de23645364a238536259e06a82b091b31fdc8a289831302261c662890b1b96144453491910b2a35647d6856d0ad211a408d8359113229dc46c8d5b077123ee47d8c94858329cc7928a7d14e229b453b8a230cce1fdc8ec876505821d6a4aed2210d6123ee6188833015a0a6c185895922de257447d85d092bb4a1c07082b092b316f407140ad8616202414d830b056203341578fed01ea035c4ac81a91486092403788411066259c51f8f2514ae022c119842f0d0e1cb43af8d9505360c2c15880d71fda03d40668959055e06a41248833192a164c4208a3f019202b44c18e5505360c2c15880d71fda03d40668959055e06a4124883314ae022c1198a430d0e01bc64a8461011a20fc217872d0f4a2fac3ef869f0b26210451f80ef1e4a259c064895c97d7444470d8cda94af0a6c0998df106863182521c089010e021400a4a3f85360ac406680d71fda03d42a089ff0112021431394a093ff0a6c26e87dd1e361a1c07981330805259e41f883305360c2c1578fed01ea0ac406b80cd12b206a44ff896726d21f7433e8a3f19b5256614d830b12b128fe98b896726d23b749bd49ff908220cc592830b1fda03d458b8af5107e2d2414d8b0713fe20cc54c49ff834a457c5988ae112e7126c78140ad93063954056495d92e61fdc4ae497395ca351c57b495d930e372c4c0890b1306395414d830b0562035c06482af107e21042b6811105e6336c124880f00de118422f863312e615544ae497389da10024b6d6c5068525760258a4292b34c24731494d9e3a076248bcd8b193a34ea405cf6706d61b3a2abc55715a9148641b8c4d0a4220223e4c7fb12b91b3633d903e846320dc8d541fb85b61cc2022c4bb2c9d00fe25987050829006637686cc802f4f8c00ac017002a00640228231203600fc29b896c807f2004ad689170032005c00a803f03f61bf4a68475ba29a17d47b9415189921fdc2fa8dea808b0544b56862b122e005c00c8015008a00fc3ad81d902a22facb56475b82a25ab438395ac82a325cc9ac8017002a006448b802102a247ac36d880b26e217ac3b291cf19621f243ad480b802e005400c8917004205448f5849b12e618ac9ac8013147e17848ae8cc5123e18cc2c989ff1a4a25b20a8c017002a006448b802107b225cc022820512b225340a8880a92e725cc2a0919494931d343a5802492e7005c00c8015008a43142958a490c1608c478084db147e30a44b985950bbe1f6c01f87e51066480c52b8635030204348ca4a57923e247472a8c43225644b406482f70562406a524c017002a006448b802126e23c0426d916d008a431429586270bbe365452b8a4916ef19043f24a578032005400b8f0109b628fc02290c50a56189c25f8f1b185225cc48b8bf9240653442cf8d9094932924b569371002a005c00c8917004245b402290c50a56177c6ca89831caa3c0426d862714ae5bcc37e95ac94af006400a80171e02136c51f84bf185225cc1c084eb0b3e440c4b64a49802e005400c8045218a14ac78084db0c4e30a401f8a49230a480248bc019002e005448b8c2914ad245e00b8019002a011401f8c6f2d5a3034380862316ee152498e841306860e44638891709aa376c6498c772a39324e00c8017002a00fc86284ff22fa465263bc4d519fe1414a56967d203531c600c8017002a2ddc63796ad0e0200fc0228549181a08c498e9371082a12449ac8093130e372c6e7916712da164c6954b77a6b231bcb568b7717d715548ca4b77802e006400a8973008a00fc63796ad181a08c43809201082a2ddc2488011126228fc9b8859518ee024a52bcc6f2d5a1c0400b8019002a011401f8c0d218a295c5f5853d002214ac498862698df4654637854d14a656b2637c017003200544b98c6f12b20e04638883f108a20e4901823126e2510464789170022027c80d4c8f898635dc0494c7196ce56b2637c01700320054022803f16ee1bd480d921f2b5930a62998c28981b153c6064c2989a63c02606c70121c5171e2e3850497ef1fdc2fa87651c192f76529949497af0ebc8e7899497ab141c2308c1a96f315346334367878a48041b3801f06ca3b643678b7904e2428a326c53f009603cc078864d00892eae4919077162915f636487d7275215f2291c52302f621d25b5cd9d14e216542618d9d16d60e042758a7d182a17947ec4b6b9fae367453344738fee11cc40a49b38a66186c06d89b293bb1d2458a49d78cf23d8c4c9d2a90d9d223623082b52a7613fc2ea457582b21a1c2ba488182b21a1c352857588c20d8c2ba806e8eaf28f40098a5c8e37310c60a87f1098644b427582450286114c42e805b1122234c4a5871b019600240558e388e37305426184eb08a61fc448583810eae032c05580a9121a1c6c99644718fe20024054932d217611c4212423d89a6282c31287dd2ce63c041c781990479206e7c189868eb71f3c6f5468f88c217622aed43f0026297a207c0690bb105862f29238813f04ac5c680c10dd2423466a8d2f081e027c3ad881b02c23c948288a7d0bca29b20b0c0c119aa34bc2ae868f287e15743748d2f20a2058453d427585f609d20b0c6e90eb6)) (q (ReplayFast.packedGroup 6 0x14f437783c5208e12342914e458ce624340cf86b292bf257c534499393261b226dfc29d1b7d390e6398c949c831b5435381cf152938f618988089037206c7944e3995423cd42f5801315652f6e420972491032f6c4404e378362340a6fdc5e11bf5388eb448d6c929b035c80a41d9929a0764292852b011a4b2a240c53d0df6364c1e290290902076270fd1b30ad938663d491151919384e2f28f809c1b46cc2b44e0b871a01ba081c103277a18b2704c17d0c4537fe1d1905116025d94a138679276a275a6f5c29d053e0212446c88d101d252e4a5875c801f30c44038809001e05640cc40d181a20212308c60f0c2137962a98e1a9bc320cc416882b2e1e12343114ccf999e201a6edc83b0fc1370e6b696729b7f0a6c14f929906c60212440c67b1012201c0ac806f04a222048324dbd93a629a26dcc6f120a12f6e4038bdb08c21b32308c611002d150e2a18df1036a0a8c0424db1813e2aca6d0c48902f6005a03fc07f113d367e00f86851ecd366e3f387e50e02212a6ccc65707de1b3a3c1c7810f06005a6cbcd6d0cb936562ed859f0e1d363614d82f29aff1f5c6bcc72f090e1cca6bbc7911d8d295e6bb829b05620a6c6f8822d05da433419b808b016e052423c8a5709a614cc76f8bd90c022f04b2f4d7785360abc1588cdb05da0bcc0ba8017016e052423c81330a66184c9574d6d89be13740424d6b88c2141a6b3c0d902b214126abc54d01b6042a302c60511d7165458b486390c64572472cab311ca3a0c53e48e591ca374c57a48e5908237dc27388e51e4a42e401448e590822c9427380a5159642e40088b170b2a29f427380111e8637dc59d8b0709821c1c02585551b822cc41488667278a23f41ba90dc8d2b199c1be83830056360c26187f719061d944ca889d2cb220540cf8981121642ec2b480b308de21644758737084916760cf86d70cce16742d0874d11ca1a540cf92e6946f2b9c55e8b1b05225d8a4c7c6670986227449586d7181239545f2874d0e9634ec0cd85950b422904973470ba222130c36e83810f5220ec4209297169e274452c8b390eca199c4ce89831256227434a819b0e9a1d2c38585a125cd1c2e44e828f07021a3491d892b1caa1a5427881bb253907de48f891d1caa310c4c78a37225903b61c084eb1caa25d471d873f0e1638ec3a4912d167a0bdc15780ed166a44445d7878f0d0214740fb4d4b8dfa41446fb804f14c634fe31686791b81324e4ee8b108f43204407a87a10bca2a8c58880a5109638944ee8c928f43204407a8d3f014a212c6fb8d9d1c4a076c3d08d4595b6416456f47a1a5261e846998f8114ed35064ee8b0a9a7f2a8c55687f71a7d335e07a85930ba6029466b883f10662ab45528aa315661fdc2f28d3f9b2e34e66c58a9d22be298a69acdf7009d34ce59a8ad7122e2c9a697cadb1a762caa695c0f50ba6029453180f501de174c66b88331e4a20fc0528593155a2a945518aa11566024c4c18987198a372c28a8d8b0c6a039c90a8a9c9a4b0bcc17681750685344e3b2917e91db3eb4319811b08ce23b266bc0f50ba658dc667ccd7199e03d42e980a50b26076c6898e831b3a2a945548aad153a37ec5504d199b162c02689c0f50ba602945314d0389ca50ba679c339066e005a675cacd15ca2b9c57180ef1ab6371c6844cdf8f2e28fa66bc0f50ba633460528a9e999f03d42e980a5199e3cd45524ccf9b3a298a663c4c314d9034e0698084997f35cc5db80849977331472a80ef038e1924af84c2b89c230aa4b1c22f1f8d0a3633d947112c649c4396872f002e4f8414684e3176e595c0ab8f8496a34d440458b5083d71a140f58f0f0d952d861cd8b610109148e29485230a49172606e85c90a0932c653e8cab8ec629d264ec6790dca21d62bd8874993717945734c9396622c642f28b0a83ef1b240fb86d298ef138c27080848ac314b429383c50ac12fbe7958814979705f45e54b598d02005c5c290fc81131f6414e829f17dd021e2648b58810b02140448087002d31c63be86810f8231be22b872c8f1304842c747878f121e1c00b4c5b8bea2c52626c3c31e0930a637681ec981b56d49f3858e980f0a4455c403f8aa2012c01f4bfb834e07b22e3c0db0a8e171a5f5d14517f645325acc5f5198e4512459c0d7063519361de864c8d570a44459924f0d5607847d288869487232c4b74a3f8c3e187400b46538b1240bc322865284bb205412e881894471bfc5ac4967802e183c90448fb8cf6201c34f8461180d23665108a2514aa3a0c51843718e621cbc3e18371095610ea201d68515dd0b06a35882b091a20b205ec19102b502d6b578a8c814b0c2c14d88fb12ce02f4511831f18620294354895911f620fc4198841015a0a6c1858a4308f202ec05a8df10fba0b041a1808d1d5a4ee4293853d1a3d0b0635482c114d502f64ac88fb003630c4420829b061628fc20180bd195a02ec158440386160a6c46c88fa817b0c2c201806917d5029647d80ad0536029426f87dd017a19e453940bd814a0a6c47d84df0fba256400d8c31108202b418580bd148611e40688beb08061a045394beb80da175464a4a4385360c2c15840bd944623ec26f8959186220cc420829b0616359c299814d067e336c1a182f3011e02f487440a5815a02945354a3f91f60a6c1858966814b30c4420883312b2) (ReplayFast.packedGroup 6 0x1b8c09091870a5e203c35087dd137e30da090c2070022038437184a10cbe19541f6801f024215ec32b858d03625d2c0a4814b29b1048610380110cbe03841f684a10dc604849eb8e288243081c32f80e100220fb437184a10caa051c2c485d70fb6048400b81eb039229fa0a3c65f054e081c00884a101c20fb400f864f0dc6069c00980e309be177c3118ee9205e05c40909679097e056c0a38b7514fa29a4064974b1032338c7d78982834f007c153820700221b8c009814b0b1a1a8477481a72cf2051a327c0110dc6586442091650c9d0fb637184a1010a33842c7902f0b12052c43a857b10120f2c1f64655840e00443718949033233842c7902f0b12052c2bd880907db210431141998dc6334a070c2a7040e0044250865f00260384403884107da203c0a5858d0b1e136c2708ee9010a59e40cc8a7e87db081c070880710820044250865f07da29fa250c6830d0a02121f6c2a7040e0044378801301c6461c71487dd0942338432a81e70f4649f2070c65f040e004400980e32bba03848c383ed16b625621f6c65f040e004400980e3230e0fb44acc08509c232a21f6c20701c2197c29b8207054e004400f801301c6461ca17931100de0fb488486ef08c60fc625d8efb011a354a1f6c2a7040e004400980e30d0a007c1f8839d07da02342bd8d5287db0fb476844a18026022c7748d5287e30a9c10380110026038c8c386851c52013488184630fce15641f884a11da1197e15382070022004c071880f0cbe037c035842d186e0384042808916b6298232fc207002216163788a6081bf037c6db865f10410a8e1e58ed881bf121c3d197310116037c5c242078b7a203c4ac94330a9a152402785bd09aa0a8c7bf95b51a461f7c8d68841054e004c12886a70b0a53c4b3f82a9085a1f7404281b3285e081c54c8a8f17122a345498a8317ae2a1a2c2c5bd09aa56d48168585186e43ecb78425182aa0944156831492b30a8c69188410b7a0a9c009952927a241bc60d87df0a922edc1cb8959194e4394a3a4bb78b7a1354151952920de152484285890bbe4f442a68111054e203c17b8a750026137c53e8ccb130222ec53887371b022b124acc5bd09aa0e3c1cb86791ece14bc3ee81b1024a45d2151c95915560a8c4ac8eb2854731f442089590b7a3b9c299854d176e3dfc2c285bd00360a8a5dbcee70a9a16f45db93f89dcf25642de84d50a022edc93246298a9a29f226fc4df0026506ca5980a50c512ede1cb93048c532aac3fa8ab285471354009812f05462edc87d8ee90c5249a42ee4c7d9a4603d226fcee709bd0be64168c7d05f20ce400b44df9dee137c5a04ee79dce39bc0528aaa9ddb20cc7714ee79cde02943fd8aa29dc74bdc4034d2b9a9646ac69588069db71ce45874eb3854e2ab2729c0f30c1a14aa6d6c6f51261182e30588289a6b242c7074d2d99ae201a475cd4b14fd187630e92608d9b36b489644df8ff62c52115cd6d04564be225cc7950f2e005a0dacd6d17a61474888419983ce49f207bc8eb15e902fe6a582a70cf634b437180bf002203dc44088330fbe21040da81991ada137426f84b92a123f044cb8d7f0e5e10ec3d2806b08b6022c1398133068a5cb225cc4dd1ada1b3469891d1006609e20dac67b00c21b34860872c83331494294817b1dda3c1c31340f7817e34b415380a5001e20cc3ef84b9138635b465685250a520a7c8d040bf9a5a1b8c153853309a63e1c6568833017e46b44e08a0f014a066205fc6e30cf60e3c50180bf22ee06d407b87330e5e022cacf4d2d9a96310433d869f08da37f4a8480a52079324637e8cd2978b1bf48288d351b8128de4098a62929319e437e86a1039e3242464c29f2716264a455c41f25fd20fe34091611ba205f48f98622854f22ac153883f26350a9e1538d2d0e062a121b6d76315390a9e273836d129234b437487031ca620fc75982a71db628dc5e282c11156210c4648ee3179a2a3473c83810ebe1dfc2758e6f11f2555c5f48c072bd629ca5e2ca371d660a9c2738d2d0e0220fc97785590fc928de51b8bc511553b8e4a48d2d0dd2394c41f866516be201c3bf8f7b0e5928de76d8eb3054e139c1b689491a5a1ba438186d51ca620fc5f088c905822f3473c875f0efe2d7c7378a8d070213acaab8c0711f228dc5f495eb161928de2738381146e555c2f0892d05222b0276dcd2d0e023b6a759cd2d0e023acc76dc70315053ace75989491a5a1c0c5444eb39156210c6968703153222ac05289491e56139c41f8d2d0dd23acc1c0836d100e164c6478a369d97139c2ca8d3b11f2304466090452dc93ace69687031ca62a321b6c9491a5a1c0c1b68eb29937326c5724ec7961a130c5754ec595a2130c5664ebf9616130c5744eb39512130c5424cc7998e29a21b6c36d0a9a20fc3f2436d907e34b438086e91ca61c0c4a48eb3150e4c6c1b649df8a4a14a44ef817b255a141a759c4c915113abe58384c9162d3a9e5af8e6f12190dc6125824f06e13a961c08c8e9d3713245514e939a460042647c595191d3a3655184c3153d3a062f285a897332c646408afa818f031c04240298052163c2c58485087a1a0c5cc4e79905605f44144bcd802e188c3c68bcc9ce705f44154e6fa63e2b0c3ff8b0e9cd32c740498b0e9cb755a42ac4e57a17a2c2a729c83f19d1077e13881de8a47))) (q (q (ReplayFast.packedGroup 6 0x1cfc76a8b2a8a47072c0ff861b00dd0a7e06d854d1a1e43b45ad81cb010a0d941c58d6700dd05b62a6801b003a0a7c26c89bb2d4a470c0e7846116c103f606d854d00a2186c6dd8d5702da148c2eb80fd222e0a7c1cb90ed27de0aca2ebc4d30bd23672291cd570a9a36ec0b689bb275a03f2281d05d13051286ac092d8888b022c69242cd8ada15a409c83551705038e8af8a92815b140c2918445059a50c458f80ad11f230445a48f29158a038c0498b10859b154c2eb40ad859a11145a4852316022ab44e980ad0aa621046f29111168e4a34028865516ae036c4f38d571b762c4425080e70ca21d6c285875f210a47fa32acaad13a602b42a9911100a237945958adb0a462bbca30838109de0324087810b031203f400d829f13c502b61668445163e19543ef865f1656212c2818aef155a274c2228b490a462c040568ac50ff20c946ff8b9c8cbf19542918b1f0a06518457784452862274c56d8b49160228444e48381104e34a42778b110b4e038c5628f291306331480780cb111600c42d446558a46140ca308aef155a274c56d8b011c3644445958051070234a42778ba1019225c403483131cfd0b363e28b2b088a2d246b88fcf15de2b6c1c082cd168e1f942a98b1f191e2c44a838aac859b148c3e28b2b1ae22bbc7e78adb070211145a48b010fca154c58f82cd0139111622281db1525111600988331076195416384450a07081c54944458a462c445a38b1f0b322c042f084c914a227245778649120a24748a087bb0b06464431a863301ce03a41d181810922111469483750a0639d495f44458fe223e472a88cb12ea15a42b6912d088a046c1818ffe8c932bbc5888b47163e166452889c9182a1c6c324465580262c444198b4710762c7c2cc85231602178456286550aaa15345778c4f12ea25e472a8cc51b96140c694465590662d1c56282fd00262c4441d8b1f168e16642918b010bc22ab44e9911100a2386cae4897512f2445c72a8cc51b96140c6948aee8ca71bbc7ef81b10c9f03c49a745e98a82470c4d986511b75175e8888a928a5f007c1e589d68a4736e454944e382fa2cca0f5c5411daa00440f581991d82099c00b42a5829a0a92240c0db12e110262a48d9a828f004c0148147287d0fb62a28bec828f04c4936876f028e2d5c53a43c98a66294a152c84b1f3d04c6014813105490e863c386d0854b051c13cc20714c5069e26a81a70b22529c9cb42078a9a44420a3c01301c600440a382790332027c01484df1b7250fc5ba8da912d226041038b9884f3154c888420799963204978943483d7136c2a080f322ad06c62918c7a828f051c53141a789c6007404686ac833300a49fb4147802200a4098c09f27ed02263ef8cb2805300a415380892f0d03863ec80c3853a2322014c089005217042db85c3174a0a9c10380110026038c37186790d3e11dc0708ce1009a1f74061857b02623b4424083610065030e670801301860d84b958ed081873384410808501861642098cee92cf243da06fc01314f902260148ba5040e0044098831101121f64bbf84a0811300a45d2813106220a9c103801103d63b5c0a380130fba37d404481a70742037c2a0938b0a4a15dc3d940df854e081c0088029174a04c40d3831103d61f7414785b70026051c07184df01be4dec0cc9408834f1b8c685419980262dd45408563111213040d38fe703622caa06fc20700522e94098831103d6004c07185c3054e00443ee80890b2616dc0a380df056e09e4b95828f16ea158c26f86f110263b449bd83a3033222242608b9d034e2af40d88b1884f3032415385df1dd259e413c86f110261b249bd83a30332330c44442799dd259e42ef80c909be2a6416181991996387436989870746372c6618b891a322b3a06fc13100522e9418881eb1bea1f742db81470b864a2c0e582ab00a225c42a090f5005216dc0a385c1054e081c008801301c61f7c06f922b0e1216440b58e5a83d71f6c27084e3055e0714042419995c6100455b8ae70bd6206a09fc49b103504c601485b7028e0a9c10380110026038c26f8a7f1b721bc4070937b00262dd42b1972915da2bfc26081a681c319e44bd4029a20603841038011005204c437190508263081c0708029054e00446dc81311fce2a4a098c0e1040e00440148db9152100a61538207005204c4a308ce713ed04c626f8013054e081c07180e1028e00a49bd8b750ac6069ca6282a7040e03840a38011027e00a426f801301c64dec2b18b75034e0664378804303622c645748afb281a2e742d483a30cca3b44b94808d18be57746fa813083632dd40d886691e8204820d3ca0d149a271458e8ac316522bb456c8f892b422bfc2f58b9d0702260c4c085a910360e9c72a8cc51176169c2d184ef0a2a403c057419988120a44a62402981c2081c008813f028e1bc4021801301c6204c33c81990fba0a940618279005104fe00982a7040e004407181a703d61b8c33c8a7f2a0e5d9470d8ce1132637d409f83690792194a0f5d4c7151a42840d8cb3d2862518433485a8834f004c0708147040e0a9c5a18b4926d6004c53f80110dc619e42f497652a1233844c98589091253720a3c20713a60042070c2a701c25e1a090d1192b41038607084e3040e004433c87dd0186163c2c58fbd1f6d038610380110942197c00980e301c2) (ReplayFast.packedGroup 6 0x263c9134879ab721ed443c96c090cf2b2c5ad8abd167a2aec56082a7142e260c6628867131f352c55c915d22be2ad2433cac115962cf455d8b5b157a0a9c50b89831b062b143b28f2b157e26dc64183a303ba219c0fe814d156a263c55b486796b62b04644804b0aaa1c1c2098867011e4d425adcac107e212b45628be115961d945ad8ac910822f6c4ce8d9d1d061bf44c18d8319112d6e25685531daa489a59ecac3153509462a685230052329c2de943320de58f41288315006a093c236820b00964212561cb570021285e79585e5280923d625987051abd0fc632383f111a3285c7374647959203c40098a0687e30fc45658837133e2a6a1f8cf2b0b6e440c563437180261dfc4038c730b960dc440443679536164c55d96611592139c3d49507108e0e741b38841158d0d9eb3f961300d610c41f841d99bd60ad2026c53d18ce01347eb8d930dde0f1420981d906ce191c269924090a72694261859509da1fc4401814309d6114c516824510e6239c44a856906aa2b0c39c8ac5158e55340afc4e70986165427584ed134a28b41538ac9013e214c55a838110c22afc37a815f2dca4144532415f8fe216542618905198a310c485891f1afa200c2b68635048a02a40af939c90a718ac26182a715920f6455e85990fe21ea44d28a2d013e2b0446888f9182a3954465891d12ea35f42b4863310061124233824510a523461538ac909862af42cc84eb07b21fc43d488f5167a25bc4bc88cb1b9615a4319845106aa119c24ec38511a2127259ecabf15922af4836903091eb0a9c56484c3157a1664275912b09ce0f643f887a9134a28b479d837d11ea1cfc517875510e622544738ac3121624744c090311e9e589c64c8aca9587130c3f8856d0ad211c408d807b084923d655b859f09861ea44ba896f12f2395466288cb1b9644ac275837507020e0c55a89310ada15a4054813915862af441086330236119c24e88f511352b0e96492351c222ae2498c70115862af4964854f157224c42fa8aca958717942f08acb157220e469044f789ee072406a4a4b8eda3ae238dcc150e3644aa50bc0132965282e43f897693ff1a0c34291d293cf1aec68f49c982f64d9a4e2c3db09d526fe419882a937703543ee49b39646126c5a340af807202ba166c02705991e8631587a0862f3b8418b416d82da2d3a020c013008123c640888f092f71d2492a4969854e37824b3c5eb14952576333895c8cbf137432f49598fb63032021c4db0085132e3c784ca8f6f13743db46438252190a0dcc29d0371148e26a852292930a745ad48e38dae238a050c013014123266ec915489b31e3c6ba4135ae1631da06ac4d70269021606a80848247048c042412982520212067c0cf010903360668084825f04bc04240b981720212062c0c5010902ee05d8084826b136404240b7816e021200ec01d026904ce00e813281f3007407c401b803604d2459c01b0265222e544859f1509209e94b8b4f2bbe1aac40b48218b2a3a523ddcb151646178458247a3a2aa32b2384cb47169e2ce458a8adf02a22c12356c6fd210d1aae1938b4e8cbf3c7c2924655947e407400a4649a3aa03e22f4ca731a12299a2d6c83b07ce0ce419b8966837307240dc43e7907620b441587970c210ea65058edf01090dfe9ec8aea8613008453b429fa2920c22076cc2501d905b63b28b23286a2c1456f8f71239e381a092c125010903c61f38ee1159103b600b879119b902b6286862b0bc205b4a18402180422bbc0718adb01da154c58f8541160202b40088b110b2a2cd41d7915b120a3054694837f06ee17846b78b2b198a260c48f890b198603c45a4829f1c4a2a4a14fc8330c9103c62f0859509861fdc85d8569232204f479480a911d903b60788b4901da02b4010801116222bbc0718adb166a1f9442092cd163e175c6478b0107022cac5568bc5152503c6ba880ed81da02b401080111622038c56d8b3501e2241414f8b01075e392c8ad8b491bb62c7a14fc0ed20a103c660a80ad004200445888aef168e167c2618a5113920ea2076c0ad004200445888aef168e167c26180e315b62cd452889c90daa03b458080f10bd21f441d784c3120a24cc2d640f180422bbc0718adb015a2cd40088b11168e167c14f84c32ec62cac37e8a9281db008457780e315b603c40568b3500222c445a3859f053e130c54986fd16565d8c14780ed155917a660a83a98e3613b2078cb490daa02b4010801116222bbc5a3859f053e130c0718adb166a2ab496685d716020ea40788ccb183248e44c082f7158a242c14d90bb05624cbc08880cd1b1a258c11389ff010903c605680e315b6008457780111622130c5a3829f0b3e1b5496683a9166a2d242eb8b01155a294450889c90bbe17dc2fc85e90a4e039c0788a172ce62b14a1686550ef2220a32acc4f285a1aac4b745e98fae1f6c26e8d6d0bd20f4429580f3002e08ac78781c103921c322f4c5e91ad90ea65a48b3514a228444e48b3d2aea551c81089a30bb626041d4830521ce10ca2f4c7db1afe08940d4822f056622cc15745d78bea5de48a2452381b216fc282402180422ab214fcb470fe24a340b6c013162100862a680e301b603f40b6829f0a0e1f6c26b8b5b00410a7e07180fd02da036c2a6829f0fb60a743f291c30fce02142308523056e20142ba8b47167a)) (q (ReplayFast.packedGroup 6 0x16b63b48c0e87df33340a3437f8e920082062c2732ac5025641d87e506fe14dc06280952b4a2e349fb43e7853a340a1bfc09519aa031455680952b4a154c9ff40958a72154c04a8a6a84b7003c4404095812a03162a9883b1c4a298204ac55314e218ac29c85450aa6153c062815f07de20ec1bf80950cce20445c9801305220f9c31e8ea682d32b443ff8f48812b1ea44088b9311be24144998a67213217a433383af0db2145c12d809517fa05a4441957d10e201221bfc2a702be20445c9801315ae2c34575837f0ffe0e0414895570b5a2d7c482863d999a177c2f443ef8aa60fbc53945ad95d630549e58593100e0dfa1f7c0130a72154c2a7854510222e4c062815f14ee20ec31592210cce0fbc2f485df052216b4636890d1812281c3ff8829147a2b44572875f093d16b641d85390a8a154c2a7881117260fbc2f485df1266299c6a695ea87df199c1f3c905018a057c40885390a8a2e4c2a98013052224343ff8a6c818b03142a9892514f503160628339066e005c41d861110521e2c2a98a770b5a22c2062c5390a8a153c2a9883b00260f9c52f83ef0d5e20ac3f7882d0ebe5c3c2ef86110c7a09b45348aab014a0a6c53d82f505da052c09988b3018a1f74332868b1c4a44e49a5892d23dd2aae4088b93105a177c2f48909126e2aac4039538955720445c98aab23dd0816417808f01160812417cf791b310fbe1f7882f07ce22c62a988938e7229d21f7c82f0f52057c1f388110a7215145c9854f0026224c1f788b12a722d0458a893305221f22458c83b11612aae555866f23190fbe449883b11622ce2102c3ef040920be417855314ed20be1f3855314ea20bc562855314e52b1641d8c44905f297c1f384df0a7215142a78553107619bc4088b93105e0a440af482f8d52227c45685e90bbe20bc3af87e30daa1c0c8134a5f8a72154c53547ef907648743f748b1a6ea20b2449c83b25fa1fbe308882c8d5f20ec17c88b10c21051e40094491126051c9a6915f2bcd195623091de828f20040a3944884b71acc12d86ae828f051c449455d9072487430e8654828f20042ae8a5f028e4e841ec89b719de1fbc2a0941514a61f9407e8839108a39b4a1f8ea526a915764db8011028e4e8467783c92bcd051e1ec8ac5136e20042ae8a5f002650fc1938ac91306360caf38147112657ac3f74ac99002004ca1f89b70022135426f809d10324d542ef840b0b665bd22aed5e70aba4d5467784ad112515764008ac5075e137c677855d22b633144c18ccb2bce38eca1f455d8bd617842ae4ac5936e537a55fc12f018d26de4008cef136e512255ec83d1af618444144abb8f0e2ae648086d08f4f1efc76187a6956f171460d4ab599de1fbc4dbc09f28291fbe52289bd19de1ea440087ef2bce12b4b8d9355157220e47368011280650fc52f89b7012521d62cf871a8fdf2c9c5af8b290e8a1d1c3f78a45140a20042a985410a9a15549aa9403274239b4008934d10ea13041d78a5f156a2adc6618905121202ac60a890b126e44fc2b482cd0e2e067c35b4ab999de5d046aa48758bd63d34009943e8cef0a4c33b464f957214a429280f30c9e21d255cc7d716ca35b255bc0ef2aae227c1c088ad156b3d34b734a9b924e35ba540c611105d077e30c81df17f505ce540817311652a06b0781730265113e3198635089e3472532c6e70105214e4c8872e865717e41958818907f0e8c8ad4367a58220fa0afc15f06ce1bc454046458cf236421b3ca6515362b143228ab706ce057c82887e313a62ae43f38ab50aa62af424d885310662b2c2f591671c32247c48d8dfd1caa304455f8bb31969214e55e8a9b158a191455b8ac91096004c55d85e110a5306648e867901012a6e0af809f153530361038bed93a603f25cccee501092e162a68a2a967b15247a8493185ee0d3a1b3ca6502be0d9c55b820715011916540815f040e29921b3c15f09ce191431585950b4a583455d82a700522b1449889a506cd285e2f8916894171b74908876d141526963718dfc9263057c4e98a6483631bbc26d81b08c8b057c55e864513a6153c8888a608c8b057c55e8a9b171a164c54091110de2076c2a986451082013c4098ac92486167c55d819918ee1a046b988679bd61f723f5c6e32395191e2f28ddd142d057e532815f0f52219a0afc15f0fd6004455d8ab7134a28b456282a712622b24323859f14ca589c5658ccb136f1c6c4c0415f9536057c5cc486790ce2a02429c5951b16247c48e8e551886242c42949738b2a37ea0afc15f159638ec540415f936e2af455a87eb156e004455d8ac10bca25cc0498ac5130639540af49b7936e29924b9c5951e56384a3f5ca8112e61bf456089c7156a1fac6208ab9170a0a9c41c88450c8e2b2c5ba8abd199229942648b3d15751fae4b986fd0fd615345324be18cfa02125dbc59917052e665408b8590ce29925c1c5e11ac645725b0c4d52152102c2d995d696b717942ca84c30dae344c4c18e550d2a13aa4b9ca65136e2af44b98a80936f2d6c540498faeee43224b9c8670e0625cc6aa8ab692e72afc4338b3d157638ec56585e5211639c47658ab490cf2d6c55e8b3d15762b144c788671066457c6ce8d711c4a2ad455c8ab712e62afa4c7cb5b157a2cf455d8ac90c8e16644c7897510f1263e59e8abb16b62af45648ac1198a) (q (ReplayFast.packedGroup 6 0xffe0d98403037606b432a8eaf172613242a483ff162919563af81ad061e100c0d986990caa23841ff89bf106615240be8623011e15ec96e868503da333c16046558caa06cc18781bb035a1d7c33c8f630786138c39047ab974e412a390d06d14f9138e47084e3137d1a663af830f080606cc1ec84df1682274450c8b150f764fdc3468f6307462fcc57989270a22330c4828c15121634a42b68569088e02a421087211e960a4c47e41b3835a0c24201895b2c464c1c55b875f035a0c24187840312b6588c00981b316822b7c3dd89b30d3219e47b183a30a22242465c87ab1d2e276a0d9c30928ba0c24aa8875f06120c3c4ad8013035a2adc55c8edb09be17842cc8d5b123e2474662890b0a2a14443a4856d01ce0e8c08886d11ec61b2476c81b3154e1f5c3ec80cd018d2ae64ad81ad2c4624bc53d4ab7835a0c24201895b2c46004c98384c91db62c524adc1bb12b62a6255ac0292a1d256e4ad81bb061e2aae1038a7c92b706ec570895b08062c1c184849b061e1d7c57a8aab00522c5c79280f71ab63c0c48f8b31198a41347b14aab861e06eca43884b0f89293624488e088070c3c0dd81ad0ebe4144526840314f929360d6905114f606b4828892f91260c223b1c6c9079a149c4188179166519560dd937a8a3f134c2998c1b0caa141a201c3ff106623844df8e7918fe147c55c43ff90661f82187c309037606b455b830f2c462aaa187c30f03760c2455b8761012a2f2400981ad14ea41446aa87e71656155456c430fa56e0c2216ac7390611099608880c683770c2440881ad0ec606ec5a08cab04ca0b542a687e110961d247e98cab1bca55d2132c763152232ac0d690510ec606ec57f82651daa4fda132c4e719561d8c0dd8b412aea20440d685550aa60c3c4ad96eb09361d248b38c191fa506ee4088cb1035a355401482650ed61db43b18811035a137c16a8cab17b6256c0dd8aff0b2a17942618a4d141a39a419389831302261c6478beb198a242c6e5845117ce03ac798856883770b540148265102206b4aba8cab17b6256c2ca85e50ec61d7c3298e69222a0c3a0d6c1ad2aea1bc40dd8a9084cb2c443b18b0e837706b43b18308835b06b404a875f07fe20cc73c88e10376188c5b189bf28d602948c541bb8376352c1328ac5061109965b181bb1a962a3a0ddc1ad07fe20cc6ce81ad07fe20cc0dd853d0fc906ee1ff875f035a26fc4708a3f04ca09bc5b1809500521b54027870d029a08040dd892f08062baa497cab515922d7c5f2892f18462e845888b1f176716546974ba194e61d8453a4ab5956a2b6a5b1cb6306112d962ab8ada96c71bc43718a8d0de24282595c76108062c3c4b98afe95932c9c5948761165506b65a48b43156e1b8c39b81ac87ff0ffc564461b8a9a186c2404ac995560c249fb86fd256e2b163b08a90956f526c59d4ab595ae1d8456c4aab96722d1c3b08b4094bf1514b9c87e6940f577c59c49e78f3e129418f8c3d197d14be371852e82572004299853902562e84a7285390a6615044f38e9900f2237c53f412b8a6614e42a089e71d3201e40958a7e93cf3a6440089e714de169454f49e780f224b604f884b03b5237e3408e291bd6030c21c83cb006a1eca458c77d0e5d22364468df10b16163c2428016911b04b45dc488b8fb61402440c0350fc120ee33181d118a6141c158838f1bd5198e33182b28f3f1354b3e84a5086216ec2c78847025d194e3778c7b0fae194a357c6af0c83174418886408d5f1e7c3578c590fdf19fc5f0479f89ee1aee28486af872e59fa320c5d103a2190415a86638fb22d8c6f546418ba2074427f86408ca30a6c64a85d10b7a074444682b50c831a94a2c8be08b933f7c29f80f3193a14922e2c82910560cdc51f437f8c22407400b409181220dfc420923a86ff134c12185390b8a4904294860d06fe4ab455b45c59f3e171426985392159171629c8f9f048617148de90ab00d6117433145c58a723e7c04884d30486270450786bb0796291c05c87dc812314e404887e486ff134c29c92410a5218340f9d2ad2e2a0e6c28340918a72134c1218091248214a43068641255a427a048c5390fce14e4269824301224e54283850108161714941853909a617249538841012a013c957808d0116279c1bf870d07a2072c00f81f304024fdc3d2898d0e610dfe26983cb10cd0246269824321560d842e2845d1bd6024430489e70fb9024629c84d30b922f647fe8090848714e435787e520a2090c26991c3275a036c32886410b8a4f5485590d484871abc29c87e51082008404a837f1daa3794008824302be2dd454c879f0eca2a3a3cfca9705fa222c2ed46bf855e512c83242439bca14e476a87e51082008404a8243053619ec6568d6d039208bcb448f0f1afe1e921bfc6af0a721f9442087ef06fe1afc440879e8d7f414429c883b0f261e4435f8e53002d22061bf90510de2419c010483b8d021c2e711967286ff1fbc07a86af0536414429c87e51082008404a870d1bda4e046a283270e160dfc59395d51b2a0bdc55a9317056235b476e80cc8fdf14e43f28841004202549c0815f0fde14e43f2884120a21c346f680110042351441d870b908214e4597870b162920ee19282fd20aa36523f7d0510a721f9437888412c591abe29c8c210c7a48ea345c15505e118f629c8ed514fd) (ReplayFast.packedGroup 6 0x1814620814d0dfa1c0c1ab8a588c0b181452082d514aa289451a8011147a1d5c51886991a9629123abca551bee2892302c75714aa01c4039805500ea014c02b8a251082211429c8a5914a23b54302475794aa01c4039805500ea014c02b82d5144a30e47128c3f14623e8c51a8011147a1a647698a408d330e04038807300aa01d4029805705aa3e7436c809b0b2a009469d42d594aa2894514809f14a20b5452c807500e601c402b805300aa204c302435786ae3e8a16ac699144a295437882d5148228a40528a2d064a1fe43ab8a391b7228823abc0970136239475e8c808d33289452a86f114ba1a64b118a588d33297452a8cd50eae295452e8095148216643f88a510d322bd451a8a250de2025c04d8749148a18ec33c93a7123a310c0408879147228a4570967295eb2954512820714411a6603a807300e2015c02980550f1e1a622e4cd6d078a1722570c7d71eee35b2405c7d7101507663208509072e0e3c87281d8957b1e1c99c801686ff20f455e8d7b0f160dfa53ec6ff039e0abc3ec8cd91bd52726091806e91cb17842f587568ed31fac3b4483b8fea20623f5cd0f038203523b4c0db1a1e072c9a247678d0e59ca356c83314b907de26181f68d331ce47d34629870e1402302c7491f4512f623684bd1a161a7cbbb8aab08b254242e8967e897b44a4a3444a78efa1cbc3df84a704c20a1a1b5c3870a0d0b7634083cb0da614944e48528854b10ac398421b8fba35b41b58ea1079d070e4fe917f13f106ee33d8d0a80cb1a0403240f7844e0bca033c067153203dc0e18845037619ec3168ab2838703dc54c86fd0436019a07bcb3100ce2a6407b87030c0903de0338a9914fa12b45ed948681bf2114b8d4067953218a488880670fd606ec5a48629164a2a6459d80f7160e037c59886fd0cf61ab4350869f15c2070c0e68375071e0e5c36d80d500de38040698cb90a0a24845a085d105b9037e07b8b3b00ce1fac0dd8b490c522a6434686670dae0a944728ae1097a037c26a9433210a16242c7963d1dd6049c6d39301025d12f658383af16922c9424d8a1d14ba2c5c7578f250d324574718818312121da43b39022854b1faca4240f780ce1fac5a48a99054a053437e938080cf1fac5a48629164a2a6457a84bd162e03dc41d8b3b1daa2cc436b8b7111ca2b840338b798936292469d4b718fd62d243148a991daa4e0241dca990c5244423f5ca990c520a9c5ee468f81b643b48e18b570a0e359c34746298c521faa34ccb25162e3c948ae8dc70d311fae3f5855514f91fae53e87eb123e331472a8a9915662b8457a8b250a822c1c5b8883b01ee4f2c40980668fd72acc5708b2514fa15045838b71162e03dc6ad8309013e1faa5b8ca9901be004404f86f10376010c3408c250fba37ac51dc439205e2d6216ecb25162e0b746ad48b18cce2bea406ca15139a2dc2223ca3b03d90ee633d945a873f1a0445843578e9229421a6c01313f907ae1ab85692096111c1ae846f070a3e3c1dc40df80262d045988b7916922e8406f80131532004437884bd16822de40cc868115ea2d24598859303d6154c2aa8b07164a019c4068ae1093634a447f8c1512ae32e448e922307461b243af863b069a0e7a5bcc01316f236c40084b799772004c54c8b7914f92ee60098a9925b22acc35cc70316ae013c35c4ba79dbe02125d0c5bd26fd2d8e09782f2968745541794b4180262acc0098b4327f62d025a1c013169a2a6437e87e31daa192c27d8079902601e25a0d3bd21912cce24a85e30c652cae1aa842495b340bc31185889043179c4104475876e11bc23a856895931414283857507351e2663b815902aa1e2421c80c6958b16cc096860719fd2ae606785069103007c34483fe81ff19ec86480ff1572135400987dd035602e483785071096220255cc533157219ec864977701fe10c45628ad914fe07440e48ac895b3070c0e68ac980de0494a3d4ac58cf64324bbb843700263ba48b8872f0f8a1e9255cc67b0a9a4324009884b28d2298a446cc77025e163caa0888c956f3574b604a9395262a5cb7e9066956b4a5c07a80f087131bec33d8388932f3ad45714393a2e2023c8a743898d421a7c4cb839307120ffa555c67b08da5ddc34f914f07260e24047917107fd276e63b87dc93ab45543ee49619bae1f024adc38f0f45224e26b85050a020364980483b967600444b047eb854e2d3c3d48af5160e29744ea8b3b00222c5c8ae887512091c8606d883a8d332c946528b4883e7134c29990d50a5205ec0f94659819e1412302cb49156614dc9bf448782ea22ca201c29b1e120ea21ffc72f0e66121c21d430f8b3e17d42c341bb83762bd41878bff2a1d0c3e0dd8b4316924e0c57a8b43169206cc014830f167619bc54c88e5029a2b845838eaf1e4a4772187caf515562a620ddcb43061e2ad4a5481bb07fe2cec5928b4915c24dec201860487ff2d0c5a48737166242e457083ff0807352c54c43ff964a139c07b8b17160e356c48f8e550fd64f2a187d4eb169e14dc55941bb91ca2a620d9c1bb061206cc04a8b430e7206b60d9809503762d3c0d682d590821f8a0d9c403061e06ec0d983ff160e0b5458288331f9e29aa16ac3ff08060b5457f43ff836619641ff830922be224a32cc3ff26c60c2232ac08f0116188c32c43ff83760ffc0098029169d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc3524005942a001450e8003140a00044fc803b007a27a403b8a11108a280404e876f141a070c64286d913e237dc4f241c3943a00ec01c893b126e22dc4c281c3249e27b20e1c2a714321fb400089f9038635b426d890f0bca27f20e1c29b054e28643f686a917821f7434381c3012627f20e1c01113ce04bc04285bb1cc24b6204ec2a714321fb433386a9007600f435b8937130a2dec40b881502be0c7c2f289fd00221cfc3cf8a0c80ef001450e8003140a00ec3a487651906286449b80a5130a2dec4f640059072000c5028a1110661d2450c400393ca00044fc86a9178a27a2000c039007a02744fe84c907c6000450e8a150a06025428d8a01198a247c00188331072286450885990dae362c50289f120da2782001ca1504721f8a000ca15007a00ec04e89fd099200e42fa851b121224dc6348cc5130624144858c430fee01dc00280030002262c0e18a01106e28441538a190b3215a42b6840b10061d543a9813b13b1102e04e89fd099200e401e85f50a3633144c18909126e070c500883714220a9c50c803b18d224144858c43131621aa0e1c03d013a27f426480390bea146c66289830a1a070c01e803b013a27f426480390bea146c484893718d228341f182390ebe1d9450888450816281436c96f913e1102e422867b24361ef4255914f0e590f8e04e89fd099208e401d80370072262c01e8a1508162864281851b120a2424621890b197224dc64286b30d6a2814332866f0ebe283434f83750f9e28743b28a1110d6280442287bd092212cc1f189f090d7014c3f88599100615a42b68245089204ec8cc47cf8fe20254500872d0b324de2281c5f50bc2019c04a8a008817285404e89fd099200ec01c803d0a06102c506866f1c5d140e1538a11013a27f4264850d007200f44208833143a3c942818d12881702744fe84c9047200ec01c803d11f628143338e2e813b28540098a1d04721aa401d8037007a004426a809d0a8a102c2d983750f9e28443b2886b0d6a24e4600886d14321d245029007217d21b64208e9290d71b5c36d8a05200e27c23e7c3ed002102760098a1d140217ac3e78909198a24dc4c1883714220a9c04e8a18906f00ec01e8765144e1ada3e7c013143a28042f58039007a146211cc6a9007600e401e86d5142a1f3c5028c85127222b43b189f5106e27f40098239143a102c50085eb0a3120de50a883714221c044f8803d00761b543e78a05190a24e445680390992457428d8a010bea025403348378f9e28144f48a15106e28043a48537143120de01e803b0daa1f3c5028c85126e261433390790f9613244fe80131b8a28723e7ca150daa00ec01e86f50df6284441b8a011ea623745f48cc10d661f3c84c4837942a1bd450886fd0daa00ec01c803d012a2a643b286b5127222b43b189f52e7227f426485f50a351d8e286886c8eaf036c5278769009606246f5863f02151b1e3eb867f0cfa2ae2356c2931c091a66571859515f1049663b8125018d15ae71c8aa4823f0ce417782ed0c0a39940948687023e1cb47568809106e20cc3bf875f044e04449e1801302ba2c4c4078b21166e2d14037868706a21c542c985d108c22bc43ee8d6d16061a64029897315ba178426189cd142a01bc22186ad165a199c71883b50d8e238c0518b6f177623a428a8425120a242c2b546c780a6178426189331272242c6e5856b2322109447389768d5b57b425b46998daa1a7c5a94605845e089c094811f085e01ba271cb11054e2c4a1abcc5b16090946128938c85ab23bc2124099a4a61cb2039c6c716a1015e03986f10f1e335418482670d021b2c0f38057040e01c400980950d92274c04c8eb12506136204cc013124e1a043c786c9074602649c68d8910222e4c340878f0d920e8c009809704a314443d58cc50452247c04dcd8b20b102664938b050f762bcc49187aa812f1d247a640758ad2106426c40738de21e3c340807114f6298c04f83090e92204c53840718d92293427140578d021e3c36482a31ada28fc9ad87630a82553c5314055864e2faa029c25114b229545128a2100a629042a984ad14a21d2476a8a4480a70d5c51c8a5505aa288404c8011147a181452e85f5146a094452c859f00e201cc02a807500a6015c7ce8a25012e026c6ac8b83123e28c472a8cc50e0e1554025913f10d6412a302ca21013228d41288a5914aa0b540088a3d0b3e2894038807300aa01d402980571f3a0d5c51c8097012a29045c1915f146102661288a5906ae28e4038807300aa01d4029805705aa3e7452a8a25012e181404c8a5d012a457c5208bb7146102663028a55144a026452886478e06355204cc25114b201c4039805500ea014c02b82d51f3a29543a48099148a1b6c4e38a308c0b0b5452a8a3d158628a2128c2d514aa28943028647147a00a42de8a211586329c2a68251260641bc449969d019d191e510860514aa0a9c528854d0c8e297404c86d50fcd191e52a86050a9a5d4204cc357147201c4039805500ea014c02b82d51f3a026404d8bf68c0b295451480a505aa004451e8a35054e29441ab8a3900e201cc02a807500a6015c7ce80970c0a29042ca89730c8e1ab446c460594aa0b540088a3d146a0d5c51c807100e6015403a805300ae3e7404a884114ba236419385d686af2954512807500e601c402b805300aa) (ReplayFast.packedGroup 6 0x291e1ec8aa31512040e64881cf1daa2914081804e948b073c37e881304fd29068af8a6c947b32bc684425b9f0e096a51cc7b322a9023e047808b0c4528d62728ee484bf055c18982b08343067c0d0825e820f062492681069463242c48249cf939e280a516c05b11a527ae4f58a0294530a6c11789ba8e431534390455f8abe1092513c32500cd2896473864e94431d7c3b289bf00cd25a656885e115a5213e6e98549054e4c8401c884e915702544b48833054e252c9028e7886470c8c4554531830a060c29847e981b61fa42e84a1d81aa1422251c08f0f16128a207c06d081d286614e942e8e43036c390928901a9285613a82d0934f023c0458c16815b02b45804657811e1f7416186569297188c00b953510591e2606d854b00964f2496b810a8e4b173c1c896748dcb1f6c3f546439642177c2f28d4f1625157e47488568943036c0e7866288ef2284bbe8b7d09690a2e0f38d9e846f073c8888def09fa198a0dbc67b2eee1a920d3cf6d1565055602d894a810719f433f80cc806b46e46f8402f811604b40178035003e020c0aa829b0bba05f467f947b0b7a16ec73080db034d055601a84d502aa16f477e902e834f051c53d4155810600bc9194083806a135421c8687094240ba01ac12d02aa33fc2de8ac522aa51ec86d8013034e212401a8227088a093c0bc84d50b2200bc5e087dd018e1a0439280cf01061efc07241a7825a055467f85bd28f6004c8aa90db006a089c222830705ee2b140bc859309aa019c19f8bc1018e033c53d87ed100625bc6088aa1196a2a920aac03522aa13540be817b1d52069c817403589aa455404689a702fa04b417a8643036e1f72017c4d5005e00d40aa8476834f04b417790db08620d143c4806e82ab05545c38847044e4b620aac38f0cfa007c0178035025a022c2ee829b0d3e299411b402f825a022c26a8e5f034e4b64a3d902f02fa0a2c2848477085a10e4037823302aa00ba23bce5f0f46190a145c4d5071e1e8c9e841a7825a13540d3838f22aa1e8ca7490da834f135472f812d034e436c3ec829b0d3e1bf411b41a780262b14096808d09aa05f419f8cff142a1b8c37d86f52a66560c4d3867d2ce651d201ac17d09aa069c01a8a15010613540be812d034e00d450a8a650a0e33fc0bc816f158a0a2c7b095690abd00d6096817d28f605e426a8035071e455423b80c68abf13e47b0855e851730cc32e83cb22a9069e096817d19fe51ec14584d509f613fc50a80830dca069c53280512d89069e26a812d19fe13ec2df8a4714561e8c0d34a15811a1a7c724867d134d0a2e2dd828a942331dc097858e941b12948dc8227025e3632505c36b110d282681a8a078e8e1d143274a0596422c0cafc85e100262c4a500c5730ade21cc2cd87629203005c480826b03710bfe0c2818305fe193a4fec0e70302032408446618cc21cba4fcc90b1886249c39c88030ada15a43a8874f02760d6423789f580b60b524f8c42f0e5927b62058a6a93d3216c44d49e79d362a8212dcf7d0dfa096a4f2ce8b15d522c64588afc93c32144327459d8b3a320a4c5c62d153d127e4da849f161525ee193914512ef21d44c0493b8f9e193a49cca8f064e2a1c5448a830bae2a12355cb39160a1aac58a8adf0bae2bca1f6c6f507d9203653184ad14fd1ab68f48d24814756640514357a52e2ce41ab8a071f8638ac5c8400180021ab2029c0531019243e029919890eb014c43a444f8002014c22745ad8002014c2d648ab80a6000445548fb8002014c50542cd8002014c166471b80a61c6a13ac05304e9167600080530b3923be029897688e70004029847291cb014c973443380a610ca298c00100a614c2057c053015d23760008f4a91b3014c000917880fb000403e427b8002014c13d449f80a6127a2d8c0530b6117fe02980010bfd22de02980012cd5220e00080531ea900c6000803090ff00040298fee8227014c000811290f3014c4bd487780a62dca439c0011f4921b60008fe490bf00047d4437b8002014c1bd400d8002003242dc00110b5215600088548423014c000821090bb00040298f8a90b3000442c48518002214242bc00100a62dba41bc00100a6220a3e7c053000221fa3cfc00100a6217a3b7c05310b9016e029805a8ec7014c43b46b380a6215a327c05310e5144e0298bba8a073614af544ab9306102e6c195eb14e10ffe4c38dcb1b160c221f2cd3108b622021f1c7c319ca0a1a1b5c291158d0d365a68ac7166e2cb433385a881db1bcc34080ec847301ac1ff41c39bd60aba0b9c1730a51027606696b1021100f657285e115cd00e66f587db0a96036c1b540378c12183400b400180022852001c6f3078a14fc3274001800627c40008a0913a62782001c003000228244f0820713c9000e00189f9006e00f44fa89e1013a28141c0803914021d8c4848cb907ca1b744f284ad142100e64fa809d140a0e0400189f9098200e401e823914220a9c50c913f11f233042898feb0a06070a11cc03d093608e4911409d813a27a211cc03911ba32e466089211fd635640e1c34d143902760008a0913ca00163718c2e8007000450489e11b722792000ca15000a35a4000866700062812000d6590006281449c8c01000227e450a8005006e00f44f28c3913e230fc7f889f48007000c50a4077905220aca448a3e8077)) (q (ReplayFast.packedGroup 6 0x29ec54b85ad1aaa1c0c6b8884b0b5a2a5c1038d550e061b548af816d169e090c52f835682db1aac0b68de514f51aae2d68b4f11923b2438480110d551c260b68a5f1d9205b41f685ad11921c220b6ca7b0b5a2d3c1938ab10b5a05b459188c9160a3b2456f8b4f0fc61c844259543156a03046648b3891b3269c417416d91923b242d686f50dc62d1c0b68b3891932a5c464908b14f523267648adf168e232446c89130dc62f3a489cb230b5a2ad45a78b390022249c4898f8091b33b241218a7a91932e0462047cb88761cc22d6c5ad14f6457c54b47bb8d021e3c36587718e5e1d9e1348770813b35b43b3809c8b5b16b4ba98bc30b591c0641c8c448dd3134c299809500264fdc37487950f2e005c51f89eb21aa46b44e080611a3e103c772967325311ba69fb80950026277437484d30a66118422d89c10a0e1cb4772868701091ba68e487ca8b5b29ec3748b3915be02545918b47002616b4579892713661c0456f86db165e2eac4918a488b5b16b438093f68b5b1ba42d687bb0a3f232428f86870d12033a464c8c9279a27ac25c48c9812a004c3e591ad08b61cb4af08795147e005c0798bd88f771c8455845ad95be2d1c3748b390db6025459189b3002600943dd8b051f86132451e915d030a060c4848cc5126e247c7ca8701167227445978b910e9a16b2374cb47152e1ba402b93f490e31c845304701952e1ba60818ab08d73023c41845dd81160ce42ee44dd8cfa1374b3943ef8cfa0d8c34f40ad853a36ca01ec03d0159028633d86e30f1e3d8c7588b96807b0fbc012803d1e4a20e435c8f4d0dfa02842f08b1f0ad6073c37440a187de1ae47a686fd014219ec616856a81430fbc01e8f251072028458046e988da028639c80a08d730fbc012803d1e4a20e435c85e116d91ae61f7803d23f23c921f7c03d1002004c42583ef013e15aa1f7c56b015a00f4400801310961c0c0088d5509aa0fbc2ef8dd30d72013c96c8dc1028e3b946b9947b2afe5714b6745eb88f63b3a1f7c01300ce00f4400884b01ea0fbc05084d5005e1cfca068e5f0ad61c8414d967301f619f43f78abe87df00bc2ef93270f0601b4b478a0d0ad5059e58d809715f902b65458097150d028658e809715fd00f601e87e2812f17ac2f080670026009201ec5df007a025c79280670bd60fbc05687390e922bfca0686e30142059c26a887087df025c033803d0bd63c942ef86e90e021bd40b3801111924e8204bc5df012e1bd41f74097807a004c01285e1015a1d247a686fd150d00f62ef803d012e1c0437a88d9105a20a419c878b1295236658c85df1e4a03d4a5a88c9805e13549938bc10f06089cb4788c90e622d8c9289642812f20042ef8b1f012e3c94a6b80f509aa1ce458e8871919232b204bcb1f0bbe20b4414833912961e54a2e403d8bbe00f479281670dd21b8c8359430807b057c04b8b1b007a2c6c3338b190dfa2a2a04bc0130dd21b8c04b8b1e807b2be400980250992434c36a8871007a4ccc933487195f2004c01284c921a6177c414875f05222a2cb7d8dd312d101fe03f8933057e3212387cad312aa2c6a2d1cf431e562b2a271d28307a2122c39643c7878e379a257c2490ba112b61ca86c71be512063eb850487d31c1425784168787012c4a6848082930f0c254841480930a6c15882af19b636342228479029222cc09980cc804b2a2446c84ad09c600942c980491066273a024c0490de20fa4033870f15ca295458484ad09c6126c5228b0b004a168c2d380490de226d457b80ef1e4a1cdc5878681064e127c551891b12a2029450b88fb1e56008a24fcc111982207473b904a809312b427188010e1e2b945228b0d009221c4315809517f2153c29c8067093e2b42438cb0910e223665208ad090e312b42718049148a2c2c5868a031066019c5eb8af707d341445364049895a138c5228b0b161a1b5c3878ae5004a26d43838ad10702293c584849b0b4e168c501883300ce1d943a688d90ec63944438804907d1293e52887df1405127e57b8765093d280e2568f3f004912b63878025095a249a387ca45161629b46b88d550e061c3a4eed1ad1836280c9e68b691c4d273e5228b0b0e92201c58a4903a35a273c60d4025804a2a8a387cb110e1e2c54420814d10662c2457b806714da081c4818bd71619240e568890318cd16b635985ac8f97134c29991ad141e1762012c02515ca291458587cb029a0f2464947cb804a2b943e587031aaa29b23e5c7cb148a2c2c5888a4f10822772527cb110f9600945728dd315a22c2424d870f162a0294419815f00ce3c9440d47cb804a2b945b3870f26362c52012ca45161629b452a8b09004a3a0c56881db16ce36745868a59162100960128b110f962c3404f8aa28f97009458888390e0629545368a4516161f2c568905115ee3c946b747cb804a2c447388a6c804b293c52a8b0914da291458584e322be2b441c08a5d1066019c0128b0d1b724f2c7928cbc804b2914585874d09361b741c089b52eb61d9457b85410e96009446c84eb1ca21f2c25f92231f020e8c72c4a5d94da457c56884e314aa2c245228b0b03b636745868a59aeb62bda52aca6d0aa6294661084ad94da12b45888a4f948a3502526d2a1102d1c3e522870e948f424c48d4a4595122a8c5238ad120da270e37d8c67039e374c4e18c8b1489) (ReplayFast.packedGroup 6 0x589c03a8a9c81032a8453180630066004c012819b1552268403a8a9d2c4e00848af838924c501d68ae897310ea2412031c03300ea015c0a3807500c628da03aca6100c7274c050803300c61c04010406383361ea40508033002600943f884c30b4a018c37186f107321e3c34093c305f2177c4b788cb00e9018e01980a100c6015c3c7868127861b24365857b0102061c51f40818d72111a031c19b0b4a0944828803d00c6051c4098aa1010224740d842518142094482880330d72051c33c8f791c39094682880330f36051c33c882e814300cc00984e70142208c12886ef0ca6457c3dd826f24ea051a137ce372749094601980a1107200844118013004a130c0cd85a5062e09bc8288057007a018c36483a304a2204c5508081120a4562128c4e710020942137c317006602844128823058609bc03186ca84df00cc0508823104a0c5c161826f17f637240a342c38d0223cc36593a5058650bc0d792f8862f00cc05088391046004c012819b0b4a1b8c37883990d020be44ba8e55150634ec54642f98fe2169489696c123ce0bdc14d86608143066c0198fcf03b60c5c48a802105f2169405089791b9637441cc87e10a822a0c01e8d8a87331b8c0a3431782fa00cc18b8337002e1f14242859c862f05f4a3586230a824b0460181468363362caa840a1802600943f887b501425b02098c5a50d9a362a03cc7f109861694896897512de25e472a88cb1b9613ac2b48b3308a2362c1aa8385119e239c39c842480c719e40a3403389ce066c098802501ea004403385a50066027c53f83171b6a00f2019c4e7036204c401280111892139c03181b1026200941bb94070336019c1ee803d0bbe139c03181b1026200941bb81b300221b8c4008fd101ea057c55a80792eca14bc4eb839900660f34221858d2b8a005c12a8b7b0be217bc3e785a51306260472a8c431232200c81a8a09048a3e9a1eec4e700c606c40cd8131004a0ddc07a80670b4a32344c08c430f690dde008867906ed04c60d8819b0b4a130c09883dd0dc619121eec19b0b4a019c0988981188620042738ab50bca130c48585690892200c122856d0276261c6e589831b0606c4346846b08e600ac1aa805b11a60e146c583f31b9e2cd443583dd1a7911ce09889831caa066c261941288d704c44c18e551302130c0cd85a509d61ea40158874826304c40cd43318e920c220d8c063033620042738707004a004419881b1151a24b4553433180222004541892d153906c60cd85a500ce018c383802508e625e46e5896f117225d472a84e701ea2dd40af81b110022ad41c0846b133a0cc427584f30fa6131c17e82d1059e04e412c811d112e215a383c131036316944c08c4308e606c401244739002139c55a8803002203d4aa6809f2d8106c640084e7156a169403389811886051c38a8803048a261c6e5890b1306395426185e50ad215b4224813b08e634ec3a48adb24722a740af809f036111ce56a89bd1b16243a0d8c80109ce2ad42d280671302310c2b1880305ee260c72a8d3b1352351456b8879153a299c567908b0091018e0cd8063036211cc3d4806709ce004401285e510022ad42d6cccb1306260472a8bf110e911ce4008a928363018cb7e86ef100216b41e281b108e516b637780630336200401e8a9300ce139c2d2809f15422a9c18b84c101ea00941ab8b9b074606c67dc81468263200403384e7156a179466540638b5a20042738ab500ce066c8af8707002203d4098868102be06c401e8063013e298a031c5a523ea13047778a710522018c4c04707a2be1c1c4008a630fc6212c0cd8067004a457c2d6880109ce2ad404f84c30b4a29cc04989811aca199c53845ad8336019c273906d0b5a2184413802490c300440608a62904f41b40498981188644b417b8a7d14c516b6400884b1d09066e0cd8aa48713004c1c4419b9516066c41386fb0b5a2c7c0e7846d28b921061c288d30ea2016a413c5ad2add1eee02b87ba8e370a4c4f4811a8b5b066c7388a6e86ef03d44c795091891066e552819b06ee204c545437783360ddc58f86f514de139c0088e99004a26e482885ad0e3624120cdc4e7104e004458d80251d322c6456986d90cce1d4c26184e70452434c4dc8bad10ca5d8c72a8755033625d451788e4904f2c6404f8b6c8b5b00f40e34377a0d6040c545414389863054621890b10c213ac401873906ee050c3b1864f10b2239c23845a18a5e19e4bb289d71ada4f022cec4d9136d14de5338a6914e2331c53785952ec5143e0a78192893f03c424f853714c5127e4208bde88e7212c7eb4357920a331460a89831a5213b41be8472835b04a417740f1952e4064078416d8ebe143c0d641419302242c4c18e550b4213b409c856c81e32a5c53d859d15be0d5c579816d165e16b42a98541160a50d40788b3900222a6a078c59d0aa616b42a0943506ae550c5828b2302da2bcc56f8b2f169e27443788827168e26cc9fb8f030d022c5407a815f2af203c42d4849f01d2246c018814111dd209e04f8ab08b3b16748888a968b3b2a5c529835715e616b40088025098605b45978b390cce2d3c55a89d1168e209c4c18981125639546c1889d225e16745d5470990fe193a355c03111dd03c6378816d0b5a2d3c0af80f12af2307c5f5896713062c541d188b50332493c34091cc86af))) (q (q (ReplayFast.packedGroup 6 0x227c44e88cd04223d14191856884df44ecaac4243a6362aba102c339066e005c3c58bbf090a1cc416d880883ef18746bd8017147e40720f8ceb71cfa14fc0739141160507be1858d4283bf2bc426187c883af1b847df878503bd06de4018a2f048a114c487408381064ef20d8cb37027f2c6c836872100222b5c5758b0d005616542f28b39014a0a9c560813f1669059e09880951636004c5868aeb036216540158167167234cc4198e83151d06c6575802b1672063e4198d9c826304c4575802b167220cc7128a8e826329cc3908aa88207129465f4041872e0e3c1ca84d3002619ec3ee84e3008102761178e651d9a2202040cb5d0f4501d638e81d6805701d401584e7031e02040db80210486040c0a38681002204c2040c08109ce00ac08181b10a72027401280112222237c0a3409d80ea063c01581b10486040c0f7809d12e907be2cf808100ea063c01581b10486040c40084e7012a2ad489681472d820bdcb398a57262e35b20d8c10309ce00ac0d881b70aa604c4008911120cd04c60c78801271e00942cf802b0aa602043f38095031e20042738ab500ce17d455b81ef13021d2409841ef8536167c2738c43121644b485d82f7022201241578df118c207fc4b641bb9caa29c44af93ca836f06c4081905e8363063c184410380ea06c404081030056379453041b1810201d4273818f020600ac04a8067002206c41218938836301d4040819b820629820cbc7d70a52149c3048d1e831f00ac4228bdf1ff504c672b8cca813b167c261807509ce3954275895f14e1026e39792490f8502060408801247620340154081805618f404086f524b600aa040c09b01022a8204dc02b16aa298a040c08100ea026c5568075004a00ac04a8067153a0544554409b8cf21b8c10240818056139c0088b8d09ce01d41bb940680eb00ac40081970a9e01d203cc9fb004101d66338a9280c707bc0f882712d1100ae040802b061100ce5e28142805701e4040807500c600cc00980250fe2130c0cd85a50262026c5e290590e9200ac59389bd2cd2057cb6082fd052225d44b78e55113a22e427686710ce60b4408c81150196216c448402b8336126c03c819b0066004c012806300ea04c404d8bc50fe200ac14d905f0a82130c2d2880103ee18ec0c0809d262e252417b80c91a0e200a04dc079006600ac098809b0bbe020403a806309ce20040c7870d206d063e33d81431bfa063c6b687dd1bd606c429685250a821f7c67c8bcb105906c60308361036d063e33d801f03920a7435f41438cf6370c1178c351d7500ae03c807500c61ce43a48b29178a2a42013c02b004e13c2098c74900f214f46338a6120da2a3204dc07500f2018c04d874914e22f14530409b80ea026c14d819b0066004c0128131031e1d240a1418f8b4a20041ec81f71b15050e09880790a822b546338a8c826301d403c854101360a6c019819b00c6004c0128bc520da4a5426e805100d625c406681c9055e0bdc0988a8281771064698409b82be066c0408033002600943f884c30b4a026c6c58633093202ec4ba896f1caa232c48c84eb0ad23d143a48355108102ee0af80330026499c012409b8fe2130c48f891d1caa310c48584eb0f6a5b042b48375083206da03cc09b01020c240a1905f00ea02ec0cd803300260094040803d06121a3453e82f700f1050e04d8a60817b1bec555409b8176066c0198013004a1fc4040803d0136130c2d2855520da319cb608a8712ea25e472a8cc51b9602f205dc19b0066004c012806300ea020401e809b0612057c05d8103150e063c56b82fd026102ee2d288011a66063c9c6409b81020c2405d880100ea00cc14d803d00c6004c012819b0b4a139c04d8ad71b1604c448f82f70562032465d409b810202ec031809b2272139c4008033007a004c01287f10986066c2d281b10262362c4b98303123e24744d88d83197627e47228142836302ec541809b81760204400807500660a6c01e8013004a066c2d2810303ee026c18440bb810202ec0a3906d125d02f68a084ed13fa18d205dc0bb04de02041988a708177139c019801300ea28d438a81b110020a6c01e85d3004a066c83686fb0cf632b475882f903761cb403783ef1a9202ec091808d017906c603a8033053600f400980250336139c0d88715146a1e5c3ca801706720b0c83686fb0cf632b417c869f18c20d9409442c3806606c43cb8795002e0ce4273801300ea28d438a829b007a00940cd826f05f23ab416182b085f30b1c3f884c30b4a0bdc8dc8803088625d44b789791caa33144658dcb09da13ac2b4856d14d641cc807835511d90b0e287847902fe03e48e9426f89ce00cc0098075146a1c5414d80810aaa008463389e3019203341a88081100200cc163803d002600943f884c30336169427688f9182a395466088cb123a35f42b4856d271e1d3c80288ec836306c4836814684a318cc53584911aa2412a0d8c081125d061e41c82c11ce62f32040c033107233a40a38081006620e4666877f105605f45e68ccd08fe121441c877f105638ec398913b048e0f8a050d20b147e21ec4154081806620e46ce8e3b14c101d604088eb00e9020603a80630066004c01287f10986066c2d28aa9154e1d2455688390aba3484918836c80eb02044fd8a630042018c0198013004a066c5508aa91342) (ReplayFast.packedGroup 6 0x15142a4854d0c92064c310817f02a6053c2844193809e20ac41c817b8fbe0a241058a7e81f7372c63a8a6e81a72da42808a1308b61cb202ac0cf2d1205d411380d51dbe26ec65682a505de0b6c02a82f90a020cc48ef8ecd019e5a244dd868105b63b7c3028175044e0154198890307a6035428291d301a632b428091df08ba0a94395802f045a2ffc4df86210326123c0bf801480ab033cb448edf05b6181415282ef02ea26ec340969101aa32b41168549009e015415380a5230226441004055819e5a2476f82a501aa015417280c680ab151429980f1007a033cb448175005e009476f82db0c0a039c07d817b1062019c07887f100aa2be42a98cca85b7033c15282ef05ee5a2406a8edf02ea00bc012822d044e164c0ac85d1254e01bc07887f105b6005417380c704d6039c92687b91062019c298880285d31324ba7851485cf05d40679689044e174415280d51dbe0b9216dc0cf2d1205d411385d1054a0bbc0ac806f01aa3b7c04682db05cb2e6450d42db81aa0b6c06342a582ea033cb4489bb0d025a4439580d5195a3b7c017822d044e048c05b82e3025201bc158801704d6264417292a708c2117c28385490a9a0a92172c0cf2d1226ec34080d51dbe02dc0ba8227024601bc1358cad05c60ac44c8822d0252005cb48872b005e181424085090a8a152422e82a5809e0f4c2478621105620e41448201840229fa017c22d044e00bc99392d9002e121487d8a1105d6230a0bac0cf2d1205d40ec87d91c2e45520eccedf025e0bd20bac0cf2d1205d40ec82399dbe02dc17a41d983b205d4067968901aa1f6414d91550e6a0d8c280854d145640b434541d982ea033c11c968919421cbc8dc93030fb21a1c05b8a1a82eb07640ba823988b61cc20bac0cf03b246240ba41d9ad12035428285090a92256c64f41758e5e033c037953f2d1203543ec867b1d5608e40b7c6230bb1033e06782e705d205d476f816f01aa04bc05b89bb195a102411c81d91dda173ca1087ca83b3033c174816f01aa0b9c76f80b7137632b40ba84090472048c09781d92842025415285d8847312042848549193d076606782e905ce3b7c0b780d5025e02dc0ba84090e6210ec8a7845b0a1105be06782e71dbe0ba45e0868909aa08e424340cf83b205bc0678bc10d1208bc4b188812d1252246bf806d289e3b3415391350f4a29fc5e084d3003e2f4c0f386f118d60f3a16cc22f07c9033e0ec80cf1dbe1a1c17282d90a660cfc204873506c60da421a91ad21aa07ec5bb862685b3033c76f82e505b21a1c0b781d9004a0c7c19b8bff1dda3c9403387f710322604485880f0b261ccc20c89e70ad10cde0678edf05ca1a1c39980f1019e3b7c0b781d9063e0d8c21a81fb00ce0cdc4458593083200943f88aa113ce17d47069144866f153453141fb86720cdc00a40cf81aa05bc0ec91550f4627540fd872b05e60eec0678ecd08761214666840287773b8c40283ba83f703543d1816f03f63bb41eb88390807479c07843d783f60ce41eb80d522aa05bc2e283bb0806031c6b880fa880713ec3f243bb8c0a298a0fdc3d7019e22942e881fb101d033e06a87a302de07643118a6322aa03540678605018e103c0bc831d07750f5e06a89d50d0245540b781d9063e1d7c393840905e60ce4a9982f700ce0a9c07883d70a8a08d21ebc025154a16642ed42db81aa09ac07d854d1ad61812135c53317a905be0ec8025014a03c43f8829b1dbe0c7c13587d7097e03542698a2912c646e4201875f26de09cc204808d02de0ce40338817130626046c1890b07ca34c4156841908b2115c16d803d0ad2166450f8749163e027c1eb870f0a92420c20642db8a8a196a135c29b1dbe2f04b398b99018e05e413584090e620b6c158440989724482135c72b1b1a46e422d84590a110766009802f068607641358d8d237210c494f41d989aa2f040ec802f00260c7ca1083432242150c67f858f08721e8c4ea86050d021024311c545046a48ea204c4d51782076401780130c46102448145438026019c26a8bc103b203c43f685930b664b64b4789d50a861a0417b88031e4625bc2bb8c11103200f4299852508120182314c0290c3b051c078431d82b20c72302c0d50a9a19622cec8950c9d15ee22d8a128aa7260c662914114d514c64ba8cc5229a29aa128c25114d501c6340878f00e114be1d1816c89fb2c0457c8afb15c61a6448b8ace89e716543fb8f810eca1d6c56744e981de57c2271c3b311b909462ca917f1306261c72a8cc51b9634a41ba825089bb14045c28508895b057c563447380ce2d3220dc421083627821d6c3ad0a6218ea235c6b30d89114e3f7869b2021111eb588c3a840b1dfc41a820510550fce28986b087c71a1c396439187221cb20bbce65068a05dc0a588b287bb1234a9986268787089c63943998396390a156d1b9072e1a940e482ad143902be33580ae866303543148330872308b41138605002e10ac94089c887131d4c359436d89d613cc0648f9309d10d562a583c30f11020e0e7808318ad067637f819c804b0094589433181aa1404282839101a601ba17cc0d52b5107662de82f922aa223201dc4f703b213f401d43239bd60ea218bc2c111550a7e4ac829e85f316f4423429f88721a046b98ea323e60d8414f80168587152c256429d8ff6227410842718ffe)) (q (ReplayFast.packedGroup 6 0x15a420c8081019a02744f1915f00ae57c204ed06d09b257c2040c01501ea03bc0128055124e03c401e87f10056017c17b880312de232c2b4841912ea331453480490d0e59cc1b2808115d241b462495f0810300ac01e8a6909b21cb4af8877f0e92038a02fc01500aa03c401580f514d228d414d932f05620334343967306ca0dbc024805501e200ac00a80f50ba65604396806f0f2a1dfc2318aef09761d248368ae880930154078802b002a26b407a80250fe2249c38a82c700ce326c665898313023314621890b10060bdc1818305153e0a6c02480ef146a2b8c2b685690222112453482ef1be2193c1a1889511ce0ac40ae80cd02360d44074842508de146a024c05501e200ac00a80f5124e00943f880671936332c4c08c43153e200c17b805f013e0204024908b14d1012600a80f50091020614d81a50285017e078802b109636745344055802a017c02a8067010202941538069154a1e8454f40559066171402a8cdf10590206052801501ea01e202fc0a5002a03d402f8079954a00942ca8a9e80bf017c00a80f5014a0a9c012806919ae201c41980670fee332c035c9871b960c2469c8aa480d3029453f405f802a03d42ef8f2511c220cc41680558f2a07ea017ca631b7229fa00ac0cf00aa1d7c00a84bf09aa009406a8345022200bc02f8eed00ce418c69887f7133a1064819898080bf033c00a80d509aa0274017806b01e200f400a84d5004a1fc406780d5068a04440bb84bf00aa1d7c02f882d00ce23c44c0890b017615ca02fc0cf002a03547328307005e01ac078803d09aa00943f88345029622cc046811105b2135c3ed84bf0fae34c415684190ae6244466280690a92153427a87df079e2524159805f0d9e17a45354069819e005406a834509aa34c4732814b116602348a787d705b20ab402a850b01b61f9c3d886a2805f033c00a80d5068a1354732814b116605ac16c81770a8a2ffc32d809d2372115c698401580d601543af80cf1782005401791550f46275409180b7025e04a439384b905da01a403c8bff254e54fc31140798b260bdc0338f2500f2173c2c380f080f34c0c2ec406980aa2f0400a802f02521e0c3d1860500d202940724069978200bc3028015016e27542408549009e01ac0978055025212e42a2850906ea009403387f7019e455439382ed0d021e0c3d1875f25a648ec77187df133a29cc13f89831f562ab47288a8b150e3804541402f802a033c76f868705d61ccc1b1802f231240aa017c0151dbe0bac343873306c610bc20c8bc1005e0a6c088806909ba009403580550ebe164c2ec8eed00ce3c943fb856f23662052034c0151dbe0bac343873306c60a6c2a28507010228aa00ac0cf00aa063476f8bc100d201e407d85070a1203642a2854d0029036606c8ee281f70e2c0b7806e802b1524017802501e21fc4035803d0d0e192476f829b00aa1d7c067859309f217642078ba9085e578451c83a309160f543c78067002a060440a8983130e33146e58e9f0c6a2be207cc5050a0e0e2c2ec40799782033c02a818d005e00940348edf05360a3c343835100d628ac2a6808101f203c401e80fb021e089c394806f08860e2c51c85011752164c09d877f00f104ee1d1875f00ce132407887f111e2260c4c08587198a22744858245154e146c2b6866d07c203a409d89e0821f1a1c178873317c60d8c280402f805e2e1a07dc06b1dbe0a6c55040f99dc6224c06cc8051cce1742040cedf17fe153414d8a7f01be3b5491d4069819e01540c68edf053601a406c8a62802b03c401e80250fe21d7c033862102fe1e0c00a8791102a29cc9c784ab1a8901a60678055031a01a41b1872923121422034c069019e01540c68edf05361a1c03587332bc20b7c04085490a9a013c07c84d909721dfc3ca83d51ebe1ecc4c884f902b605c40bd882c81f301ac0678055031a1a1c040854d0c9215145e08733005e009476f82df2bc21d7c03386211e4a03e4407815b01e2060447880fb130d03e627c8153147205fc245801481032f040678055031a1a1c399802f004a01a476f829b00d61d7c507850501020e1c2c985d1254e054c078803d0fe203e408780670c4205fc3c1881529ae0ffc6a2410f829e03c207ccedf053603c4343806b00aa18fc07c808d021e053e3bf91e6821f1f943f3810f0f620144378948a80d7015406784d31782053c0358123031901ae2698533141e01a40358687070e0e3c1b1836103e6578429485250a4603649a2865f01e61234313414f89a62f0402a80cf029e01bc135817302ea06368aa8da313a905d62698bc1029e01bc135817300aa1d7c76f8687071610bc14d91ad14720f1c5d495e1253e28ac2e892a707460ef41e58017004a03c407987f117b2177c66f806707ba20548458983031a360c5538c87155105ce05b8edf0d0e10bcb32414f89a62f0429980cf044e053c2808c1b047205be3ec915506c656020a7c0cf09a614cc0a7830d044e01b40b790db0fb24554ac08b8706d217645bb852482df033c2698533029e0c34183822700da2f041708cad03b205ba0a7c22705da0bc43ec91552b022e1c1b4817280ab5a2406a8175044e01543ec9155029e14cc3968b69085e283c037414f82ea0154175915505361f640679689005e08b411380d50e5a2da45d4842f086a214c0378015141e) (q (ReplayFast.packedGroup 6 0x2bc014866514e21b8c25e40c1813e030406c801300ce024426a8015181a00c404b815f03321a043ee8f291bd6261c6e58a7701be164c2de8d8b10962cf453340df88721354817829e8183036400a8c0d012208dc06080ff005237e407840d9981a027c06c823714c1036601284c9002a3034018809702be036498d883300ce307c4c18981130a261c662890b12ae372c53b8a711e8a266406f8a671f2a0eac2c188fa81bf30346e98a6081b3036460680df00ae298206fc025006203c42cc801502be1ffc04b8ab700cd03666068a75013e0c2439c80f127f21b8c33c84f70c821f7435d8deb05560e3c67140cf8dc6168205dc4d30a661a0416e8866814b024415380550a7a366a050c091029a14cc5ee40958d020a9c400875f02da01d46e64031812200540af8a6f014a20041538309012a457c05d80a10de2076c41980670ff20c94018898316f604843af816d0d0201d43964031814a0244537809522be028410380cf04522c6405d8af903b620cc5da8ae70de20a9c4dc8e55198a2e2469484ef0d02099c2c981450062010c3ee8a3b1bd62a92018c067002a057c792900f0b5200c426640cf8122025405080051549028604880bb15f20294537809522be2b4c1538309002a057c58d80a10db60ebc03387f9064a3ec4a46902113062c746c1870f0dfa39746fe40bb812a0294153809114de00540af8db9029a36746a58b1b00222b9c4198b19004a168c033866709863ec47ac8b7a817303f439089d3109d02960488a8b012229bc078802b15ce3974323906b061102860488a6f0d5220cc050890512662a2c6b88e2522be071c38785df1a990286419809115f2305404a8d711c4a457c573822912c902560488a8a80ab0a9c078802b00aa2a12048c49f00560254033801502be024419280a5153e028404f88131d21028624f802b012a019c0088aeb004a02e429c854f15c6028456640b9893e00ac40080df1daa37b2052c49f00562a14048c545046a0242050c3af010d024605080a50a8a127c4008dd31daa02449c740a58142151400a8dd31daa2d8400a815f093e0254033854501423b548888dd3004a0c948a28983198a20046a280871c96415ca1340a194fe21c424f90670611015653080fd14fd00ce0198055006601045438013002a028433d86fd08da1a7cbbb914f090a1b7a050c033008229ac6b88833271d010604a8013002a134c2998041029a0284481840f014a02740ab84ff0bb2270422d8ee517321a1c94c40a58dfa3102050c14d1cba147a019c0331b4a0284078966f01e24fdc5e29406814314cc1538dad0c3900ce5438e3b15fe2c040198079802a20cc18b4041802a134c29980790cf601047798a0f0a0e1a940d5823d183a02e203cc05500d71c346204055812a005466688390efe02840c34049835225aa00ac0490d1a0054067805480d31fac347405580921a3400a806b27ed0126024805508e602ec00a8069054e03c40a3806900aa361c2394069814a01542398069002a3bb4078830100aa11cc0528eed01e201e402480d91cba271c0278dc114c5036602a84730026009404a80a51dda03c403c8069007a0054bb385990612218cb8340a580aa11cc06c802b01e20294553802b01e202944198d2b14fd036606c8aef19a200540198aec81b3015423982a7107203c40158ae91c4a2a1205dc131164d015606c80bb01e2029424f8a9f154a015453f40d98176127c07880a5002a0a9c4088069009251d44e38aa681770c9c05d8983198a03640718015028e298c72e8a7e81c70c9c05d8983198a036400a8147138e0c9c05d8983198a036400a81470e4201240278dc114c1036600a8147005601a402480f501de265c7fb95f0817700ac408804900d2005426f9547102e54f4665936507da00f2034c01500d2033c06c801501763e8206cc06901b203c40528aa6817702ec0a680f101b301a403c40bb817601a400a940900d20054067c2a70c3902ee034802b01e20054153806b814a4fca034cd4b00d601a407880b780562a12035c06b1cba1c8453f406b8a6601ac269838f0a0e283c33e9673145501ae2698e5f09a601ac8e985330a0e4554b208c4080d714cc269804917b214a424489c707a1012603580b70cf201243718bf318920e3c05d91551de502ee33c88d8816f02dc00a814701e20a9c9f940b780920294078809f00d62fb400a8efe80d7012400a806b014a08dc30e409d8a66134c135850707360d840f940818ffa18ca03cc015028d01ae13c804880bf22743348a748093012401580f1093e017c4198d2d009200ac03480f080bf012401580f100d2019c00a8049005603c415381b3014a127c07a84df00be352c4ce8f2500f201aa02fc049005603c400a82a7093e2e2402ac0f5005603c415380a5093e005426f81b3064e205c01285950bca01aa024c04919a203c2024c01515da1ce4577809f153d00ce39c80f0802b00cc24f802b002a2a14024867b0066127c015801513150126019849f0056249400a804912fe37b2024c033093e00ac00a8a848067020400a805501e200ac024805f0aba2bbc04e80331b110276040804900be1a043c7870a8103005402a80f100562a7a02fc05501e200ac00a8a9f002a0154078802b01ea03bc493803d14d2012401287f1053628d402f82f7100625d44b78cc51196) (ReplayFast.packedGroup 6 0x27e4f285951b1634cc3338ad480e3036c6b889490fd203548bd404d804a03bc026405f8062019c0028ac3004a17948af809101e22f7401585410a9a13a2022c04501e10136048803100ce179400a815f0ff20084a0284fd13063314af896e70b2a2d6c6994045924e48e2021c043002a057c03387f90122001402280f1007a332c4c08c43009a39c407e8011124e313a026c0050122212c9904045802a2dd4002804302be019c3fc809100620a9c05c8021291a00444c18987004a03bc7928e551b9616a454288b10b2a362c5f58d470c6a2a0c07380c9030215540844043802a057c03387f90122001401890511b3a1504052884b16ea1c3405c8291002200942f28ccb130222ec4858a850b2a130c2b485a908321994a45872d0e661234726820d19b6349c16740058062005402f82a7000a010c3af81b30d0202bc378804d0dc63674419804516ea019c01285a30bca3cb44c088bb0e5e00540af8291041a1d9c66d82cf26fa0bdc0e1404d80be001402180af0de21d7c15381b30d02412405f804d013e01c4419805f000a010c057875f054e06cc3409049017e0134378809f008a0094018801502be019c2f28a850b2a291c04040af8ebe0a9c0d98681209220040b682a30d9637ac10e821a808700140218d4b019d027650085970add01362698533054e013450c809d13be0f2c042404380be0a9c0218308813f017c1538308808b237c0144043800a017c018801502be01140218d9d13a636e4419806716f6260c4c089871caa242c6e5809511be009454285950bca1fe42618d8b217616a40138f4515aa04643554095805227dc2ab80250b2a27ba021c043016a017c0218029004a0014153804d008a00c400a815f03b620cc0338b7b0bca261c6e5808100af16545344043800a017c153804d009e0114018801502be1a0402186f1036a015c13387dd00ce4d446f58b7b03ba0f2c5ac8983130e22d46e58a69249e039c2968c330bbe00942ca80808087001402f82a7009a0114018801502be237c01280711066019c2f28a850b2a010a038c00511be009401892c116d62a12022c00500be0a9c0a6853309a63034026804501761a043ee89df0d86030a022c05f000a053460680b480872dec4c38dcb010100160228a87008a2f1c022807115c6017c0ed883300ce1bc401882a71602024400a815f159e0a2c24d800515f622241c086dd0d02099c04a84fd004a010c4ed8deb1036164c51d40958d021bc414581db1066019c00a815f0bbe3c9c4ed8deb012a35cc5bd8593100a260c4958e5506d901c6022807080bf0114078802b00be2b8c038cc0d14d5017e02f80710de20144371809f01e200ac04880af0c3603066c48020815f1614038c0f1005641446208a6880bf1bbc6c789d314d601160188091002a057c0608045004a017c07889270056027c5778c4f12f2372c6ad8dbd1599017e28680c1012202bc02f86e30cf2342c3f38559096e0c4c53e96fc80bf0a9c18480c1015e29a406080d90dde1f9c1ec850d054e200400a815f008a00943ff80ef0062025c354859500e2017c1fc87e302da20cc0338357229a2fbc1f080e9130216a4647890b03d501c60578a7080bf011401280310b2a1bbc28680c1015e00540af87ff01de025c06f8473106601c440482f70522017c4cc8a750642084206fc0310b2a1bbc1538801012e14341ab82510a5e144206cc50d018202440578045004a00c404b855922222a142ca80810376247a057c0af0f8a076c060809113a60a9c0108045004a00c404b801502be037c06c891b18224114071836708e5037e05787c503b60a9c01089d3018201140128031012200540af818101c6037c1b38a2681c727dc2ab849b1e062a3206fc0af0fca076c06080910a1a274c1538021008a00940188097002a057c40383670b26019c40d8f2917d646dc4c180e71caa3e6472d40af8182024428689d3054e008402280ef004a00c404b801502be20cc0338b751e5216a40438beb1302261c332835b0746039c1f080e901d622ec6e580d90302037c0578ed108ca0d2406b84990b2e459a06bc2910ffe360416781a310b2220c1078836815f274c02280251066019c06080910a1a00545ba8beb01ce00c404b82a70042057c79489871b9603640c080df130222ec04383a301de16a4332833d0c42035c1f380af0fb9037e378834081af060400a815f10161b243c8919b02fe04441a48d80815f00546f580af22221bc413386cf16b2035c082817f03ea007418982b681b318e431a8595236d035e06b8101003a05fa057c9d300a2264c3ef810b021a0aa473d40458182004c04f80af0042024402280f1109600ac3e28d88808b00c404b801300ce00540af80911e52261c6e58983198a3954060850d015e274c04f80292a0e269406c84bf18ee04d427085110a2a0e741d180e717a6014402287df20a6023425d9612808b31dc5e98029026a1f6c34089d30122202c67a86c917f61e44022955e81b300a4340950713a6027c50c87dd1bd610e406c80df04ce28ec2c98ba5100a552c7cc93ae81bf14344c9865707462b6482585932a95036601484390d021b02057c013013e019c0188097002a057c7948a77130e372c4c088bb1306331472a80c10026019c2b18031012e00540af8a69005631442608fcb2326464407885a901d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2272019c0450a1a0074048802f0d5200cc013814d109630fa017c005005e2aa2022c00514fe07f4531403d800a007455080910ad6004c012803d01e220cc6b88a6280870ebc26488fc8073220c04e401d800a0074013864714c5009e0028a7e803b0a9c006c0f100562a7c002c031012200540af8005003a00341538e7101e2009c0158011124e2bac5668c4f004a25d4662915d15c6422c02a400d803a0014021906d001a213c01c400d803a0014021915f20da4c840068b5f006200540af8011004a011401584c301e220cc7408066808b0074021906d001a27dc0104043801a06cc00e8021000a00c4048802700220094021859515d62b34a2f86db008a414454286fd13ed011656680ef15c63ccc7194043800a009c0088025001a06cc00e802109be00c4048801502be010c82887e3008a03bc01580f11066019c0268f2517de06c4192881b09e61a347c0898313023e2424c83e1159e39543e48b9d1a520a5c14c84e28087009c006804301e200ac744404380862a0c00280430e1a009c0088025001a007401084df006201440278d9d1066384c0334051803a00140488167027e019a027c027000a0044048801d004201140188043004a25cc54340438dfa00740108031008600340138005002200949fb81b3002a057c02780670bca34044c38dcb0129013e00280270022009400e8021001a00c4048883302ce367402289732725010e006801d0aae0082013c01d0122186c6aa854d01b62d5c02881ff129201c403482b701aa37ac6b380f8803b001400e8a610086017c0278079004e05343744027801a017c027940914c2003402f804f000a007401385df008601e401580f11066238496788092e1e09cc68b402794c2001400e804300be013c03c800d27ee20cc79f8031001a007402f81b3009e2984002804300f206649fb88330fc61b54a0487e51c7a02240378443004a137c00a815f16ca0c24261849b1b16247c48e89211caa242c4ab80271a7642ec2b48f450f5e2ca408b841f04f501e6050805680bf010c5308005012200540af82a71c76294c1e480f100ce04ac008802b193648e2027ca61003a013c69f404394c20074006800500be03c415380790085017e0028a61003a013c6e0800d028d01060098024803b29844e1800d0082009400e802b01e20a9c0d984c3000a2d7c26f801502be0a4444e898300be3a144198b7b00cd017e00e800d005603c41538ef480830034314401d94c2374c534400d800a00740088081001a010402f8025012200540af8a6914c2130c6fb8e851066019c79285a914e2199c5394081802a057c1488005003a004401287ff001a0244035800d033501ae012853714e5015e00880250062015c0188011004a019c2f28091002a057c3ff806b280a260c4c38e551b9602045d9406b95de46dc40d405f802a02f2020c0f1005629a200ec01d1ba6010200ec00d000a0074153805f029a02fc035405f803a4c6c41982a7001a0104021c01502be019c3fc804f000a02446e08b7514ce52344c18a7714e61d944f6403d806216644318308803b007400680411c4a2d9c072401d81220074425803d0142015201ec00d14d600540af80f10fe600740338005012200f4006804f0082370466589871b96260445d8c43130600c41928a670522125c81a901f13321acc5398cc5075e102c28c87770ef203ac42b4041801a298200ec839000a024400e80430a660102021c0150fce010c38681cb0382035402f85070a0a4214230951680bf0aac5d340438026005433d81c90d3a5ddc06a857b0a01010641c8013004a00343ef80410cf607240e8869f1b7e0ea2020c0f1012200f40188599002a057c3f996c112f2372c0408308803b03c40188013004a166441c801502be1fcc00680050122007429987df007a11b4b60897512f233146e5808114d62cd470a8ada803b004c006800501220054021850f01ba017c15780410fb21f6c6f58649003a034c11d84b880bf0374009801528960aa418d8edf0496220404240438cc60acc15b87db00bd00360488015001a010c30d8d550a9a036c3908d71106600e402881ff12920adc06a805fa8962b2201cc0db0a9a3554048861b002a00e420390ed05664b142854043801a00140218e7120da457c0109321106603c40158d88808700540af800d002600943ff80050062024402182a7106600846ce825b100e03bc2c9804500be025c7a68acf11620e04603955680bf00340218833100e164c3f186d50122367400980ef04b600141538021002a057c01287ff0062059c27e886313522b54333805f1c620ed41d98169052224cc174851312b9017e048800d10660a9c6ce8021002a1d7c5108d4d1cf2023c19d404595d63ccc6754043802a057c0098025000a00c404880f1124e00ac5758acd189e25d4662915d15c641442a080b70e063b54060400d8062024400a815f00ce0034836872106ee00942f28045001a19ec3168721150a00540af8031000a019c006906d0e4219ec3168377054e00843fc80250bca50144c38dcb0b2a3fca006c01502be019c3fc80910e2a001401880431586457c01285e51996260c4c08985130e33146c1890b12ae372c02f82a7004201c402690510daa027c2d484cf09a2130c7628ebf1d8e26b4200876511c639ac72382410e96217400682d50139) (ReplayFast.packedGroup 6 0x110c218864f2b622cdc7fc806b1306260443c8e55188606dc89f406b866a09743e7405f8b4a3574401404f800a16944e68aaf060659f418f8819173a260c4c38e551b9644fc228863307b611a4235401f802611cc3d485ac8027001438a87a90026009402f806b00e200cc0278079003e249c04089cd16422d2c5968b3716062814578809f1ade02543a98375012e34a204fc0050026249c01980250f5227345908b4b165a2cdc5818a0515e21d4c04a8d6f15ba1c1404b93cb06fa027c48f891d198a242c5fa875513ea01a204fc005139a18cc2488a7910ea012c482883f0821025e47c8c15198224745fa86330eaa11aa047c5690ae20594923401f809e01e4038806b00be1dfc04b80050d0e1cb421a8419003e00cc009802516962cb459b8b0300d2023c790866709922444466804d19e622744bc828f13e5025e0338013004a01ac038804f00f201fc04080051bd600cc5a58b031e4229e40028b2106aa43b456e82f71d1e457204ac305030a36ba03ecf2f099202c4802889f119a15b203cc005155e0014009806b00e22d2c790805f165a020402780330efe009403c8ac7189e0bf44ba896f1caa22e403e8add1a762bc41b58321059e29e41068c9f275901f60028b4b1e4200cc03e835514f101f60028ac7189e25bc59b866715e2130c5054079800a0204038806b0efe004cb448b8f2d2635b403c85df106233cc03e8add078249bc25487b7012a14b42e9848f0322474cb07842b00de46e40ad407d800a1dfc02796891ada004c035807116963c8459b805f165a27340408033004a01f41828303013e2bc42618753012d027e00280711696004c012803300be01ac0408b2d1e421dfcb448d6d00fa0bdc14d8edf17320ac203ec0050536200c4ba8e55013e005203cc0050efe5a246b6829b03ee004c035807116963c840278b3700be2cb40408033004a1ea403c883119e6005404a8add00fa200c4ba8e55013f34ec5788021276501f617b8305060643b43a98005139a1d8c232866716422bc4261809708d618cc03e891e812f199c36c97631a1a0a4c4724095878214fc29240798026009451f8079045a447c17b87310222200c20c8a430add0226b5880148103001454a404f8efe0224b449163009e2e3c9ad80950101013e3bf80892d121a048b184d9009e01d485380958dda07b48f840918b3a046a027c0050112458c3bf968909b21a04038806b0026313451986eb1e0a132c1df8cf3229e4a0c8aa804f106231c4766845712c236840b881f907520fa42ad80cd1cf901d603a86c8811313643bf86810e5e004c0448fe304d206bc036928318523ee2047c00500262d2c5638f2100d2290c6274089800a1a048918a9481031a048b18cb7002d01e651f88251d0d01c66a18835100e01c4102877f0026056418a824f049609bc397868719e21cc2038c835040a1dfc6598809100e4394415845b252101ae002877f00be20f403c806b06fe311403f8a8100e223d454a407f800a2cda03cc83d06e101ae002806b0efe20f459b86811ba24834308406b800a1dfc41e860b00be1aa40358cf306e201c42598a9514f201de382804b0aa24702038c60b000a004c012803306d62c0c56e8b2d09920ebc36c8667121a01fa035c77f107a183c4144067800a2aba02fc00500be1dfc1dc867b0e5a004c1bf89af0cf61a841c98e4880bf001453c8005139a19ec3bf872d08320ee434680130e2a1ea402f82c3127a2bc4033807100d600cc5a580691222233472a8979036e4f2a038c77f0cf61cb402f86f7002601c2033c6f70026019c038c45708f60fbc21d40678a7e1f041308247050e012c20a84170782453a02fc67b0efe1cb4928806b00be001456e8419002600945818a050992019c59b8d09146201a2035c3b90efe20d49e74069800a004c0128b03099228140198b4b1e4215a2033c9350dc201d202fc0050cf61dfc3969251002601dc41a8b4b1e42017c51f8427135e1f0202fc67b0efe1cb4418805f2d0612b419c9689002e35b421a84832d6214b202fc0050efe20c45de8b4b05fa0a4418f80330026009456e880312ea25bc72a88b9059e08341dc8b2d193e34ec57893ad155d015e1c3837280ab0014a244051800a42da027d155035900ce0028033004a1fc45a5404d87221cba022c79f129d00f663b817d02f21644b4d80c68067004c01887ed08e500c60028b4a805f312c8218687025d00ae3fb8572805300144e68ac7167e046408a841a804f0c1c10f8d8c80434eb423090ed1a1e4ec48dc92c4803b395440785931a5100560028a7880230c2c328400d87be165433382e9121a227caab80eb057e24cc466838311c62e2c2af8568800b009c006801d000a00c4048801502be2ab42b58a630022457c5538a9d0dfa389472e849b153e00ac07888331bfa019c014881b0b2a0092008c005001a2a84048856b003a2ab40138031002a298c8af8a9d09361b740088067034e2f5c4c18987155239446e582070c722a7c1c083468023001400e8aad0062009c8af8a9d093600345508013004a3c0c54f8207007a2aa2006c00514fe352c0068021031e024400280152462057c019802f0d52004401287ff008a01aa006c0330019008600a815f006600bc3548011004a1ffc022800524620074018806700ae17940108ccb1306261c6e5809f1d1a)) (q (ReplayFast.packedGroup 6 0x1744124844480af12b400a80712842019c64a830b0536296c2578e62805700ac346805500e200a425680b100fa11cc05087430e8219a4055809d01421fd42f288151302242c20f807b095a02bc2b4856f00ae13440c2809080af028420f84650bca1fd440a86371302124c485893f011215a42b78723097e1324088820d00f203ec98181a305e61f648aa83bd00ad02ae01580ab00e104560c28183127502ae3468055005212b4058807d08e6179405087f50e8602bc04e8c79089d02762c98039992a019a015c0a100fa11cc3ba87730d1a01540388029095a1fd43a180b7016211cc2f280af1032261c6e58067192a164c2274029816201f423980ab00fa11cc19282c701621794346805501421fd43a187410cd202bc45d890b005600e438f81d90052164c2b2880f05ee0b4a01cc07d08e60c9405885e5015e02843a08743005620744c1893f121622ec34680550fea06ec3348723038e085410b85930b3600e404e880f0d660d4408b82cb0592215c03381c308ca4394044819b0e4900ae48588bb0bca1fd43b987750e321c5c08a859b0d66215c08b802b0fa60b5a014c56d005248fa0ecc7d30ace0b5a0e3c7230ad2085c2678038822b1fd43b987750e2e15bc08b81151275070e3a087430ec61acc33482cf05a21c7c10a8217022e220c439885706f20e941af40ab9302411203ec68d0376015441a807d01c601c203ec0b10082165434684c301421fec02a81bb106a1d0c3a08669015e02ac3af878d0f0a1e2c03e807f002e01e430f81f7228612b4069831f121a555c3ea889d2ec624cc348837d118224446438e6b08ea220c50a88d6815720d405585df105102ae05880410b2a130c41a87430e8219a405780ab00f217144158e79095a0cec0e18ce5123a3e5a055c1c700cd01f605880410b2a1a3405081bb0e861d04334850d01ba1e343c5801700fa010426480a10ff602bc60a890b121a070c6a384eb21760a3c25680ab059a04440ca85dc80fb1a340dd878d0f16005c05880410b2a132405087fb0e8619a428680dd015e241448e807d03b21a44694955711f20a3c46585692176044401485dd032a464420d4029895a0a5c01441d98f0a01fc020850d01ba241474e83b3099214545fa89330ebe19a405783f2838f010426488350e861d04334850d01ba02c405793a3100e2024038859305ee0c2c25681c3123a2084069827083871fec48581c3084215a20e1c90b121a42ec14b888283731e6449a847d037106ee050809f0e6e013a0dcc8130dc2342c25141b78896060c318862f10ae15a44748b2a836b242c3fd86770f920a5420d808e8367167c2618d348363130c4cd912c811f1f4c04740958b560252026d689009904c627b8130825304a41aa41ad8ac6175200dc563003506ae2b188b28267158c09941a78ac613920d1c563087d066e2b18440804b163c01241998b1200920c9c58b00490646ae28024825f04bc012418f8aee00920c6c5bb0049061e2df802482fb170c012417b8afe00920bcc5790049049e0938024825b04b401241778b7a00920bac42d004905ce2e0802482e3185c012416f8c0e00920b6c603004905ae300802482d316e401241678b6e00920b0c5b50049057e2d9802482b710dc01241598c2600920abc4390049054e2188024829f31dc012414d89b600920a4c4d50049050e40080331005050636b8694811f1f34047413f8b3e11c209dc59902c104de2618140826b1be42f641318c821aea095c44b093904a62a88756824b1fdc19541238aa210a2036c06d1cc104863758148821f19fc48041098cf612f2081c68326f904063408d7681ff1a0461240fd8f0a186207dc5cf20e103e633f81b881eb267c01940f18b1a0092077c59100490016002900c81cb00140f840e3800a090a06fc00503bd03760028a0481b3001432140d5800a282a069c00506d50346002856080a7001402940cf800a0d32061c005207503060028e40817f0014a1b40bd800a1012016c005005902ee00283f4817300147e440b7800a546205ac00519f902c60028b20815f00144e640a5800a2132050c005167d027e0028b44812f00144244089800a2b7203cc005160501c60028af080bf0014388404f800a2cb201ec0050e2500be0028b52803f001400f8b2116962bc42d2801308e600cc02785df0bca009426d802f0ebe1e0ca1b812d0b22162c2188729125249cc557402f800a00cc0098b2116962bc400f804f08e6179401284db0be217bc2ef85a5139a00bc4ba896f1caa22e401e8ac7286e0c9417e806700e204442c8858b00be10c4494819500de04dc03c885704b20dac1674079912e21b408e80a909d901c60028ac706d60b4202fc4db0b2230ac2c584311bd624a403780d10112049201ec0712d1232fc02f803d12520c74615915505dd00f665f805f12520c746159155007901c626d829b02061294494805f0b2210c4b3e91b90079017eb47812e807b312c6f88c2b007a005a017c0051642004c23985e5004a177c00f8b4b15e216944e68033189e200c55784ad06060a6c08184a5051a24a45968753116e09540178017216a04b41fd803c809f004c2398ccb000a2bc42d28981130e310c6e58803069218d200fc00516422d2c57885a5002611cc4e680330e2a1ea45818a050982025491c84ad003e009402f8303009e) (ReplayFast.packedGroup 6 0x4c0c20c83ef08ae1c8c8aa87c1041a09cc17a40a982f21af4097409d8df2334c04e8127025e19f41f7869f026a11840cc409d8df2064c077817d02e60fbc21e97310bd601ba02cc0070022016c0408039000a01fc03880a1095a0cb433787f51022013c05880af013a2dec40089831302262433a889d117624fc89788690152016417b824505f6203c404806702fa05cc05281cf00de1ea41268155041a3f1202cc32d0fea36041678059042a08fc10b873b10b20bfc08985ef092a18da02cc4c7059e0b4410a823f042e217c42c88af128e226413e875d069e01640c1811c815320042c984550b4e201c40780a505ee1ea4167823f02a9027601885a5017d00e6050807f007201c2047c807101205cc981408b80f20374b2440698942019a02dc007009e00a600a806709420202008c01500b601c414787cd000e013c05080d305260a5403384a101b6004401880510e8e1d141618089005211cc04b808b275a01a2045c39720d21a740e8847680d302c4057807901ba32d404a89830ec6331483a88588053022401880b1015e0104045807901ba02543b1841b10b200a4034408b81b63bcc229901680fb019c0ce808080b71f4414787cd000e013c05880a1015e016c03e8473011600c4047859308aa16542d3814d101e201c32e80a500fe00143d48155016e08fc17b814d22a6260445d893f0e461064012811105a612b41858066811f001c045803100fa11cc02d828f0f9a013c05880a1016e023c47c8c1122a6206403f85e5029a1972047c0672ee20c2c069408b80fa016c00380511002025c05885a508e60a3c02780670116001405b85db01020bdc0d2408b902619e43708fbf1a1632dc0e488a10b923e4203ec0d3000e02c403e8067008202bc0508595051e013c1638293052a022c89580c925720202045c7470f9a23e472a88cb12ea28bc503841b112a023a03ec007009e00c4033828f01a60c2c0d2808080b71f4c058807901ba016c239807d198a0aec28a407d808216543e987cd0142244448f856d0ad24644410842101a602cc05782c70e35016e02d8067000e01e43e680b110de204401880dd00f21f4c3e680b101a6325403e85931c5a459a03eccc50a2211a472a8c951862164c05284eb138a1ea45f3812a80d7304462e806a80b7037403c87cd0162028405787390e8e1d1404a805b0ede1d8c47b88910b4a1f3404a80af052a00040658d47198630541d383b1123a55aa014ca3120e9009e3e987cd0bca387c40a400780ce001c256868d00aa32542c9830b014201f40148027016e139c14782af0562097c04580a308f202740378173026606ac06640a39b1a37c4024409d852a0a4c14782b1055e11cc3fa80b1015e09240e28d25019a09541a888552f1a0cd463188568117022c0248444804f01f405b8029013a130403c807d08e6009c002807f000e12b405087f50d1a01543a18741016202a42f7881f1306260445a8d83127e02ac05182c518d21b6407383a30112020400a80670a7e012c0868c95129a43c429540ab88e602c42f784c5098e001403f80a10fea02bc0f0885f10b2193c45485a721ae2e7c23381850c6d02a62608079098a131c33480390fea1d0c05880af015217c440f8981127e02ac0f08859037d02ae3fa80b10be2207c4c188b502ba028c16286d901ce022404080150a7e012c82940a9807202bc43b9525098213143fa87410cd231a469b86d90d260edc46b88db11d221b43cf842304262e7c43e8944813b01f4239802700fe02843fa8669113a260c05b9152807302c42f284c31ed5009e0038029014201f401380b1098611cc3fa86692162165426184730bca1fd43a187410cd202bc276889d122242ec09c876f1136130c3fa889d1222260c2b490bb0e2e02a408d8163103d009e01480a100fa11cc3fa87430e8219a405880af004e01e406e84c1113a247c4c18d6123221c2440a40278d1a015400384ad0052139c033814d192a0a6c50c87dd02fa05cc341806f025e01b401380cd13fe015c06840078d1a00a4050807d037601543a187410e6e001c0338473016217bc2f885e5007202843fa8669015e0c9404e807f000a454c4c18981113a19d445d893f098e02ac10a821700a502ae1678d1b05f6289204ec47301ba02c42f2814d0bde17c42ef868d013a37ac1e5852d01561e1c079801481570f2c76c86ed010102760a68a19064a139c05880af0fba1a0c04e80d10a5a0334063811103224d6c12a88570f9e045413a88af1b0222ec462832e813b05343ee86831432583c4ff819313c605f40b990e50c2a01ba003c0a10d1a015403e80290072001a048c0c904c9015e0b88159002d001e23987f50e861d043348057042e16a4003832d016202bc2618f291302261c45d8dcb059e0b5c17b880f0b260bfc31a4057865a015c3b987750e3216a405784c7098a217c42c864f02260bec7da40578fea02c4057923f103e217c4c3864f1b96464201cc2c701a500a6346805500e201f40dd802900721a3402b801500f7036c033405788e605dc40782f702920284284850500f612b4192805680f73ef422c90852946064cb3f8f170296341202bc1770292009406c811125da20ea01cc177007100ae050807f000a140c1fb40298d1a0154038807d005200ac02b8255002e01c4256801500ce3254185829b14b6))) (q (q (ReplayFast.packedGroup 6 0x1e4403a40a981521cb2055c72d24e202a60a9806e814700dc226403b8076360204ec609079a040429281e71ad9024607580e900a5022e33387651ed101d60ad872c80ab01d43964043800a053c01cc15b02da0662008c1530331002e2c989ab02cd0026306851d0cb5001e0a285b0800b05840b4806e8003019c01c8011000e0a6c02b8055000205840b491b900de07441574001800e004401c805700aa0104018829b016e028423987f5001201c40578001097e130403c816b0cba064c0cc807f000a454c4c189811b06310c5178a0710be0654735812f0daa0fba000c007002200e402b803100a2015414d800b0002032415a80ad03a20244051400b8142001c008803900ae00c43a3805100aa010414d80b708e60b1c0048071015e0bdc8dc84b10086022c6f18c0508c6002c03f8005029e05d44d185db025e0a4c2d782f50326281c63288a704aa0862045c041016e11cc0508459071a022c09781c901f25d947df81dd0daa01fc002897c81170a6c02082f5004a03c43eb814f18ca0724a404043a37212c40208473041a0b8c0058459004a03c43eb814f02de05b40e481af2875002e05087f51bc6118c03f8005083219bc4a191528003001c008803900ae00c40288055008202dc05084730fea002403880af008616bc219808b041a002c6f18c0500fe00140a7866f1346454c000898106a224fc054872308320092005c0a100ae00c4020808b053602dc04e80a91be23184a108c65001502a614d812f03920aba04ec04108e602bc1a8867d06ca0d8c1b08001184e00944d18767025a01fc37083a081170a6c02080b708e602bc176844505e65084087812f06a200044d1807f0dc2378c1b08aba8087001c008803900ae00c4028805505360104021808b05da11141799421021e0246093812f00de05d4258838d08c5022e0218007002200e402b803100a2015414d820d01163efc6f181a90146049c705812e811700e40208031016e028423987f5001201c4057808a8087001c008803900ae00c4028804100aa0a6c05b80a108e61fd40048071015e010c0e882531f7e0834045c07f000a19bc4d191530bb60a4c14a898313020c1472a893f140e13c439188e710a210746f4405782ce325201cc011001201c400380a1098600e401880570376027c1188473016e44644c18e5500ce32542c98c730b9607445d8906880af004401c803125de001a021c2470502349201cc081007211cc0a3804300ae0012021c14700ae00e400480710b3e130c00882c7014201fc2398747015e02dc2ed8e3f060a26045038895036900e6008805106fe001a008c067000e004402a884303750046256832101a623440048071000e0284057801100723efc03f866f01021be4613884319a61a9c3eb87d90cfa00c41ba82fd0086010441e82c10b3e130c14e80d5113a177c47c88bd105a20a427882d1018a0242021c03105fa028403f866f064211cc002915319f606c44c189810b2602e445d816b05a200ee0888192807312b419080d311a2002403880070142014404f80310a4211cc88c8983130222ec040881300fe19bc06f890d0172059c25f816b101e3f6c0c94011839e0202004c0670012020425080148017241c0784009800e015462a81ba800f001c0278009001602241ca8011002a152c363401194460202005c08b013a001c0278011007211cc02880310012028403f866f00821fec040800b0086134c0338641039e00ec280404389a60e3c03381310c4a0212005c3d900850026050808b00fe027404f803908e6010400880b100120224038849b0db6165426187610ff602bc06f9213123a254c1d6400987b200e423980070022010405087fb011601fc337809d013e1cf439d80ab0a1a02c403880df12661fec33784c3113a250444f88cd110e23e42ca8761015e555c27680a90bce178c0608009001610841a985710e461adc09c825706f503061ba804f070a233c46a83b71b56030403340a989861fec2b490bb084202a2055c0b100e21654261807f015e01e406e80b92aae0f7c4888887008642ec47c83d909da02a61c281391459010e06e8089008601e204ec0a1011601fc337803908e601043fd8011000e013c058808f013a00c42cc80a900f203742648887113e25bc45688cd189e44c48ae856d00ce12b417b808902220a6c0518c128153001c047808b09a6013c00a82c30a6a020437c939b19a65ac4b0d8446813b20d4071408f800e013c6518067014200e4239804101160044003804f016201c42ca84c300fe19bc3fd8081039e1a9c1ba95568117019c003804f1026020202dc8130cf21b847df80fd0f0a1a7c0e481ed126a06e413187c107d63e4201cc0810072001c02cc04f00af204c033403980b601c44088011000e013c05880a1015e01fc00280810072016404580570062025c02887470e8a169437c809d04aa0a0c3e3808f09220bdc2c391310bde25e408a8dd4813b02c40388811000a028403f808b009e00e402b803101561be42d280970f4e0a14119809d05ee02a2055c04f0df2334a04ec811013902a605b85da813b019c14d8d24811f1be43e387a70f7e09cc13682f105da049c3ec8cf70269015e0a6866f0fea204404780a50df2334c04e85df00ae04f41418981127e02a4055817d02e6201403781cd043e0932055c80f004a) (ReplayFast.packedGroup 6 0xcf415a8017019a474c287817e804f000c0038047011d00766f580cd0565000e00380a500020074001807f00ae011c038809f000e02c405780010e2a11cc027807300be1fdc2ca84c3102a022c4c18981004e02cc72a8d830282242c641899509e215a43a5874d033e010c09c835913b1017e00380a500bd01ce00380b1014a11cc2f2805e802305cc008405f80a6019a001c00700020294001801d801e019a001c0670d52015c027804700e2027c00380b100021c540528473100e03d40298593003a260c72a8ba30112005402f80030101017e03884c3016217944c0890b0ad242ec4c18e551746261c6e58cc5130a02bc03c8137018220840808e9f0c6a13ac599900504f60d740db8f3d113a0ca40d0401d800e02c423980a50002014c2f2917f1a0201e400e84ac80af019c000809f000e11cc3b2807f0d021d7c02380710162029440380f500a6164c26185e500ae34d44c0405780a6411461884ac80a72024403817321c9001e003884300cd008e376809a801304b40b78192800f00240038067002a020c0404009809e011c038809f08e600240dd800700ce0054040800300fe04ac01187650cce1fdc26180d31e822672021c7f70bee11bc2b4402385360c2c011401b8ee2006a01bc14d02d6149200dc3c522d5002623981bb000e011c004813300e201e425684c100362dec4c1804f008e034c0338015010222742a8804b0cca199c03f86f3006e1cbc3998319082635e40394037931a082410581cb1fc5006e03c804f013e00240dd80070ebe1d943b5876d00fe006c4c18681116a011c03884c1095a04cc06980150102227402586f30e5e19b4335898d012208240ee924e803706ec04f876500fe1a043af84ad064a001c8a2816700ce006c00a818b0101006e96180a88013019c01b804700e201e4260804f013e06ec02b801b0fee17d44c18d83001201fc64182b9011500de03381bb013e1d94004807e80470e64157401b80ae1fdc14d8817063e3aac72140098d02008a003c0670012027c239807f0eca00dc2568b7b130222ec4c18e55064a001c02380011bfa017c099801b00f201c409581cf09863f041ba9509139619ec399820d095a0bdc06982ce806f0004003867b00ce008e14d830b192a0f0c356401b813e01fc3b280890db601c405784c102a20ebc0218133095a008c1928b7b1a2a260cb7d8cc51b0619c428b800b8a261ad2004c001000e011c0048087001500260008007008e02dc038807908e60024005cdfd0dce0202004c043228a260c72a800b00cd001e05b8067009e002403f8667013e11cc3b28007008e01c4000801b0266205c4c1812b0986034c44e401b85360c2c8d58057192a0414639864b044e363435686872c1e065a004c067014e001c027804700e202ec04f8001025612b423981330d02011c03880d3067a014c407967f06260c4404080150a7602740048793006e005c051818901e635b400d817e80131a04397811d18de3f8c6f586d30fba08ac0c4800880a7130c2c984eb2aae23e4336866b1822232c40b8c63149604943af80530e5a046464b40a78002001c043c067003b1a0414d830b2ce61c2c6b6822f0d2d001e05b804700e2022403c84c1009e02ec04f8473015e18ac400801d00fe1d942eb95eb12661d343a58c151a52001c277401d808e01c40448079098202ec04f8473003a04cc0118131095a01e403880c7098245144c18e5509de029c6948593009e030404383a7101e0bdc8a28981117612b405780d323b203ac06b4131800211cc0338167008e01c405d8079003a12b4099868102620bdc8728313062201d40a980fd01525784106875f002e2dec0b7898101e222ec08882d2803b019c1858057228a00744c141359bd630146cb412b82ce04ac0a9967e82671fe41f840c189863ce2021c67b0086059c09880c102a64c0a022c0450ef504c60b3880e825705ac0b38129829a0662082c80f18e61734082400b992a31cc00581d10f39049e41a8c451c6a0b04704411d8d0e27c208bc153004a03ee07d812d0f05045637681e70da1043e28490850049011e0238066821b0a6c08f84b924e1041611182a1088a06aa080c6330bc2179458340e789a64eca063c32517d5011e00a86af01b602049d881290dca040408985d10a12421403c84ad008e0c840638473021a2fac9ed8024818f011c00a8081276204a404480790dca171c05880db02261744284837501ba1abc02093a31e5e027c4848cc51972247c701810500fd011e00a80810dca036c08985d10a12043c872838b1bd6039c15981c1018e044417b93b10b8e037408081290d5e02c403c808901a612b415e810d08e601049d187ff013e02f41688047117d043e00a808101b6043a089c311275d041604480411ab6164c2848001210a1362023c49b1802372c6ad86390b260604284810506ea011a086c015020212b43fc80150202020437285c72762036c06e8ccb130222ec256810d021f4ebc989410d85ee43946c085cf022214241c58deb05660704063410186163fb207ec1530e6503ee0749689025d03e6009800081d3055c1f140e386661de40f18a4c81bf1a1471040ad879a02b206cc7d90d0e04bc179400d876a0032068d2eb0049031629d80a2818357846988017029e05bc0cc404382b616046988042815b11fc2be40758d02)) (q (ReplayFast.packedGroup 6 0x2bc042807108e612b419282fd00fe013c333802f00f213040698083019e017c4b785fd0bf622f44c18047003601cc009825910ad00be00e808500e200bc31584ad05fa01fc027866708e6143429d80d3011605340b580a701121b64003803b00c2164c03e8c4f0eee25bc2ff88b902ca3602030c53b013a018401b403b803a12b417e800f247226042c988bb0075029e2598705007e012c20b8361063233b40cc4085800200bc00a807580f60304061854701524d1405e85070aea0322017c00100fe000c0408015003a02bc2568473016204ec19282fd009e031c0448753014e01e406e8033075e015c043898100ea1f4c3aa8085117600ba053c0c700ce029c2c98021210a58d403e408f811e0072052c005000102466b680b880df19e437080cd000a009c25340638136053c05a822f00c6079403780a51a4901be33d80fc800b0014037809b01f603dc002406d80da02440a4810e819704fc06540d19a6202fa033c0e700cd00860108066819b311c03340c9a75e019a063c35500cd030e3b4806681831b9403340bf819a019a05ecdeb00cd02ee3268066817359cc033406d80da019a05acebb00cd02b6159806681570ac403340a9ac42019a053d3ad00cd02968dc806680bb017403340a398c2019a04dc29b00cd01be18380668013073c0334005800a002201ac06702be0524b10400980ce0a6c00440118022051a004c0fb01360022012c06701b605242a593c90a0e061c0c6838700de41a40e2812f00d900260a780250012054c01a409d82d604a204dc06701f608bc4b1868901fa46e2024c0670dda0a8c06f8deb019a026c02482b081371bb43de80ad0969026625487810f81016e033881300b620f40eb40858ede5802029c6e101320e7c7f1805280ab1df4376868100a90066033809b0efa1a04396872f01d2429c6f58115003202140f48b951fc5026e033814d0efa1a04772832302060a8c0ab86ed0ece2f4204cc0670cf2342a04bc06709661bac2a8804b007e490c09083bf157a0334083403998ae019a00bc01d0e92013a004c0090072005a04ac75f00e501de25980768127000c0004091830e063403740238efa1a048b1872d01324944011408f8e7e0282003c00701c501ae003806a8117001c0d8401f800e06ca001c003003d021e00380948107001c06a407d800602fa03ac00712cd01ce003899c80bf001c05c4057800e3322024c0032895011e0038a2e8087001c85d403d800e3fe2019c007190100c60038816805f001c16840278006025a00ec0030061006e00382ce80271d541c440118d021df439786eb09661f042139248801f001c665400d82d6053429340078066000e033808100060004009809f000e006c084867b001a01fc256832100821ffc069804700e2148405885950986073c37f8fc1011254241ba849b0e661cb4275820d0ebe23e447f8c151172255c48e82cf06960ff2006c0070006011c0088000800f000c020804700e2001c0588595009e003428684c3015e003c03f86670002004c04f802f003612b406987ff06422214bb19557113a24344438081126e02241c1837d118e247c48288f911c6208459984ed0f3e215c064801511b609d407283b703021eb4643401b81020004003801d0029003e001804700e2001c058800d0002004c3c78681001e009c00d803c804f1a0407086cb0fba1d9c97c400f8d021e3c00783c51a21003e009809f008216540278089017602f45bc400d80f2000c020804700e2001c0588015001a0004009809f002201fc4b9807d01110036040804f00f2001c05880030082011c03884c301ba0054007807f0cce0004009809f005e007425680d30ffe0034af9401d80060104023830b0536047c40782b1055e12e412f81ad03820474066400f800e000c00a804f004e022402586f32486010c3c7868101fe34441df801d001e5b8a021c079000e02c40018041008e01c42ca84c301ba005402780270112012c37992430142030c3fd8043095a034caf9890d2aae0e8c48e837522a23562021c30b0536195415882af019a01240e98cf31cc5009e05880030082011c038859500f203746b78f0300fe126c04f81ef024d004633d878f09b2204c397876723e249d41b49509026a429a007c30b00060a6c08f8041008e1a045d780ed021a069c0ea40078a42000e0338027000e000c6238080800f003c0018027000e011c03380110ffe02c42398071009e17942ca9045098616a44c0890b0cca02d47074011801e001c02380b108e601c425685950986024c185829b13063954bb7400f804e004400180470086003c03340538efa1862007c67b001e042437b8e4f02a65424b3f8b7f00bd004600880668087000c0138075004e000c07d930312c6053c021805318ca08b406c948880a74c0c178822700be203a021c0fb260601cc077822702ae2d0a008c0b7009e11cc0018027000e010c02b807f095a199c3fc8081002a014c0b98153101e0bdc00888190b52260425f80d08023177c06e814d0021014e02990e52cfe05f403782850226072ca4882af049a03343ec969102ae393c101407582e6054c08b8d31029d01ce008819300bf05f4037405781f60c2c64a8d8d02fa05ccb3340438006009c003877d0d0201d439680e90e5e054c6f590e52cfe05f40c7817b015202ac11282490442) (q (ReplayFast.packedGroup 5 0x2435283750e9e1d4439c807f001a022436d800700e211cc05b87650062260c4c08e551b06310c4858e6b008e193c3b188e710be223c007859f019613c2007c001003a001c006800500a219ec00486a52a121cb4a459533091a00340039509000a0024007819901e21f6c03194ad0159003e001807f08e61d942c9846100ba01f2006c001003a014404080050cf600e2003c081000a01a400a4005802e000e04f80018006003402d801d001a000c3708679000a01c4239801100f21304000859f0bea364400740018002000c003800c802300742398003001a1b8433c800500e202dc00984c30b3e3644018875f0c321a840048767073e0002006c0f9003a02bc006800500e21ea4239801112f601e2008c01d000602dc2398019000a01c4006859f009e1aa43d480010e7e1a043be8065002200b42fb85f920ee23e472a8c1112ea00c46278143008a12b417b82552d1201346b680a32842031400a4011803a01c4007801f1301003600a800d0022000404080550005004600e80190006025c008400d8032000c29d8037001a0f341e580f32d62581c0004019800a024a009c00100060534340877d0e5a055c05e87dc800b00a4002400780de014a002c01501f2020400280750001001600180c7004e00140118000800b007406380b1000612b417e80051302310c0a38c0b0031001623984ad064a009c0588003006601e404a8048800703e40008003019a0202001c081003a02bc009804f000e01e423980050bea01c42cf808f000601fc6b78089096600bc16386670e0a0084187917f05ee0c0c182898313021d4c3b7805f12164cec44d8043022202cc051811b02ba0d0a010c75f002a0074003807908e600142fa807f009e004c038859f1ade0224382808f000600bc04d8077007e012c2a880b7011a048c1b09689001e471404c80bf1312060413b80ab10d224c2009c007000a00bc03f804f0102026c23987a90026030c00a4013803a02bc03c85f5099202c43a98599007a021c00983290ef21d642ed8057130e0c0c235936080270074264803d0b3217d43a9801d015e1d54227864f00d6246a002c02f002600040028002802711cc017800700f20054027803500f60094058806d011203ec0154007802a020400e80af004200bc04d807f08e61ea40618071016e029401d85f90bee001c0308875014226048a9400780e2013c33380890db2001c41b8857114602bc00e87550026011c1828975011624ac14981bd17c9018604d80c30a7612cc382803f0096105c05d83bd06320344085403b815e007403887a912ee003a010c081005e026c049802100cd00be0408015003a) (ReplayFast.packedGroup 2 0x408003003a00043a48058800302040018001003a02bc00280510cf601fc00680890db6001c03880090d4a0dd4a84800f0082167c399872d041a1d7c0088d31012201e41d790770f5623e42f98be91982377c9cf800a8023007425680d305fa0c8462790b30035003e0008003015e007400280510cf6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470574 : (runProg 6 (evenMask 217) (s2470574,get4 s2470574 0) p2470574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h54 h58 h59 h64 h91 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470574 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3158,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z998 u92 92),Z3963,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1838,Z2409⟩,⟨⟨(R u71 Z302 71),Z3384,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1193,(R Z4034 u20 20),Z1193,Z1193⟩,(R u71 Z1994 71),(R u121 Z2525 121)⟩,⟨⟨Z566,Z3713,Z566,Z566⟩,⟨Z1491,Z4128,Z1491,Z1491⟩,(R Z2164 u122 122),Z2690⟩,⟨⟨Z739,Z3882,Z739,Z739⟩,Z1707,Z2313,Z2835⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3245,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1034,(R Z3979 u12 12),Z1034,Z1034⟩,Z1869,Z2429⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3488,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u121 Z1260 121),(R Z4053 u26 26),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2038,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z610,Z3761,Z610,Z610⟩,⟨(R u32 (R u27 Z1535 27) 32),(R Z4144 u60 60),(R u32 (R u27 Z1535 27) 32),(R u32 (R u27 Z1535 27) 32)⟩,Z2203,Z2712⟩,⟨⟨(R u1 Z809 1),(R Z3907 u26 26),(R u1 Z809 1),(R u1 Z809 1)⟩,Z1745,Z2336,Z2855⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3302,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3999,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R Z1904 u69 69),Z2464⟩,⟨⟨(R u65 Z409 65),Z3596,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u27 Z1336 27),Z4084,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u57 Z2067 57),Z2627⟩,⟨⟨(R u6 Z648 6),Z3805,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1584 u96 96),Z4160,(R Z1584 u96 96),(R Z1584 u96 96)⟩,Z2259,(R u54 Z2759 54)⟩,⟨⟨Z873,Z3927,Z873,Z873⟩,Z1777,Z2363,(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3331,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u71 Z1139 71),(R (R Z4015 u12 12) u20 20),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1949 70),Z2486⟩,⟨⟨Z469,Z3654,Z469,Z469⟩,⟨Z1460,Z4112,Z1460,Z1460⟩,(R u121 Z2107 121),Z2674⟩,⟨⟨(R u7 Z697 7),Z3839,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u65 Z1670 65),Z2275,Z2807⟩,⟨⟨(R u27 Z913 27),(R Z3943 u12 12),(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1821 u44 44),Z2383,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1002 u92 92),Z3967,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1843,Z2413⟩,⟨⟨(R u71 Z310 71),Z3390,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1213 u96 96),(R Z4039 u20 20),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u71 Z2002 71),(R u121 Z2532 121)⟩,⟨⟨(R Z576 u92 92),Z3721,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨Z1513,Z4132,Z1513,Z1513⟩,(R Z2168 u122 122),Z2694⟩,⟨⟨Z772,Z3886,Z772,Z772⟩,Z1722,(R Z2323 u125 125),Z2839⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3258 u123 123) u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1041,(R Z3983 u26 26),Z1041,Z1041⟩,Z1880,Z2433⟩,⟨⟨(R u1 Z373 1),Z3521,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1301,(R Z4057 u26 26),Z1301,Z1301⟩,Z2043,Z2594⟩,⟨⟨Z618,Z3776,Z618,Z618⟩,⟨(R u32 Z1543 32),Z4148,(R u32 Z1543 32),(R u32 Z1543 32)⟩,(R Z2220 u123 123),Z2742⟩,⟨⟨(R u65 Z824 65),Z3915,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1749,Z2343,Z2859⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z3313 u96 96),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u70 Z1089 70),Z4003,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u54 (R u6 Z1915 6) 54),Z2471⟩,⟨⟨Z421,Z3619,Z421,Z421⟩,⟨Z1436,Z4088,Z1436,Z1436⟩,(R u57 Z2076 57),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z664 70),Z3816,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u32 (R u28 Z1599 28) 32),Z4164,(R u32 (R u28 Z1599 28) 32),(R u32 (R u28 Z1599 28) 32)⟩,Z2263,(R u54 Z2764 54)⟩,⟨⟨Z880,Z3931,Z880,Z880⟩,Z1784,Z2368,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3339,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1148 71),(R Z4021 u12 12),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1965 7),(R u57 Z2493 57)⟩,⟨⟨(R u27 Z490 27),Z3663,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨Z1468,Z4116,Z1468,Z1468⟩,Z2126,Z2678⟩,⟨⟨(R u7 Z704 7),Z3861,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u65 Z1679 65),Z2297,Z2813⟩,⟨⟨Z931,(R Z3947 u26 26),Z931,Z931⟩,(R Z1825 u44 44),Z2387,(R (R Z3103 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3211,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1013,Z3971,Z1013,Z1013⟩,Z1848,Z2418⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3417,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4043 u20 20),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z2011,(R u54 Z2553 54)⟩,⟨⟨Z580,Z3737,Z580,Z580⟩,⟨Z1525,Z4136,Z1525,Z1525⟩,(R (R Z2191 u44 44) u59 59),Z2698⟩,⟨⟨(R Z790 u96 96),Z3898,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1730,(R Z2328 u125 125),Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3263 u123 123) u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1051 u69 69),Z3991,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1886,Z2450⟩,⟨⟨(R u1 Z382 1),Z3550,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R (R Z1318 u92 92) u122 122),(R Z4061 u26 26),(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,Z2051,(R Z2616 u59 59)⟩,⟨⟨(R Z627 u69 69),Z3784,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1550,Z4152,Z1550,Z1550⟩,Z2251,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u65 Z832 65),Z3919,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1757,Z2353,Z2890⟩⟩,⟨⟨⟨Z190,Z3317,Z190,Z190⟩,⟨(R u70 Z1100 70),Z4007,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1923 6),Z2477⟩,⟨⟨Z453,Z3633,Z453,Z453⟩,⟨Z1451,Z4104,Z1451,Z1451⟩,(R u57 Z2083 57),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3826,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1640,Z2267,(R u54 Z2768 54)⟩,⟨⟨Z889,Z3935,Z889,Z889⟩,Z1795,Z2374,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3353,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1155 71),(R Z4025 u12 12),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1973 7),(R u57 Z2502 57)⟩,⟨⟨Z504,Z3689,Z504,Z504⟩,⟨(R Z1478 u125 125),(R Z4120 u60 60),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2142 u58 58),Z2682⟩,⟨⟨(R u71 Z721 71),Z3874,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1685 65),Z2301,Z2819⟩,⟨⟨(R Z949 u91 91),Z3955,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1830,Z2392,(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3234 u59 59) u64 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1025 u5 5),Z3975,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1852,Z2422⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3445,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u57 Z1235 57),(R Z4047 u20 20),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2025,Z2571⟩,⟨⟨Z599,Z3757,Z599,Z599⟩,⟨(R Z1530 u96 96),Z4140,(R Z1530 u96 96),(R Z1530 u96 96)⟩,(R (R Z2195 u44 44) u59 59),(R u54 Z2704 54)⟩,⟨⟨(R u1 Z798 1),(R Z3903 u12 12),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1741,Z2332,Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3295,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1056 u69 69),Z3995,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1895,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u65 Z402 65),Z3589,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u28 (R u27 Z1324 27) 28),Z4080,(R u28 (R u27 Z1324 27) 28),(R u28 (R u27 Z1324 27) 28)⟩,Z2061,Z2621⟩,⟨⟨(R u6 Z638 6),Z3791,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1576,Z4156,Z1576,Z1576⟩,Z2255,(R u54 Z2755 54)⟩,⟨⟨Z840,Z3923,Z840,Z840⟩,Z1769,Z2359,Z2903⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3321,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1126 7),Z4011,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1938 70),Z2482⟩,⟨⟨Z460,Z3645,Z460,Z460⟩,⟨Z1455,Z4108,Z1455,Z1455⟩,(R u121 Z2100 121),Z2650⟩,⟨⟨(R u70 Z679 70),Z3830,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1653 1),Z2271,(R u54 Z2777 54)⟩,⟨⟨Z896,Z3939,Z896,Z896⟩,Z1799,Z2379,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3376,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u32 Z1172 32),(R (R Z4029 u12 12) u60 60),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u7 Z1978 7),(R u121 Z2516 121)⟩,⟨⟨(R Z524 u91 91),Z3707,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u32 Z1483 32),Z4124,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2154,Z2686⟩,⟨⟨(R u71 Z729 71),Z3878,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1696,Z2306,Z2824⟩,⟨⟨Z983,Z3959,Z983,Z983⟩,Z1834,Z2398,(R u57 Z3118 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3181 u58 58) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z999 u92 92),Z3964,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1839,Z2410⟩,⟨⟨(R u71 Z303 71),Z3385,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1196,(R Z4036 u20 20),Z1196,Z1196⟩,(R u71 Z1997 71),(R u121 Z2528 121)⟩,⟨⟨Z568,Z3716,Z568,Z568⟩,⟨(R u32 Z1496 32),(R Z4129 u60 60),(R u32 Z1496 32),(R u32 Z1496 32)⟩,Z2165,Z2691⟩,⟨⟨(R u32 Z749 32),Z3883,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1710,Z2315,Z2836⟩⟩,⟨⟨⟨Z35,Z3246,Z35,Z35⟩,⟨Z1035,(R Z3980 u12 12),Z1035,Z1035⟩,(R Z1874 u5 5),Z2430⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3491,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u121 Z1261 121),(R Z4054 u26 26),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z2039,(R Z2591 u122 122)⟩,⟨⟨Z612,Z3762,Z612,Z612⟩,⟨(R u32 Z1536 32),Z4145,(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2214,Z2726⟩,⟨⟨(R u1 Z811 1),(R Z3908 u26 26),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1746,Z2340,Z2856⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3304,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4000,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1905,Z2466⟩,⟨⟨(R u65 Z411 65),Z3613,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u27 Z1339 27),Z4085,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u57 Z2070 57),Z2630⟩,⟨⟨(R u6 Z650 6),Z3806,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1585 u91 91) u96 96),Z4161,(R (R Z1585 u91 91) u96 96),(R (R Z1585 u91 91) u96 96)⟩,Z2260,(R u54 Z2760 54)⟩,⟨⟨Z875,Z3928,Z875,Z875⟩,Z1778,Z2365,(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3333,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u71 Z1142 71),(R (R Z4016 u12 12) u26 26),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1952 u118 118),Z2487⟩,⟨⟨Z472,Z3656,Z472,Z472⟩,⟨Z1462,Z4113,Z1462,Z1462⟩,(R u121 Z2109 121),Z2675⟩,⟨⟨(R u7 Z700 7),Z3840,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u65 Z1673 65),Z2276,Z2808⟩,⟨⟨(R u27 Z916 27),(R Z3944 u12 12),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1822,Z2384,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3207 u122 122) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1003 u92 92),Z3968,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1844,Z2414⟩,⟨⟨(R u71 Z311 71),Z3412,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1214 u96 96),(R Z4040 u20 20),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u71 Z2003 71),Z2537⟩,⟨⟨(R Z577 u92 92),Z3722,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨Z1514,Z4133,Z1514,Z1514⟩,(R Z2169 u122 122),Z2695⟩,⟨⟨Z778,Z3895,Z778,Z778⟩,Z1724,(R Z2325 u125 125),Z2840⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3259 u123 123) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1043,(R Z3984 u26 26),Z1043,Z1043⟩,Z1881,Z2435⟩,⟨⟨(R u1 Z376 1),Z3524,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1303,(R Z4058 u26 26),Z1303,Z1303⟩,Z2045,Z2607⟩,⟨⟨Z619,Z3778,Z619,Z619⟩,⟨(R u32 Z1544 32),Z4149,(R u32 Z1544 32),(R u32 Z1544 32)⟩,(R Z2221 u123 123),Z2745⟩,⟨⟨(R u65 Z826 65),Z3916,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1751,Z2345,(R u54 Z2860 54)⟩⟩,⟨⟨⟨Z187,(R Z3314 u96 96),Z187,Z187⟩,⟨(R u70 Z1091 70),Z4004,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1918 6),Z2473⟩,⟨⟨(R (R Z442 u12 12) u26 26),Z3620,(R (R Z442 u12 12) u26 26),(R (R Z442 u12 12) u26 26)⟩,⟨Z1445,Z4089,Z1445,Z1445⟩,(R u57 Z2078 57),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z667 70),Z3817,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u32 Z1601 32),(R Z4165 u60 60),(R u32 Z1601 32),(R u32 Z1601 32)⟩,Z2264,(R u54 Z2765 54)⟩,⟨⟨Z882,Z3932,Z882,Z882⟩,Z1786,Z2369,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3341,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1150 71),(R Z4022 u12 12),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1967 7),(R u57 Z2496 57)⟩,⟨⟨(R u27 Z493 27),Z3665,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1471,Z4117,Z1471,Z1471⟩,(R (R Z2138 u44 44) u58 58),Z2679⟩,⟨⟨(R u71 Z714 71),Z3866,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u65 Z1681 65),Z2298,Z2814⟩,⟨⟨Z937,(R Z3948 u26 26),Z937,Z937⟩,Z1826,Z2388,(R (R Z3104 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1017,Z3972,Z1017,Z1017⟩,Z1849,Z2419⟩,⟨⟨Z315,Z3425,Z315,Z315⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4044 u20 20),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z2016,(R u54 Z2554 54)⟩,⟨⟨Z583,Z3739,Z583,Z583⟩,⟨Z1526,(R Z4137 u60 60),Z1526,Z1526⟩,(R Z2192 u44 44),Z2699⟩,⟨⟨(R Z791 u96 96),Z3900,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1731,Z2329,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3291,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1053 u69 69),Z3992,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1889,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u1 Z385 1),Z3572,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R (R Z1319 u92 92) u122 122),(R Z4062 u26 26),(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,Z2054,(R Z2618 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3786,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1552 27),Z4153,(R u27 Z1552 27),(R u27 Z1552 27)⟩,Z2252,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u65 Z834 65),Z3920,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1760,Z2356,Z2891⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3318,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1105 u118 118),Z4008,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u54 (R u6 Z1924 6) 54),Z2479⟩,⟨⟨Z454,Z3641,Z454,Z454⟩,⟨Z1452,Z4105,Z1452,Z1452⟩,(R u121 Z2093 121),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3827,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u1 Z1644 1),Z2268,(R u54 Z2770 54)⟩,⟨⟨Z892,Z3936,Z892,Z892⟩,Z1796,Z2376,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3372,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1156 71),(R Z4026 u12 12),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1974 7),(R u57 Z2503 57)⟩,⟨⟨Z507,Z3690,Z507,Z507⟩,⟨(R Z1479 u125 125),Z4121,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2143 u44 44) u58 58),Z2683⟩,⟨⟨(R u71 Z723 71),Z3875,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1687,Z2302,Z2820⟩,⟨⟨(R Z950 u91 91),Z3956,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1831,Z2393,(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3235 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1027 u5 5),Z3976,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1860,Z2424⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3446,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u121 Z1249 121),(R Z4049 u26 26),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z2028,Z2577⟩,⟨⟨(R Z601 u5 5),Z3758,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1531 u96 96),Z4141,(R Z1531 u96 96),(R Z1531 u96 96)⟩,(R Z2196 u59 59),(R u54 Z2706 54)⟩,⟨⟨(R u1 Z800 1),(R Z3904 u12 12),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1742,Z2333,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3296,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1057,Z3996,Z1057,Z1057⟩,(R Z1900 u69 69),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u65 Z403 65),Z3591,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u28 (R u27 Z1325 27) 28),Z4081,(R u28 (R u27 Z1325 27) 28),(R u28 (R u27 Z1325 27) 28)⟩,Z2062,Z2623⟩,⟨⟨(R u6 Z641 6),Z3792,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1581 u91 91) u96 96),Z4157,(R (R Z1581 u91 91) u96 96),(R (R Z1581 u91 91) u96 96)⟩,Z2256,(R u54 Z2756 54)⟩,⟨⟨Z845,Z3924,Z845,Z845⟩,Z1773,Z2360,Z2904⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3323,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1129 7),Z4012,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1940 70),Z2483⟩,⟨⟨Z463,Z3651,Z463,Z463⟩,⟨Z1456,Z4109,Z1456,Z1456⟩,(R u121 Z2102 121),Z2653⟩,⟨⟨Z682,Z3833,Z682,Z682⟩,(R u1 Z1656 1),Z2272,(R u54 Z2778 54)⟩,⟨⟨Z897,Z3940,Z897,Z897⟩,Z1800,Z2380,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3378,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u32 Z1178 32),(R Z4030 u12 12),(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u71 Z1988 71),(R u121 Z2519 121)⟩,⟨⟨(R Z525 u91 91),Z3708,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u32 Z1484 32),Z4125,(R u32 Z1484 32),(R u32 Z1484 32)⟩,Z2156,Z2687⟩,⟨⟨(R u71 Z730 71),Z3879,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1698,Z2307,Z2829⟩,⟨⟨Z989,Z3960,Z989,Z989⟩,Z1835,Z2399,(R u57 Z3122 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3200,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1000,Z3965,Z1000,Z1000⟩,Z1840,Z2411⟩,⟨⟨(R u71 Z308 71),Z3386,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1202,(R Z4037 u20 20),Z1202,Z1202⟩,(R u71 Z1999 71),(R u121 Z2529 121)⟩,⟨⟨(R Z574 u92 92),Z3718,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨(R u32 Z1497 32),Z4130,(R u32 Z1497 32),(R u32 Z1497 32)⟩,(R Z2166 u122 122),Z2692⟩,⟨⟨(R u32 Z755 32),Z3884,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1716,Z2317,Z2837⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3247,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1037,(R Z3981 u20 20),Z1037,Z1037⟩,(R Z1875 u5 5),Z2431⟩,⟨⟨Z368,Z3495,Z368,Z368⟩,⟨(R Z1263 u91 91),(R Z4055 u26 26),(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z2040,(R (R Z2592 u118 118) u122 122)⟩,⟨⟨Z613,Z3763,Z613,Z613⟩,⟨(R u32 Z1538 32),Z4146,(R u32 Z1538 32),(R u32 Z1538 32)⟩,(R Z2217 u123 123),Z2738⟩,⟨⟨Z814,Z3911,Z814,Z814⟩,Z1747,Z2341,Z2857⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3307,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4001,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,(R u6 Z1909 6),Z2467⟩,⟨⟨(R u65 Z412 65),Z3615,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4086,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u57 Z2072 57),Z2633⟩,⟨⟨(R u6 Z651 6),Z3809,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1586 u91 91),(R Z4162 u60 60),(R Z1586 u91 91),(R Z1586 u91 91)⟩,Z2261,(R u54 Z2761 54)⟩,⟨⟨Z876,Z3929,Z876,Z876⟩,Z1780,Z2366,Z2910⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3335,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u71 Z1144 71),(R Z4018 u12 12),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1958,Z2488⟩,⟨⟨Z473,Z3658,Z473,Z473⟩,⟨Z1465,Z4114,Z1465,Z1465⟩,Z2112,Z2676⟩,⟨⟨(R u7 Z701 7),Z3841,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u65 Z1675 65),Z2285,Z2811⟩,⟨⟨Z925,(R Z3945 u20 20),Z925,Z925⟩,(R Z1823 u44 44),Z2385,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3208 u118 118) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1004,Z3969,Z1004,Z1004⟩,Z1846,Z2415⟩,⟨⟨(R u71 Z312 71),Z3413,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1215 u96 96),(R Z4041 u20 20),(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u71 Z2004 71),Z2541⟩,⟨⟨(R Z578 u92 92),Z3733,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨Z1516,Z4134,Z1516,Z1516⟩,Z2170,Z2696⟩,⟨⟨(R Z786 u96 96),Z3896,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1725,(R Z2326 u125 125),Z2841⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3260 u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1045,Z3987,Z1045,Z1045⟩,Z1883,Z2439⟩,⟨⟨(R u1 Z377 1),Z3540,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1312,(R Z4059 u26 26),Z1312,Z1312⟩,Z2048,Z2610⟩,⟨⟨Z622,Z3780,Z622,Z622⟩,⟨(R u27 Z1547 27),(R Z4150 u60 60),(R u27 Z1547 27),(R u27 Z1547 27)⟩,(R Z2222 u123 123),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u65 Z828 65),Z3917,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1752,Z2346,(R u54 Z2863 54)⟩⟩,⟨⟨⟨Z188,(R Z3315 u96 96),Z188,Z188⟩,⟨(R u70 Z1095 70),Z4005,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1920 6),Z2474⟩,⟨⟨Z450,Z3625,Z450,Z450⟩,⟨Z1449,Z4102,Z1449,Z1449⟩,(R u57 Z2080 57),Z2643⟩,⟨⟨(R u70 Z668 70),Z3823,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u32 (R u28 Z1604 28) 32),(R Z4166 u60 60),(R u32 (R u28 Z1604 28) 32),(R u32 (R u28 Z1604 28) 32)⟩,Z2265,(R u54 Z2766 54)⟩,⟨⟨Z884,(R Z3933 u60 60),Z884,Z884⟩,Z1789,Z2371,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3351,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1152 71),(R Z4023 u12 12),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1968 7),(R u57 Z2497 57)⟩,⟨⟨(R Z496 u12 12),Z3666,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R Z1476 u125 125),Z4118,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2140 u44 44) u58 58),Z2680⟩,⟨⟨(R u71 Z717 71),Z3868,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1682 65),Z2299,Z2815⟩,⟨⟨(R Z945 u91 91),Z3951,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1827,Z2389,(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3232 u59 59) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R Z3973 u60 60),Z1019,Z1019⟩,Z1850,Z2420⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3441,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u57 (R u27 Z1232 27) 57),(R (R Z4045 u20 20) u60 60),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z2019,(R Z2565 u58 58)⟩,⟨⟨Z590,Z3749,Z590,Z590⟩,⟨(R Z1528 u96 96),Z4138,(R Z1528 u96 96),(R Z1528 u96 96)⟩,(R (R Z2193 u44 44) u59 59),Z2700⟩,⟨⟨Z792,Z3901,Z792,Z792⟩,Z1733,Z2330,Z2846⟩⟩,⟨⟨⟨Z88,Z3292,Z88,Z88⟩,⟨(R Z1054 u69 69),Z3993,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1890,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u65 Z396 65),Z3575,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1320 u122 122),Z4078,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z2059,(R Z2619 u59 59)⟩,⟨⟨(R Z631 u69 69),Z3787,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u27 Z1553 27),Z4154,(R u27 Z1553 27),(R u27 Z1553 27)⟩,Z2253,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z835 65),Z3921,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1763,Z2357,Z2892⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3319,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1110,(R Z4009 u60 60),Z1110,Z1110⟩,(R u54 (R u6 Z1925 6) 54),Z2480⟩,⟨⟨Z457,Z3642,Z457,Z457⟩,⟨Z1453,Z4106,Z1453,Z1453⟩,(R u121 Z2096 121),Z2647⟩,⟨⟨(R u70 Z676 70),Z3828,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1647 1),Z2269,(R u54 Z2771 54)⟩,⟨⟨Z894,Z3937,Z894,Z894⟩,Z1797,Z2377,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3373,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1158,(R Z4027 u12 12),Z1158,Z1158⟩,(R u7 Z1976 7),(R u57 Z2505 57)⟩,⟨⟨Z513,Z3692,Z513,Z513⟩,⟨(R Z1480 u125 125),Z4122,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2147,Z2684⟩,⟨⟨(R u71 Z726 71),Z3876,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1693,Z2303,Z2821⟩,⟨⟨Z980,Z3957,Z980,Z980⟩,Z1832,Z2394,(R u57 Z3116 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3236 u59 59) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1028 u5 5),Z3977,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1864,Z2425⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3481,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u121 Z1251 121),(R Z4051 u26 26),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z2034,Z2583⟩,⟨⟨(R Z602 u5 5),Z3759,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1533 u96 96),Z4142,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2198,(R u54 Z2707 54)⟩,⟨⟨(R u1 Z804 1),(R Z3905 u20 20),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1743,Z2334,Z2853⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3298,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1065 6),Z3997,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1901 u69 69),Z2462⟩,⟨⟨(R u65 Z405 65),Z3593,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u28 (R u27 Z1328 27) 28),Z4082,(R u28 (R u27 Z1328 27) 28),(R u28 (R u27 Z1328 27) 28)⟩,Z2063,Z2624⟩,⟨⟨(R u6 Z644 6),Z3794,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1582 u91 91) u96 96),Z4158,(R (R Z1582 u91 91) u96 96),(R (R Z1582 u91 91) u96 96)⟩,Z2257,(R u54 Z2757 54)⟩,⟨⟨(R (R Z866 u20 20) u26 26),Z3925,(R (R Z866 u20 20) u26 26),(R (R Z866 u20 20) u26 26)⟩,Z1774,Z2361,(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3327,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u7 Z1130 7),Z4013,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1944 70),Z2484⟩,⟨⟨Z466,Z3652,Z466,Z466⟩,⟨Z1457,(R Z4110 u60 60),Z1457,Z1457⟩,(R u121 Z2104 121),Z2659⟩,⟨⟨Z686,Z3835,Z686,Z686⟩,(R u1 Z1659 1),Z2273,(R u54 Z2779 54)⟩,⟨⟨Z898,Z3941,Z898,Z898⟩,Z1811,Z2381,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3380,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1186 u20 20),(R Z4031 u12 12),(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u71 Z1991 71),(R u121 Z2522 121)⟩,⟨⟨(R Z526 u91 91),Z3710,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u32 Z1485 32),Z4126,(R u32 Z1485 32),(R u32 Z1485 32)⟩,Z2158,Z2688⟩,⟨⟨(R u71 Z732 71),Z3880,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1701,Z2309,Z2833⟩,⟨⟨Z990,Z3961,Z990,Z990⟩,Z1836,Z2401,(R u57 Z3123 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1001 u92 92),Z3966,(R Z1001 u92 92),(R Z1001 u92 92)⟩,Z1841,Z2412⟩,⟨⟨(R u71 Z309 71),Z3388,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1210 u96 96),(R Z4038 u20 20),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z2000 71),(R u121 Z2531 121)⟩,⟨⟨Z575,Z3719,Z575,Z575⟩,⟨Z1512,Z4131,Z1512,Z1512⟩,(R Z2167 u122 122),Z2693⟩,⟨⟨Z769,Z3885,Z769,Z769⟩,Z1721,Z2320,Z2838⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3257,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1039,(R Z3982 u20 20),Z1039,Z1039⟩,Z1879,Z2432⟩,⟨⟨(R u1 Z370 1),Z3517,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1300,(R Z4056 u26 26),Z1300,Z1300⟩,Z2042,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z616,Z3775,Z616,Z616⟩,⟨(R u32 (R u27 Z1541 27) 32),Z4147,(R u32 (R u27 Z1541 27) 32),(R u32 (R u27 Z1541 27) 32)⟩,(R Z2219 u123 123),Z2739⟩,⟨⟨(R u65 Z821 65),Z3912,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1748,Z2342,Z2858⟩⟩,⟨⟨⟨Z141,(R Z3312 u96 96),Z141,Z141⟩,⟨(R u70 Z1086 70),Z4002,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1912 6),Z2469⟩,⟨⟨Z417,Z3616,Z417,Z417⟩,⟨Z1428,(R Z4087 u60 60),Z1428,Z1428⟩,(R u57 Z2074 57),Z2639⟩,⟨⟨(R u70 Z661 70),Z3810,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u32 Z1595 32),Z4163,(R u32 Z1595 32),(R u32 Z1595 32)⟩,Z2262,(R u54 Z2762 54)⟩,⟨⟨Z878,Z3930,Z878,Z878⟩,Z1783,Z2367,(R Z2911 u118 118)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3337,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u71 Z1146 71),(R Z4020 u12 12),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1962 7),(R u57 Z2490 57)⟩,⟨⟨Z474,Z3661,Z474,Z474⟩,⟨Z1466,Z4115,Z1466,Z1466⟩,Z2117,Z2677⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u65 Z1676 65),Z2294,Z2812⟩,⟨⟨Z928,(R Z3946 u20 20),Z928,Z928⟩,(R Z1824 u44 44),Z2386,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1006,Z3970,Z1006,Z1006⟩,Z1847,Z2416⟩,⟨⟨(R u71 Z313 71),Z3415,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1216,(R Z4042 u20 20),Z1216,Z1216⟩,Z2005,(R u54 Z2547 54)⟩,⟨⟨(R Z579 u92 92),Z3735,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨Z1517,Z4135,Z1517,Z1517⟩,Z2188,Z2697⟩,⟨⟨(R Z789 u96 96),Z3897,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1727,(R Z2327 u125 125),Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3261 u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1048,Z3988,Z1048,Z1048⟩,Z1884,Z2444⟩,⟨⟨(R u1 Z379 1),Z3545,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1317 u92 92) u122 122),(R (R Z4060 u26 26) u60 60),(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,Z2049,(R Z2615 u59 59)⟩,⟨⟨Z625,Z3782,Z625,Z625⟩,⟨Z1549,Z4151,Z1549,Z1549⟩,Z2250,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨(R u65 Z830 65),Z3918,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1754,Z2348,(R Z2884 u64 64)⟩⟩,⟨⟨⟨Z189,(R Z3316 u96 96),Z189,Z189⟩,⟨(R u70 Z1097 70),Z4006,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u54 (R u6 Z1921 6) 54),Z2475⟩,⟨⟨Z451,Z3632,Z451,Z451⟩,⟨Z1450,Z4103,Z1450,Z1450⟩,(R u57 Z2081 57),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3825,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R u32 Z1611 32) u64 64),Z4167,(R (R u32 Z1611 32) u64 64),(R (R u32 Z1611 32) u64 64)⟩,Z2266,(R u54 Z2767 54)⟩,⟨⟨Z886,(R Z3934 u60 60),Z886,Z886⟩,Z1794,Z2372,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3352,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1153 71),(R Z4024 u12 12),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1971 7),(R u57 Z2499 57)⟩,⟨⟨Z501,Z3670,Z501,Z501⟩,⟨(R Z1477 u125 125),Z4119,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R Z2141 u44 44) u58 58),Z2681⟩,⟨⟨(R u71 Z720 71),Z3873,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u65 Z1684 65),Z2300,Z2817⟩,⟨⟨(R Z948 u91 91),Z3952,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1828,Z2390,(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3233 u59 59) u64 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1022,(R Z3974 u60 60),Z1022,Z1022⟩,Z1851,Z2421⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3443,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u57 Z1234 57),(R Z4046 u20 20),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2022,Z2570⟩,⟨⟨Z596,Z3756,Z596,Z596⟩,⟨(R Z1529 u96 96),Z4139,(R Z1529 u96 96),(R Z1529 u96 96)⟩,(R (R Z2194 u44 44) u59 59),(R u54 Z2703 54)⟩,⟨⟨(R u1 Z795 1),Z3902,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1736,Z2331,Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3293,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1055 u69 69),Z3994,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1892,(R Z2459 u64 64)⟩,⟨⟨(R u65 Z399 65),Z3579,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R Z1321 u92 92) u122 122),Z4079,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,Z2060,(R Z2620 u59 59)⟩,⟨⟨Z633,Z3789,Z633,Z633⟩,⟨Z1575,(R Z4155 u60 60),Z1575,Z1575⟩,Z2254,(R u54 Z2754 54)⟩,⟨⟨(R u65 Z837 65),Z3922,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1768,Z2358,Z2902⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3320,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u7 Z1122 7),(R Z4010 u60 60),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1935 70),Z2481⟩,⟨⟨Z459,Z3644,Z459,Z459⟩,⟨Z1454,Z4107,Z1454,Z1454⟩,(R u121 Z2098 121),Z2648⟩,⟨⟨(R u70 Z677 70),Z3829,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1650 1),Z2270,(R u54 Z2776 54)⟩,⟨⟨Z895,Z3938,Z895,Z895⟩,Z1798,Z2378,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3375,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1163,(R Z4028 u12 12),Z1163,Z1163⟩,(R u7 Z1977 7),(R u57 Z2506 57)⟩,⟨⟨(R Z521 u91 91),Z3696,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1481,Z4123,Z1481,Z1481⟩,Z2150,Z2685⟩,⟨⟨(R u71 Z727 71),Z3877,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1695,Z2304,Z2823⟩,⟨⟨Z981,Z3958,Z981,Z981⟩,Z1833,Z2396,(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3237 u59 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z3978,Z1032,Z1032⟩,Z1866,Z2427⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3486,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u121 Z1252 121),(R Z4052 u26 26),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2035,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z609,Z3760,Z609,Z609⟩,⟨Z1534,Z4143,Z1534,Z1534⟩,Z2201,(R u54 Z2710 54)⟩,⟨⟨(R u1 Z806 1),(R Z3906 u20 20),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1744,Z2335,Z2854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3301,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3998,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R Z1902 u69 69),Z2463⟩,⟨⟨(R u65 Z408 65),Z3595,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u28 (R u27 Z1330 27) 28),Z4083,(R u28 (R u27 Z1330 27) 28),(R u28 (R u27 Z1330 27) 28)⟩,Z2064,Z2626⟩,⟨⟨(R u6 Z647 6),Z3803,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1583 u91 91) u96 96),(R Z4159 u60 60),(R (R Z1583 u91 91) u96 96),(R (R Z1583 u91 91) u96 96)⟩,Z2258,(R u54 Z2758 54)⟩,⟨⟨Z872,Z3926,Z872,Z872⟩,Z1775,Z2362,(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3328,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1132,Z4014,Z1132,Z1132⟩,(R u70 Z1946 70),Z2485⟩,⟨⟨Z468,Z3653,Z468,Z468⟩,⟨Z1459,Z4111,Z1459,Z1459⟩,(R u121 Z2106 121),(R (R Z2673 u20 20) u60 60)⟩,⟨⟨(R u7 Z688 7),Z3837,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1661,Z2274,Z2806⟩,⟨⟨Z911,Z3942,Z911,Z911⟩,(R Z1820 u44 44),Z2382,Z3095⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3382,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1190,(R (R Z4032 u20 20) u26 26),Z1190,Z1190⟩,(R u71 Z1993 71),(R u121 Z2523 121)⟩,⟨⟨Z562,Z3712,Z562,Z562⟩,⟨Z1490,Z4127,Z1490,Z1490⟩,Z2161,Z2689⟩,⟨⟨Z735,Z3881,Z735,Z735⟩,Z1704,Z2311,Z2834⟩,⟨⟨Z993,Z3962,Z993,Z993⟩,Z1837,Z2404,(R u57 Z3124 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470574 ok2470574)
