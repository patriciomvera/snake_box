import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7181475885) (lf 155653) (lf 155653)) (node (lf 3422871587) (lf 3309923) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311917) (lf 125359358771296) (lf 68723839311917) (lf 68723839311917)) (lf 121510330671253)) (node (node (lf 385041) (lf 1925307) (lf 385041) (lf 385041)) (node (lf 89464347826477860678582280) (lf 12482723845) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557171361) (lf 1810525)) (node (node (lf 7822230220957683957892) (lf 3211543) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702699) (lf 11275477032) (lf 11879702699) (lf 11879702699)) (lf 98530627489893313900199942) (lf 1004422578034032798)) (node (node (lf 2214830101) (lf 3350935) (lf 2214830101) (lf 2214830101)) (node (lf 3422871575) (lf 123157382692916) (lf 3422871575) (lf 3422871575)) (lf 14027432133) (lf 13208364209366475784230))) (node (node (node (lf 1597603) (lf 62129856897071) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 3342701) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557138589) (lf 136355146301546) (lf 106115557138589) (lf 106115557138589)) (lf 122610110881991)) (node (node (lf 1695903) (lf 7382745150) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 15435874309) (lf 1400875) (lf 1400875)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 963857191877664902) (lf 3244321) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 62125695672361) (lf 15033573472) (lf 62125695672361) (lf 62125695672361)) (lf 40136939708425) (lf 141302345490641)) (node (node (lf 1302559) (lf 3227975) (lf 1302559) (lf 1302559)) (node (lf 8120639529) (lf 12483166266) (lf 8120639529) (lf 8120639529)) (lf 14966989007) (lf 66528037642343))) (node (node (node (lf 1122439) (lf 7584211049) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 3539315) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 532543) (lf 119311441666201)) (node (node (lf 5570207763) (lf 3227907) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 11275395112) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530236715075) (lf 139103053717709)) (node (node (lf 101715631349911) (lf 3506473) (lf 101715631349911) (lf 101715631349911)) (node (lf 3557187619) (lf 105563317338136) (lf 3557187619) (lf 3557187619)) (lf 128106595131529) (lf 7181475939)) (node (node (lf 10671579287) (lf 3391829) (lf 10671579287) (lf 10671579287)) (node (lf 136901614280873) (lf 119860189937736) (lf 136901614280873) (lf 136901614280873)) (lf 101553310987325458780586000) (lf 136904835916005))) (node (node (node (lf 237573) (lf 206716307046456) (lf 237573) (lf 237573)) (node (lf 8486285992611741450374) (lf 3506557) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356260913) (lf 9150593986187843141784)) (node (node (lf 46732801187861) (lf 3195149) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 15033491552) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 6510338079)) (node (node (lf 50031738740763) (lf 3506485) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464594523139899412) (lf 116559507521576) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 981897982156300482) (lf 6778560549)) (node (node (lf 87046200935750735069642768) (lf 3342685) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11584825526706189451290) (lf 138552693194836) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6107586627) (lf 7449960523)))) (node (node (node (node (lf 286739) (lf 7584129101) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 3457381) (lf 11208532131) (lf 11208532131)) (node (lf 95507501207548606221221916) (lf 136354475212896) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 118761551593620)) (node (node (lf 647175) (lf 8389369917) (lf 647175) (lf 647175)) (node (lf 128104984289447) (lf 13422362629) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728417) (lf 53332555816989)) (node (node (lf 47830433718291) (lf 3408153) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 12483436602) (lf 11745452199) (lf 11745452199)) (lf 127007083520195) (lf 53332689952801)) (node (node (lf 6241361941) (lf 3473729) (lf 6241361941) (lf 6241361941)) (node (lf 1396146674166186006) (lf 12080513076) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 1695823) (lf 131407143297191))) (node (node (node (lf 172037) (lf 61030076833839) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 3342703) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100905971885) (lf 138555109113976) (lf 139100905971885) (lf 139100905971885)) (lf 122060287959190)) (node (node (lf 139273) (lf 141304224555201) (lf 139273) (lf 139273)) (node (lf 10994520702001000833058) (lf 917509) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033746499) (lf 123709890978005)) (node (node (lf 13745439023113) (lf 3457315) (lf 13745439023113) (lf 13745439023113)) (node (lf 91882494582086001678942224) (lf 15436226662) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 99135754491495030974873608) (lf 141302345474209)) (node (node (lf 6375612447) (lf 3424585) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023605) (lf 116561118134336) (lf 66524816023605) (lf 66524816023605)) (lf 16040714443) (lf 66527500754985))) (node (node (node (lf 1122313) (lf 62129856716849) (lf 1122313) (lf 1122313)) (node (lf 3154452519) (lf 3424633) (lf 3154452519) (lf 3154452519)) (lf 516155) (lf 123709622493337)) (node (node (lf 82814444134824463330082835) (lf 3326211) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 12483354682) (lf 3020251173) (lf 3020251173)) (lf 55530505183301) (lf 9298167940976811344028)) (node (node (lf 88520954912905) (lf 3244331) (lf 88520954912905) (lf 88520954912905)) (node (lf 417811) (lf 119856968712216) (lf 417811) (lf 417811)) (lf 8560262138234951729288) (lf 6913024067)) (node (node (lf 14966579351) (lf 3539285) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184537) (lf 128656283091016) (lf 136902151184537) (lf 136902151184537)) (lf 123709085573321) (lf 136904835915945))) (node (node (node (lf 630829) (lf 141303956054201) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 1105925) (lf 1384489) (lf 1384489)) (lf 11806208975238779568176) (lf 51133398278171)) (node (node (lf 86321931657363) (lf 3326221) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 15436144742) (lf 1433647) (lf 1433647)) (lf 8412634141899923931268) (lf 6376087583)) (node (node (lf 87421711769747) (lf 3424567) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973625493) (lf 125355600674856) (lf 101716973625493) (lf 101716973625493)) (lf 5436448843) (lf 15571132580)) (node (node (lf 123708011454623) (lf 3318163) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026805) (lf 126458199326806) (lf 35738222026805) (lf 35738222026805)) (lf 51132995625029) (lf 61030076801099)))) (node (node (node (node (lf 1204357) (lf 8389435469) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 3424615) (lf 1351717) (lf 1351717)) (node (lf 106115557187741) (lf 15301738596) (lf 106115557187741) (lf 106115557187741)) (lf 52232641470535)) (node (node (lf 9961593105864873607174) (lf 16980353213) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447385737) (lf 14362001413) (lf 128104447385737) (lf 128104447385737)) (lf 141300197630113) (lf 68725718605901)) (node (node (lf 5838659603) (lf 3522841) (lf 5838659603) (lf 5838659603)) (node (lf 16040452263) (lf 13422960712) (lf 16040452263) (lf 16040452263)) (lf 127007486173379) (lf 12986944728738600452128)) (node (node (lf 12684861595) (lf 3457347) (lf 12684861595) (lf 12684861595)) (node (lf 4362543157) (lf 109963645616186) (lf 4362543157) (lf 4362543157)) (lf 5302214727) (lf 127558852591782))) (node (node (node (lf 1220741) (lf 7449927727) (lf 1220741) (lf 1220741)) (node (lf 125905692565667) (lf 3482023) (lf 125905692565667) (lf 125905692565667)) (lf 9298010295745849426076) (lf 123709622509781)) (node (node (lf 1187977) (lf 1157563659344150720) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 16912449541) (lf 102816082665643) (lf 102816082665643)) (lf 97322144410151951708749891) (lf 121510733455565)) (node (node (lf 10330428900450345598996) (lf 3309861) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751783081) (lf 1187952) (lf 106114751783081) (lf 106114751783081)) (lf 114912455614661) (lf 141302345375905)) (node (node (lf 4228112407) (lf 3195211) (lf 4228112407) (lf 4228112407)) (node (lf 35737953443865) (lf 125357211287616) (lf 35737953443865) (lf 35737953443865)) (lf 1712209) (lf 62129454227497))) (node (node (node (lf 79791760605864921497911300) (lf 811091) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6912532515) (lf 3539321) (lf 6912532515) (lf 6912532515)) (lf 516127) (lf 136904298930377)) (node (node (lf 84672462880915) (lf 3482023) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094042157) (lf 13422878792) (lf 4094042157) (lf 4094042157)) (lf 97926681115943859833552900) (lf 1826911)) (node (node (lf 6789122479188201341064) (lf 3178801) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834773) (lf 128653061865496) (lf 33538661834773) (lf 33538661834773)) (lf 58829979623499) (lf 106993846205060452603936802)) (node (node (lf 35736342749209) (lf 3473751) (lf 35736342749209) (lf 35736342749209)) (node (lf 1116998273120764056) (lf 117661971955796) (lf 1116998273120764056) (lf 1116998273120764056)) (lf 1008921229187940496) (lf 128108474212521))) (node (node (node (lf 1679505) (lf 140754200232120) (lf 1679505) (lf 1679505)) (node (lf 26940786663433) (lf 1089553) (lf 26940786663433) (lf 26940786663433)) (lf 11806208974138999439392) (lf 12765570287955625000986)) (node (node (lf 117108525670547) (lf 3260687) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449485359) (lf 1106032) (lf 7449485359) (lf 7449485359)) (lf 1630279) (lf 123710025195735)) (node (node (lf 120407194820755) (lf 3359035) (lf 120407194820755) (lf 120407194820755)) (node (lf 101167217803412) (lf 136350717116456) (lf 101167217803412) (lf 101167217803412)) (lf 6241787981) (lf 1892455)) (node (node (lf 7084274890716363292816) (lf 3440993) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064504365) (lf 138552827412566) (lf 33539064504365) (lf 33539064504365)) (lf 1531274456545771588) (lf 131407411765419)))) (node (node (node (node (lf 1335431) (lf 62129856929895) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 3391851) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021045) (lf 15435956326) (lf 139100906021045) (lf 139100906021045)) (lf 1540282755446358086)) (node (node (lf 1302663) (lf 901214) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 15033171973) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595480224) (lf 53332555767837)) (node (node (lf 118207768879251) (lf 3277083) (lf 118207768879251) (lf 118207768879251)) (node (lf 35737416622121) (lf 14362484822) (lf 35737416622121) (lf 35737416622121)) (lf 8486430125394151096454) (lf 141302345490653)) (node (node (lf 14832378013) (lf 3260741) (lf 14832378013) (lf 14832378013)) (node (lf 4362543145) (lf 123157785346106) (lf 4362543145) (lf 4362543145)) (lf 7449731143) (lf 62129454243941))) (node (node (node (lf 73735) (lf 131407344877774) (lf 73735) (lf 73735)) (node (lf 125906229469349) (lf 3391859) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244511) (lf 123709622509769)) (node (node (lf 1204243) (lf 3162371) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 1187975) (lf 129204361715875) (lf 129204361715875)) (lf 111063963566275) (lf 139103322218709)) (node (node (lf 88520954929301) (lf 3375401) (lf 88520954929301) (lf 88520954929301)) (node (lf 864788446912512144) (lf 16912621692) (lf 864788446912512144) (lf 864788446912512144)) (lf 128107132035271) (lf 9445746397716005126304)) (node (node (lf 10805829787) (lf 3342673) (lf 10805829787) (lf 10805829787)) (node (lf 106115288703145) (lf 136352327729216) (lf 106115288703145) (lf 106115288703145)) (lf 53331750395977) (lf 66528037642313))) (node (node (node (lf 7379454313395251101828) (lf 2039929) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127004935774371) (lf 3391869) (lf 127004935774371) (lf 127004935774371)) (lf 105565935583390) (lf 9150593986187843240136)) (node (node (lf 46732801122323) (lf 3178761) (lf 46732801122323) (lf 46732801122323)) (node (lf 499757) (lf 14362402902) (lf 499757) (lf 499757)) (lf 117111747289283) (lf 53332690034719)) (node (node (lf 7969822190145161576584) (lf 3375413) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 98967321215016) (lf 33538661720085) (lf 33538661720085)) (lf 12175328519692063703115) (lf 6778806309)) (node (node (lf 53328528777241) (lf 3391835) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576115739) (lf 126458065109076) (lf 34638576115739) (lf 34638576115739)) (lf 5704933395) (lf 1117020816129196200))) (node (node (node (lf 1679517) (lf 2072811) (lf 1679517) (lf 1679517)) (node (lf 89462576903014139050622984) (lf 11274616837) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691389089) (lf 14967087323)) (node (node (lf 117110136316053) (lf 3178773) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 16912539772) (lf 4228243495) (lf 4228243495)) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 2214830107) (lf 3178813) (lf 2214830107) (lf 2214830107)) (node (lf 4228325399) (lf 109963242962996) (lf 4228325399) (lf 4228325399)) (lf 761933) (lf 13208364209916567371846)) (node (node (lf 2617548835) (lf 3539297) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860061) (lf 128657491050586) (lf 68723570860061) (lf 68723570860061)) (lf 1531274456545656852) (lf 7584178253))))) (node (node (node (node (node (lf 155655) (lf 8389484621) (lf 155655) (lf 155655)) (node (lf 6644097059) (lf 3375461) (lf 6644097059) (lf 6644097059)) (node (lf 68723839311901) (lf 126458870415456) (lf 68723839311901) (lf 68723839311901)) (lf 120960776315076)) (node (node (lf 647185) (lf 1794235) (lf 647185) (lf 647185)) (node (lf 89464347826477860678565896) (lf 12483338298) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 141300197728441) (lf 53332555817045)) (node (node (lf 7822230220957885309060) (lf 3227927) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702695) (lf 12080021521) (lf 11879702695) (lf 11879702695)) (lf 98531217785703672605851654) (lf 1843297)) (node (node (lf 4093911069) (lf 3375425) (lf 4093911069) (lf 4093911069)) (node (lf 4228177943) (lf 125356405981236) (lf 4228177943) (lf 4228177943)) (lf 14832771277) (lf 131407277777095))) (node (node (node (lf 873787397950718084) (lf 7584211023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 3162479) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472885) (lf 138554169589866) (lf 139101174472885) (lf 139101174472885)) (lf 119311441649815)) (node (node (lf 1695919) (lf 7382745150) (lf 1695919) (lf 1695919)) (node (lf 32438613270563) (lf 15436128358) (lf 32438613270563) (lf 32438613270563)) (lf 5033730115) (lf 105180088500219139439820828)) (node (node (lf 963857191810515078) (lf 3277089) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62126769446957) (lf 15301640209) (lf 62126769446957) (lf 62126769446957)) (lf 57729796874309) (lf 141302345490593)) (node (node (lf 2214846491) (lf 3342663) (lf 2214846491) (lf 2214846491)) (node (lf 8120639513) (lf 136351925076026) (lf 8120639513) (lf 8120639513)) (lf 16040730831) (lf 62129454243913))) (node (node (node (lf 1237127) (lf 7584211025) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 3252619) (lf 1368103) (lf 1368103)) (lf 4362592303) (lf 136903762043033)) (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (node (lf 1053944578930204834) (lf 12080021511) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 46734412128323) (lf 139103053717661)) (node (node (lf 119307817394327) (lf 3522857) (lf 119307817394327) (lf 119307817394327)) (node (lf 3557187603) (lf 109961363914776) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443769540) (lf 6778806339)) (node (node (lf 12819095707) (lf 3424597) (lf 12819095707) (lf 12819095707)) (node (lf 136901614280857) (lf 123158724870216) (lf 136901614280857) (lf 136901614280857)) (lf 101553901283135817486237712) (lf 128108608659657))) (node (node (node (lf 368645) (lf 206716307046456) (lf 368645) (lf 368645)) (node (lf 1035920284480454790) (lf 3539325) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 35738356260897) (lf 9150593986187708924056)) (node (node (lf 83417800140907063963435012) (lf 3244301) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 15301640199) (lf 12685025453) (lf 12685025453)) (lf 125908377215173) (lf 6376087639)) (node (node (lf 50031738707987) (lf 3522869) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 117659019165736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053955576194228418) (lf 13134550210374361710628)) (node (node (lf 87046201075363972919820304) (lf 3162463) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11584834533905444192282) (lf 119861129461846) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6107586579) (lf 7449960491)))) (node (node (node (node (lf 548883) (lf 7584129069) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 3539301) (lf 11476967587) (lf 11476967587)) (node (lf 95509714830349899919622172) (lf 138553498501216) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 120960574849172)) (node (node (lf 385055) (lf 208915598639164) (lf 385055) (lf 385055)) (node (lf 101716168335497) (lf 13422862408) (lf 101716168335497) (lf 101716168335497)) (lf 106115288670369) (lf 51133398294605)) (node (node (lf 2080579607) (lf 3424537) (lf 2080579607) (lf 2080579607)) (node (lf 12819226795) (lf 12885426193) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 53332555735073)) (node (node (lf 6241624093) (lf 3506497) (lf 6241624093) (lf 6241624093)) (node (lf 1396149973103722518) (lf 136351522422836) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 5436465223) (lf 130857454854342))) (node (node (node (lf 303109) (lf 7449960527) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 3375473) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 118761685827734)) (node (node (lf 270353) (lf 141303956119745) (lf 270353) (lf 270353)) (node (lf 10994736874783114616866) (lf 1089648) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570617411) (lf 123709890977997)) (node (node (lf 18143619768329) (lf 3178789) (lf 18143619768329) (lf 18143619768329)) (node (lf 91882494649641645491191824) (lf 15704342545) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12101532526851584983048) (lf 141302345441489)) (node (node (lf 2080595991) (lf 3457353) (lf 2080595991) (lf 2080595991)) (node (lf 31339638497305) (lf 117660629778496) (lf 31339638497305) (lf 31339638497305)) (lf 14966972615) (lf 57731273269289))) (node (node (node (lf 40134926082057) (lf 7584161841) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 3449251) (lf 56628003282983) (lf 56628003282983)) (lf 4228341807) (lf 136903762026697)) (node (node (lf 10134659219) (lf 3350935) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 12885426183) (lf 4094009387) (lf 4094009387)) (lf 55531042054213) (lf 9298167940976811278492)) (node (node (lf 119307817394325) (lf 3260715) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959840803) (lf 123155503644696) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769480) (lf 6913024035)) (node (node (lf 14966841503) (lf 3359063) (lf 14966841503) (lf 14966841503)) (node (lf 136901614182553) (lf 13422690376) (lf 136901614182553) (lf 136901614182553)) (lf 123709085556937) (lf 128108608430249))) (node (node (node (lf 9887797121271134814212) (lf 136904835801273) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 1089543) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238779568160) (lf 51133398212635)) (node (node (lf 99516071190675) (lf 3162383) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 15704342535) (lf 3288719403) (lf 3288719403)) (lf 8412670170696942895236) (lf 6376054863)) (node (node (lf 120407194837147) (lf 3473719) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996881045) (lf 126455112319016) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 127558718357668)) (node (node (lf 106113677893785) (lf 3342687) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026797) (lf 128657222615126) (lf 35738222026797) (lf 35738222026797)) (lf 51132995624981) (lf 61030076801067)))) (node (node (node (node (lf 1335429) (lf 8389435437) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 3457383) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472891) (lf 136354743648356) (lf 139101174472891) (lf 139101174472891)) (lf 52232641470487)) (node (node (lf 1302673) (lf 141304224522429) (lf 1302673) (lf 1302673)) (node (lf 128105521225897) (lf 14362386518) (lf 128105521225897) (lf 128105521225897)) (lf 7121298999747529801888) (lf 68725718605853)) (node (node (lf 5838725143) (lf 3162395) (lf 5838725143) (lf 5838725143)) (node (lf 16040583343) (lf 14227767313) (lf 16040583343) (lf 16040583343)) (lf 127008023044291) (lf 1585320401457250336)) (node (node (lf 14832345243) (lf 3178821) (lf 14832345243) (lf 14832345243)) (node (lf 3825639465) (lf 116560715481146) (lf 3825639465) (lf 3825639465)) (lf 6375989323) (lf 1071984270166769830))) (node (node (node (lf 1351813) (lf 110620845065368920025317422) (lf 1351813) (lf 1351813)) (node (lf 125906229436579) (lf 3506545) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808193998979228) (lf 119311441764553)) (node (node (lf 1319057) (lf 141304157438144) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 16912523388) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 139103053766869)) (node (node (lf 10330428896601853558792) (lf 3162407) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751766697) (lf 16643981329) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125765) (lf 9445746397716005191888)) (node (node (lf 6375596055) (lf 3342667) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023593) (lf 126456722931776) (lf 66524816023593) (lf 66524816023593)) (lf 53331750412361) (lf 66527500738633))) (node (node (node (lf 110512261243017) (lf 811059) (lf 110512261243017) (lf 110512261243017)) (node (lf 6912598055) (lf 3187075) (lf 6912598055) (lf 6912598055)) (lf 106115691405487) (lf 123709622395033)) (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (node (lf 401453) (lf 14227767303) (lf 401453) (lf 401453)) (lf 112713432342723) (lf 53332690034775)) (node (node (lf 7969714099905612644488) (lf 3211569) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 29140480991253) (lf 10201464856) (lf 29140480991253) (lf 29140480991253)) (lf 58829979639883) (lf 1876069)) (node (node (lf 53328528793625) (lf 3490135) (lf 53328528793625) (lf 53328528793625)) (node (lf 1116998273120665752) (lf 119860995244116) (lf 1116998273120665752) (lf 1116998273120665752)) (lf 5839167571) (lf 136904835670185))) (node (node (node (lf 1286277) (lf 136904768684216) (lf 1286277) (lf 1286277)) (node (lf 57727649128487) (lf 1187973) (lf 57727649128487) (lf 57727649128487)) (lf 106115691421881) (lf 12765570287955624935450)) (node (node (lf 117110136283283) (lf 3293455) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 16643981319) (lf 3154468903) (lf 3154468903)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 837756402579759250) (lf 3391803) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366241058964) (lf 138549740404776) (lf 103366241058964) (lf 103366241058964)) (lf 663629) (lf 61029942616103)) (node (node (lf 8264866511433774596240) (lf 3473761) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33539064504349) (lf 123159932829786) (lf 33539064504349) (lf 33539064504349)) (lf 1531274456545771540) (lf 130857655943338)))) (node (node (node (node (lf 1597575) (lf 7584211051) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 3178861) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021037) (lf 136354877866086) (lf 139100906021037) (lf 139100906021037)) (lf 1540282755446358038)) (node (node (lf 1433735) (lf 901182) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 15033475168) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933327044768) (lf 68725987057741)) (node (node (lf 118208171548823) (lf 3522847) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695688745) (lf 14630469649) (lf 62125695688745) (lf 62125695688745)) (lf 8486466157489704943750) (lf 123710025212065)) (node (node (lf 12684861589) (lf 3342661) (lf 12684861589) (lf 12684861589)) (node (lf 4362543129) (lf 125356808634426) (lf 4362543129) (lf 4362543129)) (lf 7449862223) (lf 66527500755045))) (node (node (node (lf 188423) (lf 131407344877742) (lf 188423) (lf 188423)) (node (lf 125906229502117) (lf 3424627) (lf 125906229502117) (lf 125906229502117)) (lf 4362592315) (lf 136904298930391)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 10200743943) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 123709890928797)) (node (node (lf 84122774184073) (lf 3408169) (lf 84122774184073) (lf 84122774184073)) (node (lf 864788446778294416) (lf 92369177608216) (lf 864788446778294416) (lf 864788446778294416)) (lf 128106595147913) (lf 9445746397715736690848)) (node (node (lf 10805829783) (lf 3227987) (lf 10805829783) (lf 10805829783)) (node (lf 106115288703129) (lf 138551351017536) (lf 106115288703129) (lf 106115288703129)) (lf 62127843418185) (lf 66528037642281))) (node (node (node (lf 237585) (lf 25233924200) (lf 237585) (lf 237585)) (node (lf 127005338443943) (lf 3416479) (lf 127005338443943) (lf 127005338443943)) (lf 105015844126878) (lf 8265118743802991411352)) (node (node (lf 29139004497941) (lf 3211529) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 14630469639) (lf 11879686315) (lf 11879686315)) (lf 125907840311491) (lf 53332690001999)) (node (node (lf 7969822190145161560200) (lf 3391797) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608782372) (lf 102265856147496) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410282221763) (lf 55531981545509)) (node (node (lf 53330676293661) (lf 3440987) (lf 53330676293661) (lf 53330676293661)) (node (lf 11584834534455804051498) (lf 128657088397396) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 6107619411) (lf 1117020815994978472))) (node (node (node (lf 1679533) (lf 2072795) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678582308) (lf 11275378728) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 141300197744825) (lf 14832853195)) (node (node (lf 117110136348821) (lf 3195157) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468967) (lf 10200743953) (lf 7449468967) (lf 7449468967)) (lf 56630687899719) (lf 122610245099679)) (node (node (lf 1946378261) (lf 3195197) (lf 1946378261) (lf 1946378261)) (node (lf 3825524759) (lf 116560312827956) (lf 3825524759) (lf 3825524759)) (lf 14027432139) (lf 13208364209916567371814)) (node (node (lf 2885984291) (lf 3195235) (lf 2885984291) (lf 2885984291)) (node (lf 35738221977645) (lf 14630649946) (lf 35738221977645) (lf 35738221977645)) (lf 121510599237829) (lf 7584178221))))) (node (node (node (node (node (lf 286727) (lf 8389484589) (lf 286727) (lf 286727)) (node (lf 6644129827) (lf 3391845) (lf 6644129827) (lf 6644129827)) (node (lf 68723570810925) (lf 128657893703776) (lf 68723570810925) (lf 68723570810925)) (lf 990910679573102740)) (node (node (lf 253959) (lf 138554170359994) (lf 253959) (lf 253959)) (node (lf 97318121824421) (lf 12885426181) (lf 97318121824421) (lf 97318121824421)) (lf 106115557105825) (lf 53332555817037)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 12080783412) (lf 12819243183) (lf 12819243183)) (lf 98531217821735768159698950) (lf 53332690051153)) (node (node (lf 6241394717) (lf 3408193) (lf 6241394717) (lf 6241394717)) (node (lf 1396149973103820838) (lf 126455917625396) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 14832738501) (lf 131407277777063))) (node (node (node (lf 1089541) (lf 7584210991) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 3285391) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 139101174472877) (lf 16643981424) (lf 139101174472877) (lf 139101174472877)) (lf 122609976533143)) (node (node (lf 927837191354318982) (lf 141304224751841) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 15704342533) (lf 58827831894059) (lf 58827831894059)) (lf 5570601027) (lf 105181121531399715726983196)) (node (node (lf 1253401) (lf 3293473) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 15302008932) (lf 62126769446953) (lf 62126769446953)) (lf 12101532530700077023300) (lf 141302345474265)) (node (node (lf 2214846487) (lf 3375433) (lf 2214846487) (lf 2214846487)) (node (lf 35737953542185) (lf 138550948364346) (lf 35737953542185) (lf 35737953542185)) (lf 13893198023) (lf 62129454243881))) (node (node (node (lf 1368199) (lf 7584210993) (lf 1368199) (lf 1368199)) (node (lf 2751782947) (lf 3375481) (lf 2751782947) (lf 2751782947)) (lf 4362592287) (lf 123709622493385)) (node (node (lf 5570224147) (lf 3260675) (lf 5570224147) (lf 5570224147)) (node (lf 1417261) (lf 12080701492) (lf 1417261) (lf 1417261)) (lf 55531042021443) (lf 9298167940976811344076)) (node (node (lf 119307280507017) (lf 3162411) (lf 119307280507017) (lf 119307280507017)) (node (lf 483379) (lf 116558433779736) (lf 483379) (lf 483379)) (lf 7969930299079227113608) (lf 6778806307)) (node (node (lf 14966579355) (lf 3473749) (lf 14966579355) (lf 14966579355)) (node (lf 106115288604825) (lf 125357748158536) (lf 106115288604825) (lf 106115288604825)) (lf 101553901350691461298487312) (lf 128108608659625))) (node (node (node (lf 368669) (lf 141303956185305) (lf 368669) (lf 368669)) (node (lf 1035923583082487942) (lf 3383707) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 35738356228129) (lf 1794139)) (node (node (lf 83418980732527781374738436) (lf 3260685) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 15301927012) (lf 12684992677) (lf 12684992677)) (lf 125908377247941) (lf 52232909938719)) (node (node (lf 10404224882845128286226) (lf 3359031) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447589) (lf 119858042454056) (lf 103916265447589) (lf 103916265447589)) (lf 1053962173398221003) (lf 128108474179749)) (node (node (lf 106113677910169) (lf 3211615) (lf 106113677910169) (lf 106113677910169)) (node (lf 855787295844155546) (lf 123159664394326) (lf 855787295844155546) (lf 855787295844155546)) (lf 102157552558725185994768402) (lf 7181459531)))) (node (node (node (node (lf 548899) (lf 8389533773) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 3359079) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187765) (lf 126459138850916) (lf 106115557187765) (lf 106115557187765)) (lf 990910679573102740)) (node (node (lf 647199) (lf 17249050845) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 14227767301) (lf 128105521160359) (lf 128105521160359)) (lf 141300197695665) (lf 68725718605909)) (node (node (lf 47830836387863) (lf 3473689) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 12886089792) (lf 16040452267) (lf 16040452267)) (lf 127007486189767) (lf 1585320401457348688)) (node (node (lf 10805813403) (lf 3522881) (lf 10805813403) (lf 10805813403)) (node (lf 1396149972701069334) (lf 138550545711156) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 6376005711) (lf 130857454854310))) (node (node (node (lf 565253) (lf 7449960495) (lf 565253) (lf 565253)) (node (lf 125905424130211) (lf 3441009) (lf 125905424130211) (lf 125905424130211)) (lf 7084401006900703232156) (lf 999917878962077846)) (node (node (lf 401425) (lf 141304157634784) (lf 401425) (lf 401425)) (node (lf 10994736881380184383522) (lf 16643981317) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 6644359235) (lf 139103322218715)) (node (node (lf 31338296188951) (lf 3195173) (lf 31338296188951) (lf 31338296188951)) (node (lf 91882494649641645356941328) (lf 15704662122) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 12101532530700077023240) (lf 123709622460577)) (node (node (lf 4228112411) (lf 3490121) (lf 4228112411) (lf 4228112411)) (node (lf 66524279119913) (lf 119859653066816) (lf 66524279119913) (lf 66524279119913)) (lf 16040714439) (lf 66528037642341))) (node (node (node (lf 79790579942186610048679940) (lf 7583965233) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912548903) (lf 3473785) (lf 6912548903) (lf 6912548903)) (lf 4228341791) (lf 119311307448473)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (node (lf 368683) (lf 12886007872) (lf 368683) (lf 368683)) (lf 55531042086981) (lf 9298154428528259072156)) (node (node (lf 119307280490633) (lf 3309867) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959840787) (lf 125354526933016) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443753096) (lf 7181459523)) (node (node (lf 1318945) (lf 3408215) (lf 1318945) (lf 1318945)) (node (lf 864792845361676440) (lf 136352864600136) (lf 864792845361676440) (lf 864792845361676440)) (lf 941365585509941392) (lf 136904835899593))) (node (node (node (lf 1286289) (lf 140754200363224) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 139269) (lf 22542605918217) (lf 22542605918217)) (lf 11806208975238779502624) (lf 52232909905947)) (node (node (lf 117108257235091) (lf 3211535) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 15704580202) (lf 3288719399) (lf 3288719399)) (lf 8412670172895966150788) (lf 6376054815)) (node (node (lf 102814874558611) (lf 3506487) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442524836) (lf 128654135607336) (lf 103366442524836) (lf 103366442524836)) (lf 630859) (lf 15369535652)) (node (node (lf 123705863938201) (lf 3375457) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026781) (lf 14362214486) (lf 35738222026781) (lf 35738222026781)) (lf 46734814781461) (lf 58830516477995)))) (node (node (node (node (lf 1597573) (lf 13429734147099646853164) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 3506535) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399665325) (lf 138553766936676) (lf 103916399665325) (lf 103916399665325)) (lf 47834326425623)) (node (node (lf 1433745) (lf 140754468700348) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 14630469637) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545776) (lf 53332555767885)) (node (node (lf 84023517438318590189256710) (lf 3195163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959783715651750) (lf 14228267092) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023109831) (lf 1585320401323032608)) (node (node (lf 10805813397) (lf 3195205) (lf 10805813397) (lf 10805813397)) (node (lf 3825639449) (lf 117660227125306) (lf 3825639449) (lf 3825639449)) (lf 7449731147) (lf 130857387475110))) (node (node (node (lf 1613957) (lf 131407411994831) (lf 1613957) (lf 1613957)) (node (lf 99517413531813) (lf 3539313) (lf 99517413531813) (lf 99517413531813)) (lf 1564735) (lf 136903762043093)) (node (node (lf 1450129) (lf 141303889002688) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 1187847) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 121510733455517)) (node (node (lf 10330428900450345598984) (lf 3227943) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 797232803100295312) (lf 16644186232) (lf 797232803100295312) (lf 797232803100295312)) (lf 128106595147973) (lf 8302034753247350751392)) (node (node (lf 6375858207) (lf 3178833) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023577) (lf 128655746220096) (lf 66524816023577) (lf 66524816023577)) (lf 62127843434569) (lf 66527500738601))) (node (node (node (lf 6198790635083801870468) (lf 679987) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811084653856798556166) (lf 3219847) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691405471) (lf 136904298930329)) (node (node (lf 29138736029715) (lf 3547567) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 14228185172) (lf 4094009381) (lf 4094009381)) (lf 117111478853827) (lf 53332690034767)) (node (node (lf 7969822190145161576596) (lf 3260721) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286613) (lf 136349643374616) (lf 33538930286613) (lf 33538930286613)) (lf 12175256455500821782594) (lf 57731139264549)) (node (node (lf 53330676293663) (lf 3539287) (lf 53330676293663) (lf 53330676293663)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (lf 6107603027) (lf 1117020816129425576))) (node (node (node (lf 1679493) (lf 1153058409375531192) (lf 1679493) (lf 1679493)) (node (lf 26940786647049) (lf 10200743941) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421857) (lf 12765561280206010400794)) (node (node (lf 99516339658901) (lf 3326223) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 16644104312) (lf 4228243499) (lf 4228243499)) (lf 56629748359235) (lf 123710025162959)) (node (node (lf 981871590655615122) (lf 3440955) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163456660) (lf 102266661453876) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755205) (lf 61029808365607)) (node (node (lf 8265006124671624773776) (lf 3490145) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570860085) (lf 125358956118106) (lf 68723570860085) (lf 68723570860085)) (lf 1531270608053633044) (lf 7584178277)))) (node (node (node (node (lf 1335443) (lf 7584211047) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 3195245) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100906021021) (lf 138553901154406) (lf 139100906021021) (lf 139100906021021)) (lf 1540278906820018198)) (node (node (lf 1695879) (lf 770110) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 15301640197) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602263833815416992) (lf 68725987057693)) (node (node (lf 118208171532435) (lf 3178785) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446959) (lf 14630920282) (lf 62126769446959) (lf 62126769446959)) (lf 1646665) (lf 123710025179345)) (node (node (lf 14832345237) (lf 3162439) (lf 14832345237) (lf 14832345237)) (node (lf 8120705081) (lf 126456320278586) (lf 8120705081) (lf 8120705081)) (lf 14027448523) (lf 57731273498697))) (node (node (node (lf 319495) (lf 131407344681134) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 3473779) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4362592303) (lf 123709622509721)) (node (node (lf 1812111379) (lf 3195139) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 10201653272) (lf 837765199746654370) (lf 837765199746654370)) (lf 42336097181763) (lf 139103322218701)) (node (node (lf 101715094462613) (lf 3424553) (lf 101715094462613) (lf 101715094462613)) (node (lf 434227) (lf 98966247473176) (lf 434227) (lf 434227)) (lf 128107132035269) (lf 9445746396616225063072)) (node (node (lf 12819112095) (lf 3277139) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184565) (lf 116561655005256) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192781) (lf 62129453998121))) (node (node (node (lf 368657) (lf 206716307046456) (lf 368657) (lf 368657)) (node (lf 127005338427555) (lf 3441021) (lf 127005338427555) (lf 127005338427555)) (lf 1581121) (lf 9150593986187843240088)) (node (node (lf 46731190542357) (lf 3227913) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 14630838362) (lf 11611234469) (lf 11611234469)) (lf 125908377182403) (lf 6510338135)) (node (node (lf 1269787) (lf 3424565) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782356) (lf 105564391079976) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206375243971) (lf 7047258149)) (node (node (lf 53330676293657) (lf 3178845) (lf 53330676293657) (lf 53330676293657)) (node (lf 11584834534455804051482) (lf 14227996756) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5839151171) (lf 1925227))) (node (node (node (lf 918828892453732484) (lf 2072763) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347790445215167578120) (lf 12080021509) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197744801) (lf 14967070923)) (node (node (lf 6641530511650192507012) (lf 3227925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449600047) (lf 10201735192) (lf 7449600047) (lf 7449600047)) (lf 56630687883331) (lf 1008928926708908190)) (node (node (lf 4093878299) (lf 3277117) (lf 4093878299) (lf 4093878299)) (node (lf 4228276263) (lf 117659824472116) (lf 4228276263) (lf 4228276263)) (lf 13758980293) (lf 13208337187768711561254)) (node (node (lf 6644080675) (lf 3228003) (lf 6644080675) (lf 6644080675)) (node (lf 35738221977629) (lf 136354072559706) (lf 35738221977629) (lf 35738221977629)) (lf 121510599237781) (lf 8389484645))))) (node (node (node (node (node (lf 548871) (lf 8389533797) (lf 548871) (lf 548871)) (node (lf 87650737709102135901454371) (lf 3424613) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570810909) (lf 15033303136) (lf 68723570810909) (lf 68723570810909)) (lf 120960776315028)) (node (node (lf 385031) (lf 2072701) (lf 385031) (lf 385031)) (node (lf 101716168335525) (lf 12885991488) (lf 101716168335525) (lf 101716168335525)) (lf 141300197728433) (lf 68725987057755)) (node (node (lf 1677910035) (lf 3375385) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 12482723857) (lf 16040468655) (lf 16040468655)) (lf 118210990497987) (lf 53332690051105)) (node (node (lf 4093878293) (lf 3440961) (lf 4093878293) (lf 4093878293)) (node (lf 1396149973103820822) (lf 128654940913716) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 990906280989769924) (lf 128108608413863))) (node (node (node (lf 73733) (lf 7449960551) (lf 73733) (lf 73733)) (node (lf 88255274414894044227608580) (lf 3309935) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139101174472861) (lf 16912449648) (lf 139101174472861) (lf 139101174472861)) (lf 122060287959238)) (node (node (lf 1187857) (lf 141304224751809) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 15704563818) (lf 58827831861283) (lf 58827831861283)) (lf 6644342851) (lf 105181121531399715726917660)) (node (node (lf 18143619768341) (lf 3391779) (lf 18143619768341) (lf 18143619768341)) (node (lf 91880723694654925561987088) (lf 15435874321) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12101424440460528091144) (lf 141302345474257)) (node (node (lf 4228128799) (lf 3408201) (lf 4228128799) (lf 4228128799)) (node (lf 35737953542169) (lf 109964048269376) (lf 35737953542169) (lf 35737953542169)) (lf 14966972619) (lf 66527500755017))) (node (node (node (lf 1630343) (lf 62129856913489) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 3408249) (lf 56627600613411) (lf 56627600613411)) (lf 4228341807) (lf 136904298930389)) (node (node (lf 5570256915) (lf 3293443) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 12482723847) (lf 3288703019) (lf 3288703019)) (lf 46734412161093) (lf 8265136760400524181660)) (node (node (lf 119309428007063) (lf 3195179) (lf 119309428007063) (lf 119309428007063)) (node (lf 417827) (lf 117657945423896) (lf 417827) (lf 417827)) (lf 8560226109437932765320) (lf 7181492323)) (node (node (lf 12819095703) (lf 3490133) (lf 12819095703) (lf 12819095703)) (node (lf 136902151184553) (lf 126457259802696) (lf 136902151184553) (lf 136902151184553)) (lf 114912858317001) (lf 136904835915977))) (node (node (node (lf 630813) (lf 141303956185273) (lf 630813) (lf 630813)) (node (lf 1035923583015338118) (lf 57349) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 35738221944865) (lf 52233044189211)) (node (node (lf 83418980840616371454885892) (lf 3293453) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 846773498580123812) (lf 15435874311) (lf 846773498580123812) (lf 846773498580123812)) (lf 7822338331541218279556) (lf 6376087631)) (node (node (lf 10404368998033204142098) (lf 3408183) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447573) (lf 123156577386536) (lf 103916265447573) (lf 103916265447573)) (lf 1679437) (lf 15571132612)) (node (node (lf 123705863954585) (lf 3277151) (lf 123705863954585) (lf 123705863954585)) (node (lf 1548349) (lf 125358687682646) (lf 1548349) (lf 1548349)) (lf 1744981) (lf 7181459499)))) (node (node (node (node (lf 9518817198302440767492) (lf 8389533741) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 93469629776035) (lf 3408231) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115557187757) (lf 128658162139236) (lf 106115557187757) (lf 106115557187757)) (lf 1761367)) (node (node (lf 647215) (lf 17249050813) (lf 647215) (lf 647215)) (node (lf 128104447402121) (lf 14228168788) (lf 128104447402121) (lf 128104447402121)) (lf 141300197695649) (lf 51133398294557)) (node (node (lf 5838675991) (lf 3490073) (lf 5838675991) (lf 5838675991)) (node (lf 12819226791) (lf 13422362641) (lf 12819226791) (lf 12819226791)) (lf 127008023060679) (lf 1585320401457348640)) (node (node (lf 10537361557) (lf 3547567) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 105565599039546) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 1071984270166769830))) (node (node (node (lf 1122437) (lf 7449927759) (lf 1122437) (lf 1122437)) (node (lf 99517413499043) (lf 3457393) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401632412) (lf 122060220711062)) (node (node (lf 663569) (lf 141304157634752) (lf 663569) (lf 663569)) (node (lf 96218878664867) (lf 16644087928) (lf 96218878664867) (lf 96218878664867)) (lf 6644392003) (lf 123709890977949)) (node (node (lf 18143619751945) (lf 3227941) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783085) (lf 917521) (lf 106114751783085) (lf 106114751783085)) (lf 12101532530700077006856) (lf 141302345441441)) (node (node (lf 6375596059) (lf 3539273) (lf 6375596059) (lf 6375596059)) (node (lf 66524279119897) (lf 123158187999296) (lf 66524279119897) (lf 66524279119897)) (lf 16040845519) (lf 62129454227529))) (node (node (node (lf 79791760533807327459983364) (lf 13577312605488242360368) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628003266595) (lf 3506553) (lf 56628003266595) (lf 56628003266595)) (lf 516143) (lf 136903762026649)) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 13422362631) (lf 3288703013) (lf 3288703013)) (lf 97926681079912863791333380) (lf 9298167940976408625308)) (node (node (lf 119309428072601) (lf 3522863) (lf 119309428072601) (lf 119309428072601)) (node (lf 1482805) (lf 126454038577176) (lf 1482805) (lf 1482805)) (lf 50032947060803) (lf 7181459491)) (node (node (lf 53328528793629) (lf 3424599) (lf 53328528793629) (lf 53328528793629)) (node (lf 1116998273120764072) (lf 138551887888456) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1008921229322190992) (lf 136904835899561))) (node (node (node (lf 1417361) (lf 140754200363192) (lf 1417361) (lf 1417361)) (node (lf 57727112241189) (lf 1187845) (lf 57727112241189) (lf 57727112241189)) (lf 11806208975238511067168) (lf 12765570287955625001034)) (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228259887) (lf 917511) (lf 4228259887) (lf 4228259887)) (lf 8412670172896167501956) (lf 105784551419033653416149022)) (node (node (lf 120407060603027) (lf 3522871) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366442524820) (lf 11275206696) (lf 103366442524820) (lf 103366442524820)) (lf 5436448837) (lf 127558718357668)) (node (node (lf 123708011454617) (lf 3408225) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311931) (lf 136353804124246) (lf 68723839311931) (lf 68723839311931)) (lf 51132995510293) (lf 13355938164155175485482)))) (node (node (node (node (lf 1204359) (lf 1957999) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 3539303) (lf 55528894275619) (lf 55528894275619)) (node (lf 103916399665309) (lf 128658296356966) (lf 103916399665309) (lf 103916399665309)) (lf 52232641372183)) (node (node (lf 1695889) (lf 7449862207) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 14630821978) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545760) (lf 68725987057749)) (node (node (lf 87421443301523) (lf 3244315) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 14362001425) (lf 1450033) (lf 1450033)) (lf 7896134315035445444742) (lf 123710025212113)) (node (node (lf 12684894365) (lf 3227973) (lf 12684894365) (lf 12684894365)) (node (lf 8120639541) (lf 119859250413626) (lf 8120639541) (lf 8120639541)) (lf 6375989319) (lf 1908841))) (node (node (node (lf 1105927) (lf 131407411994799) (lf 1105927) (lf 1105927)) (node (lf 125905692598437) (lf 3359091) (lf 125905692598437) (lf 125905692598437)) (lf 4362592315) (lf 119311441764505)) (node (node (lf 1712273) (lf 1157563659344150720) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 1105937) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 123709890928845)) (node (node (lf 10330428900450345582600) (lf 3309863) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 864788446912544912) (lf 16912449553) (lf 864788446912544912) (lf 864788446912544912)) (lf 110514274869385) (lf 9445746397716005191840)) (node (node (lf 86441664369572614550798358) (lf 3211601) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279021593) (lf 12885819456) (lf 66524279021593) (lf 66524279021593)) (lf 62128917192783) (lf 57731139051561))) (node (node (node (lf 7379382255801213173892) (lf 203416228479026) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218610196643) (lf 3375485) (lf 96218610196643) (lf 96218610196643)) (lf 105565935583406) (lf 136903761928345)) (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (node (lf 368677) (lf 14362001415) (lf 368677) (lf 368677)) (lf 125907571876035) (lf 6510338139)) (node (node (lf 7969822186296669536392) (lf 3309873) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638464533) (lf 138548666662936) (lf 31339638464533) (lf 31339638464533)) (lf 12175328513094859710530) (lf 6778806341)) (node (node (lf 35736342732825) (lf 3359067) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638710399003) (lf 125358553464916) (lf 34638710399003) (lf 34638710399003)) (lf 5704933443) (lf 1049465172316979368))) (node (node (node (lf 1417373) (lf 1153058409375531192) (lf 1417373) (lf 1417373)) (node (lf 57727649128485) (lf 10201636888) (lf 57727649128485) (lf 57727649128485)) (lf 141300197744829) (lf 12765570287405265141786)) (node (node (lf 117108525703317) (lf 3490067) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 16912449543) (lf 7449468971) (lf 7449468971)) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 1286173) (lf 3522875) (lf 1286173) (lf 1286173)) (node (lf 4228325415) (lf 105565196386356) (lf 4228325415) (lf 4228325415)) (lf 630853) (lf 61029808136231)) (node (node (lf 1335331) (lf 3514795) (lf 1335331) (lf 1335331)) (node (lf 68723570860077) (lf 126458467762266) (lf 68723570860077) (lf 68723570860077)) (lf 12544200348022960848916) (lf 8389533803)))) (node (node (node (node (lf 1597587) (lf 62129856897103) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 3309933) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557138605) (lf 15704391786) (lf 106115557138605) (lf 106115557138605)) (lf 1540282755446259734)) (node (node (lf 1433759) (lf 7382745150) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 15301910628) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1597507) (lf 68725718556749)) (node (node (lf 711652314142883974) (lf 3211553) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737416605737) (lf 15033171985) (lf 35737416605737) (lf 35737416605737)) (lf 44535120453701) (lf 141302345490649)) (node (node (lf 14832607389) (lf 3211591) (lf 14832607389) (lf 14832607389)) (node (lf 3825541145) (lf 128655343566906) (lf 3825541145) (lf 3825541145)) (lf 14027448519) (lf 57731273498665))) (node (node (node (lf 581639) (lf 131407076245678) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 3506547) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4362592287) (lf 136903762043081)) (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 11274616839) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734143692867) (lf 139103322218653)) (node (node (lf 119307280507029) (lf 3457321) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959857203) (lf 102264782405656) (lf 3959857203) (lf 3959857203)) (lf 128107668906181) (lf 6913040483)) (node (node (lf 14966595743) (lf 3375445) (lf 14966595743) (lf 14966595743)) (node (lf 101716973658265) (lf 117661166649416) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192777) (lf 66527500509225))) (node (node (node (lf 630801) (lf 25233924152) (lf 630801) (lf 630801)) (node (lf 783718705347707014) (lf 3473789) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356260921) (lf 9150562459341049888920)) (node (node (lf 46732801155093) (lf 3178765) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 15033171975) (lf 12684992683) (lf 12684992683)) (lf 117111747322053) (lf 6510338127)) (node (node (lf 50031738724379) (lf 3473717) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363446580124630417428) (lf 109962437656616) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314784459) (lf 57731139018789)) (node (node (lf 87045020344130017658339344) (lf 3277149) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11584834534455803985946) (lf 136353669906516) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 5839151123) (lf 7449960547))) (node (node (node (lf 253969) (lf 1925339) (lf 253969) (lf 253969)) (node (lf 89464347826474012186542088) (lf 12080685108) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115557171377) (lf 999920078253801626)) (node (node (lf 7822122132367603810436) (lf 3277077) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91277957943850287122169894) (lf 11274616849) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630687948871) (lf 1008928926440472734)) (node (node (lf 6241361947) (lf 3309885) (lf 6241361947) (lf 6241361947)) (node (lf 4228276247) (lf 119858847760436) (lf 4228276247) (lf 4228276247)) (lf 14832738507) (lf 13208364209916567142438)) (node (node (lf 2886000675) (lf 3260771) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311925) (lf 138553095848026) (lf 68723839311925) (lf 68723839311925)) (lf 119311307415701) (lf 7181475917))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x234c4b08807153a1f3443983bd14fa389e19e835e9c432a44082802d0052009c710863b0c7e2a6454481dd026e242c48688cf11a227c44d58aa90b7e1c4c2938e258da2340a711c5bf0a5d38865488e1f820a34e270ecd371939381e7038ce8928723544a14e1b903a226270cca4b1279385e626888a9c2b28246534ce9805a00ac6744c4d989a2572709cc4d1385384640e8e0f8e7e1de2706c73f0ef92136426852e9c17365c5464e098e7e20743cc877a9c0f376c49d4e058a4e2a22701c50f0f1533f63cd8cfc9c0337a44844dff861e02926fec5f90b7e270c38a8dfb919e27c26fcc823104a02426fbc98508d537d6373882b114537ce6f489849bd7243c4698dea9be31b7c389858f8b1e22626f7c9790815366e01580270f2e1f4c6cd4ded877a21c26f5ca4f10bd37a652d895a9bcf35e43144ce1805600a46704de5805a009c3cb8de38a5e16fc5544de18f4e21826efccc3152a37763788628999f00ac0148ccf10e136fe31f8dbe9bb7296c5024dd998ba24e26ebc1371bab293c6e9c9f7121d37464368dcf8f8e37365548dcb9542372640e889a9b8f12cc3014d639ac6227455086d11b8b143c3164dc389be180a6e0c96514ca260a6dfc86d1b73090c6588db89b7b233c524491394a6244a6ddca491496261a6dccaa10fa6093453c4db7849a2a826dac7d31a1936ce44e859b113536c636b8daf8122059c4768dad94aa24526d5c7970056009c6d4c283064a2aa26d3c64b10e5369636e889c9b4718642cc88989b43208c44c4d9f86ca1da26cec27914f1366e13f8a789b2b00ac01483ff06c636544ad4d99927e11a446889889b2f00b40148d8a9b2b23344c2889b108a11a26c9c87d1501364611c87d10ed1363e5268c890ef53636272807c9b17174c2fa4d8987de222a6c3c95f04fe3616468893e9b0713643014d818d2e17e26bfc7c91afb0f1c4374d7b922a29544804d798da222626bbcd7310bd35d64308d73911635c65238d6f94b629626b6c63b1ad722ac4364d69908614ba6b3c63510e5359631a8870998700b40148cc29ac7226c40e8aa89ac318d44364d5f8c6a35763e088729ab70ef44374d598c7e21b26abc02b00520cf41af83851aab31744ac4d538bf235463418697152a21ec5584d4f940a1dec6a6c8cd141d346e39f8d1a9a971b5c44e4d3b83ba34ec54c4d498da218a26a3c7a91a85351640b889a9a8700ac0138cd599aa09fa672cce5127d350637d862e9a7f00b40148a47119a27042fa8d3d951a34ee3188d398c5234de368889c99c7338c4b24d35902e1e32699c6310c5134c6696835a92c723544b14d2b9a562702697c35f1a5b256c695c8cd1a53291c42f4425884a01f2693c861148e349652d895b06bd348e2fa8d2191a6271a68fc8a710e1347645288709a3700b401580270ec6281468cc8cd134e14ac278862a941317d45048a311389345e1af8d15938e344e4fb89609a23269c687ca5b138134361e088729a170d7c3b18d09990a257a683c4e30edd341611c87689a0713c43174d01877208e414b4cff8772103467d4cfd99f62a72677c73f19dd33ee11c836c99f300b40138cb51512218452688d1135614ac67bc4f10f2133d64038a9c99e71de4678cca9148933be016802b0ec632544304ced9492292c5164ceb8d0e222a674c73f0ec5339e4d58ce594622932671c8d7148a217a49aca4312693386667886e99931ea46648aa099bf0f6c4b8c8d712e1337619f8cdb805600a41af4cd98a1e330266bc28319ab32fc49f4cd389c61532668ccbb1281333e1de835f14f933363e0886c9977234c4d64cb5805a00ac0148cb50a1e291c66088cd151a270450285f510a21d8c65d4ccb8c9621b2664c7970f7e2a24663c50f0f21268652189a0996b32c465a4cc58e8e215a661c5d50be93306319862a997f23445268860997b235c522886099772a743e1879099732184649cc9312b532ce0168027196532de211849c996b218c5564cb38a56162c2974cb18a1e1f1c3c84caf9232252e512894a995b0cfc1fa835a99570cf41c9824d06be1df44ac8ca994ca2832653c4cb0ec5329632a887099472034407806a994313942ff83730842327e20f807c993b18d43144c9b8b5a0c4c0524c999032300a64bca0d14ca24e264aca051927296c5234c918226044462a4c8f9696037c5c04c8d870a1dec645c96b191328c45094c8781a617ca63ec8df18f932164688a089907043c1c34c81899617c263fc24d070931d663a89ca98fb202c0354c7b919a256c1ae4c79919a27042f94c7781b217ca63ac8d7137d31ce3b687670f9e08f2638c8d713961862637c8ed18db01ac45fc8bf11c131ae40c877a98d31fd46024c6791760364632c8b9001d318e007806b1172294c46f4c61870a317e5228c5d94ca259262dc44911353166287862698af132c5e14c5584a2094c629c00f012222f452a88ec98a323b40484c4f900e301a626c8cf14b9312e51b8a65148931261ce8bb6988f1e8442e4c4584221db2621c7ad10b931060798608987f08ac1b84c3d89c61d9a61dc0f90c1130e61ce885e986f1e8442d4c3584721daa619cb850f422e22617cc2f185930c65ec87a117b930be61783a1073a08e45ae4c2f871e0db4616c397073a2dda615cc2b1826306c3cc8c24985730ac60687a1182130ae3cd87ad1831) (ReplayFast.packedGroup 6 0x18453a864310e2018453a8643127a29f4015802907920f2c5428a79067a0d7c4ad88cd127636ac4364d3b837e07d2692caad127a29f469d8d25153222ac4528a8515622aa42208d949a4b355c49e8a7d00c229d469e8a85114e2ac455486dd1bbe1b744398dbf1a4a2a226dfc7c71c5936e652d893a9aaf24f453e806114ea0f241e58867150a29e42208d571136090c12688170f1a2a8269ec6dd1c5534ee556893d14fa018453a81051522190c69d8d3c9a4b00ac014833d1a4a36fa69ec02d005600a4013862b10e613c43cb8d3d151214ac4d388cd12b6389a69ecdb91a7934ee0308a750c8604141e48d3b1509373622084689a7738c43144ccf9496273a49ec93d199e2a1469d8ded00c229d41e1886f0c9e195c32a8a8d1512373454c4c7598ea18626dbca65139534ee6678a85127a018453a83c3020a29bc53480251156229c54c8ab115521b746ef88731a7629e46db8de5951201640ac8157039a03e46f28a8c9bbf193c32b8a8d1512365c34b85bf1386373e6fd870c9b9b365c4e088cd1b7d36de3e38db71a7934ee3cb87cf0f9236d454e8aa1151233a46ed8dbe999f24f46ce87970056009c2208d3b155229e41928283199e373c5444d9d80c229d41e1844110e6366e32a8d939b4a2a6249eca9100c229d41e1864310e221cc082893d150a22ac4538a9915622aa470e8e2f151a36041c189c11a7a23346df8a889a9f0c94141493d9522018453a83c30c8624f44394d3f8f2e1f3c3e48d3f153a2a841c1873f103a353c6744d639952280a69ec7970f9a1f1c69e8d9a9a5f34bc5504d3f8f92372a49ec4410f2e018453a8643020a29bc534802b004e009469d8a7915520c94141893d119e261c6b1846f00b207340ac4d3d9542381c54e4d3b8f923732030c10f00c134be6748a9c92f729544bd49e38e8e1e84096c4fb0ef10186030812d155a0ebc487c02b00520cf4697458f8b1a163a030ca7d1b26009c014812d155a0e8c54881050216243c5428deb026e07340308a6d10be291c52688cd11a2270449f89ab1a76226c44e859b1c762a640f1891d1176278c3778cc31a7934ee0158027086a0e0c2248a81081a126424b831707723672487c02700520e8c42f8a4f11a6243c09b81dd1532291c46689c1148a235c4b28a91088234fc69d8855151a330c71b4d93825a2ab454881051bbe2a147028ab111522a641d1885f0052009c5238a4d149e233446888d3138226ac48781371c7622742248d929c4700b401387b91c45360601680291b0138fe206836c9a8f09346a34e05804e00a40968aad0746217c52788d3121e04dc52688d11356042c082806114da00b45338e3f1532078c48e8aa9117623ac6fc889b1132113c0488d490b2e163431c8e049bf329b45338df89c7f04b44438703115938f601580271a8e09fc55087bf0a1e2a2271dc02d0052009c36887090e0e17e454686290c5e18cc2788e049bbf04b408581051bbd38e61c1846e9bbf2ab41d18a91005a00a4013885f148a291c52788d7119a234c4b289c1121e04dc0ee8a991bbe18c454685f51986215471bca6d14ce110444d889d070a166c37782fb11eb27ac465c091119623d26efc02700522ab41d1885f149e234c4878137148e23344e08a910882077454c8ddf1a762a32096c10f025938d6450846f10921c4a719c3f507b938862df871299c30d8c1ff83e91b262ac2667c02d004e250446989ad113a185c295412d95220414667812d19c20e3c43787971bfa18fc5448635151a18ec54c802d0052009c6a885f91bc7270446689a71bc537f61c7887099c3338431d86350c7e2a645468a891bca0e6c5424de5805a00a44538ab115521a5c6fe4dd19382296c4f74ce1805a00a41cd8a851156229c54c8ab11552338454686970bf2270446689ef1a921c3a670c38f005a009c64e862b0da221cc278879719c22a242df852b0e2637ec4d44ce18fa60e7c53c4ccf952238846708cce9a3321542fa4ce18c7e2a2431a8a8d0c762a6471a8a85005a00a46a885f91382271c46688d312c236fc4378ce1077a34626dfc9a71bc9346619e8a7c999f388454881051a322a146f68a7d067a36fc468895f199d34660828a911c4211047198a8d1ba22a2471a8a9910da1e5c6ef802d004e34644e04e35805a00a401381dd026e24246a9c8cd1382354a719cc9d1c631b44715c441113936fe43687970c5613c40168027127e26ac2958a891b7e366a712c4b30a3138865488105005a00a40138e211c5618ec31a863f15322a345448441150a229c5588e25155138ae710843515220414016802b0052009c7158a851156229c54c8ab1155238bc54686970bf227044e189c7119a233c4698909127629744b08137111607341f38807153a38c443984930f2e1f3c18b828314f138c60158029077a29f41bf835e9c5f2aa44538ab111562a640168027193a18ac36884f11c5e2a242df85271352233c4f8870d0d0e2a542248883150138be64e862b0da2143c716ce1b154138ae2208e209c5320bc44c4e21952204140168029004e388454288ab114e2a645588aa91c3a18d431f8a8d1512389634b85bf0bf2270446689a713de149c712870c9c3b00b401480271c522a242df8e1d151a1a5c2fc89c1119a269c4f785270e1a13c4368862c9c5300b401580291c3a2a3434b85f9138e)) (q (ReplayFast.packedGroup 6 0x33f61bd8a051522018453a83bf00a604140ab80f9151a365c4e088cd148e216c67e806114ea041402983bf02ae03e45468159032a2814548837b14de00943cb854b0a9216046cd807d150a08d4199829e99fb2814548837b00c229d40828053077e055c07c8a8d1b2e26fc46b89cb0ba60564278861919fa2a146cdcd97138223345238c3899fb07bc36e8a98940b018453a81050c8228143154ce9919a27bc3874a059bd6018453a810500a60efc320815701f22a341bd80eb140a2334523885a940b143c55089c1140a366c674809f153a1f4467e4deb80c229d408286410c561e5c0308a75020a014c1df864102ae03ac0ac8cfd037e18a26c9c39d10b933f65378a69004a142c28380a5004608ac29bc25705350a461bd82911b960dec1488e3706f614dc5468deb1522365c4e088cd148e216c72182911bd62a441bc806114ea33f43298d92986b1e5c3d68c35153933f60308a7500a60dec6f58a910a6e2a346cb89c1119a291c42d879713de0a441c7810502b2073467e854b0b621cc454c86dd0e2533f60308a75020a014c148838f02ae03ac0ac837b1bd62a4429b8a8d1b2e27044668a4710b638143cb8a69004a1244244829f19fa08ac5508509004537ae1bd806114ea3904320863d15122a6471e8deb10b539061bd81051c8239163158a8909e23404721ce3d15113906148838f00c229d4082805302b2055c075862b00c229d40298291071e0dec5378a69004a142c283802304560e74542849103ca0a5412b80a48a6f0a441bd85371b9538be6de885a8a6f0a441bc806114ea38bc3248a990a6e36945484e3d8f2e1ecc6828a9c9a0300b40138d009c7728c44d54e2f86f60a447178e37872e29f2717c38f06f6018453a810514de009407c81550c12181c0cc858500fa08d41ba84891c0b0e74542453785220e3c0308a75020a18dc3148e0514fa03e429b872302a93816148839706f5340629589ab11a2293442d4537820a018453a86370c5618a42d58291071e29bc534802501f214dc0ab81550c12181c02981bf033212cc2c280a503ea1464274849104b634026e5c3a114f10a461bd82911993243c53e48c38f2e1ed461e8a9c852333243cb837b00c229d41488863148e293446688d1138226ac4618d97151a19243268a991bca2a2266bc2430f29230e702829199921e5c1bd8291151a230c45bcdcb1b2d15063918158852333241bd885900c229d40828a6f14d2009407c8cd702ae0554304854100b20a4430383750e52224c24488b69a771b4c3874cd786f6018453a83bb077e2a1453c8cd7155114de0308a7501f204145378a69004a18ac31486090c0e14d42d584b30b0a1c6428c84e90f8a14dc02c83bb02a6066469d4e2d89ba1d9a703c2330ed1351e35c84e30c1933266a38cc906f6018453a8e0510be291c46689c11b2e2a3407c86491c0e2a6270ec4491b49381e1b78d3d1b4a2a14224840d150138160308a75152237f6320863d15122a641bd8df990be37ae52688d1135637967118aa89bc7217c6cb8ddf9a1e291a6e5c9c710ba234c5274d9b94de29a46618a950c5618a437d85ab0149351e664837b00c229d40828a6f14d2009442f8a47119a270452c88c31b2e2a3407c815702aa351c02c86090c0e1a042c2819900fa08d41ba83e70852222c5584d479992018453a810506f6217c52388cd1382230c6cb8a8d01f205540ab805314f2351c5508d9b1b562a146a1c48906dd230e03081050002299c54886290da2227444c81b1022a240c55488c311de37e267cc70f153114de0308a75020a29bc534802501f2055c304862b0a6e0162664c37b00c229d4016802707760efc5428a791992351c42f8aa1148e293446688d1138226ac6d58cf91522365c546864d1a8533e61bd806114ea190467c87bf151133261bd806114ea0eec54283bf14f200b40138d4710be2a845238a4d119a23444e0893f135633245488d97151a03e46d58d9b1a872a243df852b1a8636fe27882430f2536ae40b8d9d8882226a6cdcd57153a1ed46a18d9584861e32664c37b020a33e466482431c7a18aa67cc37b020a350c1218cf89ac71ed454e8d5789c6182266bc02b004e1eec1928cd69a4b0f0c438493d878621ba1bdcaad127a0dec6924d3f9a1e17e2692c06114ea34946fe8797005a009c32786570caa190c5468a8915322a446f18d969a4b0e3c437437b927a2ab41bd8d2515520e4c69f8a789a4b0e3c0308a751aae2a1445588a715322ac45548d2515221b746ef88729a4b0e3c6924d57871e018453a8d25152221cc32b86551b2a2a2454c89c1119a27bc55485bf1b361b7423287129a4b018453a8d1b8c8621ca1bdca7d127a0e3c5568d251a36355c1c78d2510ca1e5c1bd839914f21f3c3e48db5153a2a84544873f09f633a46b1877c9a372ab449e838f14fa349468d8d57950a2aa44558a9910ca0e3c0308a75020a29bc534802506f234fc6f287c71b95346e5488aad127a0e3c53e8d2510ca1e5c082839914f21f3c3e48db5153a2a8468d8a889a4b018453a88730caa190c54c8a911b3a2a144538ab115521b746ef493d955a34940308a75127a29f46ab8a911b5600b4013886f0f2e21c432b86551b2a2a246f18a989b5700ac01483c907962a1453c833d06be256c4b088cd11a624ec4e38dab10da36563278e0a9aaf) (ReplayFast.packedGroup 6 0x8e414f4ef78882228277ac39d16193bce40b88989de31ee47728dfb10b53bbe28787c70c7e152a776c63f10e53bae06f835e9dd31cfc773c24d0ef53b962df870c9dc738ac58648d791ae28dc19e88569a9b093442b877b1a9a28e2770ca4b12d128465258a109dbf2cc45928edd8fea21e45964edb8892228a76cc39710bd3b5e06f8d2b9a5617ca76ac0b501660254049845b09313b4e1da885e9da306043874ecf93a63b364fb896c9d97273452d8a3899d333a44e04ec99d2e2bf2763c15915f93b161d1885e9d870e8c42f8ea314893b061da81dd10be1c3c6fdcdfb14913afe1f3888a98eb31d47484ebd8f2e1f045948b31049a3aee19282809d73043c0ee861b1d6f272c46b89ed0e1d3ad62e98ea69d670edc7574eb19b6e2912757c7bf10c13ab63b38b249d57174c74b4ea9867a0d72753c0df1d223a964df8ea3821e235c4e5861a9d373a6c1ae4ea18ba617c274fc6d30e193a766aa83869d3736dc4ac4e999036226274bc10f0c353a562118b0c9d270f044374e918ba617ca625c857189621822fec07100da17f43634e8f90fa21ec5848b1d131b10ec6a548d591aa2632746c8270ef13a2e36e88989d13043c57e4e87868a0e1a742c435089212642098b089d071e5c42d4e818f6a216a73fc0f906e539f626084f30a5539ee2ee88ba9cf3043c73bc437070d354e0ee8d529ceb21ec3804e73888211aa738c6810976182a737c5d70bb2318a736c86118be0e1a735c96514ca241a734cab514de029c06b80dd18c5399e1a288569ccb205c3c54e638c3a148409948bd94aa22f2637cc6f01213986278861c9cbf043c30e4e5d85aa0b3c2384e5b821e0e2272cc33d070d15563f7856d0aa9395e0ea843f08dd3956413877a9ca70f0414f4a0d941a394646b8a4510b5393e06d835c9b17037c6c54e4d87d211aa725c3a9067e0fa41ad4e4991be01aa723c7ad1661391636887389c871b444514e4187fe0ea46bb4e3d9ae2217a71bc5d31c17037c2f94c65875e217a45dc8bb18c9381621a83e7093137f627d86189bf3293c69085f29bcb0ffc4454de381be0d726dcc091106623cc4f48a269b5310ec44f4427896a15f42764425884e10926cdc5810ecd358e3de87a5179a143c60d4d5182d619fa680c58509cd338665f8bc30c762efa65fc63f0ca22f92659c58509d9234e4698cb316be1ec45e24cb38f7a1ebc5b448d391a6304261ac797006600d454587b714db1dac54f495b875624fe025813691a72f2c3db8b6e91a321ec467c6d717f90a461e281ef02b1018e1bd829114f20e8403148cd88460dba461c50d0f15018e1bd88cf15220a4453c806312b6258446688d3148e271c4308d97151a1efc4618a8880c7018c67e8a7c80c70dec1488a7911a22a243df8cbf00c229d41bd88cf15220a4453c88d115121efc45b8a8d020a00945348a6f00b230d454283bb01f2055c3248a9900c629b4015802714ce24fc4d5827f050632cc71182ed0656254445d88eb02260242468c06114ea30d4542837b119e2a4467088b7151a19341dd810501f205540f78a99052229e4015802710c62934468893f04fe0e0c6d24ce1852229e44678a9106f634046f18a8c919f0dec1488a79119e2a243df885b06f60a4453c87bf00c229d4082802d0052009c5238a4d119a23444e089ab0a5613c46708a8d0bf2330c54a862f0de2354454c48cf86f60a4453c83a100c2233c53a4cb59b72256a61ac37b052229e461a8a8900560ecc3df80271969338631b862a986b0a4453c837b186a29f41d9802b0052338442f48c391860dea680c37b00c229d432680f91ac53356271864d1875233e0828641119e2a84664c50f0c55233e1488a7906f61ea44674c3586f60a4453c83b300c229d40158027186a2a446cd8a8d0c9a03e46b18cb590c22934468893f1b5130d61bd829114f20ecc082802b004e30d443088cf149a2a844688cb5127e090c13f4c35852229e41bd87bb1551233e1bd829114f200ac013824d19a90a46664837b1c6e0a445448c35152237e44678a8499f303e43248154919f38141bd806114ea216c6808a471492293430b88cd119e23444e089f11356365c5468de519f137e6664839d06f533261bd8cc905222a241bd8c351522018453a8df9150a381445b8a8d10c2293446889ab1bfa37963248de5153137f6702837b005a009c4318a471492293446688cf11a227044f889ab0a56185c7058cf980c229d41df810501f2055430381cd03de1a0467c4df980c229d461a8a9105222a241bd8d9b1bfa2a343248df9153137f61bd806114ea0efc0828a6f004a366c54680f902aa181c30481990b0a01f411a83709aa710dc2354c3586f637f471b806114ea30d431e8a990c6e2a341488a8906f600b40148e051aa6216a702ce3d06f537f60308a751bfa30d26a9cd53148d30d61bd8e0514fa0e5c61a8e0585220dec0828e449bd70ea442f4cfd805600a47134ce1948e23344ad8ce085230a4453e837b072e0a4461aca7d121e0dea502c22d0ed10a461bd806114ea28145488cfd0c9a2a346cb89c1119a291c42d806114ea33f43268a8d140a2a441df805305220dec3cb8d9b150a37ac0f58c35053e08e454e87ad155137ae3cb806114ea0efc029837b020a054407a8c35093a0dac14f4c3594de00941998aa900fa1eb461a84e11539))) (q (q (ReplayFast.packedGroup 6 0x20cc46f8a2394a6288a4e5ce5113953e7e19f835a9f3b3be430c4f9b99160e127ccc8171d153ce605b80b109e213ec79c4f97849a1dfa7cac7471ec5284e5098a311f27274472f4f91821e29944e5861c9ea3192c7a849c39496270a7c7c80716713e3630b852c9f17206c7454ecd8fee2ce2503ca4b140d242e525890a935b0e1c76689ac9f1311047ba4f8790362cc27c2cb3110363d8a7bac33d1bca0e447ba4f8390aa17ca77fc73f0f3e3bfa789c7c11e2526a652589a89f0318cc62c4f5f9ebe2cc27bfc4351e6d3df62248f769ef7060c3874f798e8e209c7734f7791062c227baca5d1ee73b841c3496f931e25ba7b8c2390ed93dbe21a84989edb08e414a4f6b81be17e27b4cf6516713d9e26585f89ebf3d7c59c83d91ecb1fdc7b1c87f16593d861c783a31d8d3d7e43d83d89ebb16fc7a9c1dd0e293cd679a835e9e9708741af4f3d89f63c7e30c87791df332244e84edf8dae38aa4d5cf370c510f664d583d91dbd3a1605a80b31d0929660a98afc949309643c649ab87b22c944b4cf2716711b1e6c48d7110b90f661ec86c700da01c436586cd16723d4c78b868112d22cd44d58b291df229245828f1f10ba291c52d8a591e9529263408f1714913be63cb87a71e7929264d586270c523be42598a489e77220415e87f29df32ae404b851909c6292679d860893572cd405b80b30e762ce4313862909e2143c5888a49160a3be43cb87c5115e26ac5804a499e9629745258a491e3e217a7a5cf2d16123c545984ef9966a02d40588b31115e3d2c4d58b0107723be24d5cf5d016602c479d8f1f0c12056c42e84bb15fa29340258a3113553d761c783bb10ba3cec57e8a4d0c12012c51884bb135726ac2954969816e02cc39d88ab193a2c3459889691ea93c563fb8f149eb71f043c64969820a10ec6c48a5d149625a444d8817103a2ca43e0878d10e6090c1c7838a9eb3362452e8a4b1492364a7a9cb1d16323c5c05b83d9016601b403886c70d961cec3718f53166a22ac7714f5791022c227aac7f71e2a2c227a9cb1907b21b1c038806d0d9a2c7459c85db0dc61a045988f4b0fee216c5968a4714b629644ec888b0ce2227444083d716113d463e68cd29e971e5c3dc8f3d99a62c42363c88d0d8d224628986268d8f224459a83d9163a3c5c05b80b300da01c4340873b16421b1c5988f3d19a62c4436b8ef099a702dc0588cd29e7b1e5c7a58b290f861f145888b01016e02cc39d8b21016a1b5c77289f114962924431889d071e0ecc21a8f3c9e9702dc059873b16423d2640e872491230f6458e8f17016e02cc5988879165a3d243e08b2910323d2c4484f4f909e3d365188a2e9e97229439d4f4987b222344364f4782b62bf27a2c7b91e87216c7a0cddf0be13cfe3e18c3c9deb1d9c2718b1091232c84392c6d7113117f6278862687b301b403885fd0e4a0f6458c863111221b3276ac2391a271f143b549c7938e344c1ae489190fa21e44488b09165a2cc440d8ed5161a3a9e21d889a9d07291c4304cf3821e0e6c74b84411d9e0e1a1ecc3d9166a01c403685fd0c8e1b3432a8afd162a2c742ed87250d021b8c7538b0519462c34087839b1d2e11044e989f712da0e1c1a28cb790fa2c22651c0b501660ef465b49c187061dfa477c8ef01210f6658e86e307b12456679885a912735c442d43d98bfa2c742ed8ab5014e29bc340889310be291c5228a5b14ca270452c89d91472272c33786711132227430c861b05fa16640d884a9018602444768a55122a23844d883d9162a1ae459c888b166205f465143d99d2217c40bd856b02ca155c1ec87e910ad224e2fe8725071e02d4059889d086a126c77a484787462bf22fecb1d016602c4036807116421b1c36585fd1126211c0a8838f0c9e2cd431b8b190da6193458886811662373e3dc8f3f1dc9211e590868115fa211c59a864b0c6a2c4458c86d30bb6373c59849cf8bb61b4c74b48478bf62c8434088470c662c4436b86811de22cc2423cb210dae216457e8b190cc2176c28e89cf149627c442349cf816e02c44e78a490c3213c47418546908f369436b889905fa176c55a80a70e1e1c340e9858f012223b44758a5514a626c44da8847148e291452d8a6513b2272c33786190ad212a42e18cbd9d32155a423c70d11320e8c43188471661224e08288930dae1a0431b864d16322c442ed861b139629944f68ee51661224e36b80931572048457e86810c6618d45888b351e82224c65e80b501662cc43dc8ee513e2292c5248863113a0e3c21a84929e832cd457e868110fa224476a8cbd9d822c324b2ccbd12c93cfe6fd88629e7b126c58649f593ee27d279dc093157203e4079811e9e7315145884f37820a0e1a79ac21d16013cce2ed8e969e63385c1ad4dcf9d2e16fc6e789ce9e5f1f043b44f2d87ea222a795c39716093ca66db89ec9e2f1b4444e844916123c5c5984f27900e2cc2792ce1b16513c8e0498ab9027a032c08f4f2191160874531896306b53c7e05980b1071e0e5c1d18b0515fa18dc78ec0f902b53c6e21a889c9e331ee442e4f179d323c564408b2c9e27201c5924f118e1e222c787cd6f13dd3c3640c8f0b8e8e1de2784c33d06b53c060698f009e0f03cc1b94f0587a60dc2231c4630e1d3c0e1e780f907a53c0625d86089dff08743b14efd8c86349277dcb051df3) (ReplayFast.packedGroup 6 0x27a24ecca7113b101060178040806f29ac01b4981804a2602052c30120890166017805880ab00bc02a4057805e015a027c0a9009d0136054804c80a302a4028404f8072013a026c0390099014601c80508037006c05240198032029200bc0170149008e578802294972b640114a4395aa008a520cacd004528fe57c8022947b2b840114a3b95ea008a51bcaed004528c65688022944b2b140114a1d957a008a500cae9004527fe572802293fb2b0401149fb9592008a4fbcadd004527a655c802293b32adc011409b8136008a04cc0990045011e0238022808b011401140418082008a01bc037004526065348022813b027401140438086008a035c98100d5003e4c0800e812327a404848c793d2231a492c9e91249246e512891a91cb289447248c9944a2322462ca2511892666512899892ab28944aa48f7948623da478ca4311e1230652188c0925f290c49749039486240a47eca4311f9237652188dc8ea329543a849d794aa28724d8ca551361251e52a8946925b295449648fb94aa23ea4a2ca53128924ce5298932929f292c4a749d394b63eba474ca5b11d126f652d89d892e7296c4b9492994ca24a24c7ca6513ad0bfe4c782fe836f263c0db4977931e25da488c98f122103264fb80c8937727dc4e944b1946212c2103ca31040d215e5208856932328fc42b494f9476215a494ca3710ad249e51e88568ea327ec3a8491b93fe1d4247bc9fd0ea123ce50087508bcb26f42f248f193761792258c99109610bfe4a782fe840f24a410348e9924e081a0dbc91b036d032647b80c8812323cc04848e591e20242035c8e900d5238e471806a91932394035400f9192003a463c8c7001d2316462800e91832304007504f8f421e5c3d48b6f04721e9c6838bca994300d46504ebd87323af2648c03b1921315601e8c54a09b217c60448b9805622e27dcc73f1f71278e40c89e2a00f0f2c8034d7d8f9e35f26b1c7bb1ac5243e1cb890e822b00ec08a432b815a0caa194c0ad06510cb6056832c83bf02ac0ef41e38156078a0f0c0ab03c1039601480e481cf00a40734327815a0c9a112c02b044908860158220844f00ac11342238056088a12ac03d04a9140601f85008a0b00fc2824503807e140a267c02d099d134601684d08b8302bc2e0404f804e013a026c0270099171605785c48b8702bc2e14051804e0142071c02901c5412e3e68eeca0930ef471f5045816a4112651c8a7194538960238e249a0300d46804cb3806a32ca28dc0470a35145e02385168a33011c28c44eb806a13aa02cc04100b1174605b85d08b9f02dc2e745cd816e173207ec03101f903fe01880fe820300c40804335816a0cd219cc0b506710cee05a833a83e302cc0f840558082015202bc04100ad07ce05981f29937011c64d411f8086047a090c04302410996022826484bf011412f41238086048a273c03509cd040e0188102866f02d419b41f5816607d2131c04504c5099e022826684c3011413044ed806a13b2274c03509d113be01a84ee848300cc120423f806608fa11ec0330479401601890049f4715f47d14427806a109a823c7cf10e5398631d88708f270e2c1c3824310aa39843c948b98e7e1d243a5800f044622e4529892aa08b0b6c19b504383ba0e9c235504180a60562662c5150f2928e652d8a39198940fe1ca8c829fbb3f745ee503d889e226a81dcdbd10bd40e6029815a99ef090c67b50378dc6226281ac35b12bb292c4ae50338dc62f4a818c2370ed1286652d8a1891db1b7480a48e1a05220ac04888ed14aa2384402880300d540be2ed8bd091d723ac0484fcf89f63f3a816c2d706b540ae296852f09421342814c69d204f101c445502585fa0bec1c2502388a24086370889ca03f036c203835ca03b06241ae48e780d627a4473501b8dc6176c30c5019833a1cd280bc68717a528be5178a3113e5405619e810f072a0e24767861ea02704141c45011903a2f7245ec8bd001d403e08284f10c5922fe193806b117e254a4cbca43132d403617782ed0709402e108876ea013034c1ae499594aa2652803c7d310eb195c43a5003902e225c8015005819a063c08050038c3e13c43c7500180a605427ffc81d1d153ff6278878a9ff70e0c4504ff9821e2d127fbcfc717ad3f7e43e8be11fbe2f727fac2510e961dea7f9c4e10edd3fc62e587349fdf1f4c31f88749fdb209c44c4feb89ae1d9a7f4c40d092d3f9e36886269fcb1fd45ed4fcf9f9e1de27f1c4bb0b6215127f0c7cf10dd3f7e4408fdd8fee2f6a7edc7d31dd93f663e988729faf2f747eacfc917c13f4e3e887669fa3176c5e94fcf90a218727e6c4e10ecd3f2e2068492933b294c4ce4fc9900e2f5a7e3c80717b93f161a2844907b911660e381cb1939115e22c809f08ad3f0e3d384fb10b63ac430f4f7b94ba27c434e8f7b11153f062288fbf8dda22727decb67180e2e64192843b08d11b0e649835a8d7f1b0c360807c8d7b1af435f807c9f771b5c7604fb98f362174678877c9f6f0dc41b6819b01fd3ed65cf83ef17693ece1cc8fb1868a10dc1c24faf9472215a7d6c51f0e193eae688852a9f3709347cd87789bff01146ff4fa9806200d43044fa78baa32027d2c6350c0d3b2e39f8741182d399e7338ecb1d2d23ae52988ea9f4712d42b14fa190ae3b2c30c4e51806200d430548df80d6)) (q (ReplayFast.packedGroup 6 0x2b6c54a86df0dc20cfc10e8d0b210a44ec5a4864310e20e3c1e48c5b175a112455b83e912b231744b88929070e40941ee87430e8a314406188bca10b342c10e86d716362b6c54a8707225a2d243218871071e0f248428bad08922614726512d843a2c6c56d8a95067e0eac06f908506be24244ac895b12522f0439f863f21462fda685c6d70da20cfc68591411692190c4388629071e0f248964d559aaa2ada8a0c21d0756037c1af895f12c2322469085f909962f0431f90a30c4e2fdc5fd84f114a9342e428821d0e0e17ac2f491411692190c43688710f2e0e3c68551439a120d7a8a0c21d07560d7c4af8961190a374c3b1895b0f2e35645e0513f9a2a17e289ec6830baa0cfc1d580df1c1626fc4e4898f12c619c41eb835ca2770eac68bc0df1a2e382a89cc5d70bb222ea89bc695221144963219096a17f2ec43e08bb291d3037c59d4275a0fa09d48928adf18162a6458f8b6717e630045c0821d067e44dc60483ad0f6a21745238a4d1bd236147cf83f307e221e46028741217e3c0437386e90c6e18cc3ff8b4b1786238c724905911d20bb447551378c6a21c46b0908d0f2e0e3c31a833f16ce08743a08f0112ce369c2248387226b1b440828c9ca25f43e45bf45e38bc62302892d125225d44ce2ca8c6ea26321e4607512f9b4e1b5c85b8bfea25b04145d6912b88763a7455b512989421412893d0f916c923a63a0833f13a644542f188c1042e0a9c474512584ea449285fc21d075a21745238de9217e3e7a892cda70dae2fd4891c7f517f544865938ae718dd447e10e8f019bb637a43b18f0106bd4476069860884eb09d4605911b90f244666028c07219b206c62d42759b4e1b44866907d0dae1b8436f8b6516fe2ffc5fe887917f209d47c0911717ed09d643c8bf9075a2c6c56d8a950ea6179c5e0885f148e29346f48f4d1c762fec2df881b04e9445e4138c5aa22b1d34889c5e113a520a60ef871484eb1efc19f83ad109e0c8418d87f911d6264c724902b07e609d41ad420799120cfc3a389d30bc61784888877b105223bc46082a70426081a888c24b048e314a887c6370c0544363df8c3d1785442e34291098b721c3213bce4b04ee11a2883cf8119b2380c2d781c90df9441625d8766a2072dc486b8c24a2030c9423450eda1da181a87fc603112a139421250fd87e243ee10c835aa19b41f48668bff181643e636b8da6a19b18d443687c1219a43d436b90f7980e43c460150f597f643ce5fb90f1903a316a866c63510da1f0486650ef983e16fc5e450ed81a643ae858835ca19b22648668e99104e3062874cdd10be131c66388a44a1cf112483450e58bea0d7c805c4bb2015438e12f90e184121da286fc0df0d0617ca86ecc271c36307286dc2110ed1436683b8baea1af0c941d28468a1ab0f2443b50d388920e1a868c5ad0a2d3bce2788ef3218d433e27187cd0ecd4336864881d219721e460f50c990f2305a863c7c10f1543163e18766a187137425c50c18636213a85fc89d113220ac3ff880107e642f622690bb889631ba85cc3ad10bd42de43c8bf8a16b10ec6d250b390f23082858c3e7112942be43c8b86a15b058c63150ab90f22ed2854c64f212d429e47e88e2a14b16fc29650a38f8e21b2850c0af01561c4a84fc33d13a52c7658e801b002e00644fb509d87d2424e1928a64801f133c007899a8a3f12b42c585f30be2036428f856f2125426e1a289d2a1330cfc4e95097879221c284ac7f5184d41d683a8164a127133c4c9899d11761d2c2815091920623ba847c741211b21e4602508b83be23244915089807e16442819087801e268a842c33f1a1e37a44e9835f1f3e1d0c3a280e101b20fc445d8e4921071a54840c4cd0be141fe5e986d317a141f68358da6a0f724740ef50798baa1a0c386870f0b1e239449181df02f2060433885f31386276a83bc43b113941d66d68c509be31c3c6f8869518dd41ce83983b307522d62839cb5d075a2dda838cdbd20df217c836c3a1072e2d6255bc3e9156d41ae8358bf30dc62f92835c6d70dba2f8a468c8d1181141a61a28384a0cf30243438bfca0cb16842d5854aa0c710dc1f78468a0c32ab46048af3166630945aa870f0e1a07640e985b78b7a16dc637505f81f610841b7505d821e187a82dc3a307422cea82cc3b700960a0a82bc30d0622083a82ac25d0f29414e2d585a70971414602380430c5541163fb8b529f5f16ac28d4e558e8e3952708cda71c562e3a570cae1183e1ff46084da788922272677c5bf009614b264cc03300620dc257ccecf07112bd626f854495e332646024aed8f621eec609405981620162574c7971b4e234a572c39907362cea570c7f7100e303a56ec10f16912b66304819d0c052b1600e8ac495ab201c5c14ad1808e01143ca46158c2a0e2216ec20b05b92b363dd885c959308746564ac581e62b061b8836f05ca08fa55ec64b15731f1c4394ab7867e0e9410e835a956710dc1cc846894e7192c534c7cd10e50b7616e823c94cb0d1421b8399049a0e1452dcdc108d129563cc8e1094a71e6c67740239556008a525ca931495290e5478a4294832a1c5204a3f956628fa51eca9b147928ee5578a3a946f2a9c51b4a31951628c2512ca7f1449287653b8a1c94032a8c50049ff953e27fa4feca7b13f927ee54189fa93ef2a5c4fb49e994e6) (ReplayFast.packedGroup 6 0x16e28cdc85f148e37a487e916d149e27d410988c52336113422588971be146b643d8274a3330fa48b951918cae45f2664c641199137c68c881df1be116e619f885f148e37a41af80df01b243f48b68cdb149e27d45268d8512e6226c44e86e10dbe46b48cc88eb18a2236448e89511c9236b48a781df02ce1c541f185b90b7a07fc027832b04f146b617882f705f609e41f1827b02ce1efc48b91ab91ba013a8d4c0a9015a0a0a8d3c4cb0f6e17c44288ca6a34b0bc417d827aa3470bdc63751a193a617d425388f2a333217c5238d0f2331231642f889d0dbe1b8444d8a471bd245b44b98d0f042600ac19f88c512e6343c10c8213043a00ac19f8695229e45044738c5113a620b441882f711e6129c1ed83590be923168cb88c50bae17c48cfc4a713a5231646288c1123223bc0b3919d85ee0f8a8cdc85f148e37a48b68d0f1132226c37086df0896466647588ef18a239248a784c31182465e2ec80d91a55130e2eb84c30be1465619f8af3166646544ac8c5d12e20e1c84880c307b9465619f916d06ba03645798b33212246544b35091870e40948488114a32b25cc1ee912f07b5464e25d876ca323247448f88eb229e463e2c7870ca31b45dc155518b93de3b928c4cbeb224a2d428c3c63f2145461640e8bb2995f059c65782aaa17f42fc40e8bb6a307304440d8c0ea3032ed440d8bb6a2ff1d045f54f6781be3d9a8bec7cd10d945ee549912514ed45e632b90a2a2ef175c8bac74d129d45ce06f904322e337cc1ae516f8ba6186a8b6c33f07e6455e070835ca25709d4895887b22ad45ae00d80170089455e6148b7317c2369c36886dd02532fc48ab8b7318521b7436f86e10da20eb442f8a471bd245345228c5d149a38ec4b9833f18b6225c09483f322d30d740bd83dc8253205c5f88de916e630a41d68ab1166e2bdc5f0916b06be0e1c1c290250176090c1268c51183a23ec6368f810f2a03945e784f1025245a28b5c81716e630a41d68ab1166e2bdc1c29025048609341368c51183a31b47c08795179e13c48b4c5b90a59459e0258280825f04bc14047ef8ada1fba8b2cdad128e0aac1f080bd02cd458e4a38c50a2bb012c29751578f521efc60e8f81179d42ee19f843b07d242ea65cc21d0f6a32e47cf512b84ea21ec5f08b731b4e1b4437086df0dba2fc431a8d61193a04148958c150f82309c8aad0f1183944ae3cb839315622cdc57b833f043a44ac5dd90a916ae112462d838712ce37a4780835f0e861d1406a88bd18a22094613512b867e44aa897c2f71b5d42ee1ae83dd08d2410c23580bd02f20c6407288fd11dd09d613a85e9a25e2e0213ac2750bd2302c5b3915518120eb46968bd516ce2fcc1d685d522ae42ec6958bf30dd21b9c5ea8b67075a175406c915ca2c31d243a58c52a2b71ba4373911522b5457658f8a9915be0cfc42f8a471a1e274c2f884a7211a456e3a788bd22b2314285dcbd517e62d9c8ab914d075a2c7c54c8adf067e456c1ae83f32175456e5ea8bf316ce455c8a683ad163e2a6456f80e12177175442f8a471a1e26f42f886710cde227444c81610ad6165485d515796ce453458f8a9915be1a2c3478c6d22ae1b9c374915aa2af2c7c56f889d113221e4226844b180a20ac628515584ea17a45ea8bf30baa2d9c605833f20fa45546d39157180242745a580df22ba25644b089291a4217d425d8879180a1d1c601915f8f821d9a8aec5d5067e0d7c1088879180a45742f989bf12521d1c7978c02a2bb0cfc1ae83f30dd21b9c345915ca13b190c43688710f820f246018c07213a2eba8aecb1f15322b7c19f835f043231b48adc87918a230148acc44b105a226a8abcb67067e455c4ac908f1251455e10e9155067e0d7c55b80df175e44945a55155871e0eac43886431695454e3e0915198062074603514b89763112896c317109d17a619f827520fa449c2f483ad1b4e1b5c37086df17a62a5456d8b1b17fe217c5238a4f1a1e37a44fa912d18a223bc475891d2296274c8a6914f1c1617c42f984a701c2036463688c10ade07f438a8e4b03bd453e34c869518d945361d690fd867e43f28a5cbd316362b6c54a83ad067e175c2ec88c10426392c1af8f9f01c2037c2f583f103be31b438a85bd17f5451e1af85ed90a217b43b14d0b8d0a31b22f4c5e9195743e45ff45e9867e183c6d386d70dc21b7c5e98a9515b62c6c5fe8d0b17ea44b462888ef11d626544d0914916920eac06f85e9195644ec7058219137e27144e489291c76258c1ae83f31c92451c31f8bc10096131c2dc852f0a4e1eac25685049957037c1d5833f0e0e1a6434a8e4907e208641b1895912c224a46908dd30bea256c25384ce8bd31b7c37086d70da20cfc42885d70bb217a465551498c86451e43687c121e945168788bfa99572b6c54a88bd042636b458d833f0756037c1af8cab12b2258431f89711a42374c5e085f912b6131c0ec8c6d02ce0fc47e2512d8896226c41690b699572c6c56d8a9510da18a431387970f9a1f0408284f117822fdc02591110efa04cc4888a168bd3214458d8adb152a1b4438287070bd61a6434a85e9228244b45a4864310da189c3cb87c109e232ac5fb512d875644b41af863f12c22f046e9895aa283084c10c8e6ea25b21b431486270f9a04142788bc10262012c29390859c762432685c6d71636)))) (q (q (q (ReplayFast.packedGroup 6 0xfd48b492112462297452b895d12e2336c7cf90fd06ba2b241ee83db1b4a226c44e8213017a0bdc3708167122e246447e894b01ca0aac41387eb129e23c4003922b162e2c8c59387c11ac148c644e80039e5a1a0442c833f07ea1b7474e8003162e18d47d28e1f01a631ea74ec37b1d3a336a001c6e107ea337c796869b22d20cfc91488c9000600ec48c838702ce259c4b983dca2d30cfc1fa9168a423199419f83f52422297452b895d1b7a25c466d8f9f21fa0d741ee83db1b4a226c44e8213017a0bdc3708167122e246447e894b01ca0aac3f5894f11e2001c9158c65166548463328f2d0d02484444e9231121e2ab2918d2252452217c579522fa44e46de1c9833f07ea46dc8b4d02914ba295c4ae897122d146de44e8ad316262a34332833f0dba48a49158bd11ade46dc5a2522da052313480f522b8dbe1b8419f83f52452297452b895d12e20d741ee83db1136035489752298dbe1b841fa8f2d0d36337c63688e718a2287c44d833f07ea20b417b882507b620544ba895d1591337e19f8cdea14f429c072522796262a343328bdf075a217c912c33f07ea291c6b78de912e63cb481483dd113a1a6c3709202a44729844fa870ea2131a6c88452218176177c30d521798da485c628521f81a6181a90ec91f18a2077c90dc5b30e2548660698fa4a42f1b7c895858f0d36422c38952158fce0aaa909c029004e01840995211867e0fd45998b1319722c8c05480af10be291c5268de91c760d74069860b0976138c58787bf0a5d483e4b08dd3026548364ba8f2d0d3640a4225844d067e0fd47cf90fd2406084c63688e707c231444a686df0556238444c51fb8876112c22691faa417138c30152099f3e43f41098c62a40f177c061861aa3f7217c5238de921fa31b462886df23f5481626e8602a4070cfc87e835d119202f448c81668bcb002400685e4a3f727c448f91fb18a14806696914ca3ff1b7c8fdc58f03be1c4a837c275089241bc5b391f323f647fc1d283ab175e2d2c8928fbf17c947fe44e833f07ea06bc37683dd17ca25d44ae835d1592037c600909da13a2d2a8fdd1fb113647f64128c06a3f72d9c3328adf15322c7c1c991f4a3f30cfc52e8a5712ba253c4b883dd07b608143f582ab00ca08640b391f781b20d828facdb323df0cfc1fa88e511d624648f78f2d0d3e1a847248cdfa1fa0b3466f8958a3df0cfc52e8a5712ba25c48f783dca3e72d9c19f83f518120eb48268a4712e60f6c44d87e323e321fc602506f867e0fd434b8f2d14ae25c41ee83db1136227417b906f098547963f582aaa0df1a5c7968a57113a1b7c370889b07ea0cfc4b883db05ee0f7453089f514ba25744e18d6f0cca360463b906f15fe2afc4728c511232059c07083610be607ec8e3506f872641ba8f1c0e106c141be4e18c77113a1b8444d82f71b4a257419f8f9f22da43f41ae821301be478c8db91e489871b7c37086971e5a29746de84c320de2dc2261c665098547be19f916d06ba03640b344c38d2e3cb452e895d13860cfc1fa8d8109860eb45798b3318a236b463b816701c20d842f98213238d31de2ec8c7689871a5c7968a5d1386360453089f51b7a257419f83f510be3e7c8b690fd06ba2bcc599821301b2130a8f6cc89124d368e3758da2a3d7166430c51e991d6203c72451e78dd638a28f2cad7162e130a8f1cafb1576130a8e9c3ad067e0fd45238a451ade37a44b98f2d229a3e7c8b6835d0af2084c06c85eb1c92238c4608929122625143a68167231f0aac1f044c3898644ae36f918e898723ac2618c5084eb09d489591d2a3c31d045c351df971220745c251dd970e206c5c451db81ba04da8ecc2fb20d1475e265852aa3ab132c8e38f42a3a721ec5c651d191d631448a791d1238e34aa8e8c0dd01ae130e72484c31179473e2878794a39b1d143a188bca3971b748b7512b84ea44ac8e2c87b181546f64138c04a36b0e941f4843b067e25644b08de912e234844c283dd07b6226c44e846b08d206bc17b859b02f20c7c4758c51119624747248dad13d607840b386ef01be177c8d7ce910aea17d28d6cc0710363012895c275225646b45b991af16ae46d461480df07562ac459b8af7067e46f41ae895912c225c469091c5042608646d386e10dbe4724628844b07b60bdc44d51c9a29e382c8e3c5d70bb222f28e2c0df067e0eac33291b5185246f41ae89611ba625644b88b3715ee11241ee83db1b4a227444d81af05ee2fc436886df18a236b48e2895b02622f3c082863f0c5147160d781d90e0e059c2ec913a8e1725846e98d2112be38ec64280df0096132c8d3895b0e1614ba8ded1bd0892087460a91c121b5470e2fa84bb0ed547063e091bf984e372460e51bd8756037c19f835f12c234844ac8c5d07e20fcc5588b3715ee112444e889b0dc21b7c1c38385204a041c12291bb91d6314447788c11c92453c26151b581be0eac59b8af7067e19946328a471bd20d7c22488c4841b083415e51af96e60e4c5b9833f0cca46bc61491b5177610ec1f491b9156e30548dd8da517e146ee321886d0f82309c8498c1ca37337a46d28bf1236f190c70f51b58cca2dcc8d791b51851387e4b38e1f070d35260828d48a36b44948d9ce1d17e146be59b8af710be291c6f491af177610ec8d8c8c51c9546be5588b3708ba2bdc092919b0892) (ReplayFast.packedGroup 6 0x1940b3506195e62ab41d580df24a2049483089f1138625748e4925784260d7a92ac3ab01be494463291d1149e27d48954e4f867e0fcc7275253a4a630928ccc33f2331494e33283ab01be4944043881b10fe3082462c9471b5a0cfc10e82130556471c8e483e3137e059c494800b0ea1021e06f83ab0dbe1b8419f8c6523a2291c0438de9118a0d7a928c0af015602a438a8137121627c28e8c0df07560cfc632800d148e293c6878de91ba633741af821323a200ec01c8132a49f32243bf4df1913a10ec225844d075a00342f490b9148e293c6f489f519ba37c4387870d03be247c57785bd18d9480605780ab1666466e38a8dfb217116e61d6919b0b7117a61d6885f192645b2006c3ad2401001e003800d0bd1492e1fb82cd07b5318641290c084eb11342258c50825f16cc27b852c801b001c13a800d16f631845c0812f2496369a926c58f0b3214b2925c6810da21b74383870516fa18d464e8d611f4a189c4388603020a1e5c06984f1071e04f425d8535167a2de409890850a4904be0068b7b170204bc52e8ee11b4e1b4436e8b7d0c6a32744388105071e434e1a290d2a48f10ec923412f825e369a921c3b710bd31860038b8b04ea00345bd8b81248631846d35249913a112c226888b0e1a44ac1fb91278ae631ba630cb59076e217c5268d85148e25cc3328b03158629f436886e10dbe1b745be8c610d361a74224889b224e31446d68c6d07ee0b341efc3db07be0d340b35127876e20c49248b850f7e3e045bc4c618dba2df436f86e10da22d641db885f149a36145238d6f16062b0c53e888b07ee0fe463084491136449c924c2f110620bec5c282811f02012c5bc5243967a2e2c0068b7b1702369c36886dd16fa18dc83683450892217c5228c5d135531863cb87b50f7e2e0c61e8b7890531ea41268c6110b900362f48b59001a0e7c0068b59170220a41cc8b7708922cf45c58da5224a2df2414d06d001b2e0434b8b03158629f45ac800d171611244148a5d1ade270c7708da5113622746d98b7d0dc2490c59e8345070e41a470f9025020e091431f8c5111de471c4608b79097e17c2923c3ef248b077423552438c8647661a28e1e90531124414889ca2932c1400b801b00322892414cb810d2e04be44583f907ee112444d8b810dbe1b845818ac314fa04bc893400d97021a5c5818ac314fa217c5238a4f1ade27d44458d8922560fdc1fc9149113622743708829001a04be416909c801b217c52789f5149a36145238d0f0d2e3144475809123a231b44a88a270012003440688030ae615dc19588330e2a17e43d49111025d20a642f8a45148e293c4fa86971ade44ac44583f707f236248a4889d0dc2226c62e8b03158629f48ec912b11d6485c48e8573105145265818ac314fa1134225912798a231b4401909d90fe2e1a003c007224e0e4c84e50178d2e405a84ec007213a449e8938b66a13b001c19f827507ea45245f98449213a25644b1897114c60f7444e86671e594276224910d213a2f545648c01113622748a98d6120d542765f9833f07ea1a347968a5d12ba0d74564889d01be300484e906aa21b2fcc604924314ba36f442e889b113a1e5c3d487bf102e4434835524387ea0cfc796885f2453291c4b983dd0cce2272886cbc31c06300a837cbf307ea302465c8c01245241bc4b18a5110ba1e5c886506f87ea302465c8c0117e648a47cf821120de29746de885d0f2e1efc6838bc2a0df0fd47cf821304220cfc1ae90fd181232e46008bf30896113458f8a9915be3cb42bc869318da239c628894d143e1b9c921906f241244546d08814a487291c920885ca0df25cc837522997aa1a347968a5d1b7a41328a4c00704ea11248b48d4b152a2b6c58d922510be2ff48a4896314c648a444e51499a962c6c56d8a9522d22b245fa9149169248ac44e51499a9636948a48be2a0f74284895870f11d6060483d4569a45a035436b912b0e1a314463688bd0ad21784337520d8332056a696cbfd1c7a2c6c56d8a951a5a40ec90652418f2e1da2467c6971e5a29746de885f119e2272808d01117b112be2ca84af18a506ae0d580c302cd48fe71e8f2ca47b1e5c3b5523b8362069c09a46db836a1b6c62851fd835a480a837c0bd01820f844e982f52429001e837866504ea001c5b38449072636be58f8a9915be0cfc1fa923714ba295c4ae897106ba0f7444d889d1b6605ec05e91fd035e36ba91ccdad02cd48de19f83f51e5a15e466f86a302fe06241ee923186ba25744ba4cb5867e3cb42bc8cb50d4606140c4901f1c0204da351c6a31192277a65ac21921fa0b4c65a8282a45f38f41fa8cb9163e2a6419f8f2d207625d448d818913bb34b41ae491b8af20cfc1fa86a313ba27844ef891300d643f4166880512b2258c1f08a5102ce2174004800b018e1ea448d8928800f41bc33282750892001c5b0922f2462227291ac395167548ce00c89fca4630e3c36e8b6320da35945b8522f913a45a455f8aff067e0fd437086df245e297452b895d12e20d741ee83db113602f4897522f8dba2d8c36f86e10da245a455f8a7915fe0cfc1fa8f2d0d021a6c38291a310be2dc431a8fa51ac2180c31380d30f2e12ec278853506ba2d7c4af8e3b0a49468e19f8a471bd225cc7cf83db11360b5c8d140078726001a478c0191475001e9178665067e)) (q (ReplayFast.packedGroup 6 0x46e462e897321fa260c85d8bbb0792309c2b48873104a206c8e08c51182a251c10e8f0106be1d148e682ab017a0f8a458cda517e218d444e86d10c4e327444d833f0756309c2788105103a30747c08bcf009616fc3de89ad0a5915a661387bd15d229cc5e744c38c96482a043c007010e221c4588d2d16e20e4c60483f5067e15a42248bdf119e1a5c7968a5712e20f741ed889b098622722b4cb3315e62ab46048b7108ba0fd419f91c517fa419c36b8d4b1e5a11342258a5d14ae29844ae898f13ea32b41ae90fd042615a483d4d2d810e34b456f8a99163e2d9c1d6906f0cca468c5ea904d23e6113422591d2a0df41bc88651a38bce0eb43328daf089a48ba261c2f7098534b683680871a5a2afc53c8aff089222746d986e110be45a41fa8a471ade3cb434d91a29a5b021c8e88d2d0892352c9138bd2a3a31a5c91f4d2d810e369c36b91c51a5a217c54a8b1b2449471622491690bce112490851a1834a0e1a736c94505551d460698f4a897b0fa4821427787d209da094c5bf1dca06143894087867e021c0948c0b16ce30241d68da70da212f45a591c520d618dc22487511f0218a45e181050f7e39b225ec6d118120eb443d8bf320d61b9c374844918b612f43a8c751180512f660483ad163e2a6456f833f1f022f0c3df804b18ca00345238a4d148a37a471d8c5d1c9e40941c3838518a20414083824518da18bc45e84f1097a14aa8cec5570ced04a60948da6a337012c29541df83be44ee4728922a25f1c4c2b8870ea2531efc025924c91a3063c06680fc8b7316e442f41298252234461445e992e62612094c6dd0da2021c2f385e902522dca2f4c6d70bd2429643d8b648bd317a41d7885f148e37a47278cdd149a38ec36e86df0dc21b5c3688087001a112444d887b20d62b6c58d8bfb0f76207441285b717ee23bc7c089a1178241e60258df18a5a44a429749ab807e00e48528ace8ea31ea4126885d18be41a22f4c087000e22b42f486810dba1b7c37086d7067e21ec8358adb16362d945a48637075a42e43038a47148a112462d80d31bd231748488387070a0d7c812800900160314126821d18a22fec4e9881b0ea11a1619f92628bd31b7436f86e10dae0cfc2f4868515b62d941d690b9148e29142248c5b1bd23174848838720d24094004800b017603141268c5124022fea342c6dd0da20cfc43d8b7316ae2fc41d690b90c6e291462e8449135517a605780ab23362bfa043c087181630246d38bd516ce2c7c54c8adf067e21ec5f986e70dd217a400690b90d0a291c345866712e631b413a8c51233a226a685c7c31c051a162ea8b67075a2c7c54c8adf067e42e48cb8a4713a6456c84642a3867e0d741ee83db01b206bc8974087867e44ec043889d11321134225843b05462bfc55f8b6516e22d842ea868316de3a644118275136241e41d78ed685472274225844d1132342c1d582a3151a2c4c5698bdf17a631940068a47149e2f746f489f51046393c13a8c6d0b6e1a1438642a3913a44f41518bfd0d321a548d04d0b913a22646f88a8d16262b4c5ef8bd3075a2f743dd882310ba09d45238a4f1bd227d48a691d10d12342a8e8cad316262a3444e844b089a226441188e5124610ec19f926120f60fcc1ae4df1913a37c434186990d2a2a5456d8b1b17fa0eb485c8dbd23f537c644e843b0896113444c833f1be22ff45798b33184a3a644118275239326c483cc5d520f227c44f789c3129e26f42f8866f094e15ac2ab4df1a17237c42dcca4f13ea4282043c6d70dc21b7c54a8adb16362d945e98bfd010e003485c85e90b72293c225843b04ea27d4472914f1246077c5fd85b70e2944ee8e4913b1b4d468606f83ab113a112c2268899067e31940068a47149e343c6f489f519ba0d7c850821d0426474447380891c5220ac8a091a0a4c70fcc80e526183be16dc389513ba27621ec5b9525b87c60f7416582f724b3453c628513ba276496c92c525f84ea49762bc8c6ca4b70eac38380df24b602a459981371baa42e292dc665010e21ec614513ba276496643d8be0a4a7251c155513b8e0a1b743688665067e44ec0548b3315f62c5c1d690b9089229345228e3b18ba0e1c8348105049a2c9c6648b2f0c5e2c3c3dd919589e214b289dc6dd0dbe1b8489d8aad15e611241c98c5b232a0fc48a78c51104a30928e4cda7067e1b8436f86dd23922bfc53c8abf16e22d84836885f0892316c8cb8a47148a343c6f48c5d212241a481280df1c1631441af81f9238d472636f86e10cca0cfc8e483ab24a62c4c5698bdf18ca00342248c5b148e29146f4897318ba393c1c39069204a041c1228c5117ba36b44a3881b02ce495615583e2a4a70eac33280df24a2021c224925318b5021e36f86e123a2112c04351c98dba1b7c370833f23922c4c5698bdf075a112462d885f148e29146f48c5d21220e1c83490250012002c05d80c5049a31445ee920186be274c40d821d0ea1472690086dd0dbe1b84332833f22762ab457984490726316c8ca83e907e60fc4612882511d616dc48e81df23631c544f889c31dc231dc848513b867e42e45228c5d089216e4830c03b007a0e322dcc3ad2172291c6f48cdd236216e2151c3ab113a112c2268899067e037c9289255155a2bcc612882304ea36b483083f1043243f489d89590bb2471c4b882a307c2) (ReplayFast.packedGroup 6 0x21e45f552af97522adc5eb52ad975a2adc5fa4d4790f642da13bc33f0e0630945778b2f176e0eb421d83e91a8e09dc42e8a4714a237a44b988d506ba0f741ed8db3113611ac0c081af05ee36ba13bcc25176e10ec13b4d47984a0eb45db83e91972304419f92ad10ba291c6f4835d249a034c5ee86451a8d4ab66128277a17230941d68a4714a237a446a8276a35f22a46148c27254e0eb45228c5d0892226c40b881b103a30747a58bf1221b143c88687949e97308c371887f17fd0d6662889471b5a45341d6833f0ba645b4151892918da46bc19f835901b209fc0b3820324a91a961d686d1067e1a945f88f811a162f8460a80df1e951a961d68e4f15622cdc57b87030dda1b8c4658c5113c242ec4048c15255a15d46c586a4a55b1b8c5ff8e3717c21914955c6a924154aa631c8c58a2072ee41f4910284ef309413b8bb6a54f30a461383ad15994a963bc88510c3142760438b811712369c36b8b7f0892226c40d909ca547209444d52a1901e4a7494fc80d1c914a7634e929b87f2222a458c5bf1dca4424389869d11614a1e4f88f7b22123922003d287110e22b40035059925a1efc0259059020e14ac11284c111794a666a28d0aa52f04ac1405295901231b2949c3b103ba11ba92dc345070e42442ec80bb0186496c6955291849a41a2943c087250e2e32947cb89251e316a123c74b048e1dea947c81b215d4a1e0438b81250e369a946c4b50afa13a2945d0f117094a264058c6ca50f21ec36b8b7ea50b3c3c38852838e9a2052940c7cd1a0d49fe46e88e2a4fb23544fc527b8e1a06a438a52798c82316293bc5d50be149d62799200a4e718cc3015271a1763142937c6370c0d49b617782809f7b1acc3034dafa2760782043c003000e021c7de8c0b07ea2d9c58f8a9915be0cfc4598c07089236bc5ea889d1b66226c412926d16960f249378a5d14ae25744b883dd035e31448fc86650baa41ac4a7864323ee30048a98872a4df206c6028f2d0d1a21fc5f9526d87ea0cfc1d5924d12b2258c4b88a6307ba3cb40d7868d23dd49ae3fb91f117e5485610292149b5f0e4c44e85e707ea0cfc6d7866520d618d4918922f1e5948c619f86810cce3e941ee80d3246149a64ae835ca4cf038426390bca3ef08748fb91cca4cb195c534519991ce25341fa833f2331484634f86a1242144463a49110a4c7112c2268275217a1fe48b251fd900e30027decb67163e2b7c19f83d5114e2ebc603843b07d20e947de8987130a25744b990fd1f3e0f741ed889d236f36cc44d8213035e0bdc2b4cc511036494a001c0030ad211245b78d4b16ca1fdc43f8b6ca0c3201c5b440038ad2021c00184491a960fd419f91fd113a1b8436f86dd236e1a5c7968a5d1ade3b8444d906123f22bec58b86430726387a8fcc33f14ae25c41ed82f707ba29744ae922501222394628894d123247e42ec91c702ce084c8f151b79a9646dc5e9526197ba49463fb922d90fe2f6a915c7690eda1f3427351fd87ea0cfc44e91fd0d2e49346268f2ca3fb0eac8fe833f245a352c5468ad3245549361d58de2a47f31341ae51fd96261a5c06f9250a33332b48fe9198a403177430c4003810e15a40018da6a2d337a470f4d7b901a42ea001c6dd0dc21b5c1fa833f240211241c9800322d2297452b895d1dc225c41ae838707ba02f408a8d7b035542964078807214a31b2917cd6f1c3d489e4038b4ca44b00a40158360a4031b8436b83f5067e0eac91692010892000c52e8a5712ba25c41ae8cad21fa0f741ed80d50426059c48c894b1136209440d82aaa423203c85e5201867e0eac91686d715de2aa45978449245547ee3438f2d1e1e1c328f9c82505562534473887f165516de05785b6a393187c8dccdb7134946661f08213055544f64038bc4a14b2a743e08aa095d3201c60648c5874e46622b4c56916e6231436b90a4918b15a4003808716e6229c83b8b5c8ad3021c19f80070ad22ba457b8b3717c223145dd843b07d20e948cc8b5720ee1b5c36f86dd17e246e4321916d18b6387c4b982a2918b23145ff86830dae309c22e8b3715ee44f28e2c3c91571470640d91b190fe308a79bc5d30c3123163328c2708ba2ac459b8af7067e369c37086df0dba23145ab84490726316c8dc882521fa45b462885b7229e077c8d848c58dba2fc436f86e1184e2ac459b8af70892226c40b88251036207462888cb183a268c8d18bcf0b7e1ef479b89a71bd225cc4624f3780963cda8d1c7c71c052ba619f88a710f62ba48d1843b07d20e941928469130e26144ae897306ba3e7c87e83dd113a226c6d9817b042606bc36b882510362b6c58d916518a1468e5d48bad0d061b5c5658b0b227b0cfc44e88991d321134225913d104647246284ab98cae2ae2886c24320d1442e8e389d2895b12b428150d784223cba79bd15d0a5a12fc28248c581be0eac19f916d21fa23141af4cab8c7e31622b4c5691e6e32aa85dc3ab1c9e43f4636507b887641be1f490d6a09b1cfc4a74f37800e021c453833f15d2413421d83e9074a0c9444e84690da241ac4c38c9d1dc23cda826c007010e229c1ea8bad1a5b1b5c7084ae997f626345db49ad97621fd485548cf8e26442c458c1d318dd15a6043844910f62ac459b8af70bce0cfc44e8da5113636cc36886e117e218d464e810511622d5c1c983871c3e))) (q (q (ReplayFast.packedGroup 6 0x42aa103d1b7256d03261ac8277067e427422e80c9040e30a49538bcf1b4e0eb45238a4d148a293c3688de91c7631746e991ab16ae47040f78bf10c7a1cdc39d858308920e1c2e681050b3e18b2103d09d1b4e081c1f94f0ba1fa45b494a43f390f243346104207a22243341d687bb159a29346c28f0b21fe291c6f49131040e316c1d68acd148e37a489887bb149a361495990ff22b6453419f8cdb1a1e1c0c2cd8d470dd2469c1f952b3807200f45719271843a09fa1f9c3ad0f762b345268d8521fe291c6f4914d067e336c5eb8ad3197231441f992948bdb037c4ad4207867e37a466d8ddb159e2f145de821d10120d7c2f6820713a544c61d6833f0d7244c410e835f01a621e4303863117d53c2e1d68acd22b6291c6f4914d1a1e4334785525f815e02b44274f0b8da23c2c19f8cdb0e0621e46a38bc915d62cac5ed86e70dd2469e8b692bc9e171ae478580b3016e1ce2785c87917d62a9c785515b88964a8a785c6311e1544468669110a2b31b8c54b51118dc6351a87fd1a9043a2c8a859ccbb12c13d2e0d281e29e2f065439e4f0b8d7243fa77fc4f10b76358e263852498cf47344e94c599e2e4b32493c031006a2a3c35c860c81930cfc6128c2717960eb43df885d148e376c6878de91b4e4afc5f680c9182208741af89270c7a18c45a980df17b9249e1d6833f043a0d7c06987bf165e2aa4577887b17f64b045ee91a7194e1a2c103c7430e8a319a064d2bf17da0eb45e587bf10ba291c6f4914d1a1e293c5268b2f15522bbc381887910f6307c5fd86e70dd2081c60c80c90c7a18c45a98bdd1c9e456495e40c990f62fec43c8c1f0da22cbc5548aef067e18a431381050a2a249c5ee85d50192456c4e949278d72180c39984e50b991a966138bbb254e10ec6dd92b686b30cfc84e8da70da23bfc1ac8c290d4a42cc5f78639256621e443d8bdf18422ff431385d509e2358c2878c1b0e8e249c6448e8c8d4b1b8c43d8bfc86b31b4484e83ad159a291c6878de906b2112444d8db3102e206c40e8825183a1a945ab8f4b0ca631645f84359875a2b345238de9229a0cfc66d8a4d1b0a376c3dd851d213a0d6495a916d1e16444410e880923520d7c63680df0bda236c4e9804f0e861d1413f803d18cd444643c90cd181d3c2e84e86d1067e1eec1d68acd148e29346f48cdb229a4ad48b68c891e16175492f863913a61ba43738a4f10f218a4313810509e2143c2858839019244443a38b2715ce456a888d27115d62cac40e91110efd03262ea833f01b2058c064525f93a61b9c4de8b1715ae21e45f5881b22b6226c0b1925f217a154433a4f0ba59618e478552cd816602dc39d4a9790f62a5a785c87910f62fe440d862709e2143c7858bf6a59721ec5f152b5875a2b345268a471bd21eec19f92b5043a0d7c06992c310f23f92961c64525831ae430352b5a56a0cfc6f48cdb0da22f5c5718b2317ce3e049619131181a1b9c3748206a56b0cfc6f48cdb0da24b0437386e925662f4443c863917b6189c589850f17b22b4c1034359875a0cfc5668a471bd2336c5228db7149a36143dd851d0e061b8c95a85d313a60d6410e88090e861d148d48c67133300fc01d861c86b30eb45668a47067e174c4e98de922da1b8c6878999258a0d64964c87b15b50d662248359258f206c44d52c590f62c6a1acc6e30dd61bb41d68acd148e37a419f8cdb148a29346c289731a1e1eec224889b104a0d624efc8d9009d26662e980df1c6e17d42538575099e1a9c4cc89dea56b0eb45668a471bd20cfc96092b52587191435c887b17ea087490f835ea5834acc95ac87b17a54ace32292b29dff1b446128c27075a4afc5f686391dfe291c42e87a918b2306277fc33f1bb63bfc5ee863910f2307c43d862717f6143c2ea8a3918313bfe35c92b524e63e0460884bb1dfe306295fc6e305f54aee03589b8a56319dc337816302be1a2c63151e3867e0fcc8f14c67867e43f48b6835f18ce3922938d2b11a164322859d0b30fea304a881c5db05f721ec5fd4277867e427413b82fb115e4434855d271257642ac5798b33177210ec88150ab959a294446a8449256e226c40d90aaa57b239462889e70dde175463684c70d1617c295dd10d067e30945778aa9165e2edc5e5843b07d21efc42e8a471bd225cc87e8e4b06ba0f741ed8db31136084c0d780bd02f60bdc04888e518a222f44a68919055644540b3527187aa384292ad077176d0bee19f845d11522bdc59b8c29184e4a9c5e783ad148e29345228a4f1bd225cc71d8c5d1ba643f46d391ab238211241c3906918b609146d981b305f6206c0489091129a030c92a51c1984e1b8c5ff84492382226a8d5c3ad21fa1eec5588b3715ee1c0c0258e4f1f1a2fc48d791ab113620949388be101be256c0d488e52573248c0f1527180961b4431886270c5213c4082852d026a16ec0d49270a35f163c2cb852c9f1b393c02590fd0dda1bac8d5889b104a239462889232176078c2dd8f8d026946ae85e85bb0aee457213bd09d1b4e46bc4578277221b0eb41d28bb884ef09dc22492b91136205c40d881d235629145288c5d11aa4adc5d9910d17554ae6224889b0dc609dc40d8d46a3572b34859435991de46ac1ac5103a2060fa48dbc987130a25744b990fd1f3e0f748db83daa56f0fa488052b58c724ace35c920aa563) (ReplayFast.packedGroup 6 0x48223f1c9750fc5256e1c98bdd165e2aa457783f5067e1c0c4ad8a5d14ae25744b88cad06ba43f41ed83dd113636cc10980d3017a06bc17b88ef0122230495e894d17f60aac336917492b72f745978aa907ea3cb491b86e324622fb248dc0ab15f62c4c4ad8b0e86f700a4013837b19b6483c53a4569826a24444ea400d840a0fd484e8da7001a246c5568af3166615a46268de31af60eac5aa863d0c922fbc5ef86ed0dd63e6e70091f911353806796880f0d421a7c8764de392362ccc5798aad07ea0cfc371916317de297431e863112ba2d549268bde9af7246c6268b3315e62ab41fa833f1bc6297452b895d12e242f41ee915b1b662f7c0d78d7b18a1378e48d8c4d16662bcc55683f5067e1c0c91b90bd12b249348988b550dda18f45f74c4d96662bcc5568c4d1c020eac5aa86530c7a19245e68bef17be1bac6f18a5d1386203c9088ea124ce3a42626c43b089611345998af3155a1c0c37386e304ea23ac5f7891d0c7218f43188bcd16aa2f7c8428c4d1bc538065998af3155a0fd419f8e0114ba295c4ae8971195a0d7487e82131f362f7c926916d16aa18f45f786eb24c53e6e3188f9b0dd62fba700c43b089a2ccc5798aad07ea0cfc3818f2d101e20348aa8de30d421bac4648bef124618e431e81e3179a2d544adc0df249a38044ad515596662ab43818bdf0c8a19245e68b550f7a012c65a456987261124006891b16662bcc55683f5067e455437386e922c6297452b895d12e232b487e83db22b6226c1098568a2c71ba43738f2d101e1a4434990ed98da43b28aac00d12362ccc5798aad07ea0cfc5fe915514ba295c4ae90bd06ba2f7c06992bca2ab003448d8b3315e62ab41fa833f0e0648dc8988f73835e06cc1ee8f7312e944c68ad91f4a17b0fd419f897107ba456c6d981af23dd32e63fb8c2092370fd419f83ad0f762b345238a4d1ade37a44b98f4d1e5a203c912835b22b61a1440687f70426246c1ed83dd113648a40d7920323e62c6a48dc685067e0fd4912889724be39248cc89450cce463a006c3f5067e1c0c6128aef15522cbc1d68cb9217200345238d6f1bd225cc79686850af2239c50f881512361f8e1ed87e31135246e5238d6f1e5a0fd42bc8de9075a1a144b98cb9089a112c85e86e723a6246a7cdcb3315e609d46bdcb33155a19246bd8b549bc748447964a658d221a4c85e497792ee298a294ccd10a5108161029130935b34844c8475183de1cda103c3a71bc50816064833f213a369c7cd820515ee2cdc6138bbb08760fa41d28206840b0cfc10287510caa191c31d887b14ca2eac5e88b4707d20e947858df324991fae2ce85cc8ea3081443d83930ea237a44c28f0b0fd626b2785c43b256d1fae45292528ea32994452833f22aa1b9c37487eb0ea24abc785843b07d22adc95b835d249a2b8c591898701b23b84848889a9e170cfc66d8b0b15962ec478590eda2b631423a8c33f0ea20fa41ae80d325811d465d8875125811fae37486e721fa229419f8ccd21da46d42ea925308760fa495b8f9f130e2614109894f12e60f6c8ad889b0fd620741558ae7164e458a929cccd21e22eca8dacba917b2459621d8dc8a1db0cfc45290eca2ab2eb4956843b199a44466e48bf694cb0cfc37686eb0dc62eb456d8b1b08760fa41d292b7130e26144ae89731f3e0d7487e83dd22b6226c109817b18a2206c8b24205867e1c0c5778aa9165e2edc1f482050caa191c31d8b5317ba2fb492686e3236908165db83a507d210ec5978aef067e21ec5fd86e70dd229944ac8de912e226141ed83dd113611a433682f7063e24a462887eb040a494a532c8a5074a0fa45978aa915de0cfc55b8f9f06ba30441098ccd21da30645ee85d501b22994126831920d231444b388bd0e92274a7cdc45d11563e6c61391552222305410e92b517e222ac368833f1ada44944388b57071e1124968916906bd4b4606980df17c2189c967cfa50c121adc966c535257f12cc27452b58dc62ffc37586ed115611748aa9111182a2ac459b8af7067e11241c992bf12b231741c3915b25694b2e9538c50a57f08745588b3715ee0cfc1af80d3257a2f8478592a318a14af63548606a2ab2ac459b8af70e061954323863b0ca22d5c5f08bf1179e037c37686eb22b631444728923210a25846908dd31c6e256c0c281e2a10b1ef406f83ab22da42ec0f185bb098e256c842915ca22333348aa4f9ba2223e6a8dbc7f517d544468db863b10f2444494ad0cd17d546de1c9833f252a112488886d118b6206c8db895918ba0e1c08288790c522faa8dbc879236d23d647a86eea56b31443098111254f4734494529590f24a5437190cd17d6316c6b6881d0f82305a94ad0cd1a8d3e6e7cd863b257e2fb27cdc879183e0cfc22483931f36304410e87411156112419f887107922d4c94a89591bd224a48818e1f17d94a5619f835f01a6037c9608bdc9f3722ac3688879183e21ec5fd86e310da2fb43cb87c10c4e30642788747104e3e6a8e0c7370e7a16842e650ed8d7243b28dbc8ab181e462410e839306be034c06f92c117b546ae68a85f4a34f226474c881d182d45f6455865122f94536323887081930324898cb6f16e621e4886d0cd16d942ae43c83588d4b1bdc37a916a87e71bd431343598fea2db213bc4bb01a617d2064c35901924434352910d067e)) (q (ReplayFast.packedGroup 6 0x363c5664c8d849a4d0c6465347806200cc9a2c42306e54d061c7839726814d0e1c783932683326453f533f877a0dc299ec8190e8e353299dc44d20414ce62ea85f2a66f208c37588a0a66b00c401781ef0ca6054a999c46f030611a22b8c56f0ae23a82998d32f08d606140c08e90a65f062c0c38e90a65b1bac6d0532b82663d2c09b5329806a00cc975532785ae31ba992c44f204a226a991c01500260044340869726433944521531f8d66182a98ec44107094c6e2f7835e8eaf343c4e987570be14c661248c50a62f18ec98ac8ab1bd94c4e65d898aa62326a4297530f823607d2986c7430e8a22ea385c21d0e160d7a8d5c4cb194e0d7c42891aaa617190c984c3cb10e14c1e40993058e861d1463153038e72219439a520fa41e0d7a976d2ed04094c061928ab2a5db1f3c97652ff89f63c3274dc5d301be3a6c74b52fd8dc633ca97dc15b02ae06ec0fa52f9802a004c00887c1153e1fd4011518b8ba600540098011099617c4687918b00454bde9158a9ea5eb0bf463752f3900e008a978c4cd098a318a977c02325db201c54f52eb900e4ba63b68a9ea5cf1d1c78f52e5802a004c008810f070e25b44dd8e970bb64b8e43d89f6a4fb49f423552e1837e07d296fc6dd1c214b763188606a5b703e41b752d987ce0dca96bc61d1df21df296ac4fd09fe314a969c429085601f2968c437070e4ade4b78856a1bf175486f52b58ba6037c4e385f4a55f12cc28d52ad870e4aae63d8966a4cf0fbc84942a985e607fc1545263864a1eec42752538806075c238523790a60d6a918c1bf03e148965908019002e28f2908c7450682274a8fcc03f23f1480e31a8626a3f331b48f751f798ba24a41c383850e92041c0858c549a2b0d7468a85f2a3eb0eec71f51f38382047a8f7c59723a706d462851b5870e0be41c451998bba13cc30e518f81aa0d0c1ae518d87fe0e9c4ae8a0706c60d6c06d80d510a60d043b18811102613046314d8d8c0e18240cf8d8c993f417c64f51758fa2014c2a44c6b8e8e31aa8b6c7650b0d458e3da885ca2ab137c93951318d721cca87ec0190036010a876c1ef02b542f63738e28a0e318ac7cdc5ab1c493e3605780a90a5e2c3a7b9c6e7113138063718be699c317543384975819603f24adc6b90d522ffa102c33f213a08141fa800d15fe29e455f8b6f08923dcc670897512b62dc432a863b113a456c44d8db316762d8c376881b01be0244700894d14ba295c4ae897106c242141ed497587ea0cfc5238dbd1ade3cb4407889d0d3e1a84636897492b7319459d865312b5338655f8a7915fe1c0c5b086490c8e2cec5b88c65148e338444e4f73957e29e457f83f5067e3dcc7c68b71113a456c44d8db3103620745b68b6b1f36297452b895d12e20f6c1ee81af11ca02446288919129a4214656836123c60e3c06c81670baa253c8e68d5d16d13e367b98abf15fe0fd419f889d20e2297452b895d1b7a25c41ed83dd22b636cc7c65071957e29e457f83f5067e3cb4407869f0d4231b4838897592ea0f748ad8db3035e3142859c0df18ca324e649835c9ee72afc57f83f5067e3dcc5b8889d22b6226c6d9881b16da3e6c52e8a5712ba25c41ed83dd035e239404888ff129a42146568361071e02f40bd80e510e20e9c4558b5ca10b07ec16482aa9f372afc53c8aff22c621fc5b24f7396c22afc53c8aff07ea0cfc381889d22b636cc6708a471ee6297452b895d12e20f6c1ee8f8d835e23bc497906d18860d6c0fd82c904453dce55f8a7915fe458c4038b6516d24aac4ad4f0b8a06187274ec7ad16d1378e3d6885a996b07f41114c4da0c22dba4adcb5f12371ee442d40898ba6186c758885e801b081419f909d0e06003442c8da712b6112404486550c8e18ec328891b14ea0eac1bd491b867e0fd448d8c4d07562aec5a28b47196a1bb43718f9a989b0cfc1fa891b189a32d46f18a5d14ae25744b8924d07ba226c55d8b47035e1b8c8fc4de387ea0cfc7968f8d0d1a25649268abb168e1bb48984c4d867e0fd448d8ad3189a33847854089872602226bdd1f718a133861fa833f1ade25cc796880f22c60f74406817f0d4502266f18ce11d3a0fd419f80891af6338474e8f8d12b23dca7c6cf2d0d42203c34f88e7129a0fd43fb868d067e25c485e83db22b600141554f7399c23cb4350880f1d3a1a7c46489e707ea1a34044833f0e060d742f58f73240644c437783dd007e00ec4ba8ccf0c3902260468089011e1b9c8fa4ce19d3a378c6704e9d90b20cfc74e4f0b930a3c2a6f1c807164637245938ccd0f8222ac5858f0b130e257486d8cac99c30fd419f87031b6633846bdca5d14ae25747708971195a43f41ed83dd22b6226c10981af10360aac4a6809100760e1a670c3f51e5a48dc371916315a648c456b4cdf81be04ca65ac6eb0b2e16346708b470f7a012c92690b30a59313619f83f512362d145698bd1177a1b8c3de804b196a2974485895d13523e3250fc8ab2151256e6d38aef15522cbc224895b0caa191c5a98bdd0756287a4adcb2f15522bbc4ad8393143f0fd419f8a1f14ba295c4ae8971195a0d7487e83db07ba226c6d9821301b206bc17b88ef012223044a6918c943f0fd419f8f2d0d3e1a8466f88e718da287c6268815159225644b883db07ba226c6d981af05ee3142626c33f0fc625748bb835d01b2) (q (ReplayFast.packedGroup 6 0x4400980150db628fc0648cf3150d1b6e00a801300220bcc51d80c9150e319452888d5149e27d45238de903ba1c0c19e839107fe407c1ad90431cba10f421f8d1303ba29c453580251d821c542c6912685e70cf40648a8707220054009801105e62a6c4e38a3f1d361b6c5214e9b87fe037c34b93348db703245438e9b087e10f40088013002a271c51f83ff05e62a6c1c88fa922f6192c5498a8b0db629746898de48db7043c19e8a7114d600944ae8ee1199e463c1ad8389233207e445e86db18a213dc82e4e9b81922a1c0088013002a271c51f83ff05e62a6c0ee833d072245cc2358a43130e45ec7708c831525271e00880150026271c5258e9b05e62a6c8bd8a8f01922a1c462931e9d370324543801500260044679c437263d271e0648a8705e62a6c19e8015002600444e38a43095e27dc2ed86d319e5271e08780c9150e077419e839114e2009406f85d3026224244838d0f1bd231746db8e3706ba0e1c8da916f0c3a1a5434c83fb23f10bce19e80c9150e0e4400a801300224d64549810f25de229417980df269e3a6c4e3835d1cc61b4434089611462374c3288131039a1cda9a7c0c9269e2a1a977d3591526043c19e80c9150e0e4400a8013002228fc1ff92ef0c8e19445478a8b1cc7037c2e992b506ba25644b08db71ba6398a977c0c9150e00440098015147e0ffc9ac8a93067a0e4401a803126ba1a0497789c781be271c71b535d81922a1c1ff93591526043c19e8391006a00c43068a8f01be0d744ac8c5d26b711041c353598c763ea454780df067a03245438391269e0d746f484411c3d4d56438886d0f9e0f329a7c015002600441ff934787d24c7c51f53418baa4b8a99fc3ff067a0e4406f933586ba257452e8de4a6470fa498fc87d13f53a962ea8e370dc63a92385c0df0e154bb631d8628a5d704cc7358388a55b093427d9014a35708743db91aaa4b7097c3ca52298d02222a8c5c82b11d5456601a80332479442e228838703662272758c0bd02c9344e9918a9a952f1144085838692fb217c3afceb10c3903260648035002a004c008803325d6008a064c0c9002a004c008887d147d13ce4c8885713a634844b18a470bea0d7c3af8860895f00d4018931e8547102c464897c81932a0c15184af019229dc00a8013002228ec51f9347144a0e5c54b8d131536338c0f78013002200549a38a25072e11241a28a7114d600c40178025070e0e140828151266a054c1e28a8b0c7a27f45498c35048a09242e98113022221845228db722b2228c30c859909e6314a876c6e325c5344e2248a7114d6009442f8a47148a25cc62e8da52676226c6d9925a952f004c0088015268e28941cb8449068a00c40178a43124e2a6c00183c519c60e1c08281570c6e36945494927802200540098a430c92249a064c0150026004451f80c914862a5c54d86b91ca13236371896d13763a5a064c0110026005451f9347002a004c0088a3b144a112401a80330046372464680c91546344c54f4c8d81be0e8c224834514e229ac0128c65148e29146f48c5d06be369c44d8db3070e0e140fc81b3204a041c62891cd22152a5e01a8031002a004c0088da70dae4d52257c011002600541518a3f15064d1c5128c8d15362a5c87683952452292c2578a4322f718d47d444af872a1b5c224834514e229ac01286830baa382c68b89bf18ba263c49488a3070e19bc0fe90250216041c25750ed8022004c00a82a3147e323454d8a970dae229c03a803314ee45ec87686570c9e2a2c547868323164bda54bc011002600541518a97147d48a65418449068a1b7497250ed806200bc00883c9224a056c0ab81e5024532360098011002a4d1c5128a8308920d148768c8d24524b8a646c013002200544538879154e21b4438879725f20f1c50089fd104e1d1c6465229950611241a280150026004431d86551526287437192e485e7005400980111486191c49342a395060bcc1518a7f24524cfc5575229854629fc9a08449068a29c4535885f148e29146de897318ba226c6d38db3070e0e1481281b3012225341a28449249600c400a8013002200cc1b8837307720f9c4fe83db048a1f8c15542a38e060054009801121da4ab451d83f508920d145388a6b004a217c5238d6f1bd225cc796924b1136369c6d992290d0a15e415186a2a55b43b41fa8449068a0054009801125da18ec323865515262a3c50e810f01be4ab2976c8ab069e0054009801125da0f1c00689fca5db4bb443b52ef8c12290a976c34f002a004c00892ed004543b6018802f071e0e541cb8a77155e0bde32a90ec85e72a0c224834514e229ac00a801300222a6c1798a251a960fd404393231e5a316c52e8a5712ba3b844b890231b4a36cc1ee83db14960bdc6288dad269e2abc1e39359072a29dc321904725dd4d661ae838702f606aa9a7d341269d0bce5418449068a29c45358031002a004c012801100664cfc1b8837314760e3c1f3885f148e29146b7897318ba222c94e924b07b6408c6d983850d36392417988ea88e70dc4239837295f3090c57c535792de0e229aad31f13ed4d4e3fb8022a69f1c0c71e934ea6a3044c30d534f95360054009801123a23cb49a6ca430d0239429a5c8c912fa1022536c797006a00cc3d68a6ca67f00c4019933ea69319247d45343925229126c7c24d0742) (ReplayFast.packedGroup 6 0x4c008803306e20dcc1e083c307ce27f450e8245049a043c5518a4b19623ea45458c35151e344c6ee89f7059228fc335c68d11150b262ea8015002600440398a7f006200cc1b883c113fa0f0c50e804b06e60f9c4c289bd12e6261c70c89c301922a1c5388a6b004a10644528a83199a008c54f832507ba0f6c26582830592274c2f887430cce19ac9584d138096262c4fa89871352242c00a801300222a6c0ee8137004616fc8ae85ef0e2909ce4c28d6f1a26222a017c02f22e62aba017c859070e0e14082807314fe03245438031005e0054009801100660dc41b983e708d611a40e6900d04e6054c4318a1d07a6043c0ee826914962a6c7d48a8f002a004c0088ddd13ee175472e51778baa1a342f9517380e629fc0648a87006200540098011006601d61b8837307820f9c4fe8469064a2aaa039c073152601d454d80c91a7a2a1a852c3251d8316fc42742f387f60d6c0fac2cf08d1075634b8f2c80e70054009801105e629dc0398643147603245438ec1151e0e440fa885e80e703241798a7700ea075408d8073006200bc0a992e10c513dd631b860883eb0324543844100ea2a6c30782f30722408c44d8db303ea03245438391148a317419e9025148e37a4220807515360bcc5388a6b004a424462880d9229e0fec1ae41d58022004c00a81d5147e0324543844100ea2a6c44e86d725c507d63078a77067a29c45358015002600443218a3b10be465c5228c5d2046226c6d9909083ab0324543844100ea01cc0fa83ff1a26222c7ba8a6311aa07527ddd27f00993b0631b8fa89ce724bc1114aa78b2e1de20eac07515360324543839108d60754234860f05e629dc19e834f14d600c4017801500260094008810502a6054432186410c6e0f3c51d8a8b151e09a442f9197148e291408a8de918ba24041ad8385125a0b3c0fc827323aa088a493c9850fdb35bc6f2407581922a1c0088013002a1fb451f83ff05e629dc03a8a4b0c7a0cf41c88a7114d600c40178441124e0e1c0828153039a11ac4c3895d06ba226c6d9910b01764242493c3ff14e229ac01289671dc235bc6f489871bca0d6c89d846b113a226c6d982d70af2061417881a918dd1fb60088015002601d45258e730de227dc1798a77124e175436880c9150e110431e833d072229c4535802510fa21e45418aa707d2387c6f48973137a44544e98f9f07b61d3c16487ed256139ce0648a8705e629dc4938011002a004c03a8a4b0c7a0cf41c88035006621f443c887b0c522a0c55389f7020a1754968874125d139765388a6b148e29144e98c5d113636cc1c2910b0eea23bc6bdc203144f24d412a49d791aa393203ad173002a004c00882f314ee39cc30786551cba0f2c4fe8ec1151e174c19e80c9150e0e442208075147e226c6d98fc113ae289c1c249d794e229ac62889d707fe00944b38ee11ade37a44e9898711160d6c3ef8d7b2276211416b869f1029289e00a801300220bcc53b860f1cba0f2c4fe824d154609141218a7114d6032454384411b663f040488a2718a2226c40b83ff067a0e44018802f004a0e1c7dd811102a622f40e6846b130e25748bb904310661e3440690a4a5ef257477088d506b60e14135913aa5df1b8c44e407581922a1c2208015002600441798a771ce6183c32a8e5d079627f47608a8f0ba60cf41c88075006622949778a01049a0e144b389d30e7e4bda977c0150026004443692f910f228da8b9c015002600441798a771ce6183c32a8e5d079627f419e80c9150e0e4421e831904920e147708987227628fc97180c9150e455e3718e2aa2770ffc2345127867a0e4421f8113070d410e1fe915684e70c5c121802f00661e5c139829914f536ee42f8dbb08d539ce1798a771ce6194c5458ec1151e005400980111476174c381833d01922a1c1c88a7114d6110442f8a47148a29446878c5d1b6e23541c39331022613dc821846b08d20784806913aa0870324543839110be29140088013002a291c6b78de918ba343c2208a5111aa4cc419e83870226410c9a344f78dd613dc30c504381922a1c220833d072229c4535802507fe226c6f2835b1b66409434f93269ce70054009801114760bcc53b80c9150e0e44018802f10be29145288c5d11aa39cc8218fbb02a5410e0648a87002a004c00881cd263e39361c884371c9939ce0648a870722217c52888d5148a31741798a77006200bc00a8013002228fc1ff8fbb02a607347394fbb867a03245438391020a4d6a760c2f3269229da72ec031005e0044679c15702b612be0dd812287a31f2443942f387a2004400a801301922a1c1c8833d05e628ec6798a3f095e4d32679c011002a004c0648a8707220bcc51d83d10d024c8c6794e51913a36cc47a4cf3867a0054009801121664c821e8c015002600441798a3b01922a1c1c883d1151e037c67989f70baa34aa679c011002600540648a8707220cf41798a3b07a22a3c257887b147d271e2208dc8895f0ffc85943d187a22a6c00a8013002200d401884af13ee1aa430544af895e1b6e0648e2b150d12be1e88a9b002a004c00886e3149618c47d443d1802a004c00882f314760d3c064812507a20cf45438391005e00cc0ee8c65148a293c5288c5d1ba6235436d8a3f138e0e142378243062e0a544fe8271026e037c52184af1ca227dc3408fba938f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x217c069838f07463d1a9bdc5d3016e02cc05886190c3a1b4436e810516421cd434085f11a1e291c7b0885e9e733ce49bd537989f64de49524f398c1e4df442d8f3914894df63b880b70162025c3cb87a726de2c4279ccca90dba2c840498095012e1b8c58e80b30da202dc39a86a9162a174c3568b390d021bac3768ab5014e29bc42d8f43148e12ec6878d6f1e7217cc44581870aee0b646368c5110621dfc17c889aa6f722649bcc81d16614dde43d8b1ca6eb03e430353738ec6214c1af53719c621cd29b7c54b255e15327e5c0b501663f2a30ac8550c294db67bc8b9ea6d70674680801f01fd17a621b8345156617a41ed536986da105e20a841700f94d9e36e88990c32166428142ef85de4a8a9b2c7c91a194d8e445880d07f23922952cca91b6e4a929b0c3c1078601529afc31308b6028441e45e38c6a180a2f0c5e10bc54d7633f8883037206340b9535b937a19bc670889d0b2a06b405e817b05fa23944778c51123223048e681650696274a83ac6770cde06b40bf9074a6b31754625534f940e257491b8762a69b096c3c645b3a2121c3438785b3030631ba9a4cf8119b2072408f53479c7a222c9a0c7071b754cd644d8db300ea0bc46285329804a0d1c460532780d6288440a53238eb248da66bc44918b60e1440b8cd6a64303cc07d8174a5f32bf400c801b002e2872974c33d07220e122dec5bd0d2a3972972c819170d4b869688385070e09340878b4ea5a72d645c28b8916ee424c5ba52d197d24a445ca52b18a7e3402900c32318dd327e25092008023004464f51d580224b4a352c0110d4943f600890fc9b1b00446c6516b802245aa04dc01101350266008809880870044021409d80220272022c011008941460089050808f00440234ad180222b4235fc0110d7d1af600886bc9f6f00447db442580221092639c01118e501f6008807ca3a715f42b051b9a076261a0c8c19102e546ae1ce903aa34b1eec3d689fd047227fa806c011201929ee00880230136027443c887d107a27ec2248ad114f545ee2658f42a2e7108c23c819506dd1b0e1cb833d0d8621727b6c3b91ed945662c691d2a01b205c40e8ad114013ea60ff82549cbb1b743864e458c3a165c30d4db1933e3144281810d0c39354e12591a50ef5318e086861b035204c210dc21b042a318a689c5d30bea087465884c506be0d8c1a1932f11820b644714cb1842e0d041af4c99821e04c261ac65121452abe6ef85f49557174c551c0df14112a7e371907695371b8c74c4a098f6e132c5048a70951f2294545c65110d92a1e27d8a838bb61b4c30c4439821a2a0a0dbc161087206da541c6e522dd29fe374889c94f737245004a77915a125a535c5db14d529c610e91ab10a6329a536c8271135130626087430ec529ae371861a94772364026484d90aa382a176c44518dd0b262ed86d30c3509ce34b8ea084c3229c43740c98ba6187203ac1a703522272039c31104c100d66b78984806707a439a402f85f200ba018c20103f20d6a017c2ed08d100460088aaa804b0d242ec89d2802b162c2e240138e2a16342e14011802a004c0088cb114ee2a6c00a8013002209cc51d80c9150e0b24017807500e629fc01a803100663264536837106e62a0c43183e7068a29345228a511c76317446a838708d211ac1928a7b077e2874087812b149618c431c8a8f151600945518ed5153e132c4264025805e01d400a8013002209cc51d80c9150e29b44318a471a1e29dc54d807314fe326454183450592291462e8387006200cc1b8837307ce294446a8469064a29ec1df8a1d021e292c3188a8f08d6049c31c8a8b020e075c191906904a24d0400a8013002209cc51d807514e229ac0128d2b0bea15d4549c4bf18c529de00a8013002209cc51d80c9150e0b2403a807314fe00c40198a6d06e20dcc43183e714a22354234846b064a077453d83bf14ed1b6e0828243071509ce00a8011002601cc53f803100660dc41e18a1d06e601d40648a87088209cc51f841915060d1436d8a9321da4b9236dc07314fe00c401983730022004c00a8273147e1064541834501922a1c2208371078628741e089fd07ce00bc03a8a7114d645ec31d863f151e2a6c54581dd0096354c4c3898512163b844b98135026e41a488583dd1b66227408380dd049236c2139c0c9150e110400a8011002601cc53f803100660dc41e18a1d06e60f9c01780750db6292c31d827315351b6e36d80c9150e110400a8011002601cc53f803100660dc41e18a1d078227f4017886b10d201d45388a6b006a009408786dd0dd61bb454d86470ca22a3c5458c3500961dac54f84cb155e0e2c1c3824504920d2447788c11cfa46e48cc427383ba09cc2354aaf8096259c4b5896d1a1e38ec6e989bb1d42457409a916f0d0216c40e68e448f273b846678792805f0044009801500e629fc017834513f632645578a3e99634ca451f4c99806200cc20c8372955f4ca4011402f805e0b260648441150d00be017807580e629fc1c78c98805f01cc53f80c9150e00c400a8013002200cc0178ee112de261c528885f00ea2aba017c0150026004401789871b7a0b2451d807314fe00c400a8013002200cc1b88cb114ee0efc4fe885d0f6a456454f4cb181923b4c54342c9805e26146b7838504860e1c082807314fe03245438031002a) (ReplayFast.packedGroup 6 0x2cc26d8c4431062226a2b5c093012a025c2b58b1d1a323da26a7c7bd193f012c1d88d4e92d33d7c43287c127023c922b5c66507b2346459c820115fa183c2f380b7016a02cc0588093012e1c0439a896911562cd432f8b310a3a201c592856b10be490c42d8c65071e2c043cb8efa8ad71b8c2e98ab5014e29bc5238a451a1e35bc4de8db722ee17c4335866f1132037464f856b05b2208c412881d18da36c24b4c20122ae2c32100c0b701662c647af8201166a18ec79c873511561b4477148479c2645da100c201164a34644b4420195fa211c9c48f5f1632346459c8ab5016e02cc0538095012629bc04b82010c721cd436886f1163a1a342ea885f1a56291c06e8d0f1ade26f42f8866b19c219bc44c889d0ad64bd2100cafd108e4e245988b110402346459c8093012a025c7b28b1c8403346459c85d50d1a217c6958a47149a291406f8d0f1ade361458285f10cd612ec26384bf05b21d9c3b68e690f2e084411c8b01009609fc101820112514bd616c81ad0b2a4bd2423c3e71a322ce404a8093012e211c42f8a471ade19ac58e8f6516614e2657e838f075e0edc5828cfb16014e1620084689a3334644548b31161a21e443e8b2d16123d1640d8ea69d2b11046414e75904a3142723c051026d346605b80b3270a1ce462c8093012e346459a863b1ce934669c2889507ce02dc05987390da2316404980971a3221ec43e8701161218f43188afd162a0e8c42f8a471a1e37a49c4889d160a10ec74a4d19964a21ec62c8e4710b6291c6879385112a0f9c05b80b30e721b4404a8093012e2c74380863d0c6218e444e889915fa2c5458882fd099634645988b051e8a108c2228b0ca71724740f05289816e02cc9448734a713037c68c914b06c54e1e06f8afca70b1ab41ec52898de2085458c4f4589961eb442d8a471a1e2ad40538a6f0baa22642fa8f4510460374345928918a14e0e1b880cb1f6d34661d790b301be34629bfc1d30e1d4df63418b1ca6f70b4c2344c9590b632543b149e3941a278a953cddf10b5495e2e98f3c9f0b00d42354f6181a604da79cc63b18b13cd64e98dc792ce320a65bc697111529661b487688a070d0492b42159e722ca452c8cb716621f1458087970a06041410a8b11156a02cc05880a714de043c089811107422bf4431815902a6291c52280d31bd231746db8dc71e6a49d46d08e8918a53cd652c87971e722ca465b87c516020e844318a471a1e140c08280b10166043c57e815301a62cc410a8b1127021a047638e911629371e1d08dc69d13113c41288a09b8f02540498097068e091498e8b0d0776495c8a442ff889e209418d824905fd32de52c87970a06041405980b1012a024c04b8b251ebe4e0442d8a471bd2227465b885506f2043c7158afd161a05640a983bb078a034c79a9148996f29643cb8b2510b629147af9381042a2c442818db7113a226417e81b1156a029c27b8c51156a29bc088837f254d296610a8b111e722ca428181051ec2217c5238d0f0c1e025c52c8b251ebe4e0465b8b151132205c3c58dc70a2d32de08280b30162174c2658e8894b3085479c8b290a0604147b0885f148a36dc52c93811132205c9c0860f012e32dc3b384dd0a2e1e2a65bcb150ba63ff430c4a5994b22ce410a8b110a0604147b0885f148e35bc6878ab5014e29bc340888b05b232dc44e889903620bf459888231d8e20346288b15265e31b265bc503020a3d8442f8a4507b236dc36e861716421aa458a910526f5296628181051ec2217c5238de91a1e025404980970ece1da425d821126fa452452c8b151f0a034c1af833f196d296605980b10ba617d406980df14b14df63b487670976041405980b104664df458a85d31d1317d406981531d114df626e89e901e63e163038fbd07b13d8605980b11ec1140e2818b150c1e02cc05880931f0a4df442f4f858ba629146db861b1ebe4e0230ad1050be1140e10a8b110a063b1c59845038a063ce4594860f27023e1430d861f2706291444c8c5d113a4dfc80182430c294e0e307937f10bd3e1610a8b111376293c7b1c85b0f722cc2763c68107b21aa459086dd1de1334e5988e991ec5140e3cb80950126025c7af938110b622645228db714d63e1458e42159e722ca455a80b7016229bc28e8cd3164a3d7c9c093830f2e1f2c42d8b011662291c5228ddb1b6e3b1c30f861b113213c442885df0bba208c2a285030976267c3b1821511793b1e79c8b2919a64e0c3cb885b148a36dc5238de91a1e376c3e58b01016602c40829385071e0edc7635385820a2ca459887cb16021e5c7af9381164a2ad405b80b30162029c04a809314de025c0878afd02a6034c0898111270a12ec64f854509e218642e98899162a209441180f918a2452465888bca70b034c04a8093012e4e142fa8b1501f2452410e9372a70b2ad40538a6f10a2177444c8763104a208c10a8c52a707334c7af9381164a183c05b80b100e2152c2a684f1096613b49bf885f148e29146f48db70c32187c42a8105113a4e0c82e8afca70702cc05880950126025c0a9815901a603e48a4835f043a110458083c516194e0605b80b30da21b7439a8b20a6ff02cc058809326fb0e3c1d18afd1e8f05640ad80cb0245334e79c8b29016e02cc05887c319a6152c2a68b1509e212ec2e9937b139a26ec6878a4f0bea)) (q (ReplayFast.packedGroup 6 0xdc2729c2391ca54e5e11c83b906d94e567d280cb19393c8e7af820116421b4436e8b191f4a18d44398f2319394e4e22092e89c27384c5844d35848634d29c8c77f271f0cf49c6d357142d4806126833d04022c842df804b1c323b844d4828104fe0e248ae852d0636084c25084f924014e263218122a70303e43055371803a0402743c4371d0d4c661df864d01f240e297ac7d30a994a2619e8388a437042c09a5201956a029c537810b020e314a8f4c87d1671450e418889b05f23cca81fc39322853e3e1c48dd904fd3e1e19e903e9e4f007c07e4edd96623c9c76e8b388ec31edc02583b103ba0c942df871313e238644d482830ec24572266c4cd1e853df616982d908e13dbe2bc85730e293d8e36f921a9e671cfc3bd4ee38766458a761c201213938d605a80b1053e082414e4e0584023a3c5904d19896e1462582c7cb1c050f6622089d5199e23544f88e3484032cc41008b15160a2c4432283d924162c9468c8f8e98b306142354b0598b23b8c59a8b051a322ce47028b091d8646e48314ec39c0a2c241a28c59086e3b8c59a8b051a322ce41f78703014e29bc7618b1910be0b4c5238a451ade25cc62e8d8907ba320c2bc817f1192248c6dd81a303c13b0e7028b0907b2080458a80b7016618c47614ee39c0a2c241ec8201162a02dc05986471d871cd43688da6960b080458a80b301620e3c1da83a915fa2c14744c6491e39381670283d904022c5405b80b31d122c643188d790e693aa61ff8ea89d13381404a8093012e22643718e1391062c72702c8811f0e2cb2669c5db0dc637f262ccb3107b2080458a80b70166316458c86310e6a1b4474c8b2d1b4e3d5a64cc6930d2231b262ccc59161a2cc44558b35123629146db8c5d04022c5455a80a7042a192457e8c990dd61bb4669889b104a314455a8a6f021e0e8c8cc8387068e0d2445e4cd38126025404b8c990dc63df458e4c9984022c5462c8b0d11562cd410a864915fa2cc448d8a451b6e0254049809719a63ccc58e4c59966202dc05983d90e721b447718d19167202dc05983d90e72384c1008b1518b218c458c8647166a1b443248afd1d8a227421a8a4f1ba6199438180b5014e29bc702849b071e203440786a30312061464c4e1384022c5462c86311632191c59a864915fa02dc05983d90e721b4404a8093012e2c742ed8ec287b3080458a86a907b108067098201016e02cc04a8093012e174c2ea8b191ebe2c7431e86f10e69384e1008e130caa194c59a8b111ec6291c68782011c26195459a863d1632346459c865316223dbc74486a123d22cc28f5c1b10c3547a67b18a451b462ad40538a6f1f820bfc8f45133872e4522744c2011c2618f458c8e890dd61bb459882010caa2cd43298b110c7a2c647b78d1916722ad40538a6f1236291c6b7888b05b24cbc72482ff11d53a2668c8b390402384c3298b110c7a2c6432a8b351ede2ad40538a6f1662246c9968a47148a35bc6db888b1132227430d82d9265e20940d88c6e9c0b02d40598a471ade222c702889c9c273dbc7098b0d0402346459c80b7016602c404a8093012e31644558b3516623d7c39a92890da22c7434691330be6034c0ad83c51d121eec58051339a1e291c44c884110b53a2655a80a7012a024c5378097071e0eec42e9149148e291419e8d6f137a3174885888b101e19bc44c8e89080e44ca7b7cd19167220345984f698ba63d0a709cd19167208047b7863d0ca62c6458885d325ea291c6b78f131a1e3ddc7094f1388063a8e350888a9c274bd452888d504023dbc31e8b190ba6346459c8f69166a29146d18f13024a1c0c55a80a714de47ac90088c918da23ac4918e1303c2226c1788ea2a5eb3da461c8b34a403203c59851eb84023da459a8f131a322ce40928703014e29bc48e8e4903c20e74200885f14a20b4c46a84709eef1a7c26385f09edf02dc0598f5f26e13c4e2228f69166a3c4c44e4f698166080432a8f5f016e4dc27b2c0b3016201b40ad815901960402789c201012a024c04b86ed0dd22c647af8b1d0c7a4a2277dc39d07153a8e1ce846e9cc70c74900456b8f8221ba156c757099d08065988afd0402174c2b58b351d8a291415680b701663a8c3688f5f0e7125a62f887c3220915ae68c8b3904020ab462c8afd016e02cc7af86510e722c443688e1b165215ac5868969077a3c4c43749698ba602d405980950126025c8a4810f1d2e0cf41ca89d51cc625bc1f38f6f190515ae368860f0ad641dc584456b812e024c4418700855b08042e98afd1a322ce404a8093012e15ac350868d0d3e2c741568b3511562c345988dcd160a25a41f78f7692d311041cd810f156a029c5378807101e2c9463689691a0a2c041928469130e260c7708ccf1b460e2c77d93189b9b0e6c06f83ff067a4aac74a42ad95fa0e8c68c8b390ad61a7c35082010ba62bf444482ac85ff209481e42ad90be29146db810f0c3a3a5c62e8a511a322ce40538a6f05fe2c341568b31236a320c40791f885ff217c52888d5014e29bc6e682d318da2ad40538441266a11aa156c34516120cf45828347021e391468c8b39156a029c5378b31100e1fdc4078efb164a239c6368cff129a314458082ad05fd3ce606f83629e4b203c6364efb821a1bb430d4e698b3647aa6d1cdb71b45384e55a80a708861114628456b8ad6) (ReplayFast.packedGroup 6 0x26fc6db82150c3219744f4c4f11f321e2a32ecedd164a000c58881a907b22c341de904b1632328c59c87cd1d0a26fc6db8f51162a08543b385d3016e02c404b92af04ef152c32b8ec8842b3b745928003162206a41ec8b0d077a412c44f8b18835306a476e8b2500062c443e187d116021e5c59a8093012a025c1008b2116522cc440e8725163a363c7ca8b2883532cd41ec8b0d00062c4476e8b2504022cb458c82150352138c26b8b151c2619742e989e90776217c1198ddf04ed384e59a8b1516320f645868201164202cc058821510be197452283bb01d636dc9d18150965b3b7459287690466341458080951c26097c4308a4d148a322462e8ef51652093472a8b2d1102439c5844ef58006331c5884e139dba2c940018b11012a34143b48b0104661ea412f8cc716510f661ec8e059c0a2ce21ecc3d9166a3b7459280031622217c5238ef50ece12ec2718e1316293bd61ec8b3510be294446a8edd164a000c58887d116022cc49cf8f549d9b3b7459280031de93a3e34193769d0b000c5888edd164a1d9c74284e316290f6676e8b2500062c447478b191d9a49941ec4ecd96320f0c1eccafd1dba2c940018b111ea22c541008b211662043c0ee86dd07b2472a747c2011642025404980971d1e21ec76f8b1c9d1f3b74592800316221f3431f886d08ba08044594e1384022c8434b80950126025c6878d6f0be236242ea8e1284ef3b74592876b04ee0dc2742cedd164a08045908e758d2e44147504a2b803a08cc7db489f84021b74590407187fe01b61c88f08800701b458682011642000c7478b38800701c459a800316522cc440e8201164201b458680950126025c3fb8b2d10fe220458e8b090dae36a2038c201164239d459840039dba2c94001807109ba01b428e8201012a024c04b8f5f0f821da444f88b310f221ec41e86fd218e1e3428b8209272a27a244fcedd164a01c43e087690006137428e8095012e21bc6b0851714561e44791825e80e32cc4001851d00e2139c1008b21012a024c04b93a916721fdc5968f3b10fe205c766406d9eae080459080950126025c598806d165a206c3fb8b39114e3a1443d8b1d0dae227a036c097012a01b45948b31103a0804590809310fe3b363928b1c80db000c038851d1d9a139c76e8b251eae025403780970f821da4036801d1102430415e887f102e15843f9406d9dba2c943e08f5f00da27a41198a2b0c6a3e9443983c901f943061008b21000601c428e8ecd09ce3d5c7af8093012e21fc37e93951d162c62766c20116423b74592800309ba2c547ab84bb012a024c04b8ecd114e2cc459c85bf0d2e1fdc596887f163a17548748fca9d9b008476e8b251eae000c04a806f012e3b3479d883f0f8221bc3b483bd1afe08f279dc4b5004202540378f3a9d9b2cb459893a71d993d5e7ab8b309f971b5c343870c9eaf2cd41008b211ceb025404980970b7e246c6de8e749e570e5c1ae4ec781aa0d7a756c04b07620a0a515c0970042082428b87908007000c0d4cedd1d59000e76e8b250f2e06a458c8003166a1f3c3e08b3116022ca427d8201164216fc55a80a714de1b7440e92a513da28ac4d281290e26213c296852506360c941908577009631b490e81a71141000e1008b2103522c6428e8edd164a0254049809710b23cac3e28b311f962cb410a86590cc23b1c9c0914900063d5a7e5c20116423e2c58c4f2b9dba2c943b688590a3a1f6476e8b2504723cac0d48b190f2e2ca41008b210dba218c9bc8a44835306a45984ebd90a64c7272bc01d01f906a67af87971dba2c941008b21012a024c04b85bf27562cd43e787c10bc62c045948ebd130e27c451681a922920e4c9d68b29049a025c04a809322920cf404b80950126452458a8edd164a01bc639876d003a08446c38afd07924e226c3c04b1b0e3baa0d4cb29160208045908f5f0bc62c5476e8b250b7e2ad40538a6f049a3f2c57e839f0096395c5868ca31672203440786971dca1c543b681a903b20844636827f128232ec29684f918a220848604e57873e08045908ab5014e29bc19281dd109e395c38a8f7d103e208492c4fcb9f964eb65868325240320744274fcb8786207444d8c5b086a3f2c5844ebd84022c847af93ab166a178c58a8edd164a1f0459487cf16021e5c05980b1138628449008ebd071e09341cc839f161a2bf465186431672056c34b881d01a61dec42885f29d7b1e5c9d58b351dba2c943e787c11ebe178c9008a111dc238644e18f5f0bc62c5476e8b250f822ca43e78b010f2e093475e8afd0096311413f4ebd9dba2c943e78b010f822ca41268797016602c41e1864302b60564069810507120e2c4298855068a10d43be85f5161214847e58ebd161948067708b291602147405980b1012a024c036809722920e4c19e824d24020e2457e81050c86054c080862b003e14629d5c7971c5e080459085bf012a024c04b8e75a7522ce43fb880d101e2cb443f8b1d0dae08045908da113e22ad40538a6f1ef61c4c44c8c6d00ea39d26d0c6df1b414ea643c93a784022c8404a8093012e2cb474c86d726ed4e96320854ca74704148e553a181be0e541ae539f87de4c029c4c06d020202cc05880931eca4e240a84f239dba2c943e783c7161a3c8c7154e539dba2c943e780b50162394a9cec6df1c514e6e07c9399877e))) (q (q (ReplayFast.packedGroup 6 0x363200cc0030031005e00180168037000c00d46bf80061afa35ec0030d79109600184249943000c65040558006015202bc00300ad326e0018c9a80fb000c03e525985b24d2a919c5d32686217a90ec5d70bb2315290ac2d906b547ce9778bfea3df1c6436251ed80061ad4358807ca3d30dc41158042a2d7065c96d5159a686311a008c0f900210906172824091e3000c00d88f0a28311045db513f849a300a736c39d1cd9448639b873b0b061732736ce6d10b9105e00184168023000c96d837100220b940cf842ea1fb0eec1b74c39987210dc7364def8c4e18bc320811e9aa7000c00d9232941718a4501c0cb023d11861c9824d0f3e1cfc10e87631406282c6548c5d1286258c799877d070a0e246a9827b06b60d7c2cc81b105a211840c388eb1bdd4306188825ea167000c35b86bb00f9425616c8c6c9ebf0f1c5c48871208e229c7af5089849a1eac3be4ef989f6280477c861ea0b3169425b8560a0271f243c64cc78f96331a729c1c11ca53eae0ca81f09f331b846284f958f66132c2924f7f8f861e327b5c50b0c4d3d965c48f5f9d9a2e0a7abc3ef0cd53cee79d8b88926724cc4954f558fea2e0a191c401064611a27a8c7f7170d3ac64a28e489cdb294446a8a4518ba291c4b98d6f07de0d146c4880f20d20f741ed857902fe1fdc724802f03fe39b20d7c6750cde06bc7584f3b8fea2e1a791c74118953c5608e80989e1311241a2838c9deb012c7d54edd84b20a6a76cc63b0c4d3b364038b8c9d93263c44e88990cde0bf42ca8db89d870d145ba4e77872239da74dcbb71d2b201c5d84e8f973608745ad4e8d96ee2dd41f792d29d0b2e844038b9a9ca7033c0b94e358736491a70bc8071711384e001801721f938165c492e5170937fe80b8bd50d1a2fca6efc1190202056a6c7c59d0af6173a68cc11b0c51335e8f68f0c994707746748e0a96734aac6414b358006006400d8017147d2cc628d8b2d8a92152c2c084ec9653014c14f4b258622024e0018092816b02d460a4b0d80c22c32590c34519ad147e428851e96331e9499e400d84d20032385c3ab0e152c5622e92de96230ebc8594087869e021a41dc39b1d2920e6001818f00f91b2641c80a310751b1636280790d912c3601d90589613214c9944a718f6e29c2385c7b70e15086e015821a96031ea46c74afd807e4b52102c34f0409278e3d389e283bf02ac0ef4ad59542448255ac3a71d3529be254908894831d1c7464a018f464bfa461c0af22b1227e01f91ee909b18c4960465d859a4852106c30904190f662d28d18879f033c8f942778006006400b801b1401085656a8b888403201c5b740b78006006400b801b148102d684a8c22814f230c04bc003002e006c00c8ad0812b000c6ff4093803245aa037c6971ae9001e5f091cb17e1000e003845d016e000c5888edd164a01bc3cb87cd0fa21f0c59a8b0120e62cc45948325188e29346c2824d04f608443b684bb09c614fc049406f800e01bc7024093800e025c04a8093016e45241c88b35162a217c523845d16020f3c0538f65270d02c648889c880df001c04b8095012602dc8a48edd164a080459083ff1d9a1da458a82110d2e385c0364007812e025404980b7229201bc003839515f9001e037838f1dba2c940018b11000e499459a406f812e025404980b722923b7459280031622001c59a8f51162a1f345868201164201bc1e48afd067a037c0588b390d2e1da43b38211097644fc77540b1816221f458480b71d8501be0588edd164a000c5888007166a1f34586806f04c22ce2037c097012a024c05b9149067a3b7459280031622412c58c8f51162a1f340378e8513921da44b18211047a3bac00e938915f902c676e8b2500062c440038b351ea22c5458683c720962c642e980b50f9a02c414f8211012e025404980b722920804590865d067a35fc453926516722bf4059c6971a2d001e0018b111dba2c940038b010fa202cc7668b148167025c04a8093016e45241cb820116422c340038b0104ee2ce404b809501263a3c76e8b2500062c443e88097012a024c05b9149016a02c442f8a47148a343c62e80b304220a7c3b583c509763dac57e40b39bd2025c04a8093016e452419e8003162202d4059821506be0d6c57e80d307ce0f148008f7f092509de1008b211dba2c940018b110fa2025c04a8093016e452405a80b301621a5c13b8a47148a343c6f48c5d07b20cf44268afd078a0a7c14e821104860d7c06990132001213604b8095012602dc8a48edd164a037c775900b0bf1197676e8b2500062c443e880b50162025414e8e3504cd0f6604b8095012602dc8994277812e025404980b71db2452210acde91a1e025c04a8093016e45244268eea83531eec3a38d8e800f02dc134885904022cc40038b091e2a47a2053cde91a1e025c04a8093016e45241008b21156a029c53785f50bf2215434a869922820d7a05bc0b7166a06a40018b111dba2c9413b87d1042909de05b8b3503523b745928d05042b0e8458040b783520e3c76e8b2500062c443e6904b163208545868ca316723a144df8db7113e02da10ace5316020e640d440b79dba2c940018b111ea22c540d4838f20962c642e987cd016e02c430c84f104ed06a676e8b2500062c441008b2107b22c340d48f5119461f341de8b151672412c58c8e850ba6) (ReplayFast.packedGroup 6 0x29b460d54a78c7651b6a3694a59ea208149f64cdd99ba2a02a51cbb514da2eca747ce8f16e9528633f94770c0d527e29a949d8966145aa4dcc23104e307292dc7c924b5526600b8022a92f4bcc51f5495849a31aaa49cc2d07222ee2a48cb9f17361fd45d0548988f65222a3bc0cd28ed523e1a285d31631523665c8c28a917033c1e7947702b5522623c873ca90f201ca2254858a7a16042775481a6ba1cd2a3cc07900f610ba275c535096613aa0e1c883038551565d883ff17050c4e11782e6838751540e18019061602541898765041d4ab65e78c23183a2fc46138ef916ad469e60c8b6f17962d4c9568bec9df3043c77c49e3979e308c60e8bf113c6309a0e1c1cb0386469c33f431390fe027c1899455003a3e8ca40853f28fe51e2a41c325176151e6a3c867ea90351547d1809f00420074274807902e619fca3fc6d11e350c4e4418312a8f74ebc42e4313a8aa0c4c3b2947b234f21fc7d144ed913a226ca22881d288d0c4ea2a947f0a6a0084276842728fa01e400e81730cfe21fc3688019062610d482a88a1a34e2282a3fc02109d6139c3b2857d28f751eca3ec1cb038619faa3dc019012a0c2c10754798c0e51de0c78172a8eb1f3ca39d09d28e32e545ce8b9928df3ffc5d0546da13a2e92a35d09d173a29b45cf4e33867e38caa34cb8516fa2e1c5008b7888fb1ccc23e8734a8cf1fdc5da4aaf955e216aa32c7470ef5518e5d08bb71712301c4628b52a8c32f742e98beca8bf2f6c3a38bd8903330a46138c2316e6307440c81a8a8bb1fdc602513fa27e2d9a578caf1213a516e5ca85d31725516629f85350c4d515e6118fed1839515644194538146028422d545190f6509aa1bd43717ad513e836885ca89b0eec96d544b90b6306a9d1c3c12745510ea218c2688c3305457b8b37183a2dcc5c6833d08c1228660c8c1f104e2282a24cbf10dba302aa1cd43917cd511e60186dd17d151165f686dd180d510e5f88c0b1ffe3072973cbed1832307ca1f882725cd510660c8fed183d41168228b50a87f306427d8bca9d973b2c6078747181950f642d8cb999723092578caf1184e2fc46118f8b18152bc69d6943d11363694578543d97ba309460386971e8550ee5f786dd181150e636e8c00a86f1a5c600543586da0dcc1df80fea86731a4600543197ae2f6c3fa8bdca85f2f9c8dbd1b717d950b65c68f519ea22e22a15c33d105150a63c3820ea84f2b8405a542598461fd460a542397123d567aa8b86a3ef304c6128807185145868fb8929089e4582a10c2d918dd4bce97989fe8ac7173439a856326b9507e60e868d17ed10c603c807b086150760ad904700b133c63cd8cf11e65506e11c83b906e937861d78de0a83316042c2873c99af1d1c66b49dd8c16034c4ee54179d4217c42ea8be2a82b134c2a394138af612e2a08c07d0842118aa07c22b1db933c66788860a81b1614210540b80a6194c0ad5409869a24a2a03c0d302b5501612c93d4a8071e2c3ca87c504bd50063e28a04a7ff12ec76a53fd84721f143b453fb8c6e4dd29fcc63727ee03e430385850d7e47547ddc23506e9076e0ed81dd1f754fde07c8f74a15b1f143c6415f82be42b2880c3b322014f0e28793c2a7eb0c3c12f53f3884e151a9f8cb57184e33bc60553ef96ce1eec60353ed973e4fae3fb8ba0a7d3203c9f3c80d15a93dae3198f6aa7cb182456c80fc8e3f1c7c38c8602a7c746dc5f353e186620a529efcbed27bb4ca45f353db8a26011a9ecc3ff08d54f5e5928790a7ab1f143c853d3809640aa9c1d0c30eca4e0a0fac1f5063e0a0a8edc1d723b54f4649788e2a79f144c28a8017008d292e00d80170032292a9e6c7bb16d5005629580150a5d4f2e4038c1c866f0a7414d82e1066d4f2603e84e50c054f1e03c81950b9a1cd27dbcfb701fe01dc11f4dd5876e012c4318dd502654f161708334a7871f2c3c753c1a75a2fc29dfc6492166181a9d6d3ad17d54ef61b8836f158245b421053bb84761db29dcc50b0c591cbe02c815702a21cbc32c518b878a07bc0aa4d63905a462a3afc5711ac511962e9875f10b5118e07a836e88bf1b7434b84651116117c42f8a4f13ea118c6d2445f88be3692232c6970dba29745308dbd13ea217c6d284650e1d4ede34686748843108420f807ca76b17543418d2a92670ffc017846906b60bcc13582551266088a9d9c4410eea226a92ec3ff130e297489d846b1bca0b4c99a818524b94ec62348df306b54ebe1d1839d168148c639e92310e6543a634184cb21d23a7a9d6c7f717d94eae3e38260a75335bc6c453a7864a4a4a9d1c22b06d943463c690d10f214e264558870a70f08cc3b64c9987de10ec6c4846b08d21a4434992ff18da4cd2532ca471ade456c64c8a652703208c7b94a65889a203c53288eb26c532668ad8a471ade203c44e8db30dd223ac6288c9926c54dee4038be69cdb10dc7365379857200629bbc39716f945663a39158a6d31fdc5f5441d8822103c03e441b883a106c03e53618aa231ba99ec44117554ca64038bf09e070db478183729b73226c6d98db8a5ff0b649bd41f585aa07d2972c399068e091498e52df92e63f1296ac38f06e241b2969d2d316d21ea460652d38f361ed45b552af982a1ed45b952ab98121a0c5fe400380064d82952c00326d1475600191d48d4b000c3524d8d8006)) (q (ReplayFast.packedGroup 6 0x138413292672a9e22b403782db2a1f1b44a7ed52711310b6e33f8d5102e206e403e809909320b6c1075267903212ec3cb88af24ce53f4a87954caa0b3a645d04e8daa0a3a9c7468b98aab341cc84e8b9916ea2e3c70883ff08824d1aaabc1b90e710a4e53b82930931555619782e6aaa72e6436e8b94a30b46145db54fba9f62e62aa8c3250bd101be1f3879709c61f44270842128d64274a5e94b716b62e645ba83ad00dd553e3798032aa9b216c5238d0f2a9a553c27683b308762d6aaa7c863148e343c276954d08762e945cc8b9308be2e52aa6cba917762ebc1398baaaa9728045ca554987b606b40b3554797d23a5c5a7554596a22d3c58c8b3a85a70b4c427554387c20f7417a82aaaa830ffc5c7418d99b629f20b9c17300f20634273953f8a7e14f439a553d81be2abaa9dd0a1163d499e5d18b71183630949338bb8aa732f9434b8bd084434f441105537955e06247a15343a686216aa41d48316d154d604b905515a1324e649885caa67032c0215531886e2ea2a97c3d3158154b67f28bd6aa5721fca13552998b62e6aa93d523103a54966d38ba0aa47369c5ce552184ae083aa8fcf2b1711362e5f88be1171a362c5ab551d97423cb45c452f380324bcaa8dce6d1761546611a836caa2f1bc43135515915e1ce40dc81f0989f313c6005513845e083c16f8372aa230dc41b994790906120439e550f8df65162a86c441171d53f637994fcaa170fd41f055098c56032c8285507849a33c2a82cbab1d162ebaa81d47706e53b0e19e8ec2aa032fac60294f11b492b162248ba4895f056c56284af02ad53fe5d28c2917e22d5c1a2844910b6416c62f8c82a9fb14fc29e8732a9f70d142248fc518b6434c885924b1b660fe4812803b18dd53e65d28c1d222e308aa7bc6311bb953d65cd843b17612c566058bbb162a2fc2a79cba508762eeaa78cb9f08762ed2a77c21d171953b600b8172828b220c0a254eb91365386a70881d1036305aa70cc19104e307aa63c3bd06dd0c2e185830505cd529e1cb8b82a8d32db45e4915d16a14db65f586dd180945fe8bf8be6a6bf2fc45c68f8716ad051643f8144a56317ec9584e8d9d162e526b9ce8d171920a66b9885a8d5f0e8441444798d5e01f20a2d4c7028911cea7493ec828f2f842e98bf0828b533c3b281470b0a1a0421a84bb08f2007c25984d709ba21ec0a287c10f9e11cc9af94b728d652d475089bf138632a452e946929d24db45cf535fa94e189a0a2c87b0eca1614340843509761e5c239935f0fb25384313862f038e115ca29811f08b602540a283c5060a0a52a70d4a911264a44a7094e99e5a3d429afc68109761e5c3e294e70c5e071c9af9453012a1e52a73d4bd252252d41028f6916f511cea6e845708e61084a72c0ff29c70eec1b654e197c23da45f854dd833a067c1b94479a99e051ca6e8478a9bf1f3ca3653eb973e4fac5d254dd8d5217ec271843529ba514c28c862709d9537635486010eca10d43e2845708e6536e84e94d9973e4b1c5d054d78fee2e7aa6acb95021e2cfaa34d4691711506e210941a88f3533c3b281470b0a1e5c68092b1245614d429e87c30fa221ec23c52919726516c7a144798b0a115c948819d0d9e189c23c948f08f710841b6447988f211ec39d529190321a0421a84bb0c4e4a44a46546b972608145bd5291a5aa21749488a47148a0f9c6878c5d06e651aaa69c34516314a46445929114b951ae83692d11d4251ac1fa8b92a9a30fbc5d454cf90fe5142a66ce851749532e1fa83ef16ed53265cd8d8917614a467708dbd10ba2e8c5b892911835531e33c8146a91310841b7547f88420dd2a3ed1fd181550f64539124a53f0d149194d3797c22fc47b48c28828f21fc0a34933882e0dca23ec8eb253d11de1d18b4c828f220c0a341c3806224ca0a3c87b08ae51f4a288765038611f426e84e309ca051c3e0845b0146026c7d185cd0a323c1c23b8d370dfe191c455948910e134de7d28635019618aa23bc7c12942480c23ac64728e9051e21a8d3728a21d9422b847d09ca070c26e947d08b6026c78384e3014617347d1830506160c3c21a87970cfe05740b794c100fa1f141738147287a11d423b873928853c1e2108f06a6db29b45ce833f07ea1f8a23ec45728a21d9423e87c10f9e1f34a3f936ca98b308c60e8f7916e5530e44586971fb94db6a3e845b014638947d1867f28ee11cc9b6948fa91e51ac5be548f867a08145cf945b173a2d6c58c8ba0a8d72e245ba8b8716f62d64a478b84a6db18bc3138643079d278e42d948c88fb514422b947f28fa116c0518fa3060a0c3c3b284350f2e19fc0ae947708e6530c23e81478eca278c3e88e250c5e189c1e78147028a0a524f1c7d90a6a278a578cb9d26da2d6a4f1c62f0c4e0f3c31e946a88fb11f43e894a9287a278a23ec43509761e5c3ec8af10a7e14f423e54c38f2e1f0c3e2857d0cfe0574a60d4b71972226c42d8a4712e647747198b9f10362e822bec57d096a139aa1ed43d148e226c4b98e051c662e7440e8ba0a97f394c33f54bd974608145c552d1a5a22d8aa5dcc0718063014a4a8b66a97310841b954b7974a08145c654b5972a08145be54b3a42629d2a58cbdb17a22ef45ec8b451df22f72a57cbb50fee2edaa56d45b172a3a5c59f547d81423e8ca3e54ab867e0fa41ee54a99842) (ReplayFast.packedGroup 6 0x26a85cd0b9298251e6a5f8628a173016485c80ff019a19fc368889d08922c528d3c5d32759025e03c9479012e0dcc06694ad0cfd42e61de8d2509123d1c0dc8158a0e7195498a4f0595d2306258acb91173a2c545d04ef9a34e2e2258acb95167e3be45cf4ad1a8fa301a2fed53917e10b8e6138697180d025e1b9836d078603fa037c87b00de1614a67876508621f0c3e28d010c021aa404b8ba305c652e484e42e390fe3c1204bd4cf086201bc3e18d010d5218043e292b10b0a1a043b2814509761e5c04b94b9213a2e445ad8b9917422dd485c85bf1de2293436886dd1c762e542fe8524812f1f14340879720e61aa48f686810f2e2c541b982e305be19e431486270f0e1e0c28a83152a262b4408e8096962b2c5442d8a471ade21fc7da54a9974a30746139165177510c643f8430a0e741cc42e8a471ade512ca5b547797523da45d54fb3849a3ecaa25c88b29962dd46f28b8ea5ab532caa08b749f6b222c7da87f7174236245db406f90f601ba783c81718b5394e1028ea716ed278e08790d28fd72e4421d8ba6852719249ba428f830a11c20b9c1732896216c6108bcd17be2fbc413874724ad05ce5238d0f1132053c4138c1d17d22f641398c02829f308c5f58c0504e62f6a037c06f10fe533c0a2814f02e60a4c147848fa8da1f14218447f8b561462218d4e12a9a53e2147c28f0eca139478393fb023e4ef43688ca10c510a4e378863129423e8c2d28626851f1d943f5955727f60f4c70886d106e217fc5054173829e52a43b284bb0f2e15f427380790ace0a3c22e81730f8a278c456948d29c211fc218942d052607cc09283c5092a0cc46bc848f0b13309c60e8ac51b91123ea70860f0cca19fca76858910b6226c5238a4d149e123c6b78e3b13ea530c8148f8d18b61014811890f089e2b1c90b49e38c1e199438186f10cfe394c31785190b12278c247ca4d1c763e34a7094f9277a226c0da86ef13d6123c6a8cc5b1741123e3fb8aeb173e456c465417389ce01e40b9955708ff53042be867f28ee394c31483710776198a0b9c7d909ce01ec03c857d0de219fca3b8e5302e618bc00e87870f064f3c16183152aae0dc423f8372851f160403c857d0eca51e4147848f0fd71f1432fd4e10ac7316ca86889a891f15f4782848f2ab252da247ce110da2540c33f428f915e1bc433f87330c7a54520a7d4a90f2e197c6a8814f29521d943cb87d9091e555ca6084e5194252847d185a5051d123ea54814f0eca555ca6084e51e0e328421094a10fd6158c2ce8735091e0db232fd4a90f2e3544a5484e70ace15f40a7876509761e5ca46865f0e5e216c5238a4d148a293c6b789731c7631746e98f8d277a1b4433f815d28ee0dcc1b892d507ce53ea32fc65f29831b449decda72a0a2e7a32fc7652952139c2c0857d029e19fca3b8173003a555ca8893bd0776197a0a7d4a90eca1e5c0a78d518f8a06fa3f5c7330fd652820a7c14f09ca3c146a895269e0b2e8c6108c251e8a2ee26a8d4ad0976354478295569aa316c42e6859d294219246a8885a9e0b22bc39985ff0c923c120a7c4e70b02549c45794ad029e555aa56c6d11c21053e39987390cbe052c0a78370a9531f0ca5487c30fa253843cb885b149a322462d8af09f573eac39b549f974208145c45469973e08145c35429819e010a96fccbb146535465268e3b28d2354440d889b0fee53ca6a8cbcb16de45745a9472fa8d652dca73909d0d2e2e6229fc30905cd0b6ea23952285832e945cc8697172505c65ce843b176501be43f80a11f4606e4a6781450f2e01bc27181710f8a1464144cd41037f52a4a70885b149a322462d8b9f17222e74aa58ba0837307240dc417190fe02847d18145299e01bc27184e50eca1f640df82890df619fc6a88171038201f404c862f29ee1e1c45682db05be083a144c4e30fb2028427287650f2e527c144828fa91a216c5228c5d27d64274210944d20b62c82144c0a109c613942e6954f1942555a0dfd4cf028a21fc03784e30fb202847d184e50b9a1e5c457853f2a4e1bec33f8d5102ba05c40e0807d013218bc31487870bfe544c84e950d298101be0508fa3013e1d9425d806f0f8a1f4428c84e700f61604160872f051206fca70944309da4eb42248e8b17310a2605085190f2e1bcc0f4954f0cfe05740b881c10132083c317828d05120a3c32f81510926034c1f394a910b650a452392df28b552a65d18449295150a642d8aaf148e4b7c5c9472f915e14fca9381bf8df618bc0dcc1c10cfd01be0508fa3013e1d9425d879700de1f64273807b0b020b0419a94290e5e22b40dc86d1037e1bec24c849b291a10c442d83bb148a36dc6d394ac83731e5c04f807b05821f6433f81710382026410787870c5e523442d8a47149a29145278d6f12e638ec62e8dd31f1a22b404f807b066a159c0ae81b90932126c1f38431071e53ee1dd94ff2966530ca7d472f8fb21e5c37981e92a9e14fc33f815d02e2070404c820f0f0e18bc32f948d10b61cbc523945b12e608147e283e709260eec8ee8c5a8e5f216c52389730e5e555ea5294b6aa9b316c9f6472f87761cbc1b680d307ce2abc7e28b92a853027c03d82c1115e14fca9386fb0cfe05c40e08099285218baa93ce11288a499ea80881b1d1914fe37995570cfd01be0508fa3013e1d9429f853d0f86)))) (q (q (q (ReplayFast.packedGroup 6 0xaee15d820ea7974f2c60c419798324f2c6064195832a065c1b746059bca1a0430255738c9a4dd2a04d139281222ea912c33f1251451e00d92248933107422984989bc3376c6f4914713a534fe6f080df1a7e291aab8c3b9046a0a52ab7c0d3192555b65ca833f16f955ae5cc833f170155a605780ab0e293246648877caacf02bc0548b1709f614b2ab2c4fb20b90d4e1a985f4a5371a8494d4e6f8bf217c40708e6eaac72e1c1fa8b9e91b7236c4db804d002955861159434845308a415b82e6aabf0f140f7849caabb03ac9cc555b849a4e3a388c0750e21556652e925d05db110c17644ff905e13fc3bc4313856e0c4a027c04f0505555e6d38b98aaab02ac056846e9aa7005c6a9554f8e26170e4da85c2aa97222caa0c1830e29092e12588311e6554fe1268280aa731aac2c34c5994a223545238d6f080631644455515807e00f43be503d906240f29c2c31f27093a8e2038ea285db3c4c17655038d424cbc44544ab8b2e18442558500a9ff141c02354e79832395460f54e587660ed459d5467a8ce2eeaa6fcb9d104e2e7aa6bcb931d4e2ea2a47c3a316795236350869f1c9152163a48778a8ef2e745d08b5b03522e7a7e7c80d18d931166f48c44938313ec4e08fcea8eb0e5c5bc546d872e2dea2e2c8cb13721712622cc451959511e1fa833f07b549b6125926c8b8b14ac296856f0b89510e0eb8c6ea8571aa4149541187422d6a9c1c89d1132450440e947ca6db2f3c27d8bf0a6bb09347bc833d19164c72948c89d288e29b49b652678a0e12e2786cc231e1a309a92dd1410fee52fa7cbc73309121cd27acc3bb282123c600b88f09a6f32247cb44798d5611e2499c6a90c051b3e11d8932865723ac4a8832a8cf7209c78f448f96ce3de460243d396562bac552925d184505ae1d0942a80df05ac2c28d4100de1f0424786b32a5506463e0942680df21ec6a0819102d621fc441867b00de509c00f85850d0212ec3cb87650f8a13741e994e7291a537469b842129ca52e21e9c4b30c4e18bc26e87c50eca1614aab83d329ba18f436743d389ba1f143e18765096616149b5938329720f4a6a0c87b110610c269bcd3725223d64a3b4c6997aa16fc5de4679970e37945da412d8e7e04b2277c047008618b2247c7c10f8e13ba144cc0118d2301a0c8c67902d751d400f84b5096605ac43f887b2a2a19fc441828924b6509c25984b5003e1d943e094df0d92064404f81b91a82510c24783d929ae511292dc8830cfe4d749818ed90a7a16042e6948501421d943e087cf0322523a915c64724561cd27b4c87f27792aae2d7883c8e5f51b4602448f8966008492d92ac85131374a1341bf97922db45f58b8717b62aac5a84173883a53fc03e416ba8ea545443f887b02d6135ca13416b90f621fca1381bf096a21ec43f88830cfe007c25984bb0eca137426d816b0c5e06e40c8848e82d71e5ca468f6924ce05ac39787c502e505ae210819106e60db40b583bb01fd06fe00f84b526ba54fc43f9451096a008443f88830cfe007c25981bf0512028404f883d28050a263e2887b0eca0644aab41bf8f2e06fc0dc8288837f06fc31795390c4d06fe3cb81be83230644a8155398c7a047aa93cbb1176a1fd45db5515910621fca604e5b9cb62d12a89cb7b043a2d82a88c10f2511541644e946f1d3245027b4cbdd28f23da45f654ff85625552a7dc441177153e67158bb0a9ef174c6fe54ef873a0e845ae54ed98ba4a22a5fc441176952b62d585af0f29529615a820ea9430cf458c5481a9de2dcaa3fc81b184d22de45b8a8ca8fb11045d9547985c62f72a3ac88300dd51ce206944ca8df38ac5da546d8d2e2f6a0b9d48d288605cc42d9445148e343c3fb814e80df21ec03752b1a13a51a4a4f8d738fea2e6a23acd3d1729051660e8097984e271c5dd406faa5621ec03787cd0f9e01643e0876509761e5c04b84e5028a4ac430091ed0d520b1423a8d7328e61624a3683c9224a056c0ab8489092204641739051056e5292a36d28b15022c1c5c88b5b17322e745d08b75167e16fc126881d22ba269c4d28d6f195240a444c889b0efe203422791f8a51708149458b88a17351bc5ce4e8d903a1dfa6b9c7cf0f8235cc102867d973a2e844e38b8e88eb11d41de947e88eb21fc32f43d9a9c2316a0a2c09700de1f343e081450cfa21fc23a860721720f6474680f728da51e2746c8d11d1a19fa85cc4750c0e1f04a3a88ab143e234485c946d8da24ab6a708898a17319fc399859d1f4519f60a2806f0f9e1f0443f94f927da0814a658b890b4f2e145ac909316ed11d63e0863508e90f661ec867d2405051604b84e500de1d940a283bd08f5051604b806f0eca169c43f90b90f9a1f04303937501f60514a3c8e8d8df61be450185190c5505163e684e524561f047468144a457173405085a129413a3630380fb01e64dd43e087cd0f9e1d94a4092310da2219c9568b1506da0f9ca2087f7176a305c8498b6c8b4f01bc3b287c10f9a025c1ec887f1f4602842d3859d24063a3485cc5ff10d60dc2746c60726ea03ec0f88735028b5384746409780de1f343b28145245634042be807910fe025c3e787c1291e51b431d86f128f1025e03d80790f9a15f468087cf0f821d9404b83bd06da0dc485c886528fa03fc06694c10cfd51f6075814b09360cd41808303041e) (ReplayFast.packedGroup 6 0xcbc24c568f8caa4c243eb886cad1b0f240f7865502a94e8619e93a0a44f489c5a9568b8fee19e2b44c07508d55a1e19e8391247d5a1611d8372ad070f2c8234a3d954a2bac5958c6e94632a745718b2318dd289602380430c5d287652189fd146227fc51e8a1d0e162892b40cb8d067a2e345ab967f872a3baab3ec267053958065cc9601175d59ee60e8c150e7e59ea247cc0316ce1eac247470b867a1c2ab3dc79d194d587619e83ff08820e4470f8d6f1bd2274cb0e888a9ecf3d9c5d8567981be04daa4ac33d29292ad619e8ab4acef152c2a485810b9d566eacd8ba0aceb0f0c68d567390f622cab38c38721a65432b37cb9917aa2ebc5a58b8107d2081ab36c7d32b9d59ae3689382acd32ea41cd8b44accf1f3c1e0962e8fd71fac5c8566581260cdab31d60518322dac3de8bc6acc30e441cc8b589cb30e4472c476f846e1dbab2fc04b2cbb037c97548a1914251f44508fed297d596e5d98fed17695966183829cacaf18fcb2ac7d310d948fe91f888aaca756d474556518792196a932c3c924c9593ea4d9648ac9b0d24460564b822645ba63ac5d318e959266ce8bbaac8f08ec3b452a5882e4a941b7823b01ea01f243ac7cd10e93b063b6806f0ed110f63d18ec0863b10f418e846eac8b366c2e7548589fa5212677c4fb19dd590e0889288ac8312ec29555d9887a2bf29d9c33d07224eccaec563f83b21c3a70bce17171958f632b95cd8fa65732b1dc4f10a85576619e844107225762b1cc6510f9a21dab1bc49d060a125ab1ac7cf1a1958ce3288a68ac631f3c6824e759a1e39d2b17c2391c0e58b614f829b0606099ab15c1ab1f8958a64038ba49d7f343c6b789d31d7e572ab13d62304095896adc8c10ac470f1c3e98876a7674ecc98e5621821e2d0ab0fce1b17d9585e00b801b2c2d58762f5835cac37005c00d8019146158661e58fe0ac2f006452156158ca6079c39b561381c21a642f955d781c217ca9adc5d526b552561ff95d691c320b44705363901e4d8a4e0c7a713812ce619e8b3883b702ac0ed548b8f4a52529fcc3bf27f14ede2ea93b6a4934284924535b80524d6a689cd971a2516ce85085b2825b1ebc0964e77888239da915c6a9245543a62e990e8a66b02b499a451f807e147a52dc39114b530e61ce8c389b0f0eac6c3432b815a0caa9e3c1c12915076e01381da9bab1efc6ea419d833a4f1aa0ed265283958463cd9142801b0d3c006424f8e96093a125c79f04953a7e3418e9eaae30cccab8560f8ee25382a85c33f2a1558363cd88608a070eb428155f188ba57c2a49c6b30c054dae1a79492a3a718049b544b5896a474a594c3c51651582e2bb84ce904302ac0568470849f2084127877a9f3302f4aa148c5a29e3e623f5c7eb17862e9c5bc88c5168558261f4806cac0f2f445d48e791689491e6088b8916a62f2c3858b6e9ff33fe45e840359b1200d49235605ac0a1eac3d18b6eac0b2f2c3d28b5eac07381c11c829f05360cc413356019f662d9aa2ed45d180d57fe4558d5aabfb5124adb88989cf7177c73d55fb8fee1cbaafccbe9172a43c45f655f797b22f74ad18dc89673037c1ca8b38abeb1b747f64fa39f461d9aaf9c3cb10ed578e21d95e2abe3576c1cd8b3cabdf2dd46e68b3eabdb03ac1b74a35928628d29ccc239273157ae1e19264abd30f2c93255e790fe2b82af2c3c310e539de1a283911ced4356455865521a9578e1f7833f2bad39e61a2839b1cf11cce39d8733033207c60dd81f0abc33b8492e55df8ba657761d58aa2abb70e441ca8b40abb3253c92e4e77a4ba3b8473b55d7874e037c934d26924b957561a289d312ce20eaae9c3911c3d5746172807c92ef25dc7e240ff819a063c07f55cf8c8657361e58872ab972154ae4cc8706dd571e43f8bb49ecf2e9c7b38b40ab8b21fc5cf55999a7a2e3a6aacb6f174230646088b89176e3554acc443190f610c29aec39926b9518e5ee914128c5570e4d685f0ab8350345cd55bf938e2ebaadec325276156ee3e7820494b7296c97452dfa5be14b2adcc807040a2e0aadbc81d184d56d640e8c10ab672e945f08c0b16ae2eec5c694f31189561eac38b56ab631aa43238602a9330064a4c554da9c25532ad7c59d0af61732ad6c7f7179107b61e1865501ea07b4a0e46a7aa662b02096c5d3099604b4507880b10121a9aac2c0172b0950e6a1c8da6ab5751146d344af81f20f0c32784ae9c2b132c1b7836d01a6084470a55a98d52191cad3c06f0c051a9e68786a71d41569600f811eab4711245c946a78d4e17d2ad0c82717b51a9e0c486a6ab3f0e4c5c5559d97522ddc7758b40ab373064acccbb71f662dbaacbcbeb19062d42acac39d176932be5c187f517110bae234846b05d6068c6575593976e0fa45c454df8a0e37ba3f8c7f1041d51dea6f9476aa372a745918c112a362e6aac8d4c92b1f222c742880707de2edaac6c1132aed52261dc9488ab170ee41b755898666124a979c01b002e4bcaac3cbe117e238dc5c65567964e559c58755858032006c4ff43818efa0e0449455838e5e308aac0c3c5093555fe08c8042a4f72084421927b18a10df61be89d2aafb1fd45a8540d8fea2e7a29fc53f04cd4f869fb9573281a51324f0c7f710fe303a12bc25727c11a9e03589e10d4d55ee4418ba4aaf321fc60f5577872e3962abac3a316a5)) (q (ReplayFast.packedGroup 6 0xf14029833116520a7411597550232141c3128a248937050c06783c500a603e407580f50272126ca9982850a92141c091449b804208ac70385370032048c2858b2c850b54cc269842100fa0cccbac4143819e0f1402987cb2eda050c709850d2eae152c07585a31c06048a0a1c7cb078a014ca0780cf022e071c0f280992072142407a854b0a92160409fc4212b1201f2067c3c500a632dc3e5940f019e0284bb2976b0841033e02983c5196e1f2cbb6813f0286194c32b8e130a1a033c210849b050a0dd224dc421119a22b424e40cf996e1f2c02980cf09355db612d833105395dae08b941501315d9609f8cb70f960f14029940f02860dd404a8e13022e071c04c84930a120a161428790893714342e38546819f04fc65b941b0f960f14029940f0286190432686530cae134c2c280432ea2033c466836f084e1f2c1f3840d2eca0a7412d845b115a126abb2c10506625d8470996b90cfd506ea0d84e11da95d86bb29761182a309c6f18c28aec35d8452e8ccf2ece201cbb4cbfb180e0b245f6576797ea30041648be6aecb291c5228d6f1b6e5d845f88c0b05922ffabb0cdff111532de02983c5027e5d8c320864d0ca6195c082976106ea0f9c2118cb6aec71f44b014cb798563f5c56891f710b6291c5228d6f1b6e32dc0035761878a041432b8653027e19343208239119a5d7e61593df1fae2b448fb885b148a5d766db91caaeb737fc3418bfeaeb359f404ac0a3013e0cc414e809509255d5e1e280532072152c2a481eb0b023eee2108fbb00f95d5613380a3013e146c00f8122aea720d4a135751822e079480054158a125052763c3af06863b1aba7c3bd20bd45ae07d83c30c9e45ac0ad41db938a343c71d89ef0a5e076c38a53db82324f6c3ca574d8c52046cb51574b8fa63412493c3ff064a249c23452f787fe11046f2925d25ee298aba4c45d069e512a37cc3a70882578441d46218df21884188574790f6309a8d0c1a723415d1643e8ba0ae8721f49de558d88a25632ba0c39b16a9526600d9498ae7f4ff45d8573d834605e46d7573b900620144714a378036005c00c8a36ae732d741db8b40ae6f07842375735864a09246d7846e9b2b36541c2558183ca5602b99c7970f1d5cc63e48e92aa630e5491f44bdaa6212f2b00d60118055a8e00b96a2a91b059c0fd83e0a6c7203ca469362897b2f545d48b7b097a2d12b97c7410f5a4d0ab96c39717115c961cb9724ae57238c72488c12e4204448da572982ce0f82b93c239077e0db2b92c33d24655c8e1088ec0819300fc01d80c915ad5c8647588bb02223912b8fc03f0076119456b571d82ce245c3fa8e72ae371ee43dd8b5eae07132c5574e9d95da3094b818c1095db2bb474e8b70ae331fd45e45717add63094b76cc110f662f2ab75d6ed2dd62f3262bcbd518ae3002a6fc01f29bd5c565cc8437175d5bb63d696ecac5f014cb175713873a2ec2b88cc030f42301a9f9cd8f27e55c3eaaa8e6318da0fac234570d87d631b27d0c7411f41013e192804eae171f042d4458b8f924d320d2c6970ba6291c5228a4f1b7a343c6db89f51ef63a4479b916f13321c34387858b03495c26a77885e834b069409381dead6f1d047334fad97963eb4b5b4c6998d22f72b83d49d0ecd5bdeb7b8bc70f723062b82c13515f55c0e3da8b6e840308045b94e0f982a383c60e551197e22d5c5c683af2a214dae9b58c2d1715523e1cb948eae0308dc14b5041878a4102b7fcc2717120fd45d056f3ade62e727d7c4b71f5d15d62ba856f0e195bf65c487ad1705122624184891e8d5bee73d89d2adf323ac95042b385661fca61ccc1918722e723a8c6490ea15bde3d087a7179524b64968c50ade31e84b78568588425a1261ccaa1164e2ecc61c8c1cadeb339c29756f3970a0fd460e56f18f722f1a7d1c2310ed116962d28fa2addf4ebc42f56ed8f722f12b75c7af18255ba661387ad18295b9e207832f09255b961ff8c92adc7096c85656e18a12150ab61d6c318295b7e1d28b3aad0f0ffcb4356dd8c9e5a0ab32cf2920b95966b328b252cb15b6e07686089877193c1e18c3b00de21cab6ccbb72daf3a545dd56d58c9636d2b68c33d2da15b4e3279308ada30e1c6e093d8acab192cb2a4ccb8f9a332ab67d08909f6214472f4cef8f4a33ba844c4fb049a0e7c087938d21114d3641b934c8a2f145c2d456cd8ed21d9c11e807b09cd5b2e452886cad932e445d087bd16b53ede7db8ac0ad8f1d9ca1356c5a0d22e82b61cbbb16e62f3c605876116ad5b061e18ab8ad7f2facac18c74ad7b3b8472c5651aca221bab5dc44117755ae62d585af0f155ade5f694610c315156445880728a95ad632a9682860f0c1c181878c8e3b1c74390886c861b0c24186878cad672e245ee94612d6330445a98b6f2bba2f2ab4ed69d17b95abe28a8ed89cb7396c5e856ad9796206c5e4557daafa2d4a64dc5a9012a326c3c656ab98165aa65f88d3d1775011602280470f215a9e4538d7ead4b3f3403e56a38036006451256a1864a296ab4fc33d17050c463c8878b062220f2923d247180d5a7640d8bda8b531e44592878a8b4b16a42d2878aad371e342d68790ad334e84b4bd22716ad5a5609c8734ac2f56dc44d55df9102509a0dfc1bf181d561697c8d532b0a292cb0d96172bbe4522b49c10f16815a4659c8b568933) (ReplayFast.packedGroup 6 0x12de27890c6893713d427c8c5289231a24b1f44899bfe2ffc605868317c112165c18bf5180217543418ca288f74c34941445ba4220d0440a84278e9e274a184c5e111dd0a461ff9268850b1f2443741b98cca195c3278bcb17ba132c3419416832f460ca944119972a2e645ba88ed167d045e234846b0632510a067c50909ae151a021c0cf0c9a065c0dc8043022e014c1e287cb2eda194c08c80eb2ea2005ca0d90010a1a4fcc142829d0522103410683090fe6509a184c053022e1f2c1e2976d023203acba880172836065cba94291878a57b408c4285890a0dba08cc197023206e403e8117078a014c3e5940f050a13842699496850b065c08b83c500a61f2ca078ed5292e04640dc807d00a6045c3e594148373045c3e58488822f045c0cbc0cf0c82194c43d8a24822f045c06983c50086033c32b86530c9a190402997632002073414281b9042230ac0cb8c1d182a30a45f08c0b10b61cfc5278c95289227d42f7870e832f014c1e2811701a65d8c06786571856194c0219001039a19343208fd723ee4f7c568885b0d2e293c4fa81972ca6521c38742858f2e350456891f710b6293c4fa828517c22fc45ff86831a750a166ff906b0e1d06e602183c520020dd42428b28822f364408b80cf0c9a195c320865318563f5c8fb93df15a2174c42d8197148e29345228d0f191236dc2f994790d2e1c1c60a95b7000e3fec704411980860f1407a81eb2001045e02983c5019e190432686530cae5d8c6a08ad118560a1442d8a4708b6343c65b907e819f010c1e2805302ae0a4482080d301f203ac0e681e5019e045c213811908f60c242488d41037112461848427008641040f28053078a055c07c87cb27fa5db400d8b2c837359dc3e887d303710c260218053078a055c075811720820794213811908f6033c0e680f901a60a4402385091a820c243e9849a8613010c8208053078a055c075829101f2033c08b842703ca046423d80470a1212dc6a0801b066213c4069829d2c062c9418487f320d63f5c0cb8fed2d7d11ee316850709dd109e08b80432772109c23d8d41084f109c02987cb0a1a152c2e3807d091308d41998b2888f7028c021904103ca0f14029847b0fa6401c2448491274659f223dc0cf008641040e68053078a055c07c80d30522126c68281b995a230ac142847b0371126e3cb87d103722b44142847b90b6291c522845b1a1e36dc65b8bd117a6185c541428597be2ff45f792ab196e1b4c6744117819e010c02983c502ae03e4069811720ca16ac2d087970fa21f2c3e98d410a8a12ec142445b948e293c68789f5196e1c3c6ff8be0850b47dc7eb8aaf0baa095e5ff814397ea04fe4038bfa822f010c82081e500a60f140ab80eb05221bfc08c94ff00a6010c82081e50522045a08cc22b04ae006208bc62b0dfd033e067887b0086014c1e2815701d603e4213849b14f6141c1488a24819f014c1e2804302ae03ac07c8427093629ec2118291019e01f411a957106662ca43e5853e819f134c2a28d8f0971010e067811727c2046408d8427027e126c02185071bde033c0a18d41022e4f84213813f0232126c02185070846046c02982851c261bf419888a92abd0a1605185a104ce1514ab884d300f904fe09f8285022e046c08c80cf084e0f14029845b06620c3c14a9571045601f402184d30aba499a22dc88108b50a1614287d1284d109e1e280f5059307ac81c413f822e046c08c80cf078a014c16484270a0e1514a0980cf078a04fc81c81eb1f7504fe1e280f5027204fa213c0430456095c709850b0a8a171c23d42c9822e046c08c8143078a014c164813903d6109c7098fbb09a6010c1158256884f028c8f4802109a6099cab8807c8593045c9f082850fa213ac25d87d30286046c6a08797019e0f14029903901a603d409f84d32a6607dc11582571c263f5c8fb82c9115a2b4424b885b081a2abca668e2f148a21442ea85d714ba2ffc56d8b1b152a2feca0492a085931bd42a44117819e045c07c86092ae61614a44411782860a143e98d410fa21e5c0678105078a014c08b8f47039a07bc09c88cd03732b440dc8bd117be2f4c4e582c883732b440dc8bfd17de4aac3698eb7059106e642d8a451b6e5d9cbb4932910b6293c4fa8a451b6e291c6878465059213c45ff8dff04e63f8c38a4117850a1f4c3e887970286033c08283c500a6028408b81c703ca40e407a813f00f606e427885350a72146c25b84270d8a1af47eb91f708ca4f7a362ccb3110621f43624cb388621b14211888d092d109e0e38587027d06e60e3813f01a606e4a9984d3282615120dcc1c7027e07243e987d10f2e0414010849b0a92109c2a285b11b1e160c0dc8ad11966216c5238a451a1e36dc65b8bd105922f4a65bcb312eb617ca659cbdf17fa2fbc1648f291d3d109e24d8021020a109c65981b92ac20f9cbb04b318baa174c5f145498b9615146598734893708ac2119434850b050c06783c500a6126c050811b03ca580c98c828500422cc2142c49b019e0f140f290392a66014c0a180f5050a152425b80a102364dbcb16823500fa160c0dc85cb2632580c0828db52ebe289643e906b0a6f21e49de449b8286033c08283c500a6126c81c97572ec607bc0f58db50a6e384c285859f0246153400e88cd2c5a08d403e84df2ebd14de06797570286))) (q (q (ReplayFast.packedGroup 6 0x2dc00c80170036008c220900d113521ae7ce877e8eef0e241c58349068e5762022c04513fa451c455886d0eee292c02289fd228e22ac00c80170036008c0239315201a4e248a4838f078e0f246a992f9021e3cccb0d93e504ee5c2cac2903710d53cce3cb801b0032005c85187cd04ee27fc126938f1e6521aead489f6808b27f48a387770032006c00b80470c8e1954328804510d64144b8587c91f6e5612022c01b0032005c02290518eee292c00c801b002e008c13b8d4123622c7275cc6d3143b176c75c49fd8032005c00d80230eee292c36e900d11311dde00c80170036011c8d290510c7e190c31d877726fa27f4b8587c91f6e2872a07c845050127f600d90510c76006400b802313fa451a9bed0510c76451c00c801b002e008ca0489fd9a822c7480687248eef414431d91470032005c00d80230c7e586c2df864325f24694521886b10d2503c05b81dd281235043bb8b1d13fa1a0c7498715229227c44e190de8eef503c05b838f20a218ec8a3864325f218fcb0d80190036005c8d28a43004609dc6a0937d0eed503e828886b0c76190c31f80170032006c8d283c7077a5b3450e50518036005c00c90508df30cf437c54098032006c00b804701261e429f2c24d07260cf408796cf1d9e4a228d2c63520a144ce2208391067a0a4257ac44107fe5a8214dc5cb15e9010642f885b0f2e0e3c00d8019002e010404983a113fa0a6c01191a5226546c63718e1a98cf04441bf8c668bbb17743a689d2a2e321fc4fb5129902e1e52462d1091ef64a1c90b912911d51c4e459887085a33d8c220846b08de0b4418e85bf0e26231438a4761a36245c46a088832b664d948d891711a82302c5ab8be12d522eec5b98c271166461c6668bcf182a37bc3b05171a2e2302a8d8cc0b2d5246c49f2877116e6183c5dd8b57073611046058af71562309c45993a71ac2461c66689870f2e2f3cb6185bf0dbe421a9f9c881184546c68d88c1d0f9222cc43651b19776302c2208edf14da46c45ff53e5ac9e302c4408e1110fe4aaa9e1c6090b0a3e926e2c6391b893fc635b8ff0a77337bc93b8bfe997b18940e485a899475ae42d481c90c551fae5bc8ba70e062d0c3f5888317821bfe2ea86830dae328a2c8c6830baa3bf48c3973111a61dc430786ff178a2d345b485bf0dae012c77289f113de26a44de915d0a5a19bc26384bf0b2214144cf89b119793fa606e85f28dff1a0c2ea86ff230e1a0c77e8b430dae4ee438781dd174e0ef40ee8ba7039a1b5c6d3889d172210d47f453b98dae2b3c58786830baa27c44f789c30be217cc262935ba6b622629dbc6830baa1bfe26585f11a1e27bc37f5395a78a124a987c635078645ac07c939502ae056c453930e8ec316fc3d8876122ba26bc4d488d5145a4e9c44b90a4a347201c5ff50c18a1e3bbc8d185a306211f96863847ba1821e4222dd18511450d4645586512c450ab66b78d0f0baa19ac2f882d9030e15dc72488c900d623fc4cd8a210fca0ab4071835108b611ec4e942ad801602fc15647e59a1e17542f88577137a132c25f881508b6038c05f80bd13a61f949db445b9a1e17c42bb8c7708b622ea2c9c00b017a4edc67085930aad4e8e7d2860909ca1b2a677c53919dd1dde19287a30b7e012c0ee871513e227cc70c89a91e9a3aec296877708794e56327916b18764fdc9ba85850d954dbe86385131a161f047978209050e5b329a4c64725794ca603b86caa3b335bc8ec42a5854a0f6a98cc3ed2e194aae36b8bfea50738ac5d55269975e2d2c73c8b98a4cf34d444d51e9922204d2843c04b03ba242c77089a9026a4b94296915d20f2041c2509086a1a30084868517197763b7c5ff507f8186424262bcbd518ae17c2838c881180940067158bae9ff72f942e98bd49fc71b8c79b4d3b9a762cc45e84fd1902e158a7dec8830ac53ca6224950c95bb2b745f14eb7a2ee17d46f7cbcf099630526c7c441175934ee5988fd099672eec3468ba898fb1bdc9764b2d816204da594c7071c4a02845014a7b867a29ea27cc24d09f2207c3bf49cb911615b4432c17d24b116ce44e844f0b651dbe4418bac81fb219444680fc8dff1b5c772428b930e3b8470891352ce103f63b786ff2b9e219431a8873114a272c1458d0d114e178c7d285c7096613a403c80fd272a1b4443c95048b8f18ac31381c90b8d1dbe37f86350ede139426e8b291f4a1da411b822d00fa03c48284b29a0621afa592c6c514051dbe37f85e30ede1afa53dc3e922e23932512cba1173629545ce49cb90ca229c43c887d0cbd1bfe43287cf0fa61f2437f93f90f2e229c4e586bf0bc61c1c08288791d962894a70896b19122284368920309e21de4a3e889a9397229c31a89cb0c4e1b4443c88a0944b2a1c5128bb114f62e0a543d141176e39645c44a7b88823962512d4230fea52fc72c8bb4939701ec96689ca8dff219437f89cb911a178a37fc7c90fa61f3c37f870691db546403e47078c6a1c1a432c6352caa358443896d30f9e1f241e080cb0dfe1c1e8388c9c8dff18d42e386c5814207242f7ce252405171e501811f0c0e007c36084e8819718249f280cb003e11fe64e847f0c550a2e9a48cd91f02032c08e8fbd0dfa41942d7828b2785152632796da8a7f202463e4539934a36dc543451b8c8e5b2a277c20921a113ae3b388651129) (ReplayFast.packedGroup 6 0x4df600b825d26f220dc18a40338dee00ca82bc25d20ae1e329a9c5131883189c37a8cbc882f13a46208098856b01ec15a841707c932f63158cbd0c4d4c7e85993c8a5f3005c97ac6f70c5206ec39a52f395564b8e3b487670476139403e4aab81f61aec30345ada0ae2aac41e85ad0c4d4a4e40d8b508b535ae42d45171a2e22fd2936c6d717a9495e60086d717e9488e41a920b906e005a8f6c455002d23b6476885aa34b1e34b4d883c88ef11dc42f8de32ae9198e31786290a1e198a8b8c7ad17f511de23b885ea293229c6ad409b9036309204cc099013523b6b7596ec813b0ee482f842111d9026e04e809b002d451e56b8b1715222fc45ca8bed14ca2f8a684c1ef0ca64102538c0df043a0e4c19e8eeb1a1229c288bcbdf0d1a2ff2876c6e317fd3ee61268fb8a14f30543d88b72a0a32fec5f68b8916a6301c61386d303ba1a1c9118de4a01b3064a838b6ea00f0d145ca4b09976e2c248034f178c8a482a584cb091e2e217a803cb8f110221f4a334f1788922edc5858acb150a4b1c5da887910fe2eec5328bac9d5b31746d3861321a535266a490d29ba33c5c9184c2f821e320c7678a6a985b082412f4b09a9de30b49d78c2f01f24e6c11a93bf16122eec43e887b27f241f45c74b09985a4ebc61780f929de4e6c11a93bf175e08e45d8838f25b60f9c6a98bad1ba21a1c5d3888b1ae22c22617cc2f1aa721fc4418cc19e522ed49638bb6985f2ea46608bbb1aa62eb46e885d519662e9c42d8f43148e132c6b78c2e998353bc616887910fa21ec5da8b8f175a374466083450baa2e9c4948a4512362eda709c0f90c924b026e8cbad1ba22eec43e8f2910fa2e3c43c92ef1756369c36886d729464aa45d74dd1985a53bc6c88bb1175a2c2c5658a851aa61ff45da8881171e216c5328bb69aa753bc61687971a0a2ec43d68bb699ef47b4ab94cc18e8e1d04b9f8bb2985f19ac5d883e7185d00469ba93f70b0a00423bac34518ba3c243ba82510bc224a258ec217001232c41ad8187214d128645e91c7094217d2584c7b310b5292e01d803d2511290e44c82fd113928fe3e48204946f1f4461e4a1d8dc6495a33dc6e30cf527ee3de8d851c763aec67b852a8e4f0ef4455887689871f3453984e31996000c2a68727098527665e58b53200e2dba4c0c84508e123c631d96ca8aeb4bbc5be44fd877a347a27acb51143a2fe21c0c05325e90c7e31a850f0f8e3e04151d0652ced09de34180379dca008e6e88fa680373ab48a5915c80335c645e24017806e005c440883c802f006c00c801713f61124011404786be0d6c0c382d9054500de00b801b003200dc13b80472a6902de2ba85f08083012c2e24037808a23c40208d53070202dc1d987a910c6294446a8a4518ba29346448a471a1e006400d8017008e27644c080371c26093422092e507164c744298855069238ac7db889b0efa1b4430b81b31062292c62888e50c5a22f448284f509420454b0d86330c72290c8a385f125260c7c8a743818032006c00b8381147e4c7c00b801b00320e0451f8879222e28da1c0c0411aa6011447887a90036006400b885b148a31741c089fb0742093487343819982006400d801709fa290c02288f10082354c3d4885b148a31745268c89148e343c4ec8981006e2c7444d889d1b6620c41d0824d0d5e0e2c7ce885306920d1c58483810366128457e88cb0be227ac346900c963b41447f68b1ca0a3330400c801b002e13f4521804511e201046a987a910b6291462e8a4d1912291c68789d9130200dc44b81b5048e113c1d0824d1f3a3b9c4ef8fb710a61d244658389118227ac05d91771a56403634b86ee9ef309347db4cc1808a23c40208d530f52216c5268c890032006c00b89d9006e330444d889d14da36cc4188a3711de1ba48b84cc18082354c02288f10f52006c00c801713b200dc126844f08a23edc47744fd808a23c40208d530f52216c5228c5d149a322400d8019002e27644c08037074209347db8f7910a60cf41a28349068e3b9c8a489fb106251cc97c84fd118223bc228810b071513f600d801700323de402288f10082354c12687a910b6293464488530efa011c70984f509fa586c6608a4a9f6f38a441785970efd3de60208d53008a23c43d4885b149a32247bc8a370036005c00c86af089222044fd4f9d90aa21443d48ee7112e1aba799c7a91ef1277e5228c5d049a0e845268c890f521dec4298389070a06c43a4877f048e36dc6c289c1021e044457e88bb13be49b268bc5d50ead319e2ed86e320ea186425485568047006400d8017113640340114b358752497258ec881146d27fe89589fd83be1c3a4fbc6830baa345a020d4990082292c00d8019002e40346bc96a28f1f1af444a409391522252020c01b0032005c0498a3f008209dc01190ed1c35010600c801b002e024c51f804125c5024e00c801b002e221ca4b80930032006c00b9353146d024e049827710fe2c743718e1b2931024e04987d12811024e00c801b002e011c04989fd008227dc43d8b3527aa4bca020c6e30bb6011447880190036005c02389d9130200dc0498041148e29146db8da325de226453581b1102e0bf43c78c510f8a319c4ff49fdac360114478827713fa2c7466989bb149e01024fec0452c3609dc27d88f10f4e216c5268c89148221fc51b4045808a)) (q (ReplayFast.packedGroup 6 0x81459f4103820630122a9cb67180a5284603410382062f6a275cbfb0dae5102273cbdd16c22f6c58c8bd8897b07fc2aa431d8f9e28120c6c87d03190b46af895db16ed06de5fd8b5313ee2e220c6c0d11b3221e432f411d8f9e573cb3383c12829040e5a88bf921be2e1a068c87d1b321f3cae788f101fa03443c890c7048621e49fe93611d861da4108887b2ea6343c6f4966f2eae59a408140d181a21f3c7ad881711e2504c07e87cf11e2573c2878769042208e406885151eb6015c9c4838f02063b0c43c811d2b3a0b447758b8916f221ec7618eeb16ea10dc2df81dd16fe1a0c0c687150db2042c0db89f885a32cf4b048b3e831b16fc761818d03ba3bacb5f8b0315862dd45bf8b870d061c5493e89f113de27e41f583ed138626f446a85f108de0c7426385531cc61b54337411d902e04745db876f1769047628789611ba652cc6f4898513ea040c7838ba1160e2b1c5c88b3f03ba0b42081cba916f62e4c1f484bd1be63e7a068c50f01fa1f3c289876904720844a0080992b9e23c4121825b050e4f3c1428261208e047443c887b10fa223c4468f291d863304275975309ce343c6f4897300f259bc081975501a25d5c0ae94ab16f55d5ebaa898d1692321c5bf5755972e2e4c59f90df16e95d4e4b395f126395d468c08c5aa6c3205c5da87cf11e22ebc3b78bb69e7b1ef4882915c8edf3a642b186d70edd154e2a993609c0b2df47028f3cae7f242c09a4991867e2642b8cc6e316c95c362249068adf310dc83456ed8caa3492936d26d17a55bae5fb85d517b1171e313862b0b8e07245018608a113215442885db17822d945a4908917ed5b6e43e8b74ada7178447156cf94e208744fb8bc2ad871a0cae156bf96fe17545bd56a99dbe2e5a551cb7517262e6c5ad8aa317215a8e5cf8b6d2bda2d42b50cbad08762e5ab3fcb5b0f6e2e42b3ec0d1013147868f08b82acef350c5a75659976a3014b2acedf17f159461e0836eac7f2fa43718bf69c0338045fa4cab8c7e1f1c2878cab0b5e32f26fdc91b1bf63882b11c6bd2a19586e0f786530e79583e5b78b5b1e8a2db223dc47b0f1549f60ee839b24f9580e36e8b7cabdb043c1cf8e971d9e434aaecc2870ed156ce1e48260aa3313c4a8c4479879e169423c867eab0b21cc437863b116555c625d96c6a41b03d490642a38546189aab0c63f0f9a3bbc2878d0b0b4659daa9ac76709b601f2a8cc817218d3a4e3e78e929917322c63f40ef81de0262a86c423012514463b3886f079a45e43f296cd0a225272a83c243291142963de90a4a9ff0f0c32a8d5c9b33229c6be4c9f8f7a0ec419283ef0876366464f54b19d9e273aa51c497093a0c1419a54998f92573a93ed27d1eb9525e3e696a481cf04d409b80bb01cd5226b4d97070f21521e3e096511999519e39f874504a93f3e4c38a5d06463c4c7e752b7a5de2fb2834c345256e41a2662c83519893ce61ff8f38a88703dc0cf86069ccf193c1e180f902ad2c5628a96b9240528763278a13879221ca500c3c91a3d006e19287bd0035116e43d906a825b1f243e783c110f2183c3238d411a7619540968c11178a30345a68c0f09f6284c500412d9d96191c6a086550e061e5c43e8e67110e04b43079443296104b6765860f1a76221c70a842308b62a5458d8bfb17ee583c096445b9e523b2c3078d3b29c2510c22d8a1d162a57545a74e678c1e34ec7338bc0a8871b8ca708a9516362f4c5fd8bc117ee04b45fa4e67968621f45c886e31ccd506e1e888ab114a2eec4e38c1ca773201c5fa513791060f54a0d845d078e21f47ed91370f9e33fc68d8a7d16062dfc5c48b8d16f22cf42ea86d71dca27c44f789c31ade17cc7bb866b01ba496289bc87d08ba220c1ea941710cb50d412b88651dca44dca9d8aa9184e50244e18a5d1ef6496433548658baa27c44f789c31ade26f49dc8fa719863ddc335867116462192a1ac6d724ae468e8d18bfaa837220ca0d8e2b0dae2dfc5fd887d078222cc7f091a324ad506e5bb887d07822eec4598fe11d35505e5e5913d179d50567ed8056806f30645e38037181950265e58fa7182133a65db87eb9dbe2fea242c48519d21faa242cb4d090a2ec2674cce9171209dc5bf4ce9899650246748bad04ee2edaa04cb53006e2d22674c0df03ba33a42fc51538882317444d92e9102e2074121901318053af60c9807c81e3191c98f8607240a03c404c4d439a822f645fb8ea510fa507a643c33d2cfd24b637096f88a432f545e98c691f950c863de82691c321f0419086431696012c2908baf076244fc75d45218c862d2c3e082691dc2386489f839f04fe084482490e7173106560ca81f286431f048a98ebd18061ef45088247069e1d4c28e826900b23b8470c8b1f15be093427c8ee710a2214c290831b0642321c5a5804b073e09fc54b892d0449321e1de8d1f1bda270c9878d4109122f546438ded077a350ca0e452198062844126877f1dce214c42883bd1a3e37b428e826900b238644e19409073e2d2c9878d4109122f54a0a821104fa14842f85415a3ea504e62d8b98a81309347708e19050231fc13d804b089208445a591f517313af68a987c118061ef41348a111dc22ebc89f83991d7a3b9a549c5d522ee17c47bb80dd01ae2a4a9e4c8310896226a9c7c87f20b21fca889c74922254e2619b809f2cb1) (q (ReplayFast.packedGroup 6 0x49545d048df80da0e04264946117ba2e24b608bcb078628245f68d5d07a2304402c84cb1d4217d4a3c80d3114e4bec215836e89932e241e196c100da193ca098d5d00b212ba1c0ca09070211741e488a711563eb4046c64f1aba3044a098abd11a62f2c02c8c2716de21cc0369445180e2fb43b88b2f15de2aa42648e7b144627bc5038d6f011602343fe8811102640a446f8e8a94473574608806d288a301c5f68771024a44243879103039a288a503c21d13e227bc5038ccf1ade13043b18811102640a452188510e8a5c847244e7b980e309c34086872b4e2fea511cd5d18220874036944517da056c0ac80d3020a186c4288855207e1d8a264c64f1aba3044a098b6f043a2af402c8c27069e527c0369445180e2aa426489ef23b2073403a815b067a0e4c069835f1102257452e9500899304943b8806d17da504c5b7864f1aba2af46088bcb0992440c2f38b2f15de2aa46b78de90ffa204c8148e4914463a2c5218833067a0e4c27b8b1d1cf5476625d870f0d02180a881cb2f15de2aa466789f11ef61ff44098e8b1486392490b8a23011a20ca7d6ca090702229c613806d1156301c5f68bdd04e633a460884cb238a2f2a674ca09114e22aca3c8bdd00da51146038c2717da49943e08e75139a27bc7d64381869e01b45f6838118222adc5fd8c85a2824bba55bca091106527c1e590470caa59ca1c0c38100da28245ee8731184e2294a228e2b176d1cc65db8a0900da2fb444388b30e62455c5fd47318c9e2cbc5778aa9257a034c8994381976e0d3c504806d17da2cbc5778aa9156e12ec2658bcb0cae321461388b322ae2fec441949f07960e040298731280e44ca642c34f14122294b1e8c07293e220c6744ab780da2fb42e98bb7141217c455b8c27114a301ca22868317f6220c83b8ba0956f0d3c50488870d1a22cc5fd865511064e24a4f4a0980da2cbc5778aa914122edc8a08511182247641c783cb07862dbc5c4833d043a121461391791796234c43e8ba115522bbc5979141176e2e2419e821d090a309c5f68ab712be25646428c5d1b6e130454392e521ce449c08888c1049223bc88184f6a3b328245db930f184e21c432a91d8a61f01b45048bb717da4c3c32a8d3d180d4c3e0368a090a2230448a08bb7165e2bbc5548d2510ee2e243e4833d07222dbc10e8484941301b45f6812508ba0f24854856b17ba51846089323261e2f2c26593ab0caa4c5486a8b890f922dbc02c839305ee034c50453ab984e2f745778c0728f209cc4fec6dd137e343c4e18da313de3dec7e08a4313f94c8e1e4856b182201b4854946117ba4eac68f8bcb0caa132c603887d10f22e841a290e1983e21ec3a096c317f524f666694268a233334b0c87c12322193c49e851121c25222987c6570f8e21da790c3ff067a3c8265bcbdd17f6309c6038687165e2bbc5548d0f055a32da036c06d05c71f1c655406d8c8601b4692936500b2219417188a7114a2edc8eccc071dbe0bea432c3c30c864dd498787291e390b8e03696750f82309c3218bdd05c64504432868d2bce2fea432d36516de2edc1cc8c272bbe30445d091d92b1d0b8e5ee806d2cea1f041a78bcb08ba4c5c60382e326461124432888317414c8e0369317180e59d43e08c27113a579ca1a406d80da526432183c91a3e527c3218d5d1822309c3fe90359102307a036cb89067a190c5978aef15522edc8a0839100da35746089035184e49741ff8e1f12ba35bc46b8bdd2646587281ad499206901b61e5864300da2aa45778b2f17120cf45db914107220f2c5b78643199a304410e8485184e40d643e949e890b49741ff903480db219c5b78b89176e0e448a0833d1c3e37a42428c11043a01b4a4f83ff1a4321f461348d79bca44cc3409218890b2e24242949e8dff008428987e4890b1da4108887d090a01b22d9c7c71a8a380a242c3ff184d074e5ee85b316a612143e487d30f9e30646a08bcb18221cfc5fd90df0d0617546908991174221f40e98c268b6759b45ee85b317f6175434186432d063044a0489bf2932306439f88d68b67190cb4194ce890b1bfc1a78bdd0e062d4c06f848504c2309ca3c94631796074c5fd888317425bfc19f953083a72bbc55486d721be343c4e189ef14ba1c3c33581d3080a16caa31c6ff1fb512165ee8b53069e1c0c5db9463156a220c6138bfb031a3f6c24246ff8e060d3c1e583c716a62edcb0495f117ba518c44186ff17f5582638194451c5557c607e95d4abb703e497d51bda37a300aacbcfed2b2e2902aeac6351ac221cc1e388b2ab2f1b442789202aa032bbc5978c1f288a238444c54b188822ddaa20cb77282b2df469e8b80a827193c9c4c3cb07a132ae6558e02a6c34b1ca80535d976e2e845f68b5328c2575261fc3c1187d4bde289878a885b066c172836b085949f65f58b512962565a8edcbb717122dbc9ae8c1ea2771fdc5fc50ff96ee477c6ce426f88820c941c9833d0c1e0ffc403913b18f2296c6d9889b130e084401e826f1c3225747708f2f21fe0d74885909101b22f5a783c33d1be70e9497b4c79867a11049d844858d061b5c24248479bfe211c6f2496197262cfc5c88b5b2bba2e6a0f4c0a103d21bdc8904909914a509a446c98520f51dbe8ed868f18f2242236cc6d916825b7c59e46d98db20eac1d38b5c8db32ddc1d88b588dab) (ReplayFast.packedGroup 6 0x6e6612885b10be5c5c1cb93fd1711055e5e5943f00de309460c87a70e06183c5978aa910b629146db94450f4e37f493a861f10a238a442d8a4d19123242037c12500da30640ab8bcb00de2f746a08bfb0baa06e4321865517da301c27d8a830d061b4c4e68ccf1a1e27c47508cb70e1a148c43c92e683730bec0368d4117f606e445388a5176e3b7c60341b985f601bc5ee806d1a822fec2ea8c19082e21dc1c783cb07860f245b78bb7049a06e220bc79705f601b460c8871261234941e4887923b50bee0368d4117f6055c5e58c1908da273417d8cd317d90bee20b96751712346c1e482fa88db343c036806f1a822fec5ee8c270d1a17540928b2f15de2aa426c4417882e01b40378d4117f62f74613868d0baa055c5e58c19024a13ac5f6846d17420d142248549262e352c6034549a93e54743e78a5d209a3042275c68d165e2bbc55484fb0dc63f8c63a82ad139911b60368d41095e11b226cc2ad0be512be455912488db1364603441780da2edc8a094eb082e41dc4408ba0882f01b40378bdd1a822fec613868d176e4504a758c1925de2fb45978aef15521b4437386e90c5204144408ba11d4e105c41888ee882f3624753877514ad0bee5db806d00de35045fd8bdd184e1a342ea8c19165e2bbc5548de514ba3b849d9406f895e13ac5fd806f0c9e01b460c8417171211b45db84eb17f615248a08391165e2bbc55482fb184e22cc18c8877049a0f2c5b742fb89d60bea2a4cb2f15de2aa495e80d322665d1a275c46d095e105c327815700da2edc22092b708822e241c8833d165e2bbc5548e1f1ade38ac46b86d10dae309c3138c071c4a167c452913088db105c036864f079221cc50f8c0708da1f3c6a0949f09b3220427544af8c9e055c5e5806d183212bcb0284d9184e524c5fd8549287a21e45f68c1f09f6176c3a3867a8a93136461384af00da1fac4b38de90a911fae43e959a8a9313646138417171212bc5b78393067a193c30480d306ba564cba244d98c9e447426c8aef082e2e245548b2f226642a45db44d9895e105c5c4815700b201b42a4864f165e2bbc55484d910ce1fac06988572266287c5db4857a93e301c4408d4109d51fae7ba8cf289b312bc5b784171712193c5978aef155213643408f0714262eda26cc64f0c0512be32793090c9e180cb6e860901a61a0426c8c2701fa524c5f684af17f5136620b8b8908da5a1c5db44af914e321220bc64f01f218240ab8123082e03e41e1864f27364b6c61f823501321364a21807c882f193c00e801f0a9255749ba82390b0a105a091c0f9078601648b581230fd612bc27292db2ba20dc23f5c8651df9048e73383c30c9e3c740dd854927ee048a236c4c908d91cc6327887289930f243278d1e88db309ca13846d10fe2fea236ca1f180e43e4236427b867a1cfc1c9879f223d055e03681571a822fea0abc1570792117428e806d1832049457784c9067a1cc44ec8875224a0e4c6088bed0e7e08742ed885713a6258c90a827a8e63055c398926518211cc60ab88a7184e22ac6038687099204940368c19067a11745978aef15521cfcb1e8b6f07261e7c10e8f31080a101c13d8de913a637844088b1d2da509ee3cf824d1276259c507827b2216092c7db832a89ef09341c9879f24e113260ab83c90cae2e24332806d14d2347c98a8c27180e1b5c2758da708db220474242638412098a0abd63d02ad0e061cc8f2086335784974415780da2edc0ab8d9d03cf2204a70415782ae2e841028b8907862edc1f788870cae01b409287130e062e845db843b16de30645978aef2b360d141cc889b12ce3b84417883112e6261c1ee973d08d5055e0368c2702ae2fb40f38b891dfa21f44528c0727061b5c2188bfa83cf309c0f388a5180e01b443d8bfb0dae4e0a0f3c15717da59b41a7806d232234846aa415782ae309a0dccb89067a4c744b38a392195055e8a092ef05f50236a22889c80db28240ab806d0992079c459845d07920232036c06d02ae511460381b91a1e27bc4df89c314122fb40928aef17ba51841c08b890632309c4538bb720ee2e8444187ea863336dc8e58a5d1ef61a5c6d28a431b46379418c438182ae301c0368bed037226fc6db8bdd23965184a228d0f13de270c504812515de5b045e584f703ce309c45994791ef63694521845d06331c3c0d881de83cf01b40ab94451412229c43e8a0682af06e44e189bf141201b45f68771024a2cbc5778703115619544528bb7184e055c5ee94611b46079ca7f936518222dbc18c888317f61ff4371868d25de11147644319938629745db8c1110263c4c4e488d5165e2bbc5548ba12b1e10ec1f790770d3e1bb47248c6d11d6247c18c81e108d9079e5ee8bb714ba2e241ff866b17f62adcaf341579412229461386551156055c3988b8882af504c0dc89bf1b6e01b45f696c1078630ec07c805917f6237c0ab41b994120e045c496c1078606e432a83d100b2079c78e872926e9079e1c08b892d820f0c0dc865507a20164a7f8c11179601b45ee9461099617d4069815b02ae079c091801d158106e61c08a0900da2fb460384c917ba06e46088a23184e22cc6748272944728240368bed114e21f45db90b51741237e0828a6a8373282446f806d0702301c2648bdd288a2e24b608bcb17da132c0dc8ea117f651e444188a7140f))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x21dc32a8b3f0ba657bc5d28ec310f64bf45cb48778cfa174c5ba85e706725b2c5d288771e52499ca494877867243544558877199a0f1c4b0467d867219f45c78ca9915630d233ec6512d9619f45d248358a1e545a33ec45d16ea0ce45408b07158e3ca49338318867319f4a03833922fa361c5d0940706721f3441a8d41173a2e64844838f077a0f1c761975516b601544df87a5049a32a462e94430c7e0a8c40e84f10efd42265d09407067235045cb8b9d209646c45ca4d87a80e0ce43e6867d21aa4f9219cc67d17424f944558339194b0f246524339973a2e4419c8b9509f620d45c98d41172e1754a038b3f00ae397c6c389cd0f9e0c741e396671bd258b45ba8f9b8422321a6c3cb91167e2d6c5ca84fb0f46093472f89d1103a493a19ccb9d17221e8c41a8b93280e4ecc5cc88ab262e18ec6be912516ea2d6c59f83ab01be3b0c025824d1b0e4bac10881050c5618a47cd876c85cf0adc173820f06060ce241acba1267a20d45ce90b916b62e843d2824d280e0ef4a4a8a7317224f943238727262e56a45ca881d172e422427d86e310d54f96a018b98906b501c86793e517322e7485c8b5b17422dd44e38b8f292a2cfc1c987a5049a2e4441a85bf0c6a032c25d870722ba0414a7689a4a7cb2e7485c8b5b17422dd44e38b8f292a2cfc40e83931d861e94126940715022c1c56386471156332c5c893e500962e546b080cb03d256a426e8707023e2e5c08280b925123e3c4b3896b0426444c6c28c89117a226c140877f29fa0bbc44f5495a806287c5cc549395022c1c5638b8f1e520c6299ed33d173942e685c83c70cf942e6a0387cf1ace2e54a498b9d174242e45cc88ab2679524e7f09406a8c73d745c85443849a53541c4541f8e0e1822a05d4051749502625d80caa80f3a145d292e71741501643c940c9403195c500540397424ece5ce881d1a824eae3928b96a6ff21ec5cb533d903a158a7d5c5cd014216847d54de1842e37849085323a2b22e72266c57909994c3e43d8ba525f71fdcae252e98a2a189a178c59b05e223aa973c8792b814b0631f8db500aa461c77787c70a1e0a8c3908ed8a54f1bdc08d8dc4a4e30f14a0552218d42485606e8d2aa3ff1a7c32cc5770cb1476e408961118dd3efe2228fbea3b320948c8c443113545e637080750e1d45a6370937e855b343c1569176a26f0d0c06c835e9bc3214442a8de0a26324dc12a511f94ba3b8462d8d351e110a961a288c1117a23bc13a82a4a23b143c881ce0708f542d628786391881414696086b901ee4814826d31f1f4603b2651cca30c4d40fe080967ca05b192438dc607240a03b21f9c5cd0b3e0fca24cc6b721661c6438d84989f5b18c431386290a2a50a4a998f150c0e005c35b90b3056210741f24b2d965a17ca7bacc0b0b7e309a7a0c3992e69045e1d881169c0b38145c24f398e0644da18cc39106311dbe06e876e9447183c5114c79872231e2476c85911d9249e1d2892694f70e4453d416daad659ba079c3a71e710266079809882d305b404c410182d20262074c0e9013103b6076809881d703ac04c40cd819a026205cc0b90131007e00f810082eb007c0ba401d803a05d208fc01d023d3c8e5b2868d16c13c865ab8b731baa2f3a78eccb317593b4628586410c593ae6623885d0f522dba73dc5d50d16131c7a14e678dca592a712d2ab21b9382e19e91689aab5a045f04d2197f62fdc7ff8be299e71a1c75c4ce9984e30745ff91b117e1324680585f6991b01bc5a94c8581a645da638cd3b17fe4d7c5ab8c8d17e130fe3468ea4963b2aa45778b2f184e01bc5c48b5322822edca4a8bdc95832dac5d9930117392ade8288bb69447551c30d8dfd2c41284e35d80f094132b945a0839f16b9281e119820e93b31b8c99e47398e6a21a439c492596ce1b5c5b24921a83e2f6224bcba517e22dccaf68b56860b1274182849691bf4adc5fd48c5886a125a43ac6971c1521968bc91c51165215e61b8e1b148e1b7c6b7915b125920d67ff8b9490632a349538d9682df05bc04c47eb845a548236ac6d516791dd62e98c7110bd19ee2e98da28cb3174c7a0885e8a93135cb70452383de194c39a44eb802e20d405344d987422dba236c7032889105e3da8f2283735014a0141578c1e055c38194451b4e5d120abc70302ae1934613860f17ba01bc612845d288a06940dc885e860b0c149e241b980de30941d0839716de010c5c441a5948606920abc06f184a1c0c307845d024a2cbc5778aa9179619642f3815716de1efc1d08863148e29345228a4f1b7a37a471d8db713ea06e461394451b4e3a2c7e08a431742231420b947317120cf410c835e85f70b6484541b988ba06e4a398e1d174106e64438b6f00de30941d087bf10c6293c4fa8a451b6e31745238de90bce1c0c3078b89067a511484e846c82af01bc381860f0cb2387417d860f0e0651140ab85e700de309422e8ba128e62e241cb833d0372291c5228a4f1bd231746db89f508db56340378c25171204945978aef1486105ca8f835f05aa11b4205897912fe23ac49291fe88db060c0c5870e882f290c910841703123b4220bc0e511f223f4475892123fd0bee3078703288a055c5e5806f184a11740928b2f15de2aa40dc8a47149e36f46f489f51ef63f045218da72212485c5d0947317120e5c19e84052059) (ReplayFast.packedGroup 6 0x321c104895f0f2238ec8ca4aa3a09655841e3805488fb0ce45518cab21120e045c78ba515463a14ac283391e522cfc1cd8ba102122a045838ac717224b1c7158563173e205c7ad8f2f26de08e443f8b5b172e1ba423e4aa382122e4c1c08b3f172a53548448ba5171e0e6c5d08f2915450e0619c838116ea59d41e196c1172a21cc5c88655173256645d085bf02122e4c0588261174a201c72e8b9b08eb39d44f7438187022e94ad9847507022e9419c8f29293234741a7887929b511d61c08ba51a3a2e645d08109172602c45ca8d730cae2e4457c85bf1736132c7508d0f08e935ce43983cb10da0d3c57c924e9a3b1954b654af9971e0e045d28339210e14421c0ce85174204245c980b106720e0486a91c507922e645c88d1b0b7e2e5429bce7508eb27bc72e4381867a0d3c0588b8f25aa0e4486d8f3082333e6c3b44109867211d479f853716b604645c78ba1067211d43e08af91732146c1c08b3f02122dd45d280b11bca3bdc52f4af997420e0429b8b5b067211d43e08119171e2cfc0589267172227ee7ae821b13e514de19c84750f8204645c789fb031a14da4fdc10916ea2e9408c8b8f07022cfc0588a81160e2b1c4fd447582322e3c1c08b3f02122dd40588a81160e2b1c23a8ba513f71be47088f89226a2e524fcc6d11f0111d619c84750f9204645c780fd0a6f2e5428d8d3d173111d65cd8381167e04245ba8119171e0e9c19c8b5b00aa3a3c1e68abd13f611d45d089f915f2347429b49fb82322e3c1c08b3f02122dd45d289fb14ba2a045838ac7172259fc8c64af982322e3c1c08b3f0162191c3259463173127ee08c8b8f02122dd40589749174911d64a18381167e04645c783391742353c5c887c70c965b2c23a4119823221e45d08b9f1ae60e0459f810916ea0ce408c88a71afe2d6c1d5887b172e402c3e08d6b1ac22e647618b952912535457c89ce82330e040848339299a1f046b589fb078e359c08c49fb867253343e08d6b13f6499e3e08c3c9ad7191c6b549fba99a2e945c88ba1173216fc1c08b3f16b6012cb6483390f82042405881190c6a2c5465e84f10a5a269c71d8d6f13e611cc7e589faa49f2e6c5d09629114a21e495850b984224a02843c8a5210e2e621c0c3390c9e0e0485483c9114e3574a6643818672504c5ad810916ea0e4c76180b1171e42245d2838125aa3cc486b8b9aa1132e3c220887929b1421e43d96a882130ce408494131cfb5b0409141099cfa0ce40848ba10c8e422273ec33902122e947428e398f8227a63b492e3047608cc509447d864a27a46c2898923b236cc97f925308f927a63e08e7c8cfb10fc0e8846e821304241de8b8f0782000c1c78ba10a6f2cfc5cc81dd16b602c419c83251a7a2e5418f8b912d92012c7ae89f113f2242c70c88d5026a38e475d4109821219f419c88710c6a2e542b58b990dba14dca66467d86722af45c88ba102122e642df8b3f016219f45ad87c926ca18d45ca8e5d0dba27c466789e920b919f60848b3f04d20ce455e8b9117422e642df80b10cfa229ca6687c11ace381c23d8b9509e2397436e96648cfb0e7c3de8b990b7e0ce43b88a81158e2e3c7948d3d274e19f4843898682130ce43238d5d021221c2107d5b12166221411782b7041d42264528ccd25cd3bde10d8b9081633bdc0588b930d022a045838ac7211222944558ba51e522e3c85c8b752266034c9a492dd172e4bbc5ca50b99dee0ce40588b930c8e2aac85c917d8f824b8a85ccef702124222851c647262a178c55592310b020fca844c0b117263bdc3238339199a2e6c5d0940b067202c45c98ef70c8e33347424ef79dee2e82805c64b21453bde77b8ba5173221ec43c8b9f10364eaa77bcb990d0e4bec5cb4119972a2e647458339102e1e2c3c684f10486046223acb99067209a402a831f08e919f65cc88230dbe3bda058c5e701621c0c341937f058102c619c8b990cfa2e8405887c72d821944b6593650e4e2e945048f290d1a2e5c41a8b9529aa2a8e5c7833915022c1c5638fbf23b2158c99b8c51102e1e4c7e740b18cfa0ce45cc85e7172202c44559317077a5cc4a2d856b2d922e6c5518ba510f2108c5cf87411c292a8e5cc80b111560ce433e83bd0ad63a12058c33917322e840588aa317361f044788ba51e521a345cb887f258e2e7a551cba1154650145d04aa3974a1fd43468b9f13f721fc5cb40b186722e6433e80b12e6222949fe8ba50d1a533c5cb40b197222e3c19c8b990cfa2e845ad96c901621f04a7f8e07167e27ec5518e7da1b6353a551c33916b61f04a7f8b3f0096250465d852b09e21f924fdc33912c31f0488247639f9e314210dc3b1009636144fd900b1a9d02c65c78b990162042645294cc81632e6c5cc867d16b62e54b768b3f021e19f45518b950bce516c2658b992dda2cfc02583b102122e845408b07158e02c40c4896113a2086c6a7893b1bb6202c982876284372e545838ac72332086a551c69f0d164dfc5d249618096361471d8d4f1cfa45742dd821a8213042406b80b18bea02c4099467d867219f443bc7c1280d19f65ba8b9915022c1c563867d172a18ec4788ba50d1a2e5c6ee81051ada2e3c79483912d7a497233ec67d10ee19544b08b8f11562dd459f80df0ba6183c2f38ec3021e2dd41ca8b91067235fc5ad8aa31b0f012ca8392ea92c3)) (q (ReplayFast.packedGroup 6 0x18ac107c6f7140507c60a0863b041e3b6431586f703e2280c844420f9ac2083c31d92ce841f18ec4388d61014a050410791d3259a2ca403c94190b021f249188481112a099eaef92fc841f18ec4388d61014a050406595b10c062b643e485150f06144c35b90b30d72395c1e685612a6607a464e801709320acc44240a5828218ec0528d6110e2428c1e086b721661ae43eb81f1259a144c3c3860901320da4a52820e83e318ec76c862b0dee07b650195a509d21822052c63b0282029476c862b0dee1c6450192dc814b229431d931502820294439838f03da07c4340826711022422133c0b11e5252a41a296d92752387a0f8c5e316524b720f6c63b014a21cc9a9851503da178c96e84e906d202642c0905725f107b631d93531a1a21cc4528aab262a050435487190d6e42cc64e84e9038218241b383690132282c22c82b505ce2212052c63b028207b438f86090c0656c435b90590c762aac64e81c121662294433931500ae282c050809f08b207c43eb8519046a00841338295284e20fc05287f283e342cc45285130f0e026415a820e83db229431d931502824b34259807b0d6e160496e95a9013207b437a86f70a321f2419d95df08ae4df444241ed8c762aac98a8c9d03e24c0a0a0c63b028234941e1967503da4dd49fb80f90e521c6435b941d259a480a0f6c1412cea18ec69288a5078612bc03783d30ea65a0ca7f81ed00b2228405894a90e76150416f8233047655fc03e855d0ac6205c40e90bf0fe62dac1f782a12aa10b7e03784af028218ec69288a507a653fc0f688a11e5252a439d82df07860db216fc42f04761db416f857d1a8a1fca450d4ff0c76349445288a100dd0f4e0a0863b1a4a22941e98881016a0f4c2cfc88115c10f4e05883d30c76050469288a5078659d43eb84af00de5b642cf863b2835167e21d872287a70504b3a863b1a4a22941e184af00de5b5c3e48059114a0f4c1cc83ed84022da21e9c7c901622294037863b07a6520c60a9063130e3b842cf43d387a60c944038b7287a73ca4092860f0e060f4c1f783ed15ee2cdc2cf8ee1130e11bc6d9915b00ea36ba2cfd0d3020a15021e9c469130e26147708973100e2bdc59b834521a63f148858e5918b50506037813d02820f4c452968f261621f42cf8b830fea21e4a344e599b6641fa2cfca3f01610f4e257813d0282167c3e496d9200a11047b2839100de18ecb358629020a396477092c711020f4a802c141095e167c3e494a9027a0504257859f0f9201bc7948723900e3034ada889a8b3f04f4037859f25f518961028f648b3f04f4aef4141827a23c4ae795df25f601ba09ec06f0c765a0c2cf886d22424d4c09e81410e3242cc3148fa32afd050631d93531f4a03dc826413d8b3e18ec439806f2d0644849a98c410a2a348c09e886d11e235b402c96cd0ed20b74118833b224a4bd464d937d110a0504391862502a64dc4802819b07c9050631d862902821ce209ec63b0de237740a0813d0e724af4892cd010ecd44864788d6d2241167e31d968300de167c45288ab0f8244862d388a19102593c39dc7f7182e271c5da45a7816252dc10294cb0b4d15062a086288b3f18ecb4191250b3e18a436887c1271a1f0444088a08b3f18ec438814127561b44890873b0b3e3b629d5d1250f824e0a9c6c0b1040a43fa9bfc69311c53cd62ed8f34a6df09349c68ee69a47366c2e649919a4626429a8c393073e2cf298dd33d0146027c98d533da1c6522299bc2431eb52a4e3468a92a2075cc4881531bae0e5c2a987cb4901be2f4a982c34501614bf6a4f92fb816256e4a5b52e7840a2dda372ca5d20462382086c5db0dca043430d52b18a16152a810c3bf2bb511162229020a5031a746ba4f6b8dea3daa927c4452d113e167c2888aa40f20147f68a6d23f22902813c693204d1d468598750a397316c8cec8830161465644484688a070394281518d8e064272844c6b71f490ab634682aca10f42740584427868e109a80ec62b0c4e046c2d44f319cca226277bc6ed26a13a3e1a283a1082d391652e8dbd10be22745fe86d71811070672281c100393916a1481c102e935ce31892e89ae329146db8a47137a176c633920700164672553ce29105e2a9a655c07503c5318e3e28d4095f3216c6b88ea290ef0e5c19e910a908f0cf41cb8407203a35d223ec44116690e06374844511390ce61ff866a83b31d6c98d410981be211a058c33910ee11f40588af91ab502c60848b9307022cfc0ec8b9529aa516c05883390ee22c1c5638b751d86037c1ca8e37137e272462e8db71222258c94491b51c8a04cc6318c8703f223bc1368a2695f30e040ec94d5172a11f40848b93114e22ac5d28b992396273473a8e8483b311f41c0833903b2257e31f91870a1e22ac1518055078e0f420ecc1d9173611f41c08b3f02122e4c5c8895f16ea29c45ad83c704c253324afcba1229258a20ecc47d07022e8419c8d6d17322a8c5c885bf03b22e948a48d990dfe257a0ecc47d03b20e046b68b99167e2e840848b930ed2084411c8b751d860e544fb930f172d076623e8d6d17322e8419c838115462e442df8b3f08ba02c45408b0716b61bfcb64804b12be0d3c70387e509e214b44d38e3b1ade27cc406888b0e2a076492c495f867204243b4821107022cfc5c88b5b00965b245c98b752d9a) (ReplayFast.packedGroup 6 0x461c48489f521de3d4a184c2770e061174459881b1846538400a973123ba2ad4b4e8d611a7a2faa13bc87b1a66005413b851b235a1b5c1848e2b230109de43d801504ee3474184881b2cb109de43d8d330612206c13b88a5235a1b5ca374277a52621ec699969d0612460440d827722ae2faa13bd4e1002a21b4184918110f634cc40d863b230e46b4b5686d70d0609dc8c1818d13f62db2184c87b1a66206ca708015114e09848a48d7f071e0f248ee8b6d25260cf4184969d119e2fac6b6895f235a5b3c4fb90d72305233e2ea86e31b5d0c2600a88a729c209841e48d7f10f634cc28d8d6120d62fac2ed8dae802b233c18480151aa6460445390a912764a4c646493ba9c20c2400a88cf1aa6460443d8d330f9235a440d893b17d61b8c5f588a7215236be43e96a29277233c6a991810612005449d94e09ad353841848015119e21ec69987c70f821f245b78daf235a1b5cba14d5386120054467887b1a6653843e387c10f92354c40d8c8d16de35a46d7c0a510fa2fb40588d8d8dc657b26b4c45d119e21ec69991ad0dae54122b4c56914d5354ea708309002a233c43d8d330f821f1c6a98c05014a2fac371887d20ee02c26a9c8cf10f65952184c8cf10f634cca7087c10f8e17542ed969d06122fac0529659127718d43e484fd10fa51a2184c8cf10f634cc2ea969d0bb6215442894e10f8e5ab43e091830f921e5c40d882d10562bbc5548b2f191a2dbc5f6804b0c6a354c8ee821d07563c0449d896704fe2a5c12283089aa7233c43d8d3329c21f1c3e085d52d3a176c5f680a5235a1b5c31a887d016213f492a4d3397f6206c5fc4015802a233c43e9304802b5a74a7087c123061f1c467887b1b1a47746998015183e2bac5528b2b17f22f245a884cb1aa6343c4e9880b0bea1d0c3a280d7118217c406e868b11c5354ea7087c916da1f1c5e48d3316a2012c3e091830996307c3cb89a71ad10056b4e94e10f82460c3e387c9119e21ec3cb881b0e822aa45978c8d17f62dbc5e589d30096132c4d388010ffe4384ae180150d1e4aea699c8cf10fa02c443d806f10362fe46a991811a6622944c691ac9a6701bca7087c710362f24467887b17f21f048c196ed1dfa46b4699942e9aa753843e3806f10362f24467887b17f204943e09183114e41cc6a991889b1b5a74a7087c10f8e1f241a78d8d1b5e206ca7087c928d136be43e88ce9b1b01bcb584d53a35a34ce87790e8803300645e5415381da054a467c19129c11b4e3698129119d349632393149a072eb43438bba99930f0c327916b2bb5289632395a910e525deadb8c1c8dff29346448c5b144918863e086fe81ff0fd49d040359a82457c6a087c10dfe2424321862105c6169444180b11a0219fc0ae80ff006a33244bb9118999302c44458fb507ce531ca7449778c8635041718a5d1352332201ac0b116de3234603949f073e00d45db83bd06de0f9c4bb888a9993221c3fb942716da43bc5e48b510f823cf264cd31113e12ca62df8fca9213221c31a863b28f257ec31d863512112a1e44394792bf6242643f8dfe9143101416b9236907f1bd400b478788460c141b647838a3a23b23bec38111d6358c7b94777965e2aa4577914124b90a46058833f069e2edc5978aa915de32341c7843b2bc649741488bdd1dc22a1c4f1812717da0a2c72647298c6a1f043e680ca8e3f0dc411d8d8d06dd153e07280091f3112be5d58d53175a1b8c70888812a0910be35f84290d7e08ec1b986bf047618043b641f5999219040fa43d39992190428781f59a161f0c08d86270b5e4f5a086cb5906ce2e2c0fa8b850f522cf45bb966128f6291462e8fb316ea04344418b7e821b29146db8c5d16ee2e2c1268b0314fa0f4c5be810f0bb625f4086877687a72ddc7188b8b149a32245228c5d07a604143d4824d29620e144298d030ef90f4e12694b1071507d61b38b8b167a2ddcb308b59160629f456184af07a607d45c6842f148e29446878d6f137a235436d8b7d29624b9464c8e2b1dbe0e046d98c59270a1b445c0871f020a0e1c1c58855069209244728c51123231b445e81650d22153c33a471f960629f45618dc516f22a4c6998b7a8db729146db82e7821e29aa0fac3d3167a2ddc0fa8b7d1cf25b6a0facb7706ce2e2c5c48b590f760f4c2578b3d2cc22c0c56194b105ce4b9438f8817104a208c5c08729149a29446c288d5113a0e04368809112621b6c5bc804b1a9e07d475d822504861d4c3ed878c8db7143c6e286db0f291ca67578ee316f2342c5c1471f9dbe2dda1e9cb3d06ce2e2c4b78a5107a512be5bf84af05cd0d9e17383670a832dfc257c87f23b90d9e5bb83cd21fe2d64b3084af17122df476f8366895f2cf42578b7b16ee52c469e8b8125de191c5bf8d5d171221fc7aa44af96ee12bc5bc810f0096174ca5892ef16fe220c0588e8712d625b46c289bb0c3a226c27888170f2a1e2c12187971d762e22257c7c710e618fc328941489031f5c439442f967a0f4e7698b7686cf2e0431d8d5d10e22e0c4528ecc85cf52c444d42df97f6323486f8b88852b203c51e41f1a2762fea052c1410c7602940f882950e321adc35d8c9d240625d495f8608852b02940f888a50282178c96e8295096613a403c8e572a661c1c63e93cf05be162ca1342df814a07c44528266852b050496e863b1db2))) (q (q (ReplayFast.packedGroup 6 0xd40db8bed0062309c43d8d330dc6176c646810f0c3627544b78015037e301c452886f03a70e3c8699744837f00d40db8bed0062309c43d8d330dc6176c646810f0c36273468780151a7a0b7c8a49180836f00d40188c2710f634cc00a88f1235a1b5c0df81b703a647748a4887d24aa02c20dbd4e1002a205c70180350062309c00a94e111e246b443d8d33037e5a7436b9745191a2dbc1cf88f100de0d1492a9149036e435c92341bf806a00c4613887b1a66005447891ad0dae35844539504806300c4b4e8035191a06fc8ee80df183e0cf413788831a6617548bb87df135909be646833d110e02c4b7f80ff089225743f141cd937e36dc53541bf910e00d460f806f29c2005440b8ae11eb6090c0df9181228207344418d3311be58c4ac28f2f06ca30b4186830f07ca3b7c44e83cf180e1b4497641cd991a0e6c8a080b12d8a0d141f78ee10fc506fe40b94e1002a2b847ad8243006a00c4646806f2bfe0ef48d68e071a0a2dbc12f839f013e0c1c187819509260f9c20694c3016229741a284491dc20e120a7cc1f0e8201bc058935d2bfe56aa081cd6f0cd500c600a80312302053c1de8873006a35ac0819445110e4ef4206836f0bfe5b1a0a7c035191a0054a708031230235ac8d6810317da511460f8b2f15522bbc8ee88170dca0e540878ee1199e4a246df861e82070054a708031230235ac8d68887006a307c415882d191a01bc5978aa915de359c31a95d5071e0ef45b7895f23ba1b9419e96ad12ba3b8480f8a9711c223ac5308d6f13ea387c44b91091c92101487d4031910e00d403794e1002a117401891dd020621b4459814f17da4b044f480a4829f00d422e9141191a043c0a792ef1a65053e441888708ba538400a810310da22ccad88035006247748a08873071e307c05883ef21a63b843fe8987230611ac6d385a5098613940e686d12455040e01a86350c8e2fb469e91ac80631174443803500de00541a780310c6a191c55b88b311060a444374031806a32341d383ff08ba307c4168b2f15522bbca708771020609a48a0913324ba0c6406d895d0062095449a973a8207117401a801510e60d3c03783cc806b005440d8277184600d4081969d0e62193c43683c91166201c13791828207206c13b94e1037e2fac081814f1aba509a0a7c81b04ee308c0a781bf17d600d40818295069e51a44418d330d1a2db41e49181297e249a14ac0152bca4772137c035002a43548c0881b04ee308c5958aa515d6538440b94ff1eb6477412194bf063106fe40d814f16da179c01a812504ee308ca7080152cea190c8ee826f23020f246ae8472829f00d400a83cb1a3600d440d827717d6040cb4194268207179c01a881b04ee308c00a86570caa5ab48d695830b7e201c72e8475230500d640d8277184653840a7803516da4ff42394035802a206c01a8c05029e57fc8c092930762040cb4e827718462cac5528aeb10462094a5f81bf1dc20c244c28d6f1e262034a3782950dd2042c5fc90d323390c2600a881b006a30140a795ff23022094411827718464a4ca5f83b1064a19f49298323061106fe1d88325130e3f3c33e8c50829f040cb4e881b006a301494982771846208c41291dd037e1a345fc88830162558c0a79181284e22ac6be9468829f0cfc1d382071bd226140a741bf82065a7494991dd01be206c13b8c23002a14941d581bf230219e41ff880714ba48fc8c189c310aa44142fb41bf903600d4602827729c222ac49e881b006a301494991dd0a4a0eac13481032d3a09dc61194e1102e194431d8beb037e469c71b90c7137e13c47c8452582065a7494980df103600d4602827718465384292933f230222ac2b584728a4b206c5b6827718462cac5528aeb078e44cc8c04473900e460a081c015103600d4602864710e635ac8c081032525053e422880d101e260492981d11479040e40d82771846538400a881715c2210c42090c71e7e457c2788f5b0ed25ab425d828704222db46a7804b0a5100d640d82770e0600d40a789f113de270c4d48d6f0206206c13b8c2329c2205c57088431082457c8638f3f097613c429296ac8207308cac18103110611ca0a7c81b04ee308c01a91dd25261c0c4118825029e5a74ac180df22d20cf41ca923f080e1014184c80d1479053e01a929304ee053ca1391dd10362db41d594e1102e431c93384f11eb65ab487782430f7a012c29689af1286503a0a7d29306124604381881b04ee308c5958aa515d6208c41294e1002a0f1caf88abd17d65ab436e880f116100d6949881b04ee308c00a814f21de00d45b6893b1f962fe468294509277206c9498309230200540a7803516da1c0c4f88ccf127657c45f586dd139e4ef45fc8cff28a124ee40d8b2b104a2bac411827718464a4c1849181002a053c1de803516da408c47589ef1ade21cc1a78703154a5a74ac1865b25423ce4058414f802a0c248c083bd10e61c0c40d82770c7e192c5f59583119e27c44e19571029d233e4218e5c806b09a400a9293061246041de8873103609dc6118b2b154a2bac41188252d5a43bc3de804b119e38ec40789f311623f2c36e8bf917d6359c381881b04ee308c32d8883100e00d40cb48cf903643bcb56801529c2205c7fe852c86131c0c40d82771846538400a845d11660c245b6886d297e34f49d38beb1316) (ReplayFast.packedGroup 6 0x2c5a4d6c0d32e460d824a5c39700da2c4c6f48cad188a084425d84e30ed21e5c42e8a4d1c763e32036cd6f1e5a37a434b868d163e2c6c4a58b331a8226b406f8afb0caa01b45919683040901b6403806c935b3504041808100fe017c055805b00ba0fd419f835d06c20e3c07f8afb0caa3574518821d15fe1f2486a8a7b1615252e6f483f5067e252c2f58f2a9297252c57f833f07ea1a3458d8de91a1e274c4d680d906c208443ac8b2318c6470a4d6c33f13a6020403f805b12e626b448b894902ce1974a8549ad867e274c02e8de907ea24bc4c583971f3d262e3ac8cb492971a34040807f00b625cc6f483f5067e0eb4224835d288e38cc06c85eb02ce274c48c894b0cb918161d583f5067e0d740698cad042249348c78ac91c9e09a41a790bb2412247c5698ae3231a18144308eb30f2e341c567460595be021401d803f075629345278e3b1ba604d44c58acf09c6078c322860493171efc29544a5894a467a38fc6931ae91b3603d80770d9906be636856d0aee06bc2fb45fb8c0217ec38f4981848a0e224bfc7c31a810d2e3a2834b125124f64988222809f08743dd83ad1016239c471897f11ba013c205493b8306061c09b48df96ca2dfc0068b968ec7200c90345a585ca066c03e44af9f7a21fc00a414f8522098c2d287c72d824b042578c110aa6220c43f814e895f237c00a887f11be208c41288170b4a098cb6092c105221f1c2578763124f5aec3c9d1f317e11d8e7ea937b14123efc3b186e3100e53e23b1cadb1b1e2b743c98a9516361d8a46fc5a52d824b04148859d9f7a22642ce889a8e6338045a68eab17cd169614882630b4a5b6483b80b10e4f367444080148b4b098c7eb82912db235042d28aef15522cbc5b78c11191a2fec6138c1910260ec437486e70d1a20446d888eb1c9245040eb84031f09169613185a515d2098c14889c72db116960a282918522194498a44919c021b8c8d14291877a098c14887c71a8216947eb8ad109121b24712872715de2aa45978b6f182232345fd8c191026175439f88111d7e27bc50791690922092c9ce8c6e8e4f201c380ce1b18191b26a1a8ad08b4b0ef44538a01037a0656211878706da065404f93c48a1b2204a7e429185220ef4776850c8a67227418ac44901610a461319149284d098e3e683150d920a441de904b0a66098c19d906b25590cee328872684c70c5414883bd0f9a381c13186c9067514ce3e68291062a0ef470382630d92350419dcd5d0fca14ccb634291862a1c0413186c90522015418a833b0b4a32a400a906b11310cee13186c906762f845ff8c1d0baa1cc219dc263062a0cec45586c91fba50b400a889911be249c5f985d504ed249e36b913a91bf2fec36b8c068677098c364829105460cec7a882050162219469d8015067a551446f8b6317d22c645f548df867a350c81b8b6516322fe2432cc8d17ba2fec61f8bec8e632dcc6138b8d2942308a380cd4111061c0405846c9862a1b2428dc7cd1c0e1da43b3823b09c2135c210851b00f91b26364831506121c0684e82df18691b26440854da51602c219dcbff184e2fc454d8c22862b040418a8367040a02c4441888104c6040418a83cd2c660cea080c101002a472c2a6465798b602c22d3cb53176e39e45f6454d82020054131831500aa15342d2964f0e76450444d45a58f9a43022a6c101002a098c2a68bff206e2fc22a6c5530202153489d86e326d116764ec8d8e8aa7450446f454d820254122a5cbf90d1a2f6a19dc8b3054641aca824101862a015419d81012ac2143643f907d061104063e68e070f9a220418a80550ca2152c19d96330fca1424287850d1b3e29641b9854d047601f40808017106e0c349c7454dacfa048404f825f1fa23dfa2a5c5cb09c2153225ad03317a10cee440831504c61f343b384b509c2350402a80b106763ca422b85530fe64e3c2ce854b0ca218fc83590768aa7205c75344b59a8212d4440833b1fa21fca19dc0b11a820a84a548f2908ae0fbc19d959b17ba2fec081896688af461444d433b87de55448b28b6a862b57ac18a8ab9071e098c148806f06763d6c1218881016252dc10292e729962d641928ab31b823ec219dc2630522205c4408e5301610c56131829100de22042d3426390fa098a161cb6f16a657b45f642a38f9a3562131c263016242743e68a8e84c721ec3e687690f9a3fac43e87cd2c8e21e411982c3292e10acaf580ef298e0cec54784571e52098c9b088de84c701543e6863f0546558428582630d920c5400b8f15207d14a60db89408a4b03e438f449d893a02c228dc0ef298d0c0e1818492893b0fd491f4473877a22ca0f6c635240618ac0e481ec861f09ec5074309910202c216fc8ab21390a56051809f0e010a4614a82df24ca01bc00a87f705210b7e32b8bff1a82220cb6095cd296d0a5614a87030dae21941849456852b01bc14a87f705bd0c2603792650e750b7e00a87cd18164354b244295802a1f3460290d5052352fc44d42778aa6300a0f9c8ab1af906f645383bd0846125424e81bd22e607ca137c9610be1074e10d896a837f44ec5ff41b78762012c3de81dd0b7e374c65d89f5026e45747ae80d31ce100d61e48d1a802b005401a8c8d0062309c43d8d33036e2fb408786e30bb6186c4ea896f037e5a7428d91ad1a7a46040e98260837f)) (q (ReplayFast.packedGroup 6 0xfd41b08d6f111606242bc80291f3e03fc03689d304ea0ebc06a8af3260e304a13ac33f15c21f746f483f506c23e7c07f834f04ea529c60942759ade0fd444581890af200a40368973067e204c90888c911ce246447f894d0a9e550c346893c818f03fc03689731bd235bc1fa833f11161fdc4078579018e179c22586650d260bd47cf83610052034c63688c911ce23fc4a6854f075e2bcc833860517de4cb413a92ee85eb112c4b98d6f07ea1fdc407888b0af201b4349802b11ce253417a866912620cfc4e9800d1315112e06385e71ade0fd44458579101e01b46f4834f08961974015894504d20eb484e86850e061a8a4a2c44b0cba35bc40383f51116203c3fb89731291112e1ea834f1ade03fc40383f51116031c2f38579101e1fdc03689731bd20cfc5568bfd182652f4631876904223e7c1b081891192239c47f894d13b1031e6b7806d01fe2b245568bdf26c625144898ea313ba0fd444589731bd20cfc00680c708960d82564c9dd1ade201c40783f50fee222c4b9865d001a2526063817f2a160bd40fd8e731291031e0158d6f100e0fd44458579101e1fdc0368973067e23244738ab7123224c44a689d304460bd406381fb2a9124f66b78ea307ea222c4b9833f0bd603644e98167035a24f232ecd6f07ea222c2bc880f0fee01b44b98de9067e3e7c1b083af0052062446488e7123223fc4a6854f089717ac06c89d3127a112c226865d2e5124f6a238e33127a19724eecd6f07ea03fc4458579101e1fdc03689731bd20cfc332866b0d26445c5468ad31192239c47188ff129a00341ee8f9f06c20ebc2a743dd9ade0fd444586930af201b44b9833f1592277217ac3f5067e0f74a8582f52109277655b89d28c0b1a0496e911682bf35bc2f3880507ea1ff444586810af21c0c0368de9067e336c656835d0d0a277435180d32e7612ec88a8607125e19240af800500722aec302822282bf15e4036897307ea0cfc0af8ac913a5057e3a7880502bd30fe5eb868d17e92c665798aad18a5057e4b991150fce057a564c6690bc207eca854ab98b7e40aa0afc15f07c12ade16b93d11315050e1e3904681ff050c55b88ab01fe191c43883c704092ade07f81430c8e0e946f48bb7100e2ec455b838f208e081255bc34f195a08443b487cf25cd2a3e1a79351246926b6224924a828701b44b98de91ade0fd444585790286201c40987fd180e32345548ceb0d3a239c464894d12323f142248395288e32b48c79085127b022c0b341439ade221c1fa888b074a050c5d78bb7127a340a0a1cd6f07ea221c445857901fe179c0368de9067e050c4d68c0315323004603880f010e1f3caea876917ca08441b0818923621a8a4d6c1431ade0fd444380ff19d62a3c04387cf2baa348443f80ff1ade0fd4443888b0d0233ac04387cf2baa348419f8de9135a181c327876904223e7c1ca9044951f3034500d5b507aa54a20a1c88701fe050c5008a3f010e575470e8be694030fd46f487c10ed208447cf8a01072a3232500c0ff07ea37a46b787c10ed208447cf833f06c200a4445869d0af2179c03689730fee203c95088c9128a23fc4ecc3950a9d050e6f483f518021f043b48a1d04222d2c1ca8f9e81ff35bc0a180ff13b2075460389f78fee47c24ecc0ff02862f546b783f510fe530a474c39501c903fe4ec81431a8222ac07f88e917ae32a46bf87c11ada4c6a474cfc701ff27640a18d4101fe201c6f488e911560cfc1fa886f0f9232349268b6e81ff276445581431a8237a4474856b069e03fc3e4962481ff22ac2b590d501fe2d32474c3f5067e0e3c1e383c9195a0d74474821101be3cbc5a649d982860e945db893d8fee571a0a1c3a51ade221c0a18f1d1e59050e6b78a0113b237a41fa8143050a24f41c783c7195a08444748f2f151d23a61fa833f06ba32b41a78ac911d2544a49ec9d9028622ac1fa856b151e201c5ee893d15522bbc4fb4a8f9ade19ac5eb4285915632920a1c8ab1bd20a141e4856b02850a165e983f5067e2d24987924d06ba2d941c7828493b3276487a4a5981fe2d22500c88709123cb24ecc9d9074a35bc1fa834f07aa28045d48bd7110e222ca3581f3091128066b783f50cd527664ec8aa117b22b9c5fb96eb13ef1ff4408881300da25cc6f483f5067e426490887430eb2057caa191e31d61276619f88070e7e274c5fd893d8baa2f723aec8730c0e0e3c80443a59ade37944b9843b1c6605fc2bc9447067e492c0368de907ea0e9401480bd11ce238c7248931129a23f4489875d13b2201c49e8f9f074e03947ab85eb02ce022c32e89d2927b07ec49e822293b32f741038c8c927b37940bf834f07aa09a4a4f87f7210a022c41281670cce36a23aecd6f1bca15e44b9843b1c6605fc19f924b00da0fd46f49447074a00a447188fd11ce24c472480bd01a61a042f38fa501ca0e9c65681fb001a088c4c5880715de5bec5f643a586ba0d841d283a7005607ec64688e7100e24f2036cb2f00da2c4c3ae8b331bd2201c59189d9195a0844add876893b30e4c1ca8aff2dba2bea3aecde907ea0cfc3ae80d31e55252e4038b2e8ebb017c02d80810106017403f894b146201b45898de91ade0fd444586810c0e182c25d8397195a217c4ec875d149a2c7c71d86451f192766656885f0eba29345278e3b13ea3e3485086330dba) (ReplayFast.packedGroup 6 0x2cdc59787a504d202b4057853902462bec6778b170c6a13f458581b71466213c4a5c879002914e6581853915f60eac4a5453995922c3c03f808100ba020c02d805f02022b5459787a513ba2c5c29c956693bb01fc040805d0106016c02f810115aa252459b8b2f287a27724a5cac9161e01fc040805d0106016c02f810115aa2cbc3d280a901562bec6778b170c6a032c4a58707135e04148f44ac984d227645918a35a19e098a509c6d72559276603f808100ba020c02d805f02022b54597881d0f4a497c5168a111dd125264a48b17165e040403f808100ba020c02d805f15aa207481b89ac929325245818b2f00fe020402e808300b6017c0808ad513b24c5c4eec9c716152766597807f01020174041805b00be040456a87a5015e2c7c40e925f146627d47e589ad9a822c6a4a4cb2f00fe020402e808300b6017c0808ad50f4a02b40578949145a48024a4cb2f00fe020402e808300b6017c0808ad50f4a25224a5cf8d2812559a4a4ce19128920861ff8820928b01fc040805d0106016c02f810115aa02b405483932a7d146e05680a92a7d0f863fb8a3c84fb216c34185d51bf10406080805d00be01fc040808300b609f4518805d0106017c040805b00fe28f43fa8b2e84fb0f841088101015a02a40578945161e146c59987c1165e00543de894904fa090c3c884f125be497a28dc945161e1efc1f082110a35252651a925e928b0f841088269165e3cfc1318b330f76146e42d8a4d1b0a0e848d4444b8dc62c6a1f0c3e11606146c59983ad00ba020c02f808100b601fc0808a3d08961e5c59789450f8621745268e3b23263e32225cb2f075a0174041805f0102016c03f8101147a112c4a2c083010201fc02f805b00ba1fd4518451b80ba020c02f808100b601fc080851a927b2c1c3f3c88316350f8608083e116660174041805f0102016c03f851b947a2cbc3fa8f2f16450f8628d83e1166d19a621788948a371f9c28d80d300ba020c02f808100b601fc05480ab0cd228c47408a4f14a2374c46a813715f624f41b683bb122e2c2a49ec3e70846208458547e7871e0ecc1b68423161519a642f8a4d1c761db43b484bb0f2e1f0c7c6451b8a362bec1db83e1166e4d141b98b0b07ce10a42158821130e36f48b188631d5e2c8c3cb96a5161d0f8608083e08a37146c58583b310be294446a92d91041146e1dd837087c30174041805f0102016c03f8a3d0fee2cba080c879166e0f843f381010cd2146c59980ad0152216c5268f4d1b0a24243c6824307420a02484c0ad015e205c4278b2e8a370ef4aff8873165e1a144f889a9100e2c8c28d915f09763e32342cb1f2a7655a436e8909162d19a608087e707c219a459995ff127919a63dd8b2e82032c2c0808b330766217c52888d5122d112e86d8684820321e459b8083010201fc02f805b00ba2cbc489810110f22cdc3f383e1165e2c7c58582690cd22c3c02c89451626332457d89fb0d0e112a4a2c26907c221e459b87e7020219a45878b2f163e2c2c34b89fb2ad22bec4f796751cea2c5a334c669163d24f643c8b370fce0f845978b1f04d21ec43de8b23161e19a6b6080552ac22c5c79f8b130d2e11d4ab441018fce2c2c1f08269165e24f433487b10f7a2c8c58781010ca2130a49ec38f076221cc32a8afa8cd32cbc5858669122f1104aaa4913900e28c2474c881160d1f9e58182691102081458346858f762b3467291a88cd30f8405680a9130e262470c8f4d050234d492f465d929628c2302c87d160d0f8602e805f00fe0204041805b07c228c4597854f90f2201c59b444b90fe2c6a1f0c7c10f862c3c3cb83e1166602a40578861149a361471d91a9229614ba1f0c7c107422cca1eecadb206e2b5a1abc6eb0dce2f8a17ac2ef064d0b365ff901b17e109d600283ad1d05004e009870e842f01f48598dc283ab229443741678ece1da4272822d046e284c03e415f91665cc2060c6391069001600280ff018e3092002cd6f07ea03040638de9067e0d3c577800d04ea057c60381671d4600141ab951e82cf031c1a78d6f07ea222c2bc80c105ae00ac0368de9067e1a8c0c4951e82bf031c0068aef04ea0f541a7949f1ade0fd4445857901820b5c0af8125005601b44b98de9067e075481488c911ce23fc4a681670ffa153ca8f416797f608446088c630ed1057e060802b018e03fc03689731bd235bc1fa833f184a2bbc5a9800d111609d41d78b11203e463c16b85791192238c351815f123224bc3fe8223267652320afcd6f07ea222c2bc80c105ae00ac063806d12e637a419f83af203e232447386a3264e24644a682172a864cec0b34005867e01b4060802b1ade0fd44458579156e274c16b88e7129a1c0c4b98de906ba17ac35182750cd20014569815f2a8509d60608d6f05ae0fd44458579005601b41ee937e82a305440aa865300b1030603680c71ade0fd444585791bd20cfc1b0802904ea1d4c0c482cd264e03044b989d308921f9ca2342cd867e25cc4d640c19bd20cfc1fa83611ade222c0c48f9f00da25cc2f580c105ea0b3492583e1035a19a40b3891711fa23a217ac0c10bd606242bc8029119223fc47442759bd20cfc1fa83611ade222c0c480291f3e09d42f580c111d235bc1fa888b0af201b44b9833f11f223fc48988c9059a492c1f0844d0cd2059a13acde9067e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c4c1d28b1b11062c1c1fa84491672387457d90d5163d0e960af8b1703aa2c2c09b8b3702022bfc0368b330f9202bc34686e31d4a2bec86a8b1f1d3e22644f88817199e3ff480d41d582be2c5c09b8b3700da2ccc055844107224f644c283a5160e4bbc3f3415f826e2cdc0808aff00da2ccc3e4815f163e18ec6868b03067a075458994131ad60b445978b0b10420a2c3fb8881165507560368b3302022bfc0af8b1f0c761f246868b03026e2cdc05581d50d1a2c6c6ee8883020a35b47948b0b08970e44b6841d580da2ccc0808aff0f92057c58f863b1a1a2c0c09b8b371ada5264585933f15f5057e09b8b3702022bfc0368b330f921c0c0af8b0b078e359c58981d50d0a190c4f88afb12ba2cbc4038b231a0a1da47cd8b0283ab04dc59b806d1666040457f815f1616020c040807f00be016c02e81430cb9057e09b8b3702022bfc0368b330f9202ac0af8d0d16060cf4220839110420ffc4c38f8512ba1a0434b875d1625057e22e8703166e01b4599810115fe190c31a8afb1626057c55a8b02826f040457f806d16661f240568083010201fc02f80ab00b60174597813703aa098458f8b0b08962c4c43e8b070876369458b818d1fb652645188b0f15f6132c3d7839b1f1a4c4c237444b96162c7c0808aff00da2ccc3e495f11a7a2c5a09bc10115fe01b459980ad015202ac1c783c107960f1c5818afb1616110419e846f130e242c770883b162e03f4b3c8b1280db017402f807f0102020c02d81370a36020c040807f00be016c02e8b2f00da2b543d08c47149a3d3440e925e80db2cbc0368b0f0f72146c0808aff10ba293471d87c5220a3e32036c10115fe4ff4581851b015202ac79f8b1300da2bec63280df1bad01b60808aff27fa2c0c19e806d0486146c1e98b171466277458f8a4514a2317446a8389020a34245858fb11042325c583406d82022bfc041808100fe017c02d805d164e01b43e28137965e28c4474881b0a9e2caa036c5b909322c5c2758b1f026e2bec31e8917164e040457f93530c1a291c2258b23215a14e440b8d05166e2c0c0368b071102226c44c84350da23eb411685ac88971834593878d08962c3c3d98a4d1e9a2422306c44b161e146c41e885c89332c9c2258b0f0a36040457f80a9015e24f209bcb2708962c3c28d810115fe02a405580af026e2c4c4ec885e826f112c5878917164e16e458b84eb163e146c05480ab015e18c44a48a4d149e38ec6e98137026a034c082862b1a7218a427885150dee11242938017160e12ec24c860c9293146c4a4491788962c3c28d8b0b18c62bec48b894998ca218c4a48b02922f294446a891693b327645268a4f164638ec6e993d5026e13c406f852727fe2c0a631cb270b7213ac58f844b161e146c0808aff015202bc631893d9626276442f8b23149a4f5471d84f11279318e58b84410c7a146c0808aff015a02ac23789871dc234e40829577036e2c0a629c0051c3d245e28d8916964f01fc040805d0106016c02f8ad5165e112c6318b0e8b73112c587860f0a3602a4041808100fe017c02d80af00ba16e451887b310be293471d95670a5a13c4597912911d116e62258b0f0a3602a4057885f149a38ec2dc893d8a5a20f63dc8b2e8b73040457f84f109f64f5459345398c924142275ca3308962c3c28d810115fe02a4057885f0b72293452786d11c76374c2758b230a7213c429687a7164e42b440b8c5b0dae24f229cc44b161e16e4368851b10be293471d8a4f1ba613ac59180af015627d438a868102022bfc041808100fe017c02d805d27aa2b543d38f8d097614e458986830d2e2c6c43d8b368a732c5c28d80a90156189c31b860b1ec22bea275cb1708962c3c28d80a9015602bc3d989d90a5a2c4c27886270c6e14e4317444b995a112c050809f107a2cbc656881711d22c8c62984eb164d23a628d87ad188633b492f44eb8a36040457f887927fa2cdc581885f148e0014474444b995a040457f8c53164e1f2c2258b2b106e13aa225cb2f18a62c9c28d810115fe1fd459193d5198e13c458b87f71e7e2cdc589887b08961dd2656c10115fe314c59387cb0f19314e28d80ad015e2cbc3d08c52992f21f459b4c6f800a34a23a8c053078a07bc6848f470392071c3a883332b01318e28d80ad015e1e9c629c863149a20747a74c45881a562a564c0f7263d28ce36e85b98a3616e24eec51b10bd276628d80a9015e132c3d996f510c125260808aff0f2e1ecc6828b228a370e5c1d1839d16062bec585810115fe2cbc041808100fe017c02d805d0a36206c40e8b2b164e21e459b8945a7fa244a28dc10115fe010c58787b9015a02bc4278e2f145906de07c939b046a4efa080c1b7166601fc040805d0106016c02f810115aa1ea442d81b716660e845268d8500fe020402e808300b6017c0808ad5036e2ccc3d4851a8a730414b8241b792922cdc0db8b130202350458d85d500fe020402e808300b6017c56a8b2f10fa2c1c43c94d3147906de03f808100ba020c02d805f02022b544a48b37165e1e940db8b1f103a14e443c8d25147a2c0c1268945192e519229cc949166e06dc58f88a50202191c43d8b1b00fe020402e808300b6017c56a8b2f103a1ae4564903713b22c5c591814121464d520dbc949166e4b145648b0f00fe020402e808300b6017c0808ad51292) (ReplayFast.packedGroup 6 0x9fa19cc24115ce1f0413c8af711e22b7c2578adb114e14e213cc4af15b60a741c7824115ce1f0413c8ac3067a292c4b3896d1ade37a46e989f507ba21b45778339159622ac1e48aa315be2ca456743399bca0ce4754868124322b4a3cfcedf15bd09e614e83c1157e09045738aef077a2b2c192838f007a00e401d8441071625ac6c290d704f112be14e879f077a12ba3cfc87b15ee0a741c78ac31496259c07f919c87bb0a741c7824115ce1f0401e8039007618ec31a864310d22b7c5698abb25d604d406f81dd1586356c565429d84822b9c01e803b20963574567863b15be0a7456d8883158e0f745618aef1e1225ac71d84eb13550f761208ae70f82359c14e8adb11062b1c68d8abb15a6037c19f803d007200ec1ca92ea853b09045738d5d0c762b7c3e08d1b1576359c569904b159e00e401d829d07ba27144e48e3b122213ac56180df072a04ca275c24115ce00e401f8aef0f7a16fc55f93ff0a4d0f7634185d504822b9c86f85f1158612ec76a8aef0f7a2afa14ec24115ce1f046b38ad31aba18ec56f86830baa346c55d904b007a00e414e89a7135e343c4a190df0be22b0c25d8ed50ed62afc108839f04fd0a7656f89ab15dd0906275829d07ba2b5c120890915c61e743cf8acf2cae2afa484c3dd15ae13ac14e82410f2e3584569803d007200ec151886f10da2b3c1c786430f562aec55f8e931586146e19e965c848300f401f82410e7e2b8c484851a8483545450b89431212242c120890b2a2a24245718a1712de285465d84eb053a0f7456b88e91fde2b3c1ee8ad709d60a7401c803f1225242ea8a890915c6285465d83dd15ae13ac14e8039007e2b0c485965707822b3c489cd6523ae2b4a485cac32a2a285c55f829d07ba2b5c2758efd157625bc4a1803d007200ec1cf89129213285c4b7894309d60a7401e8039007624245618e93157e242c489c27f04220e241c58345016241242208aca92170a741ee8ad709d63bf455d8e93073e2afa484ca1712de13ac14e8a4b071e0e4c7f08abe91d30e3c52544eb89d62bca41ec3a1157d208628e891b19ce26aa3f3ca4d123513ae2758aee8c0b1bdcb0a45b98d72543214ecaef053a2bcc3028a4d191216e2302c60515dd1a167f984208cbb110477d46198c66355a306c0d302662aea2d6c5ad10b9181614e8c3715e516e601e803f0f423a322d6ca450a9f3174525429d95de0a745718807103a2bdc453887d15963a9c56344f795ee201c577429d89ee2afc01e8039007e0a7456f88ab15de2b2c40e87a50efe285c4a183991d750a763b8854f053914e676f8aca89ef0f7456b877109ee047456144f787ba2b5c0c68af70f9e1dc427b8ad31a822b6c3468539159635b456f854f9e922bba29cc18d15ee00ec7c444f7831a2bdc3e7803b0c6a359c0a1838f14962b2c19e8f8912ce0ffc3408de90eb912665258ac287bb126430784f707b9146e3bf84f7903a2bba275c03d007e1e8440e8a0d0efd12663b88d40890f1b7401d803f0c3d0e9657b829f900e2b8a14ecd4115b509de30780c884832b8c01c84f7157d081e3e1850f1c06150c2d18cbc83b70d1cb2641af80b61b9c374885d148e35bc33582d90d1a26f462881af08063a8c0ed41af80b636b42ea89bd1a1e06ba0edc05b05b217547a18d2b0aee061c636934b03aa1ba43738c5083ab19c41eb889c839b09dc5c0415f80b636dc8b781110cf62274521837f259504de02d861918ea27343458d0f1bd2344a080cc2917e22f840418774815f2e4c5d2866b172d02b6b018b80815731dc08881cc8153110474a96ba810743b45f84081890e0a7414f8259048101fea2a8807187d01b602d901b139a343c6b7866b101a4cbc84a405f8d3e420202ec05b004e49fc028405b80b602a44d6405b965e01b458b807f01020174041805b00be02a48d88ad480db01b4599810115fe02ac0568b0b015e0f041e58b0315f604dc59b80fd1626037c53d8604826f040457f806d166602bc1e08b03067a0f2c57d838f015a2c2c1ff8821130e26144ae8d6f06ba081c0698b1324523e92057c06d1666040457f8083010201fc02f805b00ba02bc6b380fd0f9e197459b40af826e2c7c0568b0b015201b4599810115fe2c4c6a08b1b0d06057c58780af2ad22c8c4f889ef031a270c6b78b3722ee19ac6f280d307ce5944581415f80da2ccc0808fdb15fd04de09b806d166601fc040805d0106016c02f810115fe229431d8b37165e411c4894137815a2c2c0368b3300fe020402e808300b6017c054810115fe3fbc7f08d65161e28c45898d41163602bc7308b1e815f132c03f808100ba020c02d805f01522b543ce8101015e1a0c0ed8fa6815b01b4599807f01020174041805b00be040457f8137166e02b40f9865c815b04dc59b810115fe01b459983c7165e2c7c0368b3300fe020402e808300b6017c0548ad502022bfc0568807103a2c8c8259047161e1a14517843c826f040457f806d16660f1c041808100fe017c02d805d031a03f443d8d1f1fb62cbc5188b13163618ec58793b7163d02a60808aff01522c0c5978137166e020c040807f00be016c02e89448153057c58b8137166e040457f806d16661f2405480ab03aa2c2c1e383a5282635ac1e88afb0d0a043c1ca973f13e10e960ea8b0b02be2c5c09b8b3702022bfc0368b330f92)) (q (ReplayFast.packedGroup 6 0x904573803f27fa4c7c55f823b083e1db4a2684bb23362aea14ec0d115e61ee414e43b58dea35ca1d2c7fd15d500f60688af3007a20f40688af3076a2aec1d280c905f62b2c9fc947310f62b5c5638adb07bb112497743b581a20e8c579403d876a00f401d8389068a0f721dac0d119c62bca17dc0d115e60e7417d42618192090479f8ae68193034457982611596032455d83b505f7217c5228c5d007a00ec32e426185f62afc1208ae708962b8c3e2826088972bbc0688af301922aec17d8abf007a00e401d87ad10b629145278c5d1ba60e8c7848a4b02662b1c56180d318890f7643e8ac684c309841ee8a4484c3034457980c915760bec55f8c650895032624380d115e600f401d8a4518ba032432e8aca81932b4c5268e3b04822b9c17d8abf148a36dc0648277159e098457183dd98ba0f72130c0d115e600e401f826087bb00ec01e8f09158e0bec55f83dd19fe1262243c2fb157e2b4c0688af304822b9c577891b159e09dcb8f80c910be1eb44ea8ae312de121c1ee8aca890f034457983a91b222b0a225cd0515850f7617d8abf01a22bcc01e803b1e120e5c5638cff15850e961cb8ac2871736ac68542fb85f6034457987bb15dd0bee0688af30742034457982fb10b90cee46492b885f700e401e8a4d1b0a09fc5278dd3148a317401d8f0925120e2c561844104222b1c565840d007200ec1b991f50c190a761cb85ac84f3034457987b9104109de3e5850f0c824072130c7b323ad034613b8adf04c236dc068848715ad09de1208ae704ee2b3c3e386512d962bdc577829f04822b9c13b8acf1e7e03441308db701922b4a130c24115ce09dc56787c7007200ec4838279159609841a8833b1ad6435455f8ac315a62aec1c98cde84c32b7c13c8acb04822b9c13b8acf0f8e098456183bd1ab62af41d28ad284c3034456b8adf0dba09e4565824115ce09dc56787c7007e0a745698f3713aa25bc17d88e904c10bee02d8ad3137e034456b85d32c261b7413c89ed14ae02145338af70d2e09cc43a8e5d11161c3c2b782fa874b034456b8279159627b44538aef15ee1a5c4678e8a853b034456b8adf0dba09045738277159e1f1c01e803f143a405455d4279920e09dc56780d115ae0904573803d007609e456f829d15765b04561833d07220e244b689bb090d0a7601c803b03ba0e9213cc93904822b9c13b8acf0f8e034401e80390e061944b658af704f22b0cb608db515ca2bbc55f814f1d76130c3d88ae284f3016c2208ad71306295c01e803b14ce4e4c7158de50722112c4b686e3030a4bfc2bc89bb01921a8a13bc0d115ae2bbc13b851d04822b9c01d803f04f22aeca098abf0f7a0a7456f86dd239226aa14ecaef04ee090457382791576504c55f87bd0c9e00f401c803b143e2b2c14e8d5d29fe0e3c5618ebb1bb24a2214ec29d15ee0a7c577429d84f22aec13b8a1f01a22b5c43e887b1e524bbc56d427984ee034456b8039007600fc13c86e30dba2b6c56f95b1269212ec069829d0a5626bc4888133071e289214ec27715de1e5c3d787bd15c6059c55f427981a22b5c577851d007600fc30f89d11b0a38ec14e8ac304f22b7c4d587af09d62b8a13ccaef04ee0904573803d007234943238acb26ca2afc1d88278853b00fc0688ad7007a405213cc7bd1d7509de0688ad7007200fc569827904ee2b8a13cc2791576090457387c1053a2b2c1e490d515de2b7c2df84ae853b2bbc1208ae704f22aec14e8ac30f8200f41ee8adf0caa3474b418af715ea2afa1eec24115ce034456b8ad3007200fc2df83dd12c2149a1eec03b2eba269214ec24115ce09e455d851d007a00e4a7f83c315de2b7c2df84af15960a741ee8abf064a1ef41408cd1135512be1208ae70f822b4c0688ad704c22bdc34b853687bb0904573829d07322afa14ec7c11a0909e628e80d104822b9c092829d071e09e46ae856b0cb622ac56583b1074e2afc9fe8ac284f309e4571429d81a22b5c56985d30a3a00e401f84af15960f7457184cb15de1ebc295829d13490f760928ad301a22b5c1208ae70f820f7456183bd2bfe196c6ae44af81a22b5c56985d304822b9c13c8ae30f820f7456193fd15de2afc10d89d113310f762e980390076037c0998907053b36dc4cc427981a22b5c5698039007e09de2658aef0f5e14ac4d28db704ed03461208ae7007a00e401f80d115c609e48c38acf053a2aec1ee8acb095e2afc3db83b109ee2b4c265852b135e250c75d8aee89ef0f74565829d157612bc55f83b104822b9c13c9187159e034457187b7007a00e457780a51d7614a456f44af87ba0a7455d824115ce09e401e803900765cc43e48ac31ac20b4428d8ad287bb090457382791afe0a7455d824115ce09e48c38acf01a22b8c55f83dd0c7618d456f8ad30e162b0c57787f515d621fc2c88ada87bb09e46f68ac301a209045738279230e2b3c57187b7053a2aec1d592b30a9e24e214ec24115ce09e48c38acf01a22b8c01e80390076190c77e8ac3067a0f7455f839305390f763e495f2853b1edc10e8f8e84f30a7413c92c8874b0e6c09a4279853a229c13c8aca853b0a74577427984f21e7a19cc7c7238a257a14ec0d1074909e60688ae3114a13da068c29d071e090457387c1007a00e413c8af701a223c45778abf15be0ce48c38acf0ed21ef410889ab19a2) (ReplayFast.packedGroup 6 0x314885859b0012424217dcb9d17363ee45ad40c580b600e44b9834518b6369c22490d3264a442c2cd909101220314061894d13a63f141f182cb23c90a7609c862a852b1904316813906dd0986320862683eb052401d86d1110653f428794fd03ea369ca66414990f60984211803b0c82010c1dd8859119a0db40a48139052a028c2858ed1185a41942d085af0a8a1d943ca87d4852b09841dd88cd0272079401d86410dfa18a2130c0430076108c320803d077621f443c836f06da098414a809f1a324f140e58492852b190437e94df0c4e03ac278850f04664b4c42e94e10dfd0986051945327290406075836e811b016c445880d269500ee01d808d19ee107ca26408d80b600e401d8101007a010c1dd812508ba1474130885f148e29145278d0f18ba27d443f82950bfa560c7e0808d264a177414e8bd517c23e2c36e8e8b0d3a1a6c4158d6303be553a14ec05b007231749928fc11b6e48cc33d85d31b2e1d3c3a388cb11de268c18088c0811b560c2fe8db710aa368c14e8bd5011a302a14ec8550dba36941bf861a811b016c01c8349068e21547e08125069e365c350808d089e0dfc4758c510c3a23e407184a0852b217c52789f5148e35bc6de845d052a0a741a282fb07ce10344458ba48603044478542fb90be291c68795cb053b00e402d885f148a31745238d6f1a1e442c992829d17ca302c54c867b23fe222ca819420853b016c01c885f148a3174992910b149e27d4523912b11d623bc628899312060a745488b6305f617648e3811513010bee68785f10eae1294b05429d80b600e442f8a4518ba4c948858a4f13ea44ac4758993148e343c9198e5d0ba6365c75086dd094e15c40af84ce852b2f445ea8be120461b74100426190f600ea046d2c70119080601c8a431ef627fa01dc101007a00ec20f944d0776098410082e11c7d00ee080906b007a010c092803b1a76217c1308201148e103419a89bd08a60c041f2887d02ba122465b88810ce23a645fc4201a0d60eec42f8a471ade080443e826190be41ac01c805b149e27d46d3889d1132290caab8ba1172e2e545c984511046206c46585bd136635c2100c859115a369c44e8435092a0f9c20680ae8077193407c803b1eb1040601e804303de194c130803f089601ec2e581010a461b4414a833504020eec42f82fb081a3c6c249427997f61a345ee4101807e112c2e5856704c2194c0f7803d00860eec1a7845d10b21a0435b858510be291c17d8d0f1ade26f41ea83ed0a8613c4080888b053a121c13c829e890f2d8c3dd8bec84f3016c6cb827887db0f5442f8a47137a11743cb829d01062fc444c83ed0f8625da14ec05b1a7635d414e8a8d096a2f4c92c817d0ce10a7602d80391aea0a745488be317da496417f817d035e3382225c6530842513413081ef007a0eec42f82fb254a4f7c1f6c85f148a291c6878d3b1fae095c01c8d971f8236dc3718a6b02be041460a8c8502a90bee5228a471ade343c8a382fb020a055406983ed2b464bbc5e943ed98ba365c33d83ed172e45dc5d243ed8072016c7e083451b4e4c94371808311d64d8c5fd42fb9b6e31748698a6b172d098632981ef05f6098443d942b0e0600f442f8a4518ba220c1f68fc1200e442a1f6c03900b6217c5228a471ade343c1f68ba5172a2a045c98ba105fe19ec8ff8c512a063c921f6c05b007231744b9866507760d1486993250892439c62d81051b6639440aa88e501223ab407a8919129a24a403e8203058a47941d2c3db07c605f40d5433b886a225c896849285f70eec379865303de3d1c02486d1285600f40218da7113a0bec2068f6885f710d442f8a4d1b0a220c2498b9516b62e4c5d0831701121eec1c18280853f2d843dd8bdc853b016c42f8a471a1e20c48ff8279a65e496201ec3a1007909862e586ab0e69090632981ef07760db41b7823b046603ac7ac84d30a0e172c25c857f0e69080607c944d083e4efa0a6c6cd294503460f783bb0e6e1814b0d86f50b96005c2109636819f1bd437b8016807f07bc02183bb11521e1a01ec043007a00fa064c6812a1900fe5b48b6f2156080201ec043007e00f45b083bb06da0dbc119823b01a603ac7ac80c9148e343c067941101a235045b2917710fa2dca068c4d70f8614246cd8543029a151a067cb6f09ae316c40e90c516d503265b7885b186e1e5c5b58d9b019e05342a4403f807a00fc042c4210086108c5b983e7010a29746de885b0f2e3f32042c4e116c2222c34086971e4643145b3897f03de172c32995390e6a150c3788fae807f010c21183ec807b193407c944d084200ee26f8608807300f457b8aef053e098456780d115e600f457b80c904822b9c01c803b007e2bbc13c87b915be0a7456b885b148e29345228a4f1bd238ec6db8dd30a5614b430e84bb0b7621542ed8adb0d52112c3248abb010a2b0c30580d31baa2afc76a887f074a2b8a042c05b007a2bdc0688af305f600e4042803b14ce203c1d7901f067604d2225c27915be24cc064429d81a22bcc5678aef04f22b7c0648631053a121c71d87e6853b2b3c577844b071e032401e8af704f22b7c14e8ac321660a7c11d85fb0ed9112e06480d115e600f457b827915be18c414e8ac30f7221745268e3b100e112c57144878192034457987b9007200fcb2086028897032455582fb1596))) (q (q (ReplayFast.packedGroup 6 0x5c645ac8b3b16be3e1c7679564907b13ec126810f073e397c96b89d510a64d5a41aca9117e2187c5be4821a8fa4bbc5fb449596c62d945b591b116dd124618b841d0929076e24893de807300e40ed415f8072057a09bc039026d016e02d8b188fcf016c55b47d580b64c9a3d8c05b2115013e02d804e88fb00e402d847c855b00e402d82ac8ec7016c3b1479f8072016c728477d8072016c3be46d38072016c36946e58072016c37247578072016c42b42a58072016c15242f180b600e4178473780b600e48ed43198072016c18c448580b600e424247238072016c7834721807227f238bc03900b6235a387c05b263114fe02d853e8e1700e402d892c893700e402d849a8dff00e402d8a928df300e402d89de8de700e402d935a8d9b016c01c8b348d47016c01c8c668cbb00e402d92f08c3f00e402d9132822f00e402d81168c3b016c4e5404780b6011a020c03900b6010230dc05b00721be2110c05b0441183601c805b2e55181601c970e8bfb00e402d91ba8bc3016c01c8f408b8b016c9b145bd80b622fa2dbc03900b639da2d7c03900b6398a2d6c03900b6578a2cdc03900b649ea2c4c05b26950cae01c832a8aff00e402d95588af7016c01c88f485db00e402d82ec8adf016c01c85c48a9f016c01c8e6e8a93016c01c8db88a87016c01c925c8a7700e498645398072016c6b145378072016c8b0453580b639b2294c05b00722992293c05b24b1148e02d921c8a3700e402d8ec88a1700e402d907489ef00e42f044eb80724cd2269c039118512e602d889e896b016c94344af80b62bf2253c05b23f1128601c805b1161126601c91c688c700e489c445580b6453a225c0392399107e01c805b242d077e01c81de87db00e42db437f8072492219dc03900b6424219ac039118d0c0e01c88bc860300e446042fb807222ea170c03900b6314214ec03900b623ba14ac05b007223aa130c03900b6232a125c03900b62392048c03900b60242120c05b119108fe02d88e680d7016c035420b80b6238a104c05b18d9081e02d8e4883eb00e445c41cb80b600e447041af80b631520a6cbaf0dba2eaa0a4c05b00722a445be8b6317563c1c5f8413b80b600e45c1969f153a2ec45b48df31829034685992dc815f32345b78bfb00f3176c6c6403f868a2e8a01eccc5241500ee5c9926d1b4d003e01d800f0c8201e4287803f27c200f406883e7084210342e580af1b8a3e5c08286810b0a150c3cb885d1aea29145d28c5d21a502be41a850f0dea32f43cb885d148e29146b78c5d164202ba068c03b001e01e495392790da21bd400b80790076143c1dd8043001e07bc44c88170f2a41549fa830280f300ec007864100f21bc419a862680f300ec007803f00f21034068813b0e320904aef413b801e00ec03c81ef0c8205242e5813b0e690526007803f00760eec03c840d07aa07bc9f0803d00864a949698fd710ba29347a68c890276148c2d880850292226c4bb872300724b4c5548b6f17f63064608824b035d0526969833b112e4034608413b8da2021644092ac80f300ec007803f0c82183c01e8043024a01e42108085027621745228c5d02920904a6682fb201e434a068c03f03de19049f080430776053406841498c821c5c39080d0827707bc320804307761e5c9698e071fd60552042c03b27c2003c01f807908420eeca7e86d10a461b341bf4079801e00ec0f786410b9601e4a87873480f300f401d93e1001e00fc0f785cb0b1201ec42c86410c1e010c1dd81250d02161403c8d7507ce528c8f782410faa58ec17d40798c821e5c9698e070a86141c0aa400f807619049f0803d008614740a481f500f20f9c210840d0ace04ec3a984e1040e003c0a4803b0c82010c01e93e103ea01e4210840d0276138410380850f7604e63d48c18801f00e4244885d1aea291c5ff8ab117c2302c5d28c1d276a17541a2911313a63d0c09c874b0176003a09dc3e7039621745238d6f027602ba0e5d3ef22e24abc71e8cea82770d141f3848910ba35d45238bff17c2345c60a413990ba291c5228d6f18ba222c1c48b73049a307203cc3bb06da04ec03d803b0c82010c1dd8079047e13840808507097215ec2a2830106dd01e601d814903ea183c01e804307760494119820b041201e487e81cb027213c428582fb0dfa11540e283e482731b44320862b02720fb20e5c6410a1e18aca56811b0df901e61058233027601e40fa803b0c82183c01e8043024a18a468c8627038213c4287850b05f6005c22983e48277072c01d86410c56098401d81f5052a190408d86fd20ca04ec87e42618396098401d41cb807607d414a81490c8200f402183bb10b213c428785070a16072c14e81eb00fa18a409c957f045e0dd214ec8590c1e0eec09281551c0e0bec314811b002e114c53b41cb87761bf40f281cb14ed0a5620f81eb00fa07940fa81490076190402183bb10b222b414a86d10dfa22742858435053a0b8424a4295852a143c29a93bb0fa90a7614e8374883f00ec32083bb083e141c285853b02aa05640ad811b01ea005c03e832f045e0c2c249441f829200ec320862707761b441f6c859115a231444e437f88c601f219ac335007507d601d864103ea189c19ac50f1a810556075957f02a90c0609d862a85f7016c01c92d310ba291c5228c5d05f60d1462d8da70892) (ReplayFast.packedGroup 6 0x27b6a44876709ba145c87149e98f8235024efc80f13bb2034104492b852a203c10342fb85f624aa44fc0d901c2227a4eccb670dba2d8a4d5c3352261252e4d58c070fee252c60249ab88da1fdc36e8beb129721fc83548df8fee41c237dc7a90df22182164c0f7059116a67c0850f0df616a23dac3ad0f690b261e282c8918b014c1df920d20411ed63da821d1a4d0a4641182e084af0a5429f40b3852202cc12b472d809a237414e44758bc626ac7d2429197f602cc5fa87f5216d07761ff93a081670a4405981dd175a229c0f88bfe852302cc0ee8bad11562fcc29986e10dbe0a8c39683bd0522412c5e08bfb0b7e02c4453848917fe2a548ad870b052a295c530897113ea1c54406880f040e0fe40bc8fc4852307745d682a308ea5d2c1484475816607745d688ab20d62f8c45382a309122f4c5f98bfb17fe2f046908ee50f8211d2396c0b1016607745d688ab17e61cb470e8be28e5b1cb45bf80b111be02cc0ee8bad114e2ffc45582a309123cb452e895d17a6573c52c472d8f9e237a151c72d11020a8a396c0b303ba2eb445388c485470a8c3e0872d17f51cae70e80b0854702cc0ee8bad11562fcc151863517c62fec39580b111023e2c5fc472b816607745d688ab1c3a2fca2dac7f70e550a8e05981dd175a229c5ff814310e60ef446f81f1910207c20eecbfb05461174059894b116607745ff8a95102e20745fb87c129fe1e345bf82431b1e0c62151c45d1b1e226a0eec45d17f607746c7911083bb252c5fd82a317a62ffc3e081dd16ca2d241318bc10436297c40687bd152a457c3b484bb0422353c4a08cbb2336457427885b5218e205c44d880f05d90a8e3e082a303ba117447cc6471aba27a41e642a39296117445980b283bb077418e82a316fe23e402b82390f9e0f049fe962c91f30a8c5bf963512961174059865511650a8e3e788f92d06573c32a82a317c523e647c894b17fe2a54987861e91f30774b6e805712962ffc4ec88f916fd27665a4839b08ba363c54a833d0c362f8c31a8717a45e1c5a0eec94b17fe117454a963d169207745bf83a71b1e0cf430f848521724c3a0eed63d16921f3c4a58bff07825b54b198eed19f62fcc244906b07ce077478849afa7fa2fda4a5c87d0162252c75342a39a7a2fca059cbfb01662eb415189c717ed0a8e4d78b4901662eb43e0856b199a0a8c5f18d3d17e630d43238bc117a634ec4ec8bff10ea0f048818bfb16ca13c410d8f9293b302cc5d6844113b10a8e0598bad08820a8c4eccbfb139721e49638bf8854702cc666863b17e61f046b08bd305462f042b589af16922eb45ff8489156a2dfc1e08bfb13f62d924d7c0b3139626bc5fb49cb81662eb44e38bfa935f33343218510918b07c45ff483f8fee2ffa059c859107e02cc5fb483f97fa1dc45fd81bf0e5b43cc05841bf97f621f444081be8e5722045fc40b397fa35f43e0856b1ab60e3c1e48b7f16921cac84e80b110fa02cc66582a317a612245f1906b1d6902ce6be87c11ab615ac1c783c90e562d245bf80b31ac22f8c835948904863bcc80a40b397fe35f43e08d5b0ad60e3c1e4872b17e62dfc19e8b49152a2f4c244930f290e48fc3108407080a2204b66876917f207dc10880b308c62312395cb7f067a2d243e08b65195235ac6b68bc1261e2b746c344ef89de1da2182c72b0e5a0c123c2c83f141510967b884e5013908361cf8c7e80e708343f9878500e50bc617882068127109404949ad9dc2278a4a1c449128511ce31a8d5f08e63332399d3830da21cca4d5cb250e0d266e4d0829c93330e7c025852d134a31744c695df016126366d3913521a526062d58a0a8d4b2c5412c825b0d4a005c78a8c9c92ff01ac4cd4975945a2844acb46c58d8a1c1a4afcc731293193c1e18524928b1b4490194449227244c2ab49439916522a2f7c6fd0bdd24f60d68670927301ec99449338132181a28bc0a3013e145a496cd6101fa359c45383cc922f108c44a86c10139244e4d882e09223144c861490b81f24e62484c10507190676314819d12e9241eb6e83c714e6015c47cc8e72ccd23d65a98bed19e62fea477cbc316ce1ef460348eb96b22de43de8b8891d3096486848e784724d941e08ed50bfe0dc2472c0fb277601f2216c42d0ed9238e4c68b5a91c321f45cb48d797e218c460548cf90fe026e00a809a919b086420286c2919730841cb8b868137026c61048c9872e34c2463c805118b200c10348c3a0da567c5b848c1aafe18a245fc23323e908064f88200917b0c0414e48bba4d22f921abcb7d0bb62dfa167c24d04d234ec1ab82cf15222f8c5df8b7d168e1a34374833d01be012c97585f3020e14dc4df483d84d2386c77c42f78f9e505a055c39304d22fdc5ec8be912423a945a781ef07921954b1f8aa11a7602ac17b89bf139236dc4c7896314d6406c33781052d1a0564069805906be14741098a6e85ef09a41e48c1d17b22fdc455917701a60bdc02c963915d22192167c6e32e322f0441e8b4884ff0934025839f13863864508827f05023fd416786fe811b0e7c52e880f1116316c046818301ba2cb245cd61f17d122c6406889f85f6081a41ec7ab1079088665382d7044121d62208dcd25de2dfa435c295040d21a6037966310d220744e38d3b17562eb45ae8ba70dc6093427d886a90d320845f4485796c6)) (q (ReplayFast.packedGroup 6 0x170c33ec3c707a221c4455867c8b872f3c0038c15184e1ebc0e98be11bde2dcc0258a71171a4c54a138f750a5e38ec4f9887f046d15a62c782950b8514ee29d853e84f730744bb873f26dd074e003827b0ad2074c3e495d505c602920e9c5690c6a09ec0e9800700aa1d74352831f863e3e0477787c70e391d76003856904f6074c02a8799014a2f3c7ba8c27214e2dcc31a8b570eba0ef43f586270c5607244fd475da96e220c5c6833d000e3054a408b7303a62d5c1cf8bcf0ad202947ba8c27214e18d43ae81050c561fae27889988f3332a418f475d984e001c8538b730ad218d40e98b57179e02940258f751816483c95580d31f4a182434084bb19323b922b4c27b184e074c5ab8007182a2fc43c987030eba2dcc853879908ba32a46928bcf171a52049a8804b021e0cf49078f8f01a6036c124934901664bbc2b4932d08a2078c3d5c24b12451e6600380b517e25aec43f91f28ebb1e4c3238bf104f6074c5ab80070f924d946b58b8d2d762eec19e8f8712ce37a497791f312b651443ae888114651e4e5f88c0b0da71cac4408883002a18fa327cccf13e2202c369463fa06e02ca13dc0070f26505c32581450c9e2dcc60a8c27183a1e644bb863f1a4a09ea31fc1e90c7d1e4e0f48c1d184e001c28e8ce9014a1b2470d47398b8201ac4dc464f983a193c04b46a5814a1d82327c1e9000e0f1c1878ce9014a18fe7128c0a861f192c7ec427b971a1cfc1878ee683a7001c0e9941304f6302ca678e2484f7074ca0983cb2c7a05045128ce883a72dcc3278007182a074c60e824d0c7e287c6058c271c12283c7128c3b04f62e3231fc1d3028912de440809a83a739f400380b501e32204a5b4007800e03c45f884b7177618fc35287c103a6309c39c94ff2dba2e34a4496bb16e6090c192915714b62ffc1f4957a8e731a9431f81d3096e1f0447c86a50c7e074c3e0816683a71e4c5ab8739110602c46138007179e03c45f886a50f8212dc5dd8a351cf2074c5b947938e72220c352863f29fe1954b4194b68e731ce407887928e7312dcb5d46a5896e03c46a089268c7f12dc07896aa8a2f145c99e44b781e212dc60e95fd096e3074078863f0106001c0f98b730d4a2f8450f8d2510791a9625b8977000e2f3c60e81f316e61eac078936d0c7e020c5f894f71a6e274225bc0f117e2001c5e787c10e722dcc25b8d6b2bfe43545f08b8d29124d445ab833d0d4912de0788bf1000e2f3c605873916e61f0431f80b3184e1ef43948237143a2d5c4e789d1206e38ec40b84b727e11ce63e0863f016603c45f88007179e07cc6138c0b0e5208dc50e890716ae2e344e78395021e275481b896f102e4cdc944472993e2333c80d9519206d18fe394863f2b5235aa394c0f117e2001c5e78be11a82220c3e0863f03e622acaff90d516e621bc5c6948916ae0e3c76186a58486043cb2f463f9816220c05891b301e303c40f4c883158a2164467889a81e3001c5e78c2701e207a433e87c10c7e573c5ab8c0b17c202cc11b89f12c62270c86f8b8c8cfb302c60e8d412556386a31fc1e90f8218fc3218d1b199a0f24459463f984e001c5e78b730f7a07a47ba8b57009618fc71d89610a5d18fe61380f103d2001c5e789f3046e0c6e44180b1053321644678c5a846f302c24492ab1dc907a60788be1184e001c5e78ab1028218ec5ab81e90f824d4c6ae8d6d0ed20e3c5dd8211046e2dcc3de804b064a086c6a7896b1312250465d82991c0e5aec23d80b925ca19f46d984f123b20b8429584bf06050a6631d87c11ada1da4108823705030f346ae42379aba0e3cb1a96bb1aaa382c5c641e98c7630740f48143012d07a660e863b03d24c5404b41e992ee07a42788d791db107a60788be1000e05045ab8b8d01be2dcc1d58bcf009608dc082813303d2243211bc63b12ee379a0f4cb73000e2f3c6138c1d0f4625dc69b41bb9dea17d2078cc27000e2f3c558863501e2050c5b987bd03764c5c6b5814111562e3439487c12b524d445ab81e909ba1c1c60e89770166093419e804b020a047c7c792890172084c4b58d8519120a04a62877f0636220424d8ac50dd2228a0ddcc27181608dc60e81bb1c3627a495541bb846e302c0038bcf0c6a03c40a18d67143a0ef40dd888111064aaca2b4237800e2f3c605863501e2050c3e08473143a06ec4408883002a4aac44c41bb9ace0e3c6138b730f7a18d4058854d162a32f427893f1134a31744c640f18c6a309c0038bcf177603c460588b310da33343cb87cf183a25dc5b98ea7214a2e944ba93f281e303c43e0814481e303c400381411ace08dc64e811f014206ec69187391f4642ca11bcd611ace1c6437a86f708ea005c186825d140e1fac1e640f1800e05046b08d6700ae18d431f87190dea1bdc7d2920501e2005c04c95090a320c1c1e682370d4a0a6231fd203193a309c31a96bb237e4d4c78a9533279e4b7418686b7258e226c6118817271d03060608d40800f1f34003863f141a5aec04b889b183a205c7014a2d8b663072003ca2f145a2fc43e682632bd22d5c0878a3513fe302c00389cd1a1e36945628cff11061224ac34a3596ae2f845f88bbb2d764ff45c68c711672220c519c3e9016128be79f8a2d8f9a05144ff8a17981628566a08e24941b050c51a49ff91562a2a4fec881174927ee08f95a50d4d) (q (ReplayFast.packedGroup 6 0x165619e84412ba51446b3696988a1b19440a7cdb5029d133e01680290bed125e44094ae864325fc26741d596f2037c5a14035806a0c6c0594035806a1b5c0ea850d2559075601a832103aa175434b826e82f702f40bd816483ab1b5c2ea8697137e270c4c78a5d111606b616c867102fa19bc2b6889d1132290c0ea81ad0fc21654058888114790c8601a95e7064112264038c8c89033b7c5d3440181be0ab2190c0b30dae369c10dc59f016104de09b94fc839b252c6d341bb8dae14ca08cccfb1daa138421040358bce2a6401a8c07189e1f3408c8b8104c657a45a58c8f067a0e5430f8baf141a12045518cbf12963fec0f48db71d55046662780350f9a179c443814f1d2608e41e08cfb0d0a22ca01acc07006a27dc0594109a2b61e7a080d157016500d601a8c0680db11042ea8d0f1ade3ddc44582d914da1f5201ac6650bce00d45d7806d170204040848b4a820301b45c08887006a1a34568888711662ebc54c96190e462d9a036c887006a22cc0368efd0912201c6018511180101b601a8baf17862d2c4038c012c622d9c03691511b3901b6346880718022a643e0821b138a25ac52f92e51116100437f40358d1a17545e185e700da0ef40808a5d138638644d480351696120462b87c122ee17c451580d3097658c43b587e516ce23bc108839f09e2012ca6382830a5a10344248656806b01b40808a5d178647f401a87cf0f822d9c6018321091101b64438ad10232175401a87cf0f8242740588881039900d634685d5153200d45f2894b09124cb4601903725de290c40b90c709e23f8c03689cd05c226f449e411997021a342ea8b4b0902323c40385f3180227243e089630231040634688071802222c1f385d51786179cb1883bd16ce23bc0808b4b090228ac3e0915f09761f94a6384f101a606ea080c3bd0d1a201c600888b07ce125c321848918061f048af8e072c8e040426d8f58892f35742404489a3622f92240d1510fee226c60283fd88920c22123c24707f7203c37f43abaa8a1fdc5e48c1704fe2db21accdd10b023eaa19cc87d000d0c561c38e6b02650b367218ed884f7333c511423796fa2fac5f68b6317d22a3c4a141d383e604b63e0931a803321ec05988790032349498a95ff262e0ef42118d3b0f2e1d4c0968bbf22fe38545e8412d8162074c371812d2d461fd416140198ea621ec0598879016200640528015236e1b8c76d40198ea621e4058943110f2074cabe875310f2006443d80b30baa1d4c43c88a5099608dc6bf8ecb1e76037c4c8423790f602cc3a9887903a608dc47887d7147e3cea11bc7530baa5acc79d95dd06b107a64df895921c9074e0e988a52d1e3474b76887d016228fc65790ae83a7229432a887107924c24b76887d199a4e320a3c0070107020c43e8314810721e4011c0151135001e0118083000e302c50a8137867222cc8c340078046020c00383512d76025c516400783a62f840418023018202cc2ea8c27000e30545b9814f214e2e3419e8137183a25dc39f8d4c826f008c8c385b311565aea041c79303a6020c4418bf1004604dc0a794b6826f074c4418ac5004619440588be106a236d45dd963d171a0fa4b48408397e2074c0a38c2700462f840038c150166020c49381370fa60d4424491b1183a064416684f11e6106464e68d0f1d4217cc26286f2826f2fc4613802303a6001c60a8b73029e429c5c6819116ae04dc1d5810f067a09ea09bc1d30046053c5c68be103222d5c06f8b73000e30540598bf1028e020c1d5813709e21f1c732863f17e106464938c2701662fc40c891b1183906468e28022828b0e0452182e0804705140c88007182a008c0a281d3046e18ec0a38c2703d2020c24b87f527e508de003952b000e30545e781d317c2008c5b98b570f6e37bc05984891f4e271471d8f7522b9008e5e781d3000e305411b81e90166008c613423787f608dc0a2800703a62f846f7863b07fa533c5ff43fd96ae2fc408787c903a629ac4e68d0f1b1657fc38e43fb828a001c0e98be1179e305460e8d410e7e1e7405985d5142e18ec5f8936d010656dc78f4237828a064632a864303a62fc4605800717c22f3c60a8f7521d22ffc441872a828b170c0a2819127122dca0c8c007182a2ac40c8821d046e220c059848117765aec61383251c564a8c63c86e90dce0fec1fe867d85c220241044481846e220c2e18c2701662f3c0e98007182a008c45590968047008c5f04237832209a42e180b1046e2eec1e480b1069e0b7c4384237800e305410e8393179e1edc0e98be11bde0fa49a7898720f6309a0c8c1450b862e341e18873046e2ffc43f819088c31eac0f0423783a6309c5e78be1000e3054332846100471224011823688c319942e18b8d262a0504493414588c22dcc613867d028911860e98be11a8202cc2ea8007182a307439f85c31bde09a41268481171a11841c9970c8903001c1e184808b872d5c35285c302891c768ab8bba8d4b2d5c2e18bbb2d762f3c0e98be1000e305455886a5171a4d9461380b516e607a405989fd0baa012c1cd876f25461c741c082568e3b1b9c6d346a596ae170c3b087032d762eec0e98be101be1a94332888301620fa46138b3923b229ec0e8879e8d4b001c0e98be116ae0cf406f834f0b862eec1cd96bb1bde02cc63885d50bea343c70f45c3984e) (ReplayFast.packedGroup 6 0xd4323834f110e0524b1e922705a20cf4220889b103a2aa430d871727bd052601a81490182029443f8191910e076c715414995c2030601a80c102771f3c0b3412d81fe2232060c2050162220c01a8647069e221c15180c10d0237949c18d6f0dc616540a440c1872202ae1ff833d088202ac0158aa92b7a29e2055d21f0c3d02a62208318807b0e0485e8294806b00c45d4803117b22f7440e87f71d4e0c245ed40318062030401a85e7007a0ef483988ab262e57fc3cb80a91afa15ac6a08495016634ec34680ab14ba270c6678a11099e04b43718a22825b2fb45f48bbf168e207412340ab806200f41de8035115602a42b58d4101664c5c33580ab17da2fa43fb881d17d60ff444d40ab8bce00c401a803d262e0ef445580a90ad6350469d80b3018241cc371827b025902a601e80a9182227840188035262e2f9c2e99073153a11741a785e70166380461f80ab13b62974670866f0cd64bbc1eb861c8157333c39840a9806a00c401e95ff0f2e030498b9073077a179caf380b31a761a3405480150fba04ec52e89c3015504ee346866b07ce201c5a98bcb17da132c70a86e30be21cfc0c889bf0872146a054c80700db40dc5f6403d807a01b4af380b280db00c4060803500da050431d803d110e17540548a5d1386386409d8bc5176230445a68eb71eee03740d69365181a42f41c091d9101e28c20d6cc1117622f1434685d5099e234c5b483b10096353c75d81f907f504ee06085d50d1a02ae4438c81282d02a6346803d15c22204ac8408d81760e1a036c06d007a221c04680b327ba1b8c054889c811b00f4af3406d807a179c0378c110aa6220c9ae87412af100f601880350bce58c403694ff0f82381c3f284f1007a2d4c5db9141011a154ca308bed110621fc72f80b1183e333c1a283ef0fc5023601a803129fe1f042f38769047618ec0558279113a226c36880150c52220408280b1223e362201ec03100da1f0444396311c0e1f943b4823b006a53fc504808d0c765614310803d06ca02ac05985d50d1a04ec44080b11e520d1470f8d0f04dd04ee4438885027618a436887f728dd04ee1e78f15279e326c18683e4815718ec3e0887f1bba1bc423c408d806201b43e096311c0e02ac3f2406d806203042f39631006a3504b31806d028221a2036cd4101661a342ea8031018258c41a7806d16ba2d045d38bb3150a46145db804b04fe0232036c0c1006258c46a080b314121a342ea875302762dbc5a98bcb15523064126804b0ede01b44b38a0f2b36053e44094e68277350405980312c621cec44080b11eae0fbc7538a63103a235456040ab8062030470396310b3a205c7ad825f014652748af401f803e55fa01ec6f52d5d00c601a803d1156329401a803d115600c42f3888701560f1c6bf88711a82489c7b2863b0166219406f8395067a4f7c346849d236259da055c03100ff0854102821a807b02ac01880c1110e179c01a8b1d007a19540a0807f110602cc09d83cb07a2076c9c1407f818200d401880ab007a050432a888725fa0f2c1e88e111a82076a01ec8870bce2c74168807f1a82220c0588ec31e5203fc4b3838518b600f4102407f8182179c01a80b300fe1a342888a5d1ade18ec4e185951ecd02ae0188214807b205c12190128063221c2f38035006207cc58e803d0e76030405580350c76050401881f305a2053c059868d1102512c7618f29245d00f64438035015618ec2f3803103e62c7482380c1063a1f3c0a0814f01664d4c62081dd0ed2205c3c48211035a00f478a8c7c835b1a342f3968b14ba2574168889b088252c419e959c8063030405580350c76050401881d3050100c60a780b30a9a220495686e90dce00c452e866b1ea253ac16c8407089e0a540d68aa9118e307a0d6c80d07c100c601a80c10156053c05981410a9a220401881ad0d1a17544e184cf2cc63d4419e83aa835b1a342ea89c3099e598c5a98bcb16de09fc60c412d8d1a17544ed81ac815703040a780b3059e04b40558286859f00d40f996b50a2102ae0a780c1025a02aa143c0b30d1a0304443803516c605244558ca516fa0e4c5f485e7059e22e2055c0b301821b8c055806f1df102ae0598287236200d42f3888716d60cf40558820850f46c45c2414f806a03046a081d3029e220c058812d028208141b341d38f8235b40e941dd8f825764856414f910600d40f9887f002a158a060c5e7006a19441a88a6904c628340a780b31a8203042ce8817215a0a1c760414f910e00d43288351141a179c0a78b1d0d1a0774a2587f7110219e20eec035110e179c1a887cd0ca2098c506814f0d1a58f428885b30baa2c74534838f14ba270c4ae81dd067a11045a0959d01be32420eeca5d12ba227444d86d1103a4aa45d981dd169d16cea58889d11361b4495491de8b5b22047a845118cca14445bb8b7d10ea2cf2288c511168e455c5a045118d1a037cb438ea517550d462cf80b1006a194444385e7029e14441a886248a23167c05885b3040a167c2d980350bce16b406080b3110e19440a792d50a2219aa2d9c0350bce221c328814f1ec916b644385e7006a19440a78f65110e179c01a8651029e167c2d992d501624bf4ae692271d360cfc2d683a7005a4ad454845b3910e179c01a8651029e167c1a892fc82771a3444388070275144652e895d0a21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e921b1c02900560d8a1adc0b11745087610e87b506b6061c29f4343895e0d0c1d440bf9ef644bc103408d817e0232163c43b09d6119c6d68209058e0f7a062cdb3068a0314004833a87b710ec9a09076879746e471a43b390a21d6c55743ab85560e92194ca471ade072c44c43199f520e92135c77b0efe1d24280421b8ff2081a0dfc2d3064d04fe40188050411042640f859a8167041c29b402f830e34aa009c2d912f226d450d840900ce061c0c180131029009e0138bf7005e2fe44409145172d004e2fc84cb0025009e0178bf90ee2009a038c53918b500be5fd883f219a2382013c87911022ffc5cb8345089209ac0598bfd004e2fcc54a8da71c8a217c37086df148a3174992870b0a91009e0388bad004e2dfc01781bf172d009e0df813f16ca2e5c0598bfd00e22eb41d98bfb159a294446a8325004e183c38196a1021201d4237413f97f604fc1e58bf6827f086c5ff813f27fa2fd210dd3fd0651009e01383aa83e312ec9dd402797f6009c1358071175a02cc5fe821b17c6217c52888d50646291c6b78fbf23b20c62013c0b317fa01c45d6839d004e2ffc038887d2d41009e0388bad004e0fbc0f88b96804f02cc5fe885f148e35bc4458bfb043601c45d685e7004d0f5e40087ff040d0efe318931e86cf13ec1b2c295147615ba10dc3bf178202cc5fe8bfb0f7201c45d68441073a2a5410d8b7f10ba36f4366836684370efc5e080b317fa2fec3dc8071175a110454a821b0a6a0d9210dc3bf178202cc5fe8bfb0f7201c45d6839d17a61c0c5ff8e1310c6291443e821a877f0efc5fb8bfb079701c46c78dc887570eac5ff43bf97a63cfc5fa91a307572fec0388d8f13950c6613580b317fa2f8c54a8b311e2607620e1c3ff06320cf40e143a98bbe274a190d0d3152e041c0d74283867a4c92038c07117f5031e43b82e080e301c45ff887d172e01c45ff8449139501c689d8321152a01c4135828280e3031c038436586ca2e5a1c8c45323d90dfe406886a86cf2ffc9638d4686cb226c4408d3286430c845fd434190220822190c36701662ff4190826b06ca2fdc1a0885d148a31745238d6f0e062a541ea8449068a434c10d8db3221604141dd81ef19f20bac5e94367864216d45cb415181a605421a0c0b317fa0d048b8436581662ff4190826b1b921e8440e8899036a311c5268c89100e2fd43818a9505fe43c45cb8cff16ca1bec12683519f6e15ea0f1d1a103c50d060598bfd0f761ee45b28bc102330ee408c432197fe0c84194cbf510f2448c5fc43218e060c8411d9622864321f421180b317fa0db41c783b907762d945a4821b148a490a107cf8119b2083c96e421b972e31740598bfd04360d14992431d90be293c6e9893b25010a3e6c1893284d72fec9dc80b317fa09ac1d08b65135e0a3c8788b9685d7456c14a85c4851f09ac0598bfd05d604fc5fa8cff051d0c2610488da85d702cc5fe83a116c90b3e39f8aa70e6d0a8e021864d118a55ca147c39d175909ae0598bfd072e2dfa0fdca270539068e1df87d12c5d02f60c38588805f10dc1f480b317fa0ea41848a5111aa11ac19f8a471bd20d740c0802f20de0bcc725897307b652ac0fd81a3017a5c74175402f87d20cfc1ea80b317fa0ea416784370612291c5228a51054607f46f48c5d11aa392c1ae8fb11d0e0bcc234802f04d602ec093828e861302cc6f58bfc859f02cc5fe83a910be275c52842a3854602cc5fe83a9172e0cfc1f48a471bd20d7452888d512e61174b5086ed08d211aca55818109d602f491c42a3a0ee2e5a147c1150652255448242878e960c02141c0b310be2ff2136c69f075219620ecc85f148a368c8ff886a82670cf442f8a4518ba4c945238de91ade274c4508ea307120e1c0998b4723fe25f425380888267217c5278dd3148e37a419e80df190e34ac099826d03b10a0611687c51db909fe6de80c1040109ee4f88a5d1ef61c34445837f0ae6149a137cc291d8a2d5a113d4e52e7100060058001064107f652888d5148a317421f91a108d5009e0598bfd152a221c44487f7004e152c49087a10a6a01c64408b96804f07f45e986a1152a1a7c4078209123e201c5fa80b317fa009c5b290170f8a34145bf86c3100e2fd43e28d0516fe02cc5fe884b067a01c458893b11bd210fc4c2825e83fb2f4c3508a950d3e203c105892f100e2fd40598bfd004e084411387e704460d0492096e50bd6312a0d3c469034e11c20ecc6a10d3e37a468785f506be0d740ec81fd080a39cc10541e19e963752013c3b3159a0c9452888d5232a0ecc1928acd14a2235413c87bb149a3d344068d85004e405c137880f24c60824444891f08e2069c0f0827b136e134c2c682f9048e170213dc3b3064a2b3452888d504f209bc44c427988060a3a137c7bb07662b34526880d064a36140138a5111aa09bc0d3888908e1009e013802b050509be17e88231255097e0f08470848f0edc8b340c7948e031c2948b7e84372d245cb83a313c611241a28215952e1e7a0eecc19181a201c3fa90c9183906b619e91b4832302444ab41498aa21a2c33740c1949e27d48bc40ab948a317452390e7048a031201ac0ab006a081424b80b0806b02ac01a888702765b62055c0c11e0a052406080350c8e06b41c880ab0d5206420d6c64707220cf422080ab1c3e1a043f641498182) (ReplayFast.packedGroup 6 0xe0a380150162047405182050006527c3fb8b8710fe040203fd2ef004d000e05180150162047421d80cd0006048c08f8c8d179601fc0258c8d0c8e00540588345015e043c95e80d30629048e307864725e61f04ad48494823f252430780150162051c1f7843b14120d1498089871dc238e497040a3823e047432380150162051ca4f80a316c62d6407f8594814700540588147023a000c0968b7d02821b64051411f819a25240018a09023e028c5f6411f819a25245048003023e028c5b1411f8c8e00540588aab068a03344a48a09028e04741f7930121260a2c8be8be8823b047c08e8026823f03343238015016256a410292f316ed047600180cd023a2eac0a08a09014504765ae801501621b8c2ed92e7129257b45a040cd828e3a6c0668003014a00540588147023a009c54f937a823b579c0a340cd819a000c0528b6f00de047a066c0cd00fe2eda066c1471d2a04740a34003828e221c06680032db2047603f839920c101fe64683b116dd000e03f80cd0c8e00540588147110e000c55e88732db210ec44d94eb113a205c368843103b63b6464e94590a0e1a9c2f190b30d6e0adc9c74003823a0054058807f068a3ca400183c3019a191c0a38c8d15522dbc5db83ef023e0c7c1458e1f183211ac9c28d6f1b3a0744ac8882f022f15e408b411f802a02c40a38bb707de2aa47948bed0b4e259c7708d6f12e6261cac88ab308d63efc9778579030a0b1a08ec01500fe0f0c06680b1028e047c08e937a823f00540588345019a051c443828b2db24e7c830411d9d2a4184403939f169a26b44c3407f819a01fc0a34035828e221c01a8f64819b191c0a384c31e7e00d487f40a38c7602940a080a315564c7c03d83f325c64eec3e0870708ea1ccc43385fa814700540588147040a4b545ac8b7916ee1b545c488eb00960c9421d8469130e386475d8ea70486205c7ad91de808b0e4c19e9289152e06b412288bc802b00540224023878e347a00ac0cd02ce051c01a8031115600547ef83c722990056441816700460054b1f80a2802b009c0a38023110200542ed93ac802b051c4408ae1004e059c0a380cd006a047c6b58797023a22ac19e834f004622046658015092a20f46a686e30e8e2faa08fc1470062059c066833d004622044418d3b09cd047606681470062059c01a8a1f1fbd033639380cd02ce008c5d588811106009c371965a819b01140118167110203345be8b87170a3fb4086c6e307f903360a380311a4a3f7a022c87d0089028e440801511310116440802302ce001c4a592ac804721f4aef84330c6a008c01084dd240a2b6402289490ece1f3409e80cd10fa028a066c07b12bd028e0b38d410d95011631a8023240a13743048ad91e4e220c05193211416414c37e804521660ac420a823b06160f92051c02309ba18d456c86091e4e220c43e92050042220404f84590146327463e81c50199028e04f888310fa182444083cf0146033649c82bf0eda0dac1f240a3a77642ca011c1670046433c051811d0246033408f80a10392146490140cd8c6a11fa051c023219e18d40b380a301961c1c362811e8147008c0668231294a220c867863502ce5b7413280a3013e1464313813d0df903360668883004e21f40038167219e18d4440807d263e1394065806f0fee284c60240cd804621f40038167219e18d44408ad90e0e1b1408f96dd01ee0164303819902b60f2439d806e8047033431a8167110205a4a998f150c321824303810d00ee1ad40cf86bb0bde028c15f83e5086a2204011410d82d254cc1f0807d0d9e05a4a9983e1110618d4304957f020a059c0c781c10f2e1d9443e8007274605cc01a810c82e7059c0038881002a22ac0b98d65019e0e3c90184f11ea208f43fb8c1716da09349c8423d983e30645b7955b1481070631a8d67125a0f346b593a2831f18d40b3888101fa050c00393a3006a3d420b4c63502ce327431585ab219e1462066c63502ce05a406694290c32507a0b4c18f1106070400e81c51939059e219816707be08f421c8f3f0f82457c3b484e509ba0b7428b863506720f940b48fa310723af43034169847a059c1ef843908661f043b482dd1e7e457c26e851706720f9443e8d61110605a41724339962a116464d42e58c6a07040668c9d27461c64303423d910208f45708338847b0f7c0b384331e7e1f048af876909ca13742d282e5047a107420d84ef07523e921efc433110221f400383df1c722b821efc87d000e10cc44083df2e9e45f457043df90fa001c440945d07be0ff6441802687bf1994219887d000e059c73e888107be11cc57043df8d0e22044a594af11ea1fdc27a8bea85a33cfc5704167886622040b3887d11ce0f7a0b3c7c90866059cb5383c71ace220c4408007002a009c81b93ac82cf21f416882e308661f241fe816701490ff621987c9116635820f6c63507c2182427484b303d90b4621c8433282621f400387c9086e21b4323894b05a24a0ca20894b0866504c4408859067a0dec1fe946f113238ac3728bae87fb3b8466783fd04864f5427888832036009a21bc4330f9210dc0b3843990fa167c003443790fa22ca219c43300620ce2219c88117b62f7443e87f7000d102631d92ef17a10ff698e83892d262eaa1fdc83517550f8631a93c287bf2b8400343a9833e10ca0c7c18f0326)) (q (ReplayFast.packedGroup 6 0x28c07ec13b002a03f4607887925f903f63fb8146814b04ec011851d002a02c405280fd019604ec00a80b1004614740528887213a1f24aea413b8196008c28e8003002a02c43e081d3027657c484e413b800604ec45380070196008c28e81d300fd05063948fca8277000c06587c1004614746be8d6113d9032e6a080ca823f0054a3540cb802a032c0dd80268197047c09d814117aa032c00180150162132450e909d0f9e2b42065c0150162112431a956b1702008c28e80031696032c23a83950e0e180408281ed070e050c4b3896b000a32240038879091d050608f8141028e221c00188ab002a00d46be946a8283000c4558015016235941e3928a8277047c01380230006052c09d816702822df45bd8b85170e0d5c3718d6b0e8e1e5c7024167804e052c09d8023002a300cab58be5180a176c27d816719ae301a0b3cc0300461e8c603414b800622ac6018be52362301a09dc11f004e008c28e8003002a02c409d814116fa2dec5c28357050a1b8c3238b3d1ebe1124af688568283051c08f8027004614740018015016200144e681410bb61b8c0a58bd92152288a0a5c027023e050400a80b1028e00144e68cd30045050600a80b1028e00144b3800317a242a43238b4710e211241ca83c725a104ee0138023002a02c45c08c0317ca21e42ed8007129600144e68dfc826f1c046084123ad4e4272041c14b06dd008e0118083177a047e01881468107008c0418263002a02c400187cd13fe0f1c6cc904b039a001a041c023010600d600380311fad008e08f80350246008a096c4fd0145048e001812305c6192c27e90cf000e3c1400a80b10892372400a80b108920d140018123077a359c3cb864b09fa349486793e12d2e04ec5b78c11049a08344b58c891c1a04dc2788944824704ec3258083000628347b2812d024504ee00183c7061d04b6001801505be02c2091c003002a589c058402380060054091864b000604b427e8022825b000c50693de80470054ab68003016221e42648023046d00d608f8bbf0c6a000c0968bc3006a0ef427e8bcb1ace04ec5e39417103a226409ec6d713d2009a09dc11f177e000c01a812d0c6a13f40038bcb08e644f2043c6df0e1500d6096811f177e000c5bc813b114e00d46b3801501620bdc0434035802a02c45bc80030276229c003800512ce047c01a8bbe827700540588b79025a047c5df80031aca0f1c043412d823e2efc31a8003002a02c40a39317143e3b0c5bc8b4308920e54629411f8006005405886d3023e2f0c0a388ab143e3494323887116863b0c5bc8449071e00146e3411f8006005408f81239e7e402c55e88a7078e0ef497e411f8006192c08f8015077a0f1c2a6411f800629a44388d1f11562b4208ec45b000d03fe62d8d3521cd03f600380fd213903368fd800680ff00540e680b080070c6c00a80031a5a009a02bc0150a65000e0018c07002a02c45d7805716ce01fc09280ff17ca49a47708987273e001cb8a80cc81ff03fc0038003002a446c05840ff802a02c41a2800300ae2d9c5d78c07064a01fc1d8803120c60a2c5ea40a3900e001a02bc00301fe047408f8bd50062001c0518057022f175405740a3800603fc08b811d023e2f540188007211e300202bc00301fe2ebc03f8125023a047c7ed80a30736005405887c900ae5be412183370b164462051cbd50062028c003411f800603f431a8712823b01fc09283c1002a000c07f811d000e03f40b68959180e2ebc8a98b80823b000c627811781fe000c00a80b1031a1f3c003803117aa18d46b38d0d071e5c54ab58c53170103fe0018015016203fc003894b21b103fe001801501622ebc21d80cd180d02be43d802680ff000c03f80af002a02c45d7843b191a033643c9360814700540588c03087629b4846407f80fe000c5a58baf002a02c4a4c91511d4d01fe00180a3000602bc6468b4b0786033403f86431aba03fa080c987266611bc6d9838108c101fe00a80b100062ebc21d80af17ca21ec03f40ff98021fd484640cd80063234adf8c02815f000c5a5800700622f5405780cd180639f405140af80062d2c003803117aa5b7405740cd8006001c3b88015019a259cb0040cd80062d2c0188bd5002a02c40028b81129202be2448c00814700548434035871e2632001c147006200540588003175210ec01a80a316f602bc9fe8ff6815f051c0188d41004e10240a38031110e58d47eb40a3806a051c0188003151a2ea45ee80a3168a1954b418fc88147051c00a80b101fe26144b383ef08760e9c23583a721a6049c30f4035802a02c40a3803100062ea45b0803516f603fc4c2907b17b900d6001814700622d8400a80b117520fbc21d8a8d110e0d3c01a850d177a05045a283b100962f744038325101e1ef464f8469130e261470c8d6f1d7636243fb880d03f22f6c112887f1262009c349823e806b051c018800316c2000c0a38031002a02c45d483ef006a2f74403909317ae53fc5ec4035868a2f445d483ef08762a34b038b4512ce3b846b78973130e36249258db31f7e045a001c0030276000c05180af0c8e005401a83d128261f24794838f019a02942878e03102e0b32066c147002a4b5444380b117562a445be8b4707f603fc2db81271bed02be3238147110e5b54b1a80a527bd028e00a80a31e52533c03f40a38276) (ReplayFast.packedGroup 6 0x1276403828a814f014cbb684bb1e6e13c42a3849d0142168c053449d8e06591224bc5db206e290c77b93671cd2266a24ac63324e64fdc2878f8100aa15142c185a10b9d123e3d287a1028d0eb61e68f16841b0d3c1d6820c872b523c074839501b90abe04c8aab140e0abc98f44898d024ce41ef441d889e0a520c9c3e10c51008e9fb84dd0c6e4fdc9ba8585083a53740c982330045121e36b83fc890704dc0978035024e4b1c43e844906b511fe40b872507f911e662d835a88eb094478444738e4a02ba238c7c52061119e0b9889a84371fec10d44618dae09ea22dc6d10329116634c8fe888a75c6c5b787bf1795111e09b812f0fea02c221fcbf1024e1dd45f0424f8a02267c4d18303049e098221cc8930cd510de088830287330e741cc8146886715cc427432d8f665c0a17ac2f50659069636e81a48863175475b42a3836e0a8a0dcd6e30371107633286ca803b199400e41758cca05d220dc6650ac905be3328560804f05bc01344158d62009a204c6b5004d0fee359802687e7156c01343e18de2009a1efc6ad004d0f463558026879b1aa401343c98abe009a141c39705050d668e98358878f19343a84081890602021e1c68d0b250f06a8f812e877b099ca5d43b18b52441a1d4c3f30ba10e9e7908126802318dc008439baa22049a1c9cc3901950e1ea8d80b0842f191410b41498baa0522123c7bf048d0dee1db893e86af00a444f43398f4a13e2164c64d05910cde3228ff0863f0ee47dd429b8c8a0a6a18dc4532dcd0c56624812e861f1b048aa430b890e047217bc2d713150b96418814085c75bf407442dfae22050a16ed37702390b36b748126857f565409b42b7a8ea048a14cc8b702810a2ea5380b0850b51b407e426fa8220d6a133d3ef02850996487814084c7388c0a0423d94a6050211bcc3101f908c661980e8844b2c2409e420da0da051a0f9c4d722e907b633f802683b71f447b241d38f421dea011d57f004507361d18b4e8007000c13741c58006232a0e0c00326d506f600188c28377000c74e419f800650ea0ccc0032a5d00fe001803e832b000c331405b8006016a0c7c0032e2d06360018aec82e7000ca7d416d800647da0b4c0031e05059e00194bc8297000c40c414780062dc20a1c003181105060018aac827b000c5dc413b800622d209bc003184104be0018c24825b000c4564127800630a2091c0031799047e0018660823b000c5f740fd80062f7a074c003171503760018b54819b000c3ec40cb8006306a058c0031825029600187da8147000c61540838456548203fc87f004d015e5c68687170100ee3d9917a806f000c9d79741177100d60018cb88063000c42d8c28804703a4b3e401984c228a200ac5f10be6037432e4007800622bc1ac400380ae005405880030dae0a640134003806200d400c80031a4a008c60180070c6a301c0968c00806b000c00c80311a4a252c08e4007800600640188d25077a357c03f894b000d008e001801900623494011851d002a02c43b8803504d200ec3eb8037027a43c4603407f8062006400188a700df108c334403b800600640188d252292001c1de8d67129600de3b8801529f900d63b88057000600640188d25077a00d443d88a71aca41aa01ac003003200c46928015000e252c31a84310d9258d44924031814601fc0018019077a008c28e8031006a21ec8a48423287a009c69d8797007641ac03787c90106385439f8c030d0600da041c003003200d48a4806f0f9201fc43d80a3287a41ac018813680df000c00c8035084613f445380a3077a020a01dc0a3006a00c403788792a5900d601a8031814601fc00c8015014a001c01880cb2cea1f046a0803a8197028c03780a5000e00c403f80230a3a31a45ea8bd11ffe2f640a09251004d02960018019077a229c27e84231b32020e0418786814701fc0018019077a028c0188007114e06f40528d990329029603f80230a3a000c00c80a30062001c27e865b10f6009c45380a51822300492b8591026d029600c807f0006028c0188007229221ec01385d50046147427e865b0f2e108c45383bd1c2a1cfc3a080a50dae432c3418591006d029603f908c814701fc00a80a3000e21ec01d40a380fe008c28e8c6917ba2d145ea8a8d0032005405892610a4227c44f78807101e20344d48d6f17ae4a741059631132e2d843de93d280ff000c00c80150162051c98b907300622f445a2807f16c2568c1a28ff9073e0e1c4b689bb14d6009c5ee92c7245901fe0a38031110e000c0f98fd68033005403f8147003200c400188ab019635fca35407f8196000c00a80b1024600540588007039a00540588007003200c45bd800513de259c19f8bd50046147463480cb00fe52645438b450e2a0e548698127093901fe00c80070062047a00cc0a50196000c00c87c92d4e35ac03f800680330054a4f8019071e000c06684c91a3e4d4405140cd8276099a051c6470199006609d80230a3a000c00a80a316d2033400c92fc819b04ec5b480a516c62d64011801516ce27642df80cd004e21ec97e40cd802a02c42ed80cd00060054058887909922db4b5b8b3a814704ec011851d11a6029400180150162216407e80a310f621e42648019004e50cc76185bf02861fd41bd8beb24fa2d4422389cf009627443278e3b025d050e09d8f548147))) (q (q (ReplayFast.packedGroup 6 0xa3497a82af0f090d5612993fb044a0cdc43e80af054f3ca46968a99180230145e18b990e821ecc1a2947b1b4e36749a18a470dd21b9c336882d12e60f8c14e82a709ed0cde09d8668864f475420c84e5085a182a0cfc28f00f900de01b82c927f2384c1c783271e5222740cf839d02990c9e20c92da85930e64a77813c856f06d48f541d783ae16ba072c08d01c902860508980850b1f0c287847a84fb049c13e8c0a850306bc14e8f09120604520f2d0f900fd05e60f28516803f007c0bc848280af193416482770f96014c0f780571a1105e600f832702da0a0415b801f072a06f40e0838f02f209dc0cd819e82f305e40974281803e04bc15b8395037a0a0413b8e1b019505e606590f102f10a0615b8395050a06f41c781c1003e0c9c093812f100e02c40cd80cb103a0a02142c01f064e06f415b8285146e05b2142c01f028604741938127025e03a41ca81250382117414285d30d2e1c842f9961306aa029c78843338c82014c6ef8510864f007c12942bd90f204da15bc01f0012094e43c848281373fd404d87490601026e7fa877b0ef2094c24d4009803e049c0978395037a002415b881701362074065849d0f8a0c9c3f98881280211c49a682bc864f1d9c2be82f785760b7623890b285771924303847115910ade00f8280852f0bfc44c84d3113508b61168259052d0a46116825905750a2e31e80cf09de2302140c48318b605e6440835a8117254c4f283270116023c3774081a01e1dfa004c1c1003e03a40938143037a0e54040800902f21b5c03f848284533d340c84179825e048c0a185bf024e05040bc41f3904a0a420e7c2ff20460a4444c417982f222644128823101e408c1bf4179a0521a7494240098286049c19e812504d211740f98065080e40a40e7818502f2060452e8a5f14ae270c4ae8ee11e9a25c41b08fc506b6002425b8898801304bc09185bf05fe1b7c14e892f1206092c36b8211100e0bdc0588223125200240fc85e5022a17e41c684bb247a06420f9c143024e04bc0a0812508ba07cc370880d101e1ec20f9c143025e049422e80a785fe408c44c882303bd0206097812302821b74040932d2046203c17f837e810304a47879028803f0e5c00f8b75066616b45c6401f837a0e5c04083950892007c15b827716fa029c6d28b80814f0e5c1ca81bd0102007c15b827716fa014cb9681f3050a0ccc5c68a7d03820e3c0f78653014e3d1c5238a45034235bc33d82ea833707bc329819a803f5cb40f98285003e0e5c1998b8d07f20fdc0de8449010229f41ca891b113a291c52288070da235bc145880d11360bfc1048817010e076c5c084f905b907ce0de83970892020400f83e7072a07040f98b811136369c40b91dd0da208a45be92ef00fd08a63248277076a13e4313862905c6144c08d957f066208a49bc90b30fe64a3488741f3ae5a007c1cb8333171a0fe41fb81bd14fa0e5409282690382117417f90231c3a07cc6d384c307da0b7415b86d1010e18dc31387b91ade13c41404333872e4a3cb6d41c587fa2dd2040c39723be08c45c2833301020712199c3972e5a2e1487881c791022dd2040c85b149a322404094648027098451082950d2e0b640098815253a03b60ef8f6e81030ddc44d40579e8e07240e3833700fa0f1c0409588803f007c1458057072e5cb407691dc85c7033cba640ed90f23b3200fc057037a0e5c00f87c523bd007e00f8057072e29f40de8395024a070422e8e2d140a03b4b9691dd23be209443c8f3f08e22e343b382b7277e13945c0807d123605dc52789f5101a203c811841e80af007c1cb8395037a07041c780570f2e103c171864903de38b450280ed0666181a207c3971702316c44c848716e9015e00f839500ae19240e081ef10b629347a681bd072e0e3c62d8b7510fa2e3444c889b06661b4421a87350b625cb44278807062e0a2c27a849280af0e5c62d8b7500ae21f45c64057872e216c62d8b75148e35bc443888b00ae0ff2199d0b3066642cc62d889b16ea10d4207849288271ae4324860301271394049401f872e007c5c68501072e007c5c68c5b2db509ce20982728a0321e48ee41bf8b7e06fc21e427391520f7c44a401f850a007c3468397110e01fca1641db8cf63f0417040a7872a07040f781bd072e5cb41c7891b056e194c42d823103360b8a00fc39503820e5c0538b8103de06f4443972d050a0e3c4458a5d138636f448d82b70ca6342481c80d31d220b7400f8f6503b602562808094814f06f41cb972d050a0e540e0838f0e061a5c403888b051629744e18ccf1b7a246c42d82b70f2e08c413b8b7d015a029c1394535913a14ce36b80ae8a43113c228841e8a131bd49744281934e27bc2968f6320461cb20f9c1bd18b638748ef827705b9066e029903920820a04a99850903e5025632080530a22145c0ad8017003e066c04a45178236144632090408a1b014c3e893a48a0f1454b4d96b904862424317450180a61f442e486532072419480c44fd8f8a145480e44f98f8a18f497b90ad04b2230227ac6490821034698f80f701a110462078411263d13be31e935289cf22a4aaf83330f1d064637086df112e213c16982ef03220bd2264c6d70d0e09fa261cda12676456c0ef424f903a1e8461b89152686386c52685d70ba617642cb86e11912093a00fd371003d) (ReplayFast.packedGroup 6 0x13a626a87f5103654a226ac3dd17d513165cf8a9b172905365d08449029906b6181811592020b8408a81ac850f444c14389d289870d5c1af87550765128e5ec8b6117ba517cad08b008937126c60f40b78dae17545238a45149e030468789bd0a3627d405b85f10cde290c85e84a3122512de62e83c88967442c3cf40b78d2a02da0bdc5d51a1e05ea254cbd51dbe2ea224ecbaf175657d45d9437181d60dc224dc741213505ee4de85f302f6338224ac70d018215a21bec52306f906565238a4518ba434c0628105024a065201bc879006d00ae2bb8f42805300b4014802b26e629f2243c26514f90e666cb8a908333301c61b8c02806f21f4660819910fa00dc1ca839910fa121a244d69d29ad066643e8037180e066429a4487a9e214d2240c0d30911111e2ea868f2bad0f26992854886c30e7411242bf97d20f745ce413797b22e145888b4e806f21e443e8037057e04dc32f820f8c721f0c223416ba2822dbc0b58c1882ef15c439c4037857e04dc01b801f1b220b2201bc037041d01a62e584e1079100de43c8037176a2edc5d58a9b015d00de15f81370e0621f41b08563006e3ca424383551b92538440d8823104a12043e18aa517d62e7cb2385d310be044c1a296a5148e291452881f3125205dc4b98c5d11aa36b44a386051d0e3ec41d2806904060aaa1aacc1f17da51845d0885f068a291c5228c5d264a0d52243d69d1b391206b4e881b104620948ee8beb297e5c9419e885f0226291c5228a51053a37a462e88d5126a410c7c393930bc210aa239c3e10c4d11c631c87970146111e2878c40885b2e8455496c5068a442c216442f8a1e2c82216c52313a510ae101825487d310cc1f444198aee15e475043c98792161a153c611054d0afe43c813710fa0afc20c8bb123063a9c5cd4419aa4e10ac3fa8b9f29e20e3420c94ea88573674a708ba1071a106636892a8857f111c43e8419057e1eb421542bfa85e00dca18952705ca216c5238a4514a2343c33d88d523b23efc14a82bf0857303ca7a92c6857f1fd429f94f1057e4cc220cc87d183e30443a084188853131445e4419862a2e845f68037253e2f72207d2ef27c504de43c813683f731746d991d9070207ec9c943539bb6343c4e98353194d0a2ea0087c505150fee2e9815e87d31ce442743438e061e7a089c6ed022602220b4c38513a63654a3382690149006600c8832826f1c0c01b887d06862f2460f8b9f17b653c409b891b148a36cc5da91d91136294446a8c5d149a38ec5238d0f0f72227455282bf21a60d1488582e107f60fa406284c70e1e05a21fdd3310c2e1d7c30243e99b6647643dc879f05c2175473d95370c090f1e225934286b31a3c90a43438e0621f41a183590733206c2b14359976e06641ac889b179604bc40b94e107321e5c3c683150486217c62f96c4873320b4415860f025e216c5238a4d148a38ec62e94e1102e2e845db83152d8a0d148858b210486031427890ad0082583a1acc03717ba2edc0cc8bed28c2226c097882d062a217c5238a4518ba0d560ed8ba115520c541a29671084e177421b434390fa0d0c96387f529e90d0e0c7887d006e04bc5db8aa917962e845ee8c1109961ffc7538801105a02bc2ea877d2a6e081a19bc45327fa5bda19acbdb17ba2a6c5e842bd8f8a23a201bc335006e21f415e8bae826303540838130866b00dc43c887d066a10ec29a8394866b2e645cf8ba1103611ca193c33511e50c3e3a0909e857b34b405742a7a4220d0a144c00b0952142a0ebc4811785074681b942e82774adc9778dc917d100de43c81d103ae094c43c813b0d7221f4794803703a2443c93780d3051213943248e1129d61b441da85cd2d2a18a2144cec3003e063ca11949119260fa4ac992c7176908bea588574841f05cc09792c7057904ee09d81d110f2075e43e8f292a0a27e4a7541d190f20d5209dc879015e0abc01b884d10fa3ca431894eb2a0a0ed4368819c806f04ec20c8f2923aa1b0401b93fb078e384c01b419988762e820b4c46908d607440eb414d98222e8460f8b5317da0d143a08f34806f21e409d84191e5247541f38253006e05a40cc830f10be29145288c5d11aa22ec7088da5029a49145a3419982d204ec20c91d50d820c9c12980af1a5a0a9a0b4c13b02d210ac214821682d304ec8ea86c102d221343188603111e0d620b4c13b08320a2209dc87902d204ec07c864d258639fc0cc83fb0d7e08bc30484d5041e0a34abf8cd91a960e62107c87d1e51066609d957302d104ee0b4820f25860cdc09d81990d7d0fb681b88990dae2f92107c13b0c020fec107835502d20fb4a70872507310fb6319850f092a1f2c651413b841e04ec44a420f86aa21f40b486b9041e197a1e3c28d015d0a261b080ae82d321e40b4419986e608bc0cc416982d21ae41fd842f05110e665d791bd1b390a26a8286d7051106660cc8372854f0a9c5d74199846a06620b4c87902d10e565cc91ad1d4d0e3683b918111310dde2c083a886c30d845da8bab15362eda1b0c36117d62fb47a28b9486c31b8c977907729e22a6c5d0416982d20d5605782af844a0abc3719504855f2fac5f68441258d0a366a592ef17c905a69fd8355109a18c4301816910fa171c25984e90b024bd4a608a0a82d318c4301884d01f6481498f92e309ca08ec0b4836d0752)) (q (ReplayFast.packedGroup 6 0x7c7618c5b17424c8c5cf4037806e108c9cb418ba9c2316ca3b4163853a0b8418082090d1631da0b0c3c50335024e17c82468083065c3b88037011202bc43e887900de083c0b0834f067a007c020826510be291c5228d0f18ba062c9de85d5088e1b9c37489d30126456c14e89350019024e19e85d513a637a41a7801f173e44543a79325012501061a7801f067a2aa45ee8c1f17422f2c2ea80410f2e114c3df940102c607a406980df16a618f4277957f2315058e224877118ba489487385070e9a1d3c1218163062101065ee85d51796307c554877110c24d645238a4d148a1d343a789bd1c76317402090e716de090c3e293d52802058e8d2851301720ba44d541618112065c43c820f015e21f4037816103a2058c2ea818a83a32e1c8668b7482c702240cb8879041e183c057887d0ea601bc9fe845310b6291c687818b277a330c37386e902c607448ad829d221a0e8442d8a4518ba293471d8a470ee243341a290e701562c845e493430406012c27888f7094a14aa0e8cb9f17221fec17f8e7b10d5058e22980372a6e07c4b114161815e21f443c8bdd183e2e845c48bcb0baa0d149fe8b6f07423abc5238a4d148a26f44e98e3b18ba114c020c4491bea434c08290e70492090c1a2860f0e06074445188170fd21e5433b84f102c2058c020833a83a31c0c36886e90c5e18a4278863d00822d4a0cbc06f011221e40578335029a21f40e88aa917da307c5d0819708921b8c1cb827310c21e5c45188170f161e34278824320363b3cb624273872e1b8c224833d148e29146878973137a109c2ee8c5d1b6e111c0a488a31cce057c306882b07e20a920e8c0af10fa21e426a4197806e02bc43e8bed17122e8437184232a1a4ff435e82c30476538a044c879011103261d485f481270b844bd82fd06050036006842b21cd0226037808901463b2ca70809310b6291c5268ddb191234bc0648bd7181a303c5368fed122a31ac08bc1b50b2e0df2064c089012621f4a7584492819024e0448ecb014601bc01b8bdd1822306460f8093003e2e2419e811703a1024e60f806f17ba00dc21180af10fa17545d0849b1d1e291c5b7960d07720e8c70a8b53001e2f2a044c06f0126032400f848710be291c6878de901122f5c5c1969f2306303c0cb8c5b11363a64227845104e61b9c22382e112f60bf42ea9115084e0c0a17ec03708ba221c06c913706ba0b54205408980de024c064801f090e1c0c044885505fa062c2ea81112b810bf67f285d504e5022604980c9003e217c5228c5d148e121c044870306a63b0cb978b87173e21dc088938105f90d4e03780c90126007c42f9431148e343c13993812846111c00f885f148a3174243830f90ee0bfc12b427384e600da064c87d032e01bc43e80af012602246f18a47148a31740c585d5015e4ef437486e7006e108c17e838f01921d041d083a316da139c5a840c99a1e00dc21189d30192572a17ed3bd0da250348ad829d0892434c62d8935068a041440b8dc502d1062e5ed95a3258d024e044806f006e2aa45ee8c11183e024c00f8b89067a07442ea85d707c24aa40c78bcb10c2132c5238d0f1bd237843ff880108c6153c1ab83d703160f020e8cc110e820c3c1a940938e8201bc5ee8037084602bc2ea887d17420d14747892916de26fc1dc836f09025432044c879012602bca7081d080db2fb43718bdd00da4bbc3ba808905fa16640d88018878f2dec2e98b7c8753036429d4353831e2f2c43084cb06a6291a049c879012505362ea902e8223217c522915b0f5a317488584491b4e316c869879f03e6044430983c681270ea40a6851d01261dc4037840f10fa065a207c01f10be2914243887d1d86103ca2d8ead2529103e3d6885f148e4d0cb97917f23c22f6c99683df867a044c3d6923305fe37843a1829d13420c04256811108c90ea60a68093003e01bc01b8bdd182251845c4833d21960c3e20b874116de13cc06980df16a607bc938414d90f205320afc11114d505360378093003e063c4308a47284605345228db7090e02bc20783350baa0cf49a1917f15360adc371815f181d05366088c1f28c20c3a049c093006e21e4007841307be21f426a814c812721e403784130d020f7c43e8335032e4ef42ea803b0dc62efa037c6b9006e01bc318860301261ae403786310c0621340698037115221f443c8501003e3b0c26283a9014621845238f551bd243aa1d4c631075253040ce44c5806e22a435c887d1d86007c42680d3098a028c4308a471bd242c41e044c58d7218c43018037115213141d4c1ef0e7a50641d485310a7a328a262cb89006e22a435c887d1d86007c42680d3033a1bdc5018cd9031e218444a8a4707ce31ea0cec3b50c623e040ce4413aa1a00da037c0af006e22a443e887909d2142c0378413003e3b0c27a83d90989142e27480af10f221f40518ecb0a02007c7618861148e274c2ed95f88a0316e401b414daaea0532274c0af006e21e4454887d09d201bc00f8ec3082613d426ac4c5219a135227acba117da2d4c2248c2e8827104c01b406f80de00da274c0af10fa21e427a8ec30a0213a45cd8b9f172a176cb9745019d86007c6088c1f17422fb45c4874108921b8c2ed8fa1244a41a445184f1148a090c40b973310c113d6057803710f222a443e8423122e513482d814d098a) (q (ReplayFast.packedGroup 6 0x2ac4371927501b5051601b942481b7176c81b92ef24220adc535843703e5015e17680090c8a066c3e580db100e015c1ef8bb1153a0bb41528be710be1b8c5238d6f204e203c99689dd0289015e00482ed01b6201c0cd87cb0c8a015c5a683df17ce1b6c42f40db806e066c3e580090c8a036c1e48bf107bf0ed42878cbc879300dc38e40db806e0bb460a8c43148a3174523938103360a9422e805716ae0cf417f8877053a0a5401b8de9156214fc72780db079232c43ac83d789ee274a0cdc2ed054a06340cd880716d221745238d6f101e409c5228c5d149a3d349c0851d0e062a744068207041226dc2e08c6110ee0a520cdc03705da063442e8a471bd24e041528ab1182a2dcc1eb91d90702066a1ebc037182a0bb40c6885d148e0a94a408de9040a0f2601b8ab110120d7a1d9c037284d087e794885f090e291c6de8005043d0ec65d784410a85070e22081c2875300dc5f88b57073636fc82e439787fa2e821bec07f183d0d7e19e804686bb0ff4a4f42ed98220bb442f405780120f1402b435787da0a3444b8fcb20010c3e5db91410a850bb605b82a5148e00143fe90351741045e5f681099b6e176c37190371b463bdc521801881ab0a2424b40c9870214e48c8877c816f00dc613408f8b320062045c44922160f22027c6d71ef500a60258a4f1ba60824105891f11fa32ac0734009806e05b401b8fd7006e013c051800900523054a1b8c0117063044606885b101e2be44068c11149e27d454e82090212267c5268c891e9a594c0608dc91b4228c417c82ef00bf10f41354029809e017c00f808b014600a202fc04f003e045a027c0371fae00240278b83003e00dc60a8c0123a2167ca66404f803e00dc0278009011600a442f81bb031e1eb43d98a4700be51e46b7800504ee547405b83fc809f007c01b82cd0012022c0188a471bc237a46878c0b184e2ac46d0808f067a408c17f82e10932420cb0980c913a637bc06a804e811f00dc00482cd00620d5c5224009806e3f5c004808f17060704187885f006e063c5d88c11182a2a745238dbd1ade150c407880d05da11c49968be6861f00dc5d88c15153a21740e9cdbd08f9023e004808b011e074c3d68bb7155246ac23e41d3838200a2047c0370012022c0e08ab1059a309c5dd885d148e29146f48c5d10164764b5d833d10ee36cc821867c811700dc70b4009806e117438182a5061e028c0458009153a30545e28c11181a246cada8e1b15f2291c5268a4f1a1e3d3471d8c891ba6203c406889b041601ac1208209036a23744f589231956023c25c84d31462026c2968339009a0e5c098408f913606d404782ef05f2213c0e9877f09f6147c34686ee801300dc045830f054a00241ae408b806e0c3c05182a508ba1c0c28e801f10ba0d745238a4d148a2a7460a8c11181a35bc7a68c891d46203c40695b51b92082444c81b506be12e42698a3103b61dfc42790bd049a022a1afc08f05de0fa21aec0a30052045e01b80a310ba291c6ed8d2f149a32244bb8c1d19e2226c70788990e7e045a187c037061e30541ae818f054a2f1457c8c1112362914407880d18ba0bfc43b8a3127020d4a187c03706ba00241ae818f054a00a401b80b5061e01fa1aec037054a007c1ae8c1518225a7c19d885f006e305454e8a4518ba203c40682ff10ee08240ed8a3103e62f9c44c86e7048d05de42f8a4d1e9a291c6878a450ba619ec0bb8c6104e5013e01b851d15620b346138b5710ba0cf413b8a47149a29144948b73290208146f48d85246e20243da80e1009d0d76152805f048e0c3c2388028861f00dc42f8a471a1e330c2238a4518ba309c9c0830e80bf217c5238de91a1e14743b8835d0052204c3d6805f2e4a2fb21aec037148e343c1cc8a45184e2fc433d83de854b00dc7b2402990be291c6878de91026017c6ed80290549017e429805e86af00dc6059023156251241fd8bf080bf21443a2805e86a701fc570405f8e86017c261433b880e1a84070923e8633101c35080e11a290c465208e5514da0be425742fd880e35d40c48c9285871a7c2638d3e854b21745238d6f1bc220444098ea3040e118c84f42818e7e2a9c43b87368493092442d427390be29146db8ef703b10996132847d175509966db8c5d0ba647fc33d8ef704120a0c170425390be121c124c2ad148d091e1f092a8843f1b345c7421d967e0b9c5ca41eb98ba278a01bc03704a5032668789d32c26032206ac44b0412035410f835e81eb0eec0f580f502b507c65238d0f17aa1754ae441e9949e27d45268f4d148e37a419e8c610e2a077c070818306b9055e31b8156804b0d1439f93c9268600942eb828083a3031462d415782ae2fb20e7c5bf032107360e68b5882f7291c36b86832046073c6d6817a839b477c5808b8483370cf414a821c829343c40e6406fa1e2439c869834508920c6201bc03710f201ba05bc01f10be293c4fa8a47137a02dc0cd86d70d063a6452181490929066e00f885f148e37a45ea85d5033502de00f885f148e37a42ea819b0d061b5c06080b702f622646d681f28337007c6008c0716962e0464787ad067a3bac1d984f2832b183c6d38c5b08921b440ca41978dae062e87b8b98815f1f2c1d84089a88a5492037c87d277a14cc020d119173100de044887900825384057887d00de57dc2ea818b006e) (ReplayFast.packedGroup 6 0x3dbc1044053803e025c134812508ba062c029841709ce102c1eb83f1016e08a43d08dc910ba0f3c19e8451089e226452687d10dbe3d346448c3d05c206447fa8fdf0e0a465c12787490605014e22e812503160f5400f809704d2014c53e91df04622e045c28b891d16226442e8dc916fa291c5268d0f1e9a20340c881cf0b621c145bc850d1aee28dc25d8527030e17e45bd405388ba04940c5812d003e0f141348053153245446018c0705be372442e833d089e10d452682fd1e9a203c0428567092210ca042c2090b7a0ada029c45d024a062c029801f090e0f04a22808480a7007c2438269024a117402983c10aa605e47ef43c190be291c6b79029149e27d44078da107820bfc81181df1ede2b521e0c85f149e27d46e4880d0a4105e600f80970bce5bdc42f8a471ade40a452789f5149a38ec2438753024a30645e5939d067a408c81e829d052a077c46e8997009a05e47b7841f205610143828d7681cb0cf400f80970ea603941c283c11c4e0944202822282f3217c6de812504fe12d434084052ade49ba029c01f10be291c6b79029149e27d42438097024a11743e880530c8228dc0bc8fdf0d2e35dc06084050aa6203420f87b105d21c5400b85b12561154e00f86971aee101442f8a4f13ea44ac0608a471ade40a424380970ea630640e5903d01da1f520c5c4e90316154621e854f89a60fc2274cb85171243c45ba418b83163b0c00f8c6f090e217c5ce8ba1149e1e846e489f505fa2034407852084530fc405b87a107ae246c26284d309d208a452644019a1e0e642004517948e001428b8b988a9b35bc94e933b059d152e3438bd487930f241d9443797a2455c5d44289829a151c42f84870dc6291c52289bd1b6e368c0848ef725de290c535901b051210dc1704549a5de04722a3c14d023a0ecc5be8b4717a215163468ed68a7b4bbc1d9453b91022e1a29cc85f1b7a150a29acba9151a11f2200cd0f080245da299c3b308564bba0f5c1eb10bd08565ba8ec308924c9410a41eb83d629120e9c1d310bd0cfe0028967067e1124298cc5b221640943cf41fd887607f49e4879e8a5b409c463828310ee14e47b982948a3f0ff45cc4437884e10da194c3fd050109ee3438a4f13ea374c6de86d70992226452180c12256484c00c832904f5146e7998b3a8a2f2e4c14081a51729072e5238d6f2052072a24ec881093a110494845119b7a0ec2285cb87297e1b345da41cb900a200c0e58206893b12745da450784a20aaa280c07f082513ee204841500f913d60308a74883b025c0b6427d87ca234496e41cba046072c44c889b0dbe107201bc03704f9008e01b8022887f00dc21f44f3806e4f02274c03721b9001e01b8006800700dc00144e7806e25da26ac0372d2d0e9e01b83a689a700dcb0b44c5806e3dd2261c0371aa912e601b96ba802300dc00844b1806e505a257c037196510c601b8430895700dc6f7449b806e3c3224cc0372de5125e01b935e873700dc1cd4495806e4faa1c9c0370725120601b967a859b00dc1664471806e3f5a232c03715a1118e01b9448889700dca3c4445806e526a018c037006105b601b816c816b00dc05a42c1806e0b0221ec037158910ae01b94f2884700dca5b414b806e052a20bc0371561104e01b8c22825b00dc0964127806e049a207c0371775102e01b8b8c880f00dc5ab43fb806e2f821f8c03718390f5e01b8c0a879f00dc5e743b3806e2fc21afc03718290d0601b8b72850300dc5d2425f90260d020d3c1a704bd025e01b8097182a2e0c0048c0d1822311c523800517361fdc4408c0e837f0f3c31441af835e026c44b8384828b02cc1c44097806e00249e580370012028c0a2885d148e376c6978a4d19123d94568873f154e06fcb6c8445012e35bc40990290e6d06fe01b81450012028c42e8a4d1912450c39f8aa71e9a291c7b28ad108ba0a04adb8c271132383c370829504c225444d1833d1602274c0df84aa850300dc051885d148a29346448a471bb634bc62e8d6f15a2204c8148280828b00dc00481451eca00dc051885d148e1ff400294cd100e40d2176c6e908a2227212bc79b10ba29346448257054f0fe438f425790261e6c39f8aa70e6e06362248a7e828b00dc0048b8d006e1c0c60e879b0e7e21745268c8922862a9c5238ab1031a183c61389771b9222640da81450539063601b8c1d0f361cfc42e8a4d1912450c5238ab117e2309c4bb8a551b9222640da82a6828b15ec19e8ff507ad00f601e820701e3100c38f40d590aa0d3477b84af04c20b8480d89b30606156425840098766002403f4057806e2ac422e835e80130bb415287710012015c0788145100e2a7460086870dae373c5e280af17ce0fb4412882310be291c5228529137a36dc06a4145831a21745238d6f204e203c403885d149e27d44068a9d1802082434386d70e4a07cc421871081e300dc02b82ed156230546058c430e4a4e0436b8a47148a205ca3f8825137a36dc61180db01e22f3c7788dfb0d1201d412b40f1806e1dc428e8b0517e2387406a40db806e03c206acd4b0dae176c06a8a8280af0a9402b818f10ba291c06d8005028a2e6c1efc88107650ade14b884e828b0bb440380db806e0bb402b818f10ba2f3c0a28c15148a36dc5238703054a002406d8bf111ae27f40cdcc5d0892352444e40db806e))))) (q (q (q (ReplayFast.packedGroup 6 0x111c0d6816301b244dc16a8c9282cb1c0c440857b0b2e126a085c63d0822064205dc0010aa1026e00f80968003007c000405f85a60bd4427400b90ba40f414a89b512a20b844d8829d149a32247fa84f7101a3d3452389bd0fee042c17a8693109e35d42e0817d013619d400585568003017c00080bb0fee14ea02fc16500be06bc5f486e31132538444080ba82cb014c0008097035e0cf40b2805f17d202ec0f388990dda1bac17f93e882cb0cec17e8bd9075a5bc202fc00102ca06bc0d893cd00a600040b281af03625bc404b8a3717b2017c0728b4e83630cf442e880d27020bf45228c5d101e0bfc43b8ad4835f05940008c47148e35bc813880f1bd2203440e938111321ba419e903d19b621aa0a2cc47148e203c5268f4d1bd205120c8c63103de0f14ac480d082cb0ff405d414f9b921e8440e8899036a311c5238d6f101e29346448f4d1bd22034751833d089e336c2bd8f790215051619e8cdb021503962ea8544817f203c4068ea3041102ee2748001017e02ec09b8a471bd2001466e8b9d16b62e5440e86f8817709a4000845d01ca02ea05fc00100a602fc09b8a47148a35bc6f4800518ba203c66e8b9d16b60514813880d04123b0c12686af251206c485e82ff05c1051609b8a47000a2e743d08b5b149a32243078703103a372444c81b5049a0bfc1a84137959a311c5b540bf812e000402982691d8602fc5ce8499000a291c42e96f1146e017c09b40bf9d86117405f410b8f42207417f808481cb3b0c05fc7a1188e0bf45238a4d1bd23d344078cdd056d02ee6378b9c800330645c48001041a3ae45268c8916de1ea413a824d029d000600f826917123064029870308ba217c5238005174202ec0728fdf17122aa442f8a471ade3a8c5a98a4518ba29346448de9012e1d4c19e903d10ee04b400087a7058602fc435400190be291c6f48c87148a317443b903d067a35bc75180df149e374c5268c89021638a44178597000221442ec85d70f02094417d82228003217c5238d6f1d46037c6878ed70bea274c34f800103e902fe4178aa71fea21443a480bf0d3e3b5a085c24b053a248c46e81e31c8d039605d8b531712217c52380051742293c6e98a4518ba293464489bd1bd2025c5548c1900a61c0c22e8a37067a40f443b96f71796407c09683fd217a444c125829d05c22464491820903c61a4409881af02ca15b433940bb9712217c52380051742306405d833d1102307c51c94611832014c04b8b8910be291c0028ba1155202ec7ef8881183e40f46b78ea3149a322402f96f70ec5017e1e281ef00bd02ee0928b8910be291c0028ba1148a31745268e3b1bd2025c1348c1900a61c0c51b96f71796211c81e887701762fb48f3943f06c902ee5c48877207a19242f383c503de049413483fd217a034420880910496562449888ff086a039204ac6ed089a227202fc7d1012a0cca029c05300be102c1eb83f1080e02dc05d8341067a30dc20b83af148a317412692890216041c61b8a45149a322470d939d1f3a14da05dc05f00a6101c22e8269017502fe11f820b126206f205dc3f1016e30dc5278dd3149a32247a6840b075e1e841eb84e709a608a470d8451089e4e740c886dd053a1c2446e89a100a202ec135405f80a6523c02f80bf17022a646018c0705be2d9c89f8b4b188e0cf44668a4d148a0bf46448c5d0712041c40e8ee71fea1d2445840bf80be014ca4780bf14fa08c45c28b3d17122d64a278e1b039a093452286e10dbe21444298c5d028902fe22e805300be02fca47827f091e386c6e48487067a1b8436f844f05fa277c17040bfa91e30645548b6f16a61ea475c833d119a29345228a4f1b7a361464489f5049a31741c4810702161abc3d48fb7089e14dc14a832b1f3a4a5c05f41bd84463b1c180405f84d2014ca47845d00be477c1188b81170a2cf45c48e8b113221746e48451089e1b7c5268a4f052a0a747a68c891ba623644d081cf03220144135870901770e0c09a405f84d2014ca47845d01762a648a88c03180e0b7c6238dc9067a293422782fd1e9a017a05dc26900a6523c22e80bb090e217c5238d6f205206f44078da105f20bfc81193e685f3217c5268f4d0f420ade40e8dc9101a113c04241bd80a6523c42f84870317072c81a412d880a0b5c46440bb84d2062c632848718de291c5268b9d174235bc7a687a1103a40f4814805f901e2034042405380a6017c205820d012e0d041f88eb9149a322405b833d148a31741268389020a1abc0d88a471bd2123c1eb841709ce4e7417f88991fea3b9c3bf82e10da2118c3a484f1060618b405d86411c4e033486d405f80a6049422e81bd00be2e0454c91511806301c16f8b67227e226475c8dc9067a2334526844f05fa32243bf880d094d017e02f8a7d23be08c45c28b8916b23a2c44c944f1b92093437086df148e2934527844f053a0b846b78c8913ea2684407880d04d608242df869d2a95017e0de812d04fe2074745805e84ff2dac19e87bb05fe0bf446690231b424f9a02fc1bd091e3ae440e8dc9148e293452788991ade3d3464489f50dc21b7c814880f101a121c20f806b05de0be44d1805e825b06f460c8aa916de3ae43d4833d049a1abc5268a4f119a0bf4228844f191227d47db81df025a0b8213acc1917422dbc3d4827482f3112ca22827e825b) (ReplayFast.packedGroup 6 0x7422982051d862a0442e82fd148a03b462e910a82530cbc1e287c504b65c02060c0450c7a049400080090c1e091c23981930a261454abf82e301be114c42e80c116b202ac0e240c1808a000412380090c7a11cc28981932afe145417180df08a621745238de919fa291462e8a4d1c763d346b781ef01820ba40828077040a0ff443b928917222d6ca3580bf03e60b8444c8297235e09c442740df878a1f14198822c81830f8431e83cd221e0ddc39a4077808a2e2455480c100ee2d4c0728bdd0c6202045d0885f148e29146b78c5d0a5a40d203bc0c100020024022812501be527c094801d8c7a07bc79f83b501a2104402c839105c601dc158809f07ca00740ba942902a5037e022863d024a03045c4800100120f1427e80df0253094c5ee40df8c7a07bc068808105c60c6c5d040c19712183c0228703067e0e5a053d23b1139017e06f81e10bd9014e1f083cd033a4b72022c001003e002402980b707ae102c20b845d00be0ecc231885f148a293c62e8db7204627d46d082ff11320a7440b89a101820f3c71092750252029c092810f1d2e0ea42ef87c5008a0d02060c3b30ee2147479f83fb087e12b4b92405f80a6102c19e8001003e002405b83d70ee2117430780c1080e000c5268a451e9a38ec62e8da105fe408c14e8295134225440ab83cf098a1ee483c8df10682017c40b90ad04864a241c2812b039e37ea0abc003148a31745238d0f080e007c004840b067a0f5c79f816507f6108c86f83fc8183183c000801f00a602dc1eb840b0ee2117409280c1079e246c26287b9149a293c71d89f51b420bfc811829d11ba26846f8804d02ae1b5c7788e210d12029a0abc3d7148a408c6d082ff05c2291c6f4812508ba04541fd819503d2105c22a869500af086402b41158c6e066c19440c187a60022056cd811519023e2008bdc80a7007c029800108ba002442f8a4f1b7a27d40478a7d17022e240568b7d1ef6290c0d28b7b1e7e2de47108075101e05f2047c05310be293c6e98a4518ba291c6f48001018252cc0478c0716962f94407833d05fe21dc996901f06fd023e42f8a4f1ba652cc5228c5d148e35bc3b881b110be293c6e994b3148a36dc62e8b53288a2fb419e932510ee072c82e808f11310306029885f148a31745238de90002117409280c119fa0454603826717ca203c17f8877108e04c6996837e822b217c5238de919fa293c4fa8a4518ba35bc00481151e7e06c40984115948a31745238d6f036205e2060c12500a6217c5238a4518ba37a40608cfd022a301c5e18be5101e0cf417f88770f724cb417e837e822b217c5238de919fa291462e8d6f0362014c42f845d024a291c6f480010012001467e8dbd02f22e84a228bed1f82072c0ab8201183e1a04148871a8183014c42f8a45148e37a46b780010012117479f85171fbe33f40608c0717ca02fc06cc2ff03b50306029885f148e37a4000800919fa117479f85171fbe291462e8d6f1a1e05e40d28697017e36840608c770229014e00f8053213a000406c8a7d17022e245ba8b59159a1eec5268a4f1e9a27d46d0818b167a06445bc85bf0096203c630831d09421b840be4191801211fc685418b97122b3452789f50f762e0453e800100120f4c5bc82ff204616fc407817d0d3a55046ba40d990be0644029909d148e29145278d6f18ba374ca59818b01b206c617f8877035d062e0c88053149e374ca598c070316527a0c8c05310be0494000800908ba291c5228a4f1ade37a462e89f519fa0f4c2298131101e0bfc43b8847035e03b4935413188a6301c5b79029067a23348119325083e1a6c7b7912b03bd014e00f826900021174004805317022e24098885f148e29345228a4f1a1e3d3462e89f52046368417f829512a206445bc85bf0f723f2c2a0805e83232e048118b3d171229f479f816516f621541a3834908b2203c2fe4131971209a43078771024a09dc5bc891b0b7e1ee45268e3b2046368417f8295053a23644d0804d1be1014e029885f000200245238a451ade37a40028c5d19fa04c4407833d05fe21dc0b281af17862d2c3dc901f01da06420d7c80f205205f20c8c2ff101e211c28f817d9b420dfa0b2cf3f198e342c121881707122264082845a8263291c6f48cfd000a301c0c58ba080a7014c42f4081867a00142248e1e80a7000413b845d148e29145278d6f1bd2001462e89f519fa014c40780810f722f0c6d0902920460a0c1bf408199fa21dc141808081db4e041bf4081908e203c092808101b3237c5cc40bb901e02fc406809b83e60212040cda101da107a029c001148e37a467e877108ba301c0e58c1f04f601fa000c0bb000202dc1f8840b0102101c1d78c47149e374c5228c5d149a32245238de90f42105c029870308ba139c44c889b036a0cf41418ff507fa42f488982e1052a0c0c48e8131231e060c6554081800202dc205809b041a04dc5228c5d149a32241a083f10f42105c02984e711321b4404086f90765020631e824d01024a2204dc0bb000202dc1f887a10816105c273809b0766007c6238dc911320cf452681b5089e1bac644829d110252147fa83010826177c8ac409b8002139c04d80bb024a02dc1f887a10816105c029860f003e311c6e48899067a291c5268a45086a06d42278d0f1bd2322462e8ff502160fec0b291132702)) (q (ReplayFast.packedGroup 6 0xff421e4033805e02dc00080450012083c1e787b910ba29143e28631076a348c0cd828107fa104408582dd006500be00f805d00720004004802f008a1c0c0288a7d17122df459e8b5910be1eec5238d0f1ade01bc02f8b7880df217c5278dd3148e35bc407804b00de24ec445818503120dea028c05d00720004004802f008a1c0c22e8051014e3cfc2a3885f148e29345228a4f1ade37a40478f4d18ba36dc6e98076814f0144017803900ba217c5228179012736dc04d4077a65a203ca59851d0f860cf443b82ff05c20a5405f891d168a2d847fc8e5b1f0e407c3dd82431956400c09a827107d101be996804b101a01bc1048a4d1b0a07cc170889b05de024a037c85f149e374c37680a680bb00e4017806f00ba29f45c48b7d16b21b8c56688990a52071c8ee405d80de00e4017805d02ca0424185405d80de00e40008009005e1dc45548bed00ba3cfc229885d148e29146b78c5d00ed01be01c802f00a229f45c48b7d16b22b345238d0f1ade0bfc03783c716f6540c05dc80f04e501be0288b89005e2df401c8b59159a291499680010012291c7e082ff05c2251c6d68c5d12e6011432483cd0c0e40b407b81f7263e0b141fe8b891d862dd422490cd0756434a02fcf3f16f6540c407817680a300e4017805f00a2114c42e8a471bd2211c52282ff18ba21dc67e880f07fa04c4a5a405180be011401c8001001200bc3818f3f10be291c5228d6f1bd231744078cfd067a21dc17f805100de4cb417080bf16c21eec17e89dc80df2204279405180a252d202fc03906b9017619e8bed1552518442f8bdd0632291c5229725022637a462e88a1264a0762028d49f040a2d6c40787bb1502002428e8f3f28d62be40bb4039805e017c02e8b7d167a217c5228db705ce2e245be8b3d10be29149968a4f1ba636dc62e8a47143235bc6878a7d000200243e28269008a1c0c3b8845d05fe3f0408789e301220a741308b75126e26cc0288b79233200e4641838904860954801820303fe155429d405197120bfc9968fc1052a247446c810f0a3a3cfc0288b7b026a540c655405d80be0004004802f00ba01bc79f885f148a36dc04d81650f722d0c1738bbe81372fb41738b5280df000402e87710a8e0534243885f18de1b8c05d8a47148a0a247ef8d6f1b6e368c05f8a431dee0b8202ec26908ba01bc02e807f01361ee4ad6409b90be291462e8a47101e29347a68de9090e211c4068209013501760008045001201bc134870308ba147479f848710be291c5228a4f1ade374c40780bb1fbe02fc4068ea3123e0174655967901b22d1a05dcc6f17265354a2d813280df000400487c504d21dc45548bed16a6217c6378a47148a37a450c8c5d1b6e0cf408788771f0e0a0c80f812d2512090c80188990dd60a7404882e1126a253410482550552080c3f7837c80bf0004004802f008a058402f8a7d17122df45bc891b148e291499689bd1b6e0bfc7e08261136601bc406852915364bbc0af86a280df017c5c48001005e0024022816116f22df448d8a4505fe4cb47e0824b12320a7449a8c5d149a3d3452389731ade343c3dc8a7d04d21174040806f078e2dec5ba8f772a0622048ee80ba80bf00040178009008a058402f80c101ca05d47ef848710be054c0b241758002002417b804482570a4416e902c8213210481b40e581ca1ee40b240e5977e0f745c840c180be0004004804502c209a422e808118de121c42f8a47149a29146b78de91e9a31740608fdf101e02fc751880d01361ee406c8bbe813721dc17f809a81832e443dc80c0810305841e682bd2059017e000877115522fb442f8a47148a35bc62e805f00ef14b4084405f8002002442f8a4518ba31bc5d08283148e35bc6878bed155201144408c1f100a017c5ee94612a0609ca02fc3cd057500be00f807700be00bc53e885f0a5216b45ba402f80ee00bc02f80010012011410781650f722d0c0728bbd0c6202040ba8b90806701140008631076a0e44019827d061a005a094c0752435017e022802f10be291462e87030c1e017c59e83fd042902ee17f880f0109017e0008045005e014c123807710be291c6b7880f000a293c6e98a4518ba29347a68de9090e0114381845d0252114c43b82ff108e04ac05f80bb123e0ff459f805f172104ae5a28b61177a012c4ee885f149a38ec0f982e1235e2262094c85f148e35bc4078a4f1ba637a424380450e06117413481290f722d0c5de81d5067a407c05f880d123e0174995412984d2217c5238005148a31745268f4d1bd235bc22e80c11fbe3a8c43b82ff017503065c9887705fe211c05d402f80ee0004004804508ba03041e9812914fa2de43dc885d101a291c2948d6f16ea042c5bd85d50d1a19ac017852682530304094807682170ed400e8391021504a6000804500120f4c094812b02f3114c0b2c85d148e29146b78de918ba203c8138cfd05fe21dc076412b84ee05940958fdf018e1ee413b81758fee22045e44153948e29146b78c5d017e0bfc43b88411ee60b82063c68d0baa21749c08a47148a343c6b78c5d099e02fc063412b867a04ac5c8868d06761ee40a9416598b6369c40b86d109f1054e42e880d270235d452283f5080a31745408209018f0bfc063412b951a2e4c5de85291e3104a6022863d0002002479f83b501a20b8c16282e90252) (ReplayFast.packedGroup 6 0x102420a831e803f2e745408b9917361cfc3cd885d149a36f46448813154e408c39b8ae1009e01fa006c68708c100261a78001803e00340978001027a03a40a0812700121dc40b9841d067a187c2a1875312ba3b840e189851ade379440791d91b66442c406818910d5003600f800d171200045bb840b14fa0024152802f0f722de479f8b7b00722df41e3885f148e203c6b78f13008b47641394039801a002400082a5171200bc3dc8b791a1652c46a2402f801a002400082a517122ddc2058a7d10ba294446a91d900722d64192802f16fa3efc996824b1246011479f8b79296201bc62c8da52e6d0116006802f16fa2e240008b7710ba47645238d6f081629f45bd83c71e2602ea017c001001a2ddc5c4803916b20c9442e91d914a223542058a7d0c1e52c462c83231b6622742378075005d00e60068001007252c41178541113500e6004800d00020a943e28b8916ee21748ec8a5111aa102c53e860f2962226c62c83231b66227440b96e3037229249e781a1005f05f4076857a801b003401783fb0002070401c83b310be294446a8a4518ba291c6f480b7081e0cf4b92912720864cb4220883b1a7a4e4c2f0912700121dc499691d9272635ec14e4039801a02dc00081c1012e002401c87bb0f720d041e78277041e055a01cc00d0002103c220833d001200bc1fd80b7082e070404b885d148e29345228a511bd238ec62e88d520860bcc43b889b2726205c0f982431a1608243ca8eff079d00be004800d0002070405b80971e7e0f3c3dc885d148a317420784412726226c9638243102e104c85680da801b00040e08d290072011c022802f001a00046b7884b038237a467e880f1bca217c5228a511b7a235429a827904c9011e026800d0002070402380390f722a240e940478012003400081c10716025a01cc04d0002070442e8039148e36f46f487f719fa01fc28540458002070404b80091e7e00343a98771008a0ff4023845304d201343dc8a89067a11040548543090a07e44ae81fb1306070a026c00d0002070455491410a71011e00680010382217401c8dbd0eed011600081c1043d00e600683ff0002070442e8d75148e29443498de911aa203c1b1924f00674764076402f801a0ffc00081c115522f745f6885f04da117c7208a47148a29446de86a11bd219ec46a8543249e15fc2218044801b00041124009800200cc00081c100121c0c0178039008e00340288bb3150a46145d4804d188e0cf437c91ff06760512028c00d0002070401c8051005d013600081c117662ea43d080c7029d003600081c1007200bc554903b0019011e00081c1007200bc026804700a3271c55081d2809b00040e08039005e025c554816b001a28dc6de96f710b9011e00081c1007200bc5d98bb708ae1fdc3d094bf02ca01fa022cf7d05ae0a54079938a801300040048033825e032c40e8466801300040e0802f0072002454c85110331002600081c1005e00e4019826910be121c6de800d08fa00245d94039800212e42a7403380020704017816b026e291c6de8d6f1bd2203c67e9383076240a437082ff02f900be00090fe801b000418740099b92386c0da885f148e35bc407902905f247640d74001803e0002002c02f024d000600080090066003400080e902ce0d6c093800512ce1f1407f4033800205b2017c807016100761e88068801b0034000812f0196207423c400d8002002609388810069000600f802f016e102c22e800d068208145668a4518ba00741d9932d10ee0bfc170800107f62b345238d0f067a10643dd8acd148e343c0048de9082e082410c804680134cbc0708c92800300bc05b800d06822b34522801d07664cb42058c5d10ee0bfc17089b111f60a746db8a47137a37a410280010012105c2f38f3f079e00cc37182e725de2a6c0af92750d460c040338502803b00bc05b800d06822b345228c5d148e37a468787bb0816105c19e887705fe00741fd80332702175401c8407098654f410c8213088e12940b14039805e02dc0068341159a291417f840b18ba21dc3dd803327020b8400e83fb148e37a468782050002002420b83d3079e39ec2238057041100ce017800d07fa108a00ec02f016e00341a08acd148a0bfc2058c5d10ee0cf43078a4d1c76291c3dd8423000200243a980450ee2179c79f83cf006600749c0840705c20a740258995134237c42dd88810826445428284d10a5500ce08a8052801b0004004802f016e102c20b877104d20cf401983b300720fec42f92330226291c5228c5d0cf60bfc1708091126e0034140804d1102104a026c33d0bba1d3c18182552c8500e601783b30002011405b8f3f079e246c5228db700720b9c9778a9b080e10f40958412807300bc05b83b300023cfc1e7891b148a4cb42058c5d008a21dc17f8091126e0b844d88db7148e28643e282690ee20204203839b092e043c03f824304aa400c8cc8413040612f2019c02f0816000402280b700120cf420b820f079e1ee442e8a47149a29146878de91c76317443b82ff00660fec01c9381088e4d6473d82e1052a082446c804d080e130c16a8b10809b0fec10783cf0c1e1f141348417024a18f414584ef203a013406f934d09e214ac05c8413097e1d3c0d64039805e00040228009041e0f3c05b87b910ba291417f840b18ba21dc30787030f3e))) (q (q (ReplayFast.packedGroup 6 0x40058f2908ae004c3a98dc917422aa403383ef068a5bdc3d48b6f03462d4c76983cb03d607f204bc43b00cd002e0058550809b00043188aab25c6025c02680cc80ef00042109396802b00040f783bb0c7a0562005c00b002a01dc224813a812f139403d8217012d029e2708fd281431fdc1758bda812f0004971876d04720332047c399151901a600084e509ba1d940344071a5c6000200ac00b002a217c5228c5d18b6439c42087731831018609c8b6e80bf0fdc10380710fa90056307800b10ba291c5228d6f18ba005403b818d29fa1b9c1a2844918b64c94869805f29d6404414a829d00c2041c3ee85d50b8a0a1c00c40819136352c8a84077801601fc1ec4075a676017e5228c5d148e11240e8405d8002108403e823b00930db4000401580160054024863110ba066c522404d8002138c47286188093065ca7e400d8012003200ac01300a2217452789f51ba6291c6b7800b009a012400a94b3169e2f1c6018c19101e456c6d080870941012631883e1079a481430386270142146200ac013002a002a015c42500010056028885d149e374ca598a450c1e013c42e93c9148e35bc94e933b273a0b846d68947027e291462e8a4712e6434c0d583450892439c1f1924b0a0d002e009801500162e5400a885d148a00aca2d8db717263bdc5238d6f1a1e540c5408ba1101e0bfc0ec402b972a2e745228db7149a3224a38802b23622e82015cb95173a0eb45c88ba1003b20744e08dc8802b2e743d08ba080172a0422e885d148e343c6b7800b17260054346866b0baa0b640158046802b0004009885d001600543818a4d191238ec7a6860f173a2e8440e87f71b9222645cf81b5003a2e4481e857b0b1e3edc19c91af109e090c5ad8049062e3db200ec0010e06183c00e8421207a4e5c2bd8f7916b500560048b93149e27d45238d0f15022e7422e8b99058235dc16c8ba1101a16240c381830be63e0c38a88510b7e093a005c00110ba29346448a81173a1174009805d173218c4555931f058a017c85e8015174253f440e86e9001609a406692e280d30264a5c4015802a000202fc0010c622aac98f807b00fe0274578405d801221746de8a8108ba00345ce804d172201746e48ba080bb014459f885d149a3d345408b9d08ba2e842df8e1b039e203c63086e100960c740be405180020eec31b8524809b00042718619009a239200ac4e32775004e009801500a20a042078ea70a6601fc2224051802a014460694f51b92217ca7a8a9d17362ec45238a5100be35bc46a805d2991019e6e4885d0d8e294402f88d500bb29b497f85790fa9014600a805115422e745d9817107de217c6dd8a5100be097c46a84eb08d1014600a80130f3621745238a4d14a2376c6b78c8911aa34bc409961100a2019c12b854d00ba0254167929b00be2ea2033cb95171e516c5c98f131f7e076202fc43b18b101765d58be507de10ec9278342802b004c00a83f105020d7c1d9873f0f3600e2029c96513c500e61a2885d148e291475689d2803f0d2c3cd873f191213fc1a68ef7099a4f24188842901a9005600a8c0d14022e6a00ac013002a0afc01c8015802a1174009801f15422e745f48bd902260d14224885f034a48cc0888a450e8212da00ac013002a0afc028c01500731e6c42e8a471bb634bc12b9406802b00040098015079a0a4c00f8b9d17d207ac5a7401f802a1c0c39f879b10ba291c5268a451bb635bc4b98c891a5e204c5539407009e025439b83f90072222a00ac013003e0b6c42f8c5b148e204c5268c890f3608f4413807f0a9a3012009c0510c1e00540098f2900a630345d88b9b17ae0fbc1a2805d10be291c08181fc80bb2ec49a394f880a700540098f2900a2501c0298aa117662f64051805e80a70054a03860f0f3621745238a4d148a376c6448c5d1a5e204c02e854d009d0056028860f07e20a041af805307f61cfc3cd8703068a21745238a4513a6175402740138c1e004c3818015181a2e6c54e885f148e291462e805d009f11241a28c5d0a610056009870300a2183c0278aa1173a2f6442f8a47148a343c0338813002a14a41564067973a11241a28c5d2a464c946d98066809f004c38180510c1e1cfc3cd880710ba291c5268a451bb6322462e8d2f2c222a9ca038257009e1124216404fab460d142594047801219ac05e91768027002422e805110be291c5228a4f1a1e35bc62e89f5008e30346008b9b153a54a45eb94372792408c3ab939d068a439c86988271116004c29180b2808f217c52789f5148a31745238d6f00a2013c5ce8c0317b2204c34b929d204620448958345008d013e42f8a4518ba29346448a470c1e1cfc3cd823d2c22204c5539407009e1534aab834500cf442c2bd405f87de21743638a5118b21a7c46a881320ee3a9c92782f108d100562ea868d22ee0d2c06b801480af000411a822b2166067a028c0a310ba29140288057280d01760c68257217a54a41a2844921ce0314889832080af18c40cd40518c1e0144029c41707e20a041af83d7087a1e6c39f8345207a21745238a4512e631746a5889b1b6629b499d90e721a6024412580c50642253448c84a5074a421464a4051803e0d4c051805121f23002028c85d148e376c697804f84ae300c36b9522809b10548aa4047a64a2b5201cc17f1f8900be00080f927f6) (ReplayFast.packedGroup 6 0xeca009c007016e0d7c6218a4518ba0a0420b800b18b6439c40b8243239e0ecc70e808a800f0004005804500c6001c0138a471ade006c04f868d00264ff422980bb101a3ed43ee866b05b2343c2ea84cf137a14a402080c080370004005804500c6001c0138a5111aa291c4b98d6f00264ff403f8fb500d24fb44448489253652bc21d960f08d2493c235910115520b1a003c001009e00e40098063008a002c9f6801b27fa1fdc22980bb176e1a043438395153e001c279404f8fba006e00080390026018c022800b27fa114c42e8a47148a29446b78c5d11aa3ca402a889d1a964bbc44d880f05fe1ba442188450036013c02b852907de2a1202bc85d14a223540098a81171e4ccc076404f911611a434080071755006e0098f2925de293471d8d8500c6011406281d7175e2e6400d80aa8083217452888d5002614a45c78b5b23b20c94929838101d900e6000807f0026018c022800b27da4ff4229885d148e35bc7da8889007251741ed97508073000400580d500c5009e000833710b900660f783e10c7a015c39a95af03d9004e000802708ba018c022800b27fa114c42e8a471a1e35bc00c809f0d1a175433584cf05b2025c01c87dd0fee004c054403980020114031800b27fa114c42e8a470d1a343c2ea84cf148a3174294805480330004022806300164ff4229885d148a31745238d6f00821c0c013877100fe4fb49de8c5b068a013c7e080390dd65a7481282990fbe0bac00c40139796307c0098bdc8083009c42f8a4f1ba6291c6b780630ea601d4a5980c700824ef403493ed29864cec94e86df18b6017c175969c818f009c42f845d013601fa03ac45d004e217c04d812500fe01049f68e1d00e9026e5238d0f013e330c04d402983c6039a013c0010012018c01380d9001601149fe845310c2293c6e994b301ae1c0c2f3845d0ee2031c03493ed0a522f2c60f8b6f16a620141538028818f000406c80c709ca036c85991d32d09036e3ee8a4501b201f496e80e5022d01f600084e50842137407d85ff013201f4119831306da123424591c0818f00049c387670eda4eec859860b0c060264472836906d6157406340d980020eec324852481af00040058063004e035602293fd08a621745228c5d079a0a4c381807f27da316c869804f021e4a4c07040c7860a45b2034c80d1006307a013c001004e0114031800b27fa114c42e845d00d2049404d84c9153101a65278dd308ba52cc04d402780020114031800b27fa114c42e8a45000201fc013806904664e1c6508041277a1b74279819b27d901a600080690eda08ec02093bd0dba13cc06384fb0c15031e000809911ca0fcc488402780024ff43b487671c5a4b8c11d823309ca026401384091eb259f4303811f0c4611ea031c06315c1021e8ad8086813f2a3404f4007800218c49fd92dd000e180a062cb5d11c62d9a031ce85008a063c42e8a4518ba01fc3ee8055148a3174031405580161dc402a8ba081431a342a5408b868a044202bc001077618f40f793c7002901561a2808a808b002c02b8f3f00aa031442f8a45018e291c6b78d0f011e3ed424486a1008a0e3427991a71b461bb40508354818b002c02b80550189031e00580571e7e015403f80c7029a035486284bb01ad031e00580570f86143c6858791106e438c036d3fd0001011600580571e7e01145d0405795c2015402b806d10be291c6b7959101aa01fa036c00b0a1e036442f405780020154794807f00ae01b415181bb070e201c95b406d80aa3ca4b7792b725de2a44072405780160154794850f0c663e0466c8ca303921e5c911838710ba473c522824318ba201cb62404580aa2e3c5c98b9528b6203c0224055801600f402a805710be291c5278d0f1ba652cc036809f0baa1a344b48ae0813f036c5c9406d8002015401e800b15c21f0c08c90c50ed2138426b823b046601f407780272cfa0a14090809f185a469202bc0c700ab00f400587710fba01fc02a885f149e374ca59805701be01b4072ca451b6e14a410e40df8002002c28780d90f86447206cca4518ba002c5908e84813736f40068b990a52301a02bc00110be36f422e800b0ee2046406f80d90f9642d202ac07f007a002c79f805700aa06ec42e8a4518ba36dc07280e90136087429484f521a5018e294806321a503a600086450a1e3e0466c8f6b0536033c37b8aab042e56940b788370565039642e8a4500163cfc0448e850c66066a02bc00b01ca000432287cb0772027482f86b709be172c14780570b0e09643f88a4881cb002c79f80af011103860f58b528113022474288072871036606c806c81bf003462740db8a522f7206cc5291d09035e42f8a471a1e35bc2f8888b29a22e4a06ac4af0d1a2e4c54f8bd0818f0b4400540c59fa2342a060c0090cd61a3416c85d5171e3c4c695824100d623fc4d983c301c502fe687808f055a2f7205ecd91000102ee5d086c7176d02e666a800081671a342ea861481532aa41248bdc812f2a045d08b93101a011a033cd05000100f600780008027343c2ea8427100a1bfa005c00b00260fc421584d28027019c0098aa1173a3064294885e80270004033800b00261d4c059803d07de10ec6e48aa9012e413c0548236807b2a045d087a11b9220344078443007902ce5c78a85176e14a462340a98d1a35da033c00b0726)) (q (ReplayFast.packedGroup 6 0xc206801306de034cb9388bf01d651cc0058019001e114c42d8a471a1e45dc00d84a32d3a0cd428988990c7a3f9a00dc88100050066000800b00061034009972728e60eec22e81250142003c229885b099207c2009c001000651cc1dd80190376004c20b835f016e0fec00585d5003607bc02a800f10ba01641e784ab148a39ec196953701a6202c17f815b041218f40ed83b28037000400580030032004ca3983fb016e06ec1ea83d702f600c2009c001003206ec001947308ba0494007800b0152004c7e440198002000ca398fdf008600641e784ab016e0d7c20b818f04d20eec206845d0f06291c5268a451bb6343c7a68e3b07fa175473d84312a6e034c1ba8211090213043b8880b0a7e0bfc1048085133a076c41188430a0a3e5200cc0010086063c00194731fbe1174092800b0152004e34685d5031e000c1ea88ed100e3d0c5238a9d178a131c6878d6f101e011a005c3fd0005001e7a1802d0491000e001800729de000400593fd0006001c022831500260c543d697128027201c1c3400b8006001c794839d08ad001e00180070016416a008c7a12799002e000800b0022001c001838f04de0154007845309b2004c00e801f1236291c522801b1a1e35bc407929b101a456c00c808f04120e840ed8b628033000402c863d003203d41e8805c803f0e845af401d87422d8200dc4d900aa372c294401380aa004c42d8a471b4e343c6b780ad010d005e00081ef2c8e381c31e80f52a6a0552005c0070006007400080250e06001c0088003024a09bc02a800f00160e84014400b8002001c00780a500b2000c1c7800b004a07bc31e84ef002a056c0aa811b0a12000400b8c9b060e415c1b584928017000401287030022001c001940708e2006c007805509620e84005401b88e206ec172885b148a36dc5268c89148e174c00d835f003e0fc200dcd6f2536006a012c00700060074003845d000600f44768055002600941a94011800e000c008905a803b014c91383b718990046003800300aa000c1c78007007a0164015801100a2114c42d8a47149a35bc71d826f00264cec00e929d22b6203c0be8263151100ae00081ef1d1100762368da6802300bc0008003071e0042003c003000e0074036805e803b00040218007005601b40c7801d082e0a0421e835f07f612ac05b83cf068a1e0c44e8a4712e602d417f8db300fe17540c68e7b007654dc14a8667040e0f8c1658fc4805323b45238d0f011e29145268e3b1ade00a4407915b08e2203494d820903b64dea014c18f179630445ee84cb1022204c94d8308803b000400393fd0002010c0c7885b1d0a007467a852906a50076000802b0086063c42d8a47024a2aa45ee82ad06a5001e0018551000e00740a49574803b00e40014007824a001c015804f00521c0c13480572dee216c5238d0f011e29146db8a4d191235bc00e806318322fa45ec85c522b63f04996829480c75bdc42d8a4d191229146db801d1c764f248788bcb1aa251845f6882f1dee0d9a00ecb9d17422e5400e8b9080af000c003804f071e5534000863d047207bc03b876d0b02161426d873506e2033c15c8082809f000401580070e0609a4001940700be11c402184b10aa2015c005c0a30f06291c6ed8d2f1e0a00243c1800b148a316c6d38449148e35bc94d8c5d1bb64f24ada879f0e7e20440d98475044100ae0038003009e00aa00fc73f003d015e051885b149a32245238d6f1a1e2914a81801b8146376c6978d6f0cf602541758c1900363042005c68d0baa14a401d8c10800f002c0368007005f022402b40078006001c02f402587461322003c02f031e09a4092800711da501c5268e3b004a0f5c21e83fb079e12ac05b84c5267636cc8ad872d0a5d0096017800711da1174012402f8002002c22e8003001e01040578477004b026c1a9400b8006009400594fd0dae00ba015c02b00bd00a60008029272d017e1d184d48053029c21040258002010c01284ed05b6112401440258002010cb7b80251216216c22e8551013600be03f83d909290096000860f00865bdc092940708ca112442d889d1a96291c52286df0dc200bc6ed8c5d08e234bc0ee889b004a56d202bc43d08c6227202ac3a10681014e1a083b7080d013e0db8000808b0e74207401f803e4d0a020c3a3080d00e61d18b3e8053000caa98b95172222741bc8fc28037204c167401387422d9a005c3a31695001e0008637013a4dd42c293f68007001c140800b016e000c009843d003614f41e787b910ba00246d9915b031a09844d1824b124623fc44d881705c2352c1a283cf149a29145278a511b7a361471d8c5d1ba6235487390d31642090c27890ad068201641228029081e0c94080910107d62c32014c009020a0f5c30787b9082e1dc422e8015080e012c083919b1be20c0c42484bf161a01940144013800e02dc00183cf0f720a0420b800b06be21745238a4512e631748ad843d068a43346d38c5b21ce434c8858db3102e092c048829d123224dc4a6801302d219b427b81ff07c5004e1a283a503fe0aac16580652c55000e00380b70502002c0098039087a000c94c83c88073001c05b843d00374b1c2804003800204640078341080e000c3dd8053148a0ecc62e842e8027001c05b828100160d7c6218a4518ba004c21e8c5b21ce4bbc40b8243239e) (q (ReplayFast.packedGroup 6 0x25cc9728e87263a3f146d9910b020a090c0ae80c305d6013c02d80fd093e0144b3e40018006001c1ad8449007e005c00c807f003603f42ea801d024600444e18ccf129e003c0f7801f000204745359177020a0542000c00306b601fc00c801b01fa112400e81230baa00fc008894f0002003e0018007001e002422480111dc2270c34685d5000a1d4c00b81470fba03741cf91770be2439c04684bf048a0c9a008c00d000e002452e8db3031a0baa000c0030022006403f835b0036112400e8013002e0164002863d03de007c00a80010236488c02e80230042009403180491a0215f42c08f970fe60ae40674023802201ec08d9223002e014c9ed855d00e5004e003800d0006004400b814702461ef402c80fd0d1a001401c876708f612ec278801301ba466c6889276803b000c2a48011041e001200dc0030022001400b81471e7e036406e8079023a009c03d802900aa00f48e9807c8033000c1ad81e50285005e00680070022000c403806d0161001600680030009004e00f80168023000c065800f801a001c001881d006a22040018478801b000c097400b8006120a004c0030281001e0938003801a1e5c00180b7059a1eec0338340800700343cb8007001e004c0048003044e217c5238d0f0166002a001c007001e416c22e800900060f5442f8a47149e343c6b78dd32966002c346866b002245da004c009001e0a7c00640098026003c004800d1e7e114a008d277030e0072007c00900da004a004c00f00120032007c013001a0d7c3cd83f0801b001c0068407001e0fec02080b705fe105c005938100220bb414a801b0436104a007c00d001e12e405b92c70036104a007c00d000e0104032800f1e7e0f3c2f38407082e1d4c00180370682012c05b8863149a293c71d8dd305fe04a400d84131d321fec3fc91af052a092c4c9820713ce2ae41eb8019021e0ecc01586ee80330f3c2038341009604d40c083a6801f0064006800e803300340328003006e0d041f880b709ce006c0d48412801b003403283610006001c01b905a801b0034005801b295e03c4003885d149e374ca59802d183e0324463400d8016006c003885d149e374ca59845d001a008c3fb80188047008c5ee401990ba291c6b7800700060f5460f8b5117b62034018400d80ca006479f806d0016006c003885d149e374ca598a45001a00ac04987f7000e2d440198bea8057000c0158007076a009c318839100f600a420d802f12220144a52825d008e033c0df400d8016001c42e8a4f1ba652cc22e8dbd001a006ca2e403396da01bc5e440318cd6004401d402d800e21745278dd3296600b200cc00300364ab400c810d2759006600d885d148e35bc687806500060f54a75925b08ba00dc005801900623f7434685d50cd600442678069007500c6032800300362174a75925b006e2934644800b142601341de402d81e2203c01940278c62010c1df4023800e21745278dd32966291c6b78d0f00060f5434685d50cd6092493b9221003b15dc01d4019949a32240038b4f0a362d42008c5d506b1003e207801b088a3672003c007016e003c16680110f7601b41a0400f800e002c007804510ba36f4003800f008a02dc20781250972476476f889b108a0402003c00b000e003c0018881055d00460518009adee02f400840078046001c03283d300060074007806d29de009c52888d5148e26f4687812508a60ff4054880f101a1fdc00c8d75005a003c5d48a8d0011006634684af11122d8400c91008047008c018801180220182018c1250006003c003806507fa0074054880d0fee008ca77885d148e26f468780311aea0b64038802d8baa133c0164033870200ca018c00f29de001c38181250d1a1a4434984af11122a345ee8b61046e364c407832514a2090446a8923034d008e001800700ca0ff400e812500be02f41f396f701521fdc440843917b500261c0840305fe03b2003c0230016001c0a6806501420024007812500da53bcb848a471a1e35bc4de80bf011e222c3fb880d101e00b421b400780120194036800707a6114a003c00f0012019403694ef10ba291c4de8d0f0046002c0508d7505b212a400385d5198620343fb802c8047003c01894ef00ca02e4229885d149e27d40058023051a0fb41ab8843228100c6004800300da0f7a016c1251a56061c035820b136623f41e1802c8013000c007849d00ae003ca7780310016028400183d510be01d46bb8a470baa0b6468785f30be2133c04081870aee11040044075801e2f74038cbd90032372202bc03100ca000c02f80bd07ce5bdc414844b0fee2204397403180ca015c01880b9004649bc066840900e101961ef8002800303d40004063a70e0002011c0230001017eb93800080af242c0004055a7760002029c1550001014604c8000809f281c0004047856a0002021caab000100260048588807b52e4000403b8012149a01cce07000100de67f8000806303e4000402f86e60002016c00901c500ae2068000805308ec00040258466000200fc3bb00010076000863d01f24fdc06884e50d9d001e00781250142001a00cc4411751001e00384a88027006c57040078baa001a007c0010776000c206801306de034cb9388bf01d651cc007834107f6002c05b87bb006e006c209814b15363a641d986d10c7a2242007c0010776) (ReplayFast.packedGroup 1 0x16220400680070012000c1ad8005002e051c01f8449000204f416483ef064a4e7c17f85e9130e26141508ee11ade))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h54 h58 h59 h63 h64 h91 h120 h122 h125 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u54 Z2760 54),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z806 1),Z3773,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1496,Z4140,Z1496,Z1496⟩,Z2161⟩,⟨⟨(R u7 Z286 7),(R u125 (R u121 Z3149 121) 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z976,Z3911,Z976,Z976⟩,Z1625,Z2329⟩,⟨⟨Z472,Z3424,Z472,Z472⟩,⟨(R u71 Z1139 71),Z3982,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1768,(R Z2434 u127 127)⟩,⟨⟨(R u6 Z644 6),Z3613,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u27 Z1336 27),Z4055,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u70 Z1944 70),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2813,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3817,Z866,Z866⟩,⟨Z1519,Z4159,Z1519,Z1519⟩,Z2201⟩,⟨⟨(R u71 Z312 71),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z3927,Z1004,Z1004⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨(R Z525 u91 91),Z3471,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1176,Z4000,Z1176,Z1176⟩,Z1803,Z2469⟩,⟨⟨Z686,Z3645,Z686,Z686⟩,⟨(R u27 Z1384 27),(R Z4086 u120 120),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z1993 71),Z2652⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u54 Z2860 54),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z3841,Z896,Z896⟩,(R u63 (R u27 Z1541 27) 63),Z2258⟩,⟨⟨(R u1 Z377 1),Z3321,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z3946,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1696,Z2372⟩,⟨⟨Z559,Z3514,Z559,Z559⟩,⟨(R u57 Z1225 57),Z4019,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1841,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z723 71),Z3708,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1416,Z4104,Z1416,Z1416⟩,Z2033,Z2675⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z947,Z3878,Z947,Z947⟩,Z1589,Z2274⟩,⟨⟨Z440,Z3373,Z440,Z440⟩,⟨(R u70 Z1095 70),Z3964,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,(R u63 Z2392 63)⟩,⟨⟨Z596,Z3569,Z596,Z596⟩,⟨(R Z1294 u58 58),Z4037,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1900 u69 69),(R u54 Z2560 54)⟩,⟨⟨Z761,Z3749,Z761,Z761⟩,⟨(R Z1453 u61 61),Z4121,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2081 57),(R u54 Z2703 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u54 Z2765 54),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z821 65),Z3780,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1502,Z4144,Z1502,Z1502⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 Z294 7),(R u54 Z3178 54),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z984,Z3915,Z984,Z984⟩,Z1629,Z2333⟩,⟨⟨Z478,Z3433,Z478,Z478⟩,⟨(R u71 Z1148 71),Z3988,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1775,Z2444⟩,⟨⟨(R u6 Z651 6),Z3617,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z4059 u120 120),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,Z1958,Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2819,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3825,Z872,Z872⟩,⟨Z1525,Z4165,Z1525,Z1525⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3306,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1025 u5 5),(R Z3931 u120 120),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1653 1),Z2356⟩,⟨⟨Z529,Z3483,Z529,Z529⟩,⟨Z1186,Z4004,Z1186,Z1186⟩,Z1822,Z2477⟩,⟨⟨(R u7 Z695 7),Z3654,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1388,Z4091,Z1388,Z1388⟩,(R u71 Z2000 71),Z2656⟩⟩,⟨⟨⟨Z141,Z2869,Z141,Z141⟩,⟨(R u27 Z903 27),Z3860,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u63 (R u27 Z1547 27) 63),Z2262⟩,⟨⟨Z391,Z3327,Z391,Z391⟩,⟨(R u6 Z1063 6),Z3952,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1705,Z2378⟩,⟨⟨Z564,Z3521,Z564,Z564⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4023,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1849,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z730 71),Z3715,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1420,Z4108,Z1420,Z1420⟩,Z2042,Z2682⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3097,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3896,Z951,Z951⟩,(R Z1609 u64 64),Z2283⟩,⟨⟨Z448,Z3380,Z448,Z448⟩,⟨Z1110,Z3968,Z1110,Z1110⟩,Z1742,(R u63 Z2398 63)⟩,⟨⟨Z607,Z3575,Z607,Z607⟩,⟨Z1309,Z4041,Z1309,Z1309⟩,(R u6 Z1909 6),(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z775,Z3756,Z775,Z775⟩,⟨Z1482,Z4126,Z1482,Z1482⟩,Z2122,Z2712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u54 Z2770 54),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3787,Z845,Z845⟩,⟨Z1510,(R Z4149 u120 120),Z1510,Z1510⟩,Z2181⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 Z3194 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z993,Z3919,Z993,Z993⟩,Z1633,Z2337⟩,⟨⟨(R u27 Z490 27),Z3439,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1155 71),Z3992,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1784,(R Z2459 u64 64)⟩,⟨⟨(R u70 Z667 70),Z3627,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1376 27),Z4078,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u7 Z1971 7),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u63 Z2824 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z878,Z3830,Z878,Z878⟩,Z1532,Z2250⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3313 u127 127),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z3935,Z1032,Z1032⟩,Z1661,Z2360⟩,⟨⟨(R Z550 u44 44),Z3495,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1194,(R Z4008 u120 120),Z1194,Z1194⟩,Z1826,Z2481⟩,⟨⟨(R u7 Z703 7),Z3663,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1392,Z4095,Z1392,Z1392⟩,Z2011,Z2660⟩⟩,⟨⟨⟨Z164,(R u57 Z2926 57),Z164,Z164⟩,⟨(R u27 Z913 27),Z3864,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u63 (R u27 Z1553 27) 63),Z2266⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3335,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1071 6),Z3956,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1718,Z2382⟩,⟨⟨Z574,Z3545,Z574,Z574⟩,⟨Z1275,Z4027,Z1275,Z1275⟩,Z1860,Z2511⟩,⟨⟨Z745,Z3721,Z745,Z745⟩,⟨(R Z1424 u91 91),Z4113,(R Z1424 u91 91),(R Z1424 u91 91)⟩,(R Z2063 u120 120),Z2689⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3101 u122 122) u123 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z957,Z3901,Z957,Z957⟩,(R Z1613 u64 64),(R Z2299 u61 61)⟩,⟨⟨Z454,Z3386,Z454,Z454⟩,⟨(R u7 Z1120 7),(R Z3972 u120 120),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1746,Z2409⟩,⟨⟨Z619,Z3589,Z619,Z619⟩,⟨(R (R Z1319 u89 89) u122 122),Z4045,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨Z786,Z3760,Z786,Z786⟩,⟨Z1486,Z4130,Z1486,Z1486⟩,(R (R Z2138 u44 44) u58 58),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2807,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3803,Z856,Z856⟩,⟨Z1514,(R Z4154 u120 120),Z1514,Z1514⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 Z308 71),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z3923,Z1000,Z1000⟩,Z1637,Z2342⟩,⟨⟨Z504,Z3446,Z504,Z504⟩,⟨Z1168,Z3996,Z1168,Z1168⟩,Z1795,Z2464⟩,⟨⟨(R u70 Z674 70),Z3637,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1380 27),Z4082,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1977 7),Z2648⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2853 u120 120) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z886,Z3835,Z886,Z886⟩,Z1537,Z2254⟩,⟨⟨Z368,Z3317,Z368,Z368⟩,⟨Z1043,Z3942,Z1043,Z1043⟩,(R (R Z1687 u105 105) u113 113),Z2367⟩,⟨⟨Z554,Z3508,Z554,Z554⟩,⟨(R Z1214 u120 120),Z4012,(R Z1214 u120 120),(R Z1214 u120 120)⟩,Z1831,Z2485⟩,⟨⟨(R u71 Z714 71),Z3696,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1412,Z4099,Z1412,Z1412⟩,Z2022,Z2664⟩⟩,⟨⟨⟨Z190,Z3052,Z190,Z190⟩,⟨Z928,Z3874,Z928,Z928⟩,(R (R Z1583 u91 91) u127 127),Z2270⟩,⟨⟨Z431,Z3351,Z431,Z431⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3960,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1724,Z2386⟩,⟨⟨Z578,Z3563,Z578,Z578⟩,⟨Z1286,Z4032,Z1286,Z1286⟩,(R Z1876 u5 5),(R u54 Z2548 54)⟩,⟨⟨Z752,Z3735,Z752,Z752⟩,⟨Z1440,Z4117,Z1440,Z1440⟩,(R u57 Z2074 57),(R Z2698 u120 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 (R u121 Z3136 121) 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z972,Z3905,Z972,Z972⟩,Z1619,(R u125 Z2305 125)⟩,⟨⟨Z463,Z3412,Z463,Z463⟩,⟨(R u7 Z1127 7),Z3976,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1752,Z2419⟩,⟨⟨(R u6 Z635 6),Z3598,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1328 27),Z4051,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u54 (R u6 Z1925 6) 54),(R Z2615 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3764,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1491,Z4135,Z1491,Z1491⟩,(R (R Z2143 u44 44) u58 58),(R u54 Z2756 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u54 Z2761 54),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z808 1),Z3775,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1497,Z4141,Z1497,Z1497⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u7 Z287 7),(R u125 (R u121 Z3150 121) 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z977,Z3912,Z977,Z977⟩,Z1626,Z2330⟩,⟨⟨Z473,Z3425,Z473,Z473⟩,⟨(R u71 Z1142 71),Z3983,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1769,Z2435⟩,⟨⟨(R u6 Z647 6),Z3614,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u27 Z1339 27),Z4056,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u70 Z1946 70),Z2626⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 Z2814 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3818,Z868,Z868⟩,⟨Z1520,Z4160,Z1520,Z1520⟩,Z2205⟩,⟨⟨(R u71 Z313 71),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1009,Z3928,Z1009,Z1009⟩,(R u1 Z1647 1),Z2351⟩,⟨⟨(R Z526 u91 91),Z3472,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1178,Z4001,Z1178,Z1178⟩,Z1811,Z2471⟩,⟨⟨(R u7 Z688 7),Z3651,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u27 Z1385 27),Z4087,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z1994 71),Z2653⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u54 Z2862 54),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3854,Z898,Z898⟩,(R u63 Z1543 63),Z2259⟩,⟨⟨(R u1 Z379 1),Z3322,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1055 u69 69),Z3947,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1698,Z2374⟩,⟨⟨Z560,Z3515,Z560,Z560⟩,⟨(R u57 Z1226 57),Z4020,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1846,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z726 71),Z3710,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1417,Z4105,Z1417,Z1417⟩,Z2034,Z2676⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z948 u91 91),Z3879,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1590,Z2275⟩,⟨⟨Z442,Z3375,Z442,Z442⟩,⟨(R u70 Z1097 70),Z3965,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1733,(R u63 Z2394 63)⟩,⟨⟨Z599,Z3570,Z599,Z599⟩,⟨(R Z1295 u58 58),Z4038,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1901 u69 69),(R Z2565 u58 58)⟩,⟨⟨Z763,Z3750,Z763,Z763⟩,⟨(R Z1454 u61 61),Z4123,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2083 57),(R u54 Z2704 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u54 Z2766 54),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3783,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1505,Z4145,Z1505,Z1505⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u7 Z295 7),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z985,Z3916,Z985,Z985⟩,Z1630,Z2334⟩,⟨⟨(R u27 Z480 27),Z3434,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1150 71),Z3989,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,Z2450⟩,⟨⟨(R u6 Z653 6),Z3618,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4060,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1965 7),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 Z2820 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3826,Z873,Z873⟩,Z1526,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3309,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1027 u5 5),(R Z3932 u120 120),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1655 1),Z2357⟩,⟨⟨Z532,Z3488,Z532,Z532⟩,⟨Z1187,Z4005,Z1187,Z1187⟩,(R Z1823 u44 44),Z2478⟩,⟨⟨(R u7 Z697 7),Z3656,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1389,Z4092,Z1389,Z1389⟩,(R u71 Z2002 71),Z2657⟩⟩,⟨⟨⟨Z161,(R u54 Z2872 54),Z161,Z161⟩,⟨Z905,Z3861,Z905,Z905⟩,(R u63 Z1549 63),Z2263⟩,⟨⟨(R u65 Z396 65),Z3328,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z3953,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1707,Z2379⟩,⟨⟨Z566,Z3522,Z566,Z566⟩,⟨(R u57 Z1234 57),Z4024,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1850,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z732 71),Z3716,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1421,(R Z4109 u120 120),Z1421,Z1421⟩,Z2048,Z2683⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3098,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3897,Z952,Z952⟩,(R Z1610 u64 64),Z2285⟩,⟨⟨Z450,Z3382,Z450,Z450⟩,⟨(R u7 Z1113 7),Z3969,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1743,(R u63 Z2399 63)⟩,⟨⟨Z610,Z3577,Z610,Z610⟩,⟨Z1312,Z4042,Z1312,Z1312⟩,(R u6 Z1912 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z777,Z3757,Z777,Z777⟩,⟨Z1483,Z4127,Z1483,Z1483⟩,Z2124,Z2713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u54 Z2771 54),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3789,Z847,Z847⟩,⟨Z1511,Z4150,Z1511,Z1511⟩,Z2183⟩,⟨⟨(R u71 Z301 71),Z3200,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z995,Z3920,Z995,Z995⟩,Z1634,Z2339⟩,⟨⟨(R u27 Z493 27),Z3441,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1156 71),Z3993,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1786,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u70 Z668 70),Z3632,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1377 27),Z4079,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1973 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2829,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z880,Z3831,Z880,Z880⟩,Z1533,Z2251⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R Z3314 u120 120) u127 127),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z3936,Z1034,Z1034⟩,(R u65 Z1670 65),Z2361⟩,⟨⟨(R Z551 u44 44),Z3498,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1200,Z4009,Z1200,Z1200⟩,Z1827,Z2482⟩,⟨⟨(R u7 Z704 7),Z3670,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1393,Z4096,Z1393,Z1393⟩,Z2016,Z2661⟩⟩,⟨⟨⟨Z187,(R u57 Z2927 57),Z187,Z187⟩,⟨(R u27 Z916 27),Z3866,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1562,Z2267⟩,⟨⟨Z421,Z3337,Z421,Z421⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3957,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1720,Z2383⟩,⟨⟨Z575,Z3546,Z575,Z575⟩,⟨Z1277,(R Z4028 u120 120),Z1277,Z1277⟩,Z1866,Z2541⟩,⟨⟨Z746,Z3722,Z746,Z746⟩,⟨(R Z1426 u91 91),Z4114,(R Z1426 u91 91),(R Z1426 u91 91)⟩,(R u57 Z2067 57),Z2693⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R Z3102 u122 122) u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z958,Z3902,Z958,Z958⟩,Z1614,(R Z2300 u61 61)⟩,⟨⟨Z457,Z3388,Z457,Z457⟩,⟨(R u7 Z1122 7),Z3973,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1748,Z2412⟩,⟨⟨(R Z627 u69 69),Z3591,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4046,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u54 (R u6 Z1921 6) 54),Z2601⟩,⟨⟨Z787,Z3761,Z787,Z787⟩,⟨Z1487,Z4132,Z1487,Z1487⟩,(R (R Z2140 u44 44) u58 58),(R (R Z2749 u113 113) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z2808 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3810,Z858,Z858⟩,⟨Z1516,Z4155,Z1516,Z1516⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 Z309 71),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z3924,Z1001,Z1001⟩,Z1638,Z2343⟩,⟨⟨Z507,Z3467,Z507,Z507⟩,⟨Z1170,Z3997,Z1170,Z1170⟩,Z1798,Z2465⟩,⟨⟨(R u70 Z676 70),Z3641,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u27 Z1381 27),Z4083,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u7 Z1978 7),Z2649⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2854 u120 120) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z889,Z3837,Z889,Z889⟩,(R u63 Z1538 63),Z2255⟩,⟨⟨(R u1 Z370 1),Z3318,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z3943,Z1048,Z1048⟩,Z1693,Z2368⟩,⟨⟨Z555,Z3509,Z555,Z555⟩,⟨(R Z1215 u120 120),Z4015,(R Z1215 u120 120),(R Z1215 u120 120)⟩,Z1835,Z2486⟩,⟨⟨(R u71 Z717 71),Z3701,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1413,Z4100,Z1413,Z1413⟩,Z2023,Z2665⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z931,Z3875,Z931,Z931⟩,(R (R Z1586 u91 91) u127 127),Z2271⟩,⟨⟨Z433,Z3352,Z433,Z433⟩,⟨(R u70 Z1086 70),Z3961,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1725,Z2387⟩,⟨⟨Z579,Z3564,Z579,Z579⟩,⟨(R Z1291 u58 58),Z4034,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1883,Z2551⟩,⟨⟨Z755,Z3737,Z755,Z755⟩,⟨(R Z1450 u61 61),Z4118,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u57 Z2076 57),(R Z2699 u120 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u125 (R u121 Z3137 121) 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z973,Z3906,Z973,Z973⟩,Z1620,(R u125 Z2310 125)⟩,⟨⟨Z466,Z3413,Z466,Z466⟩,⟨(R u7 Z1129 7),Z3979,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1754,Z2421⟩,⟨⟨(R u6 Z638 6),Z3599,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u27 Z1330 27),Z4052,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u70 Z1935 70),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3767,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1492,(R Z4136 u120 120),Z1492,Z1492⟩,Z2154,(R u54 Z2757 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u54 Z2762 54),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z811 1),Z3776,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1499,Z4142,Z1499,Z1499⟩,(R Z2165 u105 105)⟩,⟨⟨(R u7 Z292 7),(R (R u125 Z3155 125) u127 127),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z978,Z3913,Z978,Z978⟩,Z1627,Z2331⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,⟨(R u71 Z1144 71),Z3984,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1772,Z2437⟩,⟨⟨(R u6 Z648 6),Z3615,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4057,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R u70 Z1949 70),Z2627⟩⟩,⟨⟨⟨Z35,(R u63 Z2815 63),Z35,Z35⟩,⟨Z870,Z3823,Z870,Z870⟩,⟨Z1522,(R Z4162 u120 120),Z1522,Z1522⟩,Z2214⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3302,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z3929,Z1019,Z1019⟩,(R u1 Z1649 1),Z2352⟩,⟨⟨Z527,Z3473,Z527,Z527⟩,⟨Z1181,Z4002,Z1181,Z1181⟩,(R Z1820 u44 44),Z2473⟩,⟨⟨(R u7 Z691 7),Z3652,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1386,Z4088,Z1386,Z1386⟩,(R u71 Z1997 71),Z2654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u54 Z2863 54),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z900 27),Z3858,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u63 Z1544 63),Z2260⟩,⟨⟨(R u1 Z383 1),Z3323,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1057,Z3948,Z1057,Z1057⟩,Z1701,Z2376⟩,⟨⟨Z562,Z3517,Z562,Z562⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4021,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1847,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z727 71),Z3712,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1418,Z4106,Z1418,Z1418⟩,Z2035,Z2677⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3095,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z949 u91 91),Z3881,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1593,Z2276⟩,⟨⟨Z443,Z3376,Z443,Z443⟩,⟨(R u70 Z1100 70),Z3966,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1736,Z2395⟩,⟨⟨(R Z601 u5 5),Z3572,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1306,Z4039,Z1306,Z1306⟩,(R Z1902 u69 69),Z2583⟩,⟨⟨Z771,Z3752,Z771,Z771⟩,⟨(R Z1475 u89 89),Z4124,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2086,(R u54 Z2706 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u54 Z2767 54),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z830 65),Z3784,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1508,Z4147,Z1508,Z1508⟩,(R Z2169 u122 122)⟩,⟨⟨(R u7 Z296 7),(R u125 Z3187 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3917,Z986,Z986⟩,Z1631,Z2335⟩,⟨⟨Z481,Z3436,Z481,Z481⟩,⟨(R u71 Z1152 71),Z3990,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1778,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z661 70),Z3619,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4061,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1967 7),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u63 Z2821 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z875,Z3828,Z875,Z875⟩,Z1528,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3311 u120 120) u127 127),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1029 u5 5),Z3933,(R Z1029 u5 5),(R Z1029 u5 5)⟩,(R u1 Z1656 1),Z2358⟩,⟨⟨Z533,Z3489,Z533,Z533⟩,⟨Z1189,Z4006,Z1189,Z1189⟩,(R Z1824 u44 44),Z2479⟩,⟨⟨(R u7 Z700 7),Z3658,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1390,Z4093,Z1390,Z1390⟩,(R u71 Z2003 71),Z2658⟩⟩,⟨⟨⟨Z162,(R u54 Z2875 54),Z162,Z162⟩,⟨(R u27 Z907 27),Z3862,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u63 Z1550 63),Z2264⟩,⟨⟨(R u65 Z399 65),Z3331,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3954,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1710,Z2380⟩,⟨⟨Z568,Z3524,Z568,Z568⟩,⟨(R u57 Z1235 57),Z4025,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1851,(R u57 Z2505 57)⟩,⟨⟨Z739,Z3718,Z739,Z739⟩,⟨(R Z1422 u91 91),Z4110,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R Z2060 u120 120),Z2687⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3099 u122 122) u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,Z3899,Z954,Z954⟩,(R Z1611 u64 64),Z2289⟩,⟨⟨Z451,Z3384,Z451,Z451⟩,⟨(R u7 Z1116 7),Z3970,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1744,(R u63 Z2401 63)⟩,⟨⟨Z612,Z3578,Z612,Z612⟩,⟨(R (R Z1317 u89 89) u122 122),Z4043,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u54 (R u6 Z1915 6) 54),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z778,Z3758,Z778,Z778⟩,⟨Z1484,(R Z4128 u120 120),Z1484,Z1484⟩,Z2126,Z2719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u54 Z2776 54),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3791,Z849,Z849⟩,⟨Z1512,Z4151,Z1512,Z1512⟩,Z2185⟩,⟨⟨(R u71 Z302 71),(R (R Z3210 u118 118) u122 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z3921,Z998,Z998⟩,Z1635,Z2340⟩,⟨⟨Z496,Z3443,Z496,Z496⟩,⟨Z1158,Z3994,Z1158,Z1158⟩,Z1789,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3633,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1378 27),Z4080,(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1974 7),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2844,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z882,Z3832,Z882,Z882⟩,Z1534,Z2252⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3315 u120 120) u127 127),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z3940,Z1035,Z1035⟩,(R u65 Z1673 65),Z2362⟩,⟨⟨(R Z552 u44 44),Z3501,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1212 u120 120),Z4010,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1828,Z2483⟩,⟨⟨(R u7 Z706 7),Z3689,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1394,Z4097,Z1394,Z1394⟩,Z2017,Z2662⟩⟩,⟨⟨⟨Z188,(R u57 Z2928 57),Z188,Z188⟩,⟨Z921,Z3868,Z921,Z921⟩,Z1563,Z2268⟩,⟨⟨Z424,Z3339,Z424,Z424⟩,⟨(R u6 Z1074 6),Z3958,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1721,Z2384⟩,⟨⟨Z576,Z3548,Z576,Z576⟩,⟨Z1281,Z4029,Z1281,Z1281⟩,(R Z1874 u5 5),Z2545⟩,⟨⟨Z749,Z3724,Z749,Z749⟩,⟨Z1428,Z4115,Z1428,Z1428⟩,(R u57 Z2070 57),(R Z2695 u120 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3103 u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z963,Z3903,Z963,Z963⟩,Z1616,(R Z2301 u61 61)⟩,⟨⟨Z459,Z3390,Z459,Z459⟩,⟨(R u7 Z1124 7),Z3974,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1749,Z2413⟩,⟨⟨(R Z628 u69 69),Z3593,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1321 u122 122),Z4049,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1923 6),Z2607⟩,⟨⟨Z789,Z3762,Z789,Z789⟩,⟨Z1488,Z4133,Z1488,Z1488⟩,(R (R Z2141 u44 44) u58 58),(R u54 Z2754 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z2811 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3811,Z860,Z860⟩,⟨Z1517,Z4156,Z1517,Z1517⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u71 Z310 71),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z3925,Z1002,Z1002⟩,Z1639,Z2345⟩,⟨⟨Z513,Z3469,Z513,Z513⟩,⟨Z1172,Z3998,Z1172,Z1172⟩,Z1799,Z2466⟩,⟨⟨(R u70 Z677 70),Z3642,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u27 Z1382 27),Z4084,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u71 Z1988 71),Z2650⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2856 u120 120) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z892,Z3839,Z892,Z892⟩,(R u27 Z1539 27),Z2256⟩,⟨⟨(R u1 Z373 1),Z3319,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z3944,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1694,Z2369⟩,⟨⟨Z556,Z3510,Z556,Z556⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4016,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1837,Z2487⟩,⟨⟨(R u71 Z720 71),Z3703,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1414,Z4102,Z1414,Z1414⟩,Z2025,Z2666⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z937,Z3876,Z937,Z937⟩,Z1587,Z2272⟩,⟨⟨Z434,Z3353,Z434,Z434⟩,⟨(R u70 Z1089 70),Z3962,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1727,(R u63 Z2388 63)⟩,⟨⟨Z580,Z3566,Z580,Z580⟩,⟨(R Z1292 u58 58),Z4035,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1884,(R u54 Z2554 54)⟩,⟨⟨Z758,Z3742,Z758,Z758⟩,⟨(R Z1451 u61 61),(R Z4119 u120 120),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2078 57),Z2700⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u125 (R u121 Z3138 121) 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z974,Z3907,Z974,Z974⟩,Z1623,(R u125 Z2316 125)⟩,⟨⟨Z468,Z3415,Z468,Z468⟩,⟨(R u7 Z1130 7),Z3980,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1760,(R Z2432 u127 127)⟩,⟨⟨(R u6 Z641 6),Z3602,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u27 Z1333 27),Z4053,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u70 Z1938 70),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z802 1),Z3769,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1493,Z4137,Z1493,Z1493⟩,Z2156,(R u54 Z2758 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u54 Z2764 54),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z814,Z3778,Z814,Z814⟩,⟨Z1500,(R Z4143 u120 120),Z1500,Z1500⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u7 Z293 7),Z3158,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z979,Z3914,Z979,Z979⟩,Z1628,Z2332⟩,⟨⟨(R u27 Z477 27),Z3432,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1146 71),Z3987,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1774,Z2439⟩,⟨⟨(R u6 Z650 6),Z3616,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R u27 Z1345 27) u59 59),Z4058,(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R Z1952 u118 118),Z2630⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 Z2817 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z871,Z3824,Z871,Z871⟩,⟨Z1523,(R Z4163 u120 120),Z1523,Z1523⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z315,Z3303,Z315,Z315⟩,⟨Z1022,Z3930,Z1022,Z1022⟩,(R u1 Z1650 1),Z2353⟩,⟨⟨Z528,Z3479,Z528,Z528⟩,⟨Z1184,Z4003,Z1184,Z1184⟩,(R Z1821 u44 44),Z2475⟩,⟨⟨(R u7 Z694 7),Z3653,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1387,Z4090,Z1387,Z1387⟩,(R u71 Z1999 71),Z2655⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2865,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z902,Z3859,Z902,Z902⟩,(R u27 Z1545 27),Z2261⟩,⟨⟨(R u1 Z386 1),Z3325,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),Z3951,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1704,Z2377⟩,⟨⟨Z563,Z3519,Z563,Z563⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4022,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1848,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z729 71),Z3713,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1419,Z4107,Z1419,Z1419⟩,Z2038,Z2681⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3096,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z950 u91 91),Z3895,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1601,Z2280⟩,⟨⟨Z446,Z3378,Z446,Z446⟩,⟨(R Z1105 u118 118),Z3967,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1741,(R u63 Z2396 63)⟩,⟨⟨(R Z602 u5 5),Z3574,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1307,Z4040,Z1307,Z1307⟩,Z1905,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z772,Z3754,Z772,Z772⟩,⟨Z1481,Z4125,Z1481,Z1481⟩,Z2117,(R u54 Z2707 54)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u54 Z2768 54),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z840 u89 89) u113 113),Z3786,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1509,Z4148,Z1509,Z1509⟩,Z2170⟩,⟨⟨(R u7 Z297 7),(R u125 Z3188 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z987,Z3918,Z987,Z987⟩,Z1632,Z2336⟩,⟨⟨(R u27 Z484 27),Z3437,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1153 71),Z3991,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1780,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3620,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1375,Z4077,Z1375,Z1375⟩,(R u7 Z1968 7),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u63 Z2823 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z876,Z3829,Z876,Z876⟩,Z1531,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3312 u120 120) u127 127),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1031,Z3934,Z1031,Z1031⟩,(R u1 Z1659 1),Z2359⟩,⟨⟨Z538,Z3491,Z538,Z538⟩,⟨Z1191,(R Z4007 u120 120),Z1191,Z1191⟩,(R Z1825 u44 44),Z2480⟩,⟨⟨(R u7 Z701 7),Z3660,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1391,Z4094,Z1391,Z1391⟩,(R u71 Z2004 71),Z2659⟩⟩,⟨⟨⟨Z163,(R Z2884 u64 64),Z163,Z163⟩,⟨Z911,Z3863,Z911,Z911⟩,(R u63 (R u27 Z1552 27) 63),Z2265⟩,⟨⟨(R u65 Z405 65),Z3333,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3955,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1716,Z2381⟩,⟨⟨Z572,Z3543,Z572,Z572⟩,⟨Z1269,Z4026,Z1269,Z1269⟩,Z1857,(R u57 Z2506 57)⟩,⟨⟨Z743,Z3719,Z743,Z743⟩,⟨(R Z1423 u91 91),Z4111,(R Z1423 u91 91),(R Z1423 u91 91)⟩,(R Z2061 u120 120),Z2688⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3100 u122 122) u123 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z955,Z3900,Z955,Z955⟩,(R Z1612 u64 64),(R Z2297 u61 61)⟩,⟨⟨Z453,Z3385,Z453,Z453⟩,⟨(R u7 Z1118 7),(R Z3971 u120 120),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1745,Z2404⟩,⟨⟨Z613,Z3579,Z613,Z613⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4044 u120 120),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1918 6),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z784,Z3759,Z784,Z784⟩,⟨Z1485,Z4129,Z1485,Z1485⟩,Z2135,(R Z2726 u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3792,Z854,Z854⟩,⟨Z1513,Z4153,Z1513,Z1513⟩,Z2188⟩,⟨⟨(R u71 Z303 71),(R u63 Z3231 63),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z3922,Z999,Z999⟩,Z1636,Z2341⟩,⟨⟨Z501,Z3445,Z501,Z501⟩,⟨Z1163,Z3995,Z1163,Z1163⟩,Z1794,Z2463⟩,⟨⟨(R u70 Z673 70),Z3635,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1379 27),Z4081,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1976 7),Z2647⟩⟩,⟨⟨⟨Z88,Z2845,Z88,Z88⟩,⟨Z884,Z3833,Z884,Z884⟩,(R u27 Z1535 27),Z2253⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3316 u120 120),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,Z3941,Z1037,Z1037⟩,(R u65 Z1679 65),Z2366⟩,⟨⟨(R Z553 u44 44),Z3505,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R Z1213 u120 120),Z4011,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1829,Z2484⟩,⟨⟨Z709,Z3690,Z709,Z709⟩,⟨Z1395,(R Z4098 u120 120),Z1395,Z1395⟩,Z2019,Z2663⟩⟩,⟨⟨⟨Z189,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z189,Z189⟩,⟨Z925,Z3873,Z925,Z925⟩,(R (R Z1582 u91 91) u127 127),Z2269⟩,⟨⟨Z425,Z3341,Z425,Z425⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3959,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1722,(R u63 Z2385 63)⟩,⟨⟨Z577,Z3550,Z577,Z577⟩,⟨Z1283,Z4030,Z1283,Z1283⟩,(R Z1875 u5 5),(R u54 Z2547 54)⟩,⟨⟨Z751,Z3733,Z751,Z751⟩,⟨Z1431,Z4116,Z1431,Z1431⟩,(R u57 Z2072 57),(R Z2696 u120 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3104 u122 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z964,Z3904,Z964,Z964⟩,Z1617,(R Z2302 u61 61)⟩,⟨⟨Z460,Z3408,Z460,Z460⟩,⟨(R u7 Z1126 7),Z3975,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1751,Z2415⟩,⟨⟨Z633,Z3596,Z633,Z633⟩,⟨(R u27 Z1327 27),Z4050,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R u54 (R u6 Z1924 6) 54),Z2613⟩,⟨⟨Z792,Z3763,Z792,Z792⟩,⟨Z1490,Z4134,Z1490,Z1490⟩,(R Z2142 u58 58),(R u54 Z2755 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2812,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3816,Z863,Z863⟩,⟨Z1518,(R Z4158 u120 120),Z1518,Z1518⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 Z311 71),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z3926,Z1003,Z1003⟩,Z1640,Z2346⟩,⟨⟨(R Z521 u91 91),Z3470,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1174,Z3999,Z1174,Z1174⟩,Z1800,Z2467⟩,⟨⟨(R u70 Z679 70),Z3644,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u27 Z1383 27),Z4085,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z1991 71),Z2651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2857 u120 120) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z894,Z3840,Z894,Z894⟩,(R u27 Z1540 27),Z2257⟩,⟨⟨(R u1 Z376 1),Z3320,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z3945,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1695,Z2371⟩,⟨⟨Z557,Z3512,Z557,Z557⟩,⟨(R u57 Z1223 57),Z4018,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1839,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z721 71),Z3707,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1415,Z4103,Z1415,Z1415⟩,Z2028,Z2667⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z945 u91 91),Z3877,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1588,Z2273⟩,⟨⟨Z437,Z3372,Z437,Z437⟩,⟨(R u70 Z1091 70),Z3963,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1730,(R u63 Z2390 63)⟩,⟨⟨Z590,Z3568,Z590,Z590⟩,⟨(R Z1293 u58 58),Z4036,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1886,Z2557⟩,⟨⟨Z760,Z3746,Z760,Z760⟩,⟨(R Z1452 u61 61),Z4120,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2080 57),(R u54 Z2701 54)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u125 (R u121 Z3148 121) 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z975,Z3908,Z975,Z975⟩,Z1624,(R Z2324 u105 105)⟩,⟨⟨Z469,Z3417,Z469,Z469⟩,⟨Z1132,Z3981,Z1132,Z1132⟩,Z1763,(R Z2433 u127 127)⟩,⟨⟨(R u6 Z642 6),Z3603,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u27 Z1334 27),Z4054,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u70 Z1940 70),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z804 1),Z3771,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1494,Z4138,Z1494,Z1494⟩,Z2158,(R u54 Z2759 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
