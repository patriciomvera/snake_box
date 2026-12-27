import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490133) (lf 155653) (lf 155653)) (node (lf 97318121808009) (lf 131956428636256) (lf 97318121808009) (lf 97318121808009)) (lf 13356277897) (lf 8389484621)) (node (node (lf 663569) (lf 3391869) (lf 663569) (lf 663569)) (lf 1450033) (lf 15101206733) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 737287) (lf 1286173) (lf 1286173)) (lf 66524279136297) (lf 12913153249393756454942) (lf 1157564758855909600)) (node (node (lf 11208532131) (lf 102265856147496) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 13208364209916567371814) (lf 3408169))) (node (node (node (lf 1351813) (lf 3490145) (lf 1351813) (lf 1351813)) (node (lf 129204227498147) (lf 136355146301546) (lf 129204227498147) (lf 129204227498147)) (lf 58829979607107) (lf 62129856929839)) (node (node (lf 83417800140907063963435012) (lf 1106053) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691405347) (lf 8120967193) (lf 8389615707)) (node (node (lf 14832378013) (lf 17046683655) (lf 14832378013) (lf 14832378013)) (lf 101717107875993) (lf 6510223393) (lf 3383707)) (node (node (lf 99517413499043) (lf 125356405981236) (lf 99517413499043) (lf 99517413499043)) (lf 8523341855) (lf 66528037642343) (lf 3391797))) (node (node (node (lf 630801) (lf 3457387) (lf 630801) (lf 630801)) (lf 4094009381) (lf 14832771277) (lf 132507192090831)) (node (node (lf 12282224791) (lf 1089620) (lf 12282224791) (lf 12282224791)) (lf 103916265447589) (lf 1810525) (lf 16980345020)) (node (node (lf 10805829787) (lf 15033171985) (lf 10805829787) (lf 10805829787)) (lf 94905178124557991190806554) (lf 6913040483) (lf 3490067)) (node (node (lf 56628540137507) (lf 138550679928886) (lf 56628540137507) (lf 56628540137507)) (lf 1144019321196298398) (lf 15638257833) (lf 3277117))) (node (node (node (lf 647185) (lf 3391859) (lf 647185) (lf 647185)) (lf 7449468971) (lf 16040730831) (lf 8855513644349823500462)) (node (node (lf 828746454143238280) (lf 16912523388) (lf 828746454143238280) (lf 828746454143238280)) (lf 105015777091735) (lf 68725718556701) (lf 140754602934462)) (node (node (lf 6509830169) (lf 92369177608216) (lf 6509830169) (lf 6509830169)) (lf 68723570860085) (lf 6778560549) (lf 3490077)) (node (node (lf 8486285992611741450374) (lf 15704342612) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1613893) (lf 7181459531) (lf 3162439)))) (node (node (node (node (lf 548899) (lf 3277145) (lf 548899) (lf 548899)) (node (lf 8560118009301034123428) (lf 126459138850916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127557309087940) (lf 7584129069)) (node (node (lf 1712273) (lf 3506557) (lf 1712273) (lf 1712273)) (lf 7583703085) (lf 8855446076609906966672) (lf 811059)) (node (node (lf 6241361947) (lf 15301640199) (lf 6241361947) (lf 6241361947)) (lf 8120639541) (lf 15101321375) (lf 3195139)) (node (node (lf 1351717) (lf 125355600674856) (lf 1351717) (lf 1351717)) (lf 1135011022429913244) (lf 13208364209366475784230) (lf 3162411))) (node (node (node (lf 319495) (lf 3391845) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 138554572243056) (lf 129205167055019) (lf 129205167055019)) (lf 13826097355) (lf 69826572574799)) (node (node (lf 98966516703364) (lf 1187973) (lf 98966516703364) (lf 98966516703364)) (lf 92484965266054652776169490) (lf 52233044189259) (lf 8523833403)) (node (node (lf 1302559) (lf 11274616849) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 123710025212065) (lf 3178765)) (node (node (lf 125905692598437) (lf 136351522422836) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672815) (lf 62129454227497) (lf 3522869))) (node (node (node (lf 1286289) (lf 3309933) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 5436465223) (lf 132507192058031)) (node (node (lf 1677910037) (lf 15033475168) (lf 1677910037) (lf 1677910037)) (lf 101167217803412) (lf 53332555816989) (lf 1720444884832075870)) (node (node (lf 10671579287) (lf 15435874321) (lf 10671579287) (lf 10671579287)) (lf 104466222637226) (lf 7181492323) (lf 3227925)) (node (node (lf 88859811120685952352403462) (lf 123157785346106) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 4228259873) (lf 16712016101) (lf 3375425))) (node (node (node (lf 1433745) (lf 3539315) (lf 1433745) (lf 1433745)) (lf 91277957943850287122169894) (lf 14966972615) (lf 1974385)) (node (node (lf 50029859676187) (lf 10200743943) (lf 50029859676187) (lf 50029859676187)) (lf 101167352037526) (lf 138553499295948) (lf 141304359002353)) (node (node (lf 123705863938201) (lf 10201235480) (lf 123705863938201) (lf 123705863938201)) (lf 4094074909) (lf 15571132580) (lf 3211553)) (node (node (lf 1384489) (lf 17046683732) (lf 1384489) (lf 1384489)) (lf 11953940561512599404548) (lf 15973834954) (lf 3162443)))) (node (node (node (node (lf 10872733828) (lf 3490139) (lf 10872733828) (lf 10872733828)) (node (lf 8560118009301034107016) (lf 138553766936676) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127557309087880) (lf 8389435437)) (node (node (lf 1812127763) (lf 3408255) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 1531274456545656852) (lf 141303956185273)) (node (node (lf 4093878293) (lf 15704342535) (lf 4093878293) (lf 4093878293)) (lf 3825541145) (lf 17114587295) (lf 3260675)) (node (node (lf 55528357437477) (lf 136350717116456) (lf 55528357437477) (lf 55528357437477)) (lf 4228341815) (lf 130857454854310) (lf 3309867))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (lf 630859) (lf 69826438324303)) (node (node (lf 30238650327059) (lf 11275378728) (lf 30238650327059) (lf 30238650327059)) (lf 33538661834789) (lf 67626206978075) (lf 2072701)) (node (node (lf 6375612447) (lf 12214255633) (lf 6375612447) (lf 6375612447)) (lf 1116994424628740264) (lf 141302345474257) (lf 3293453)) (node (node (lf 8412490009117514285188) (lf 12214501430) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 105015911309471) (lf 136904835916005) (lf 3473719))) (node (node (node (lf 1417349) (lf 3342703) (lf 1417349) (lf 1417349)) (lf 12684992677) (lf 6375989323) (lf 131407411994831)) (node (node (lf 2214797321) (lf 15436128358) (lf 2214797321) (lf 2214797321)) (lf 30239992635415) (lf 68725718605901) (lf 1720444884026638398)) (node (node (lf 14966579351) (lf 16107044881) (lf 14966579351) (lf 14966579351)) (lf 104466155389082) (lf 7181459491) (lf 3227927)) (node (node (lf 100617059377319) (lf 131953878499386) (lf 100617059377319) (lf 100617059377319)) (lf 1441185969645944864) (lf 136905372803241) (lf 3522881))) (node (node (node (lf 1695879) (lf 3424633) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 1712209) (lf 7584161841)) (node (node (lf 50031738740763) (lf 12080021511) (lf 50031738740763) (lf 50031738740763)) (lf 3825655861) (lf 1826911) (lf 141304358904033)) (node (node (lf 1335331) (lf 126454038577176) (lf 1335331) (lf 1335331)) (lf 68723570810925) (lf 1892455) (lf 3178789)) (node (node (lf 57727649128485) (lf 15704342618) (lf 57727649128485) (lf 57727649128485)) (lf 56630151012419) (lf 130857655943338) (lf 3359055)))) (node (node (node (node (lf 303109) (lf 3342687) (lf 303109) (lf 303109)) (node (lf 58827831861283) (lf 136354877866086) (lf 58827831861283) (lf 58827831861283)) (lf 58829979623499) (lf 1957999)) (node (node (lf 46732801122323) (lf 3539327) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 14899789974) (lf 16712007864)) (node (node (lf 12684861595) (lf 16643981319) (lf 12684861595) (lf 12684861595)) (lf 94300641405253634983526424) (lf 6510338129) (lf 3449251)) (node (node (lf 88255274378863047984037892) (lf 102266661453876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228309039) (lf 1908841) (lf 3309873))) (node (node (node (lf 11342651529) (lf 3457383) (lf 11342651529) (lf 11342651529)) (lf 368683) (lf 14027432139) (lf 110620845065368920025317422)) (node (node (lf 10256632915856606773254) (lf 12214902838) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 11363464596172608782356) (lf 12765570287955624935450) (lf 141304224522429)) (node (node (lf 4228112407) (lf 688145) (lf 4228112407) (lf 4228112407)) (lf 94902964506261946789871642) (lf 1153045214564941984) (lf 3244303)) (node (node (lf 30239724216359) (lf 126456051843126) (lf 30239724216359) (lf 30239724216359)) (lf 140200551833775) (lf 16175145191) (lf 3391803))) (node (node (node (lf 1679533) (lf 3457393) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 7449862223) (lf 140203773452495)) (node (node (lf 101715094446217) (lf 16107217008) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579666835947542) (lf 53332555767837) (lf 141304358756543)) (node (node (lf 2214846489) (lf 16912449553) (lf 2214846489) (lf 2214846489)) (lf 4094124061) (lf 6778806309) (lf 3195163)) (node (node (lf 127005338427555) (lf 737364) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 1925227) (lf 3490115))) (node (node (node (lf 927837191354318982) (lf 3539321) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 14027448525) (lf 1153054011731804368)) (node (node (lf 10404369013426501148690) (lf 12482723847) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3825655849) (lf 69825498701903) (lf 141303956250849)) (node (node (lf 2886000675) (lf 138548666662936) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 61029808365607) (lf 3162407)) (node (node (lf 89464347826474012186542088) (lf 17046683738) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15503843527) (lf 7584178221) (lf 3375445))))) (node (node (node (node (node (lf 286727) (lf 3178841) (lf 286727) (lf 286727)) (node (lf 101716168319113) (lf 136354475212896) (lf 101716168319113) (lf 101716168319113)) (lf 15638077639) (lf 8389484589)) (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (lf 3288719401) (lf 16174948557) (lf 1153054011328954544)) (node (node (lf 2214830107) (lf 1106010) (lf 2214830107) (lf 2214830107)) (lf 66524279136281) (lf 12913288357932668928030) (lf 1157563659344281824)) (node (node (lf 11476967587) (lf 11274977320) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 108202919607636519910162470) (lf 3424553))) (node (node (node (lf 1613957) (lf 3514795) (lf 1613957) (lf 1613957)) (node (lf 129205167038635) (lf 138554169589866) (lf 129205167038635) (lf 129205167038635)) (lf 12175256455500821782594) (lf 69826572574823)) (node (node (lf 83418980732527781374738436) (lf 139269) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3691405331) (lf 189122443116568) (lf 8389615675)) (node (node (lf 12684861589) (lf 17046757502) (lf 12684861589) (lf 12684861589)) (lf 136901614297257) (lf 12986944728738600452128) (lf 3178761)) (node (node (lf 125905692565667) (lf 126455917625396) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705591) (lf 62129454243881) (lf 3424565))) (node (node (node (lf 368669) (lf 3178861) (lf 368669) (lf 368669)) (lf 368677) (lf 14832738501) (lf 132507192090799)) (node (node (lf 819742003801809030) (lf 737285) (lf 819742003801809030) (lf 819742003801809030)) (lf 103915996881045) (lf 53332555817045) (lf 140754468700348)) (node (node (lf 10805829783) (lf 15033573472) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 7181475939) (lf 3522835)) (node (node (lf 56628540203047) (lf 139650191573046) (lf 56628540203047) (lf 56628540203047)) (lf 1144019321196232862) (lf 136905372803301) (lf 3162431))) (node (node (node (lf 385055) (lf 3424627) (lf 385055) (lf 385055)) (lf 4228243495) (lf 13893198023) (lf 9372026984762365821102)) (node (node (lf 828750302635278472) (lf 17046683653) (lf 828750302635278472) (lf 828750302635278472)) (lf 105015642742935) (lf 105180088500219139439820828) (lf 1153061708313116862)) (node (node (lf 87046200935750735069642768) (lf 98966247473176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860077) (lf 13134550210374361710628) (lf 3522845)) (node (node (lf 8486322021408760414342) (lf 16107044948) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 55531042021443) (lf 7181459499) (lf 3211591)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359067) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560081976655523119240) (lf 128658162139236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 114362498449544) (lf 8389533773)) (node (node (lf 1543675923) (lf 3539325) (lf 1543675923) (lf 1543675923)) (lf 7583703081) (lf 6241820741) (lf 203417839222834)) (node (node (lf 2214830101) (lf 15301927012) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 140202833862863) (lf 3219847)) (node (node (lf 29139809902627) (lf 126455112319016) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429847708) (lf 131407277777063) (lf 3195179))) (node (node (node (lf 581639) (lf 3424613) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 139654083887216) (lf 129205167022243) (lf 129205167022243)) (lf 15705145547) (lf 69826572574767)) (node (node (lf 1237015) (lf 10200743941) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 67626341212251) (lf 8255266907)) (node (node (lf 2214846491) (lf 11275477032) (lf 2214846491) (lf 2214846491)) (lf 136901614280857) (lf 141302345490641) (lf 3195149)) (node (node (lf 125906229469349) (lf 138550545711156) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672799) (lf 66527500738601) (lf 3359031))) (node (node (node (lf 1417361) (lf 3342701) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 6376005711) (lf 140203907735759)) (node (node (lf 2214797335) (lf 15301640197) (lf 2214797335) (lf 2214797335)) (lf 103366241058964) (lf 51133398294605) (lf 1720444884832075838)) (node (node (lf 12819095707) (lf 15436226662) (lf 12819095707) (lf 12819095707)) (lf 104466222637210) (lf 6913024067) (lf 3277077)) (node (node (lf 96218610196643) (lf 125356808634426) (lf 96218610196643) (lf 96218610196643)) (lf 4094042145) (lf 136904835899561) (lf 3408193))) (node (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 16040714439) (lf 7584211025)) (node (node (lf 32437539397651) (lf 10201653272) (lf 32437539397651) (lf 32437539397651)) (lf 855785096552431766) (lf 123160135041180) (lf 141304359002337)) (node (node (lf 725166411895472272) (lf 10201284632) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107765) (lf 127558718357668) (lf 3244321)) (node (node (lf 26940786663461) (lf 15033172058) (lf 26940786663461) (lf 26940786663461)) (lf 15369609413) (lf 15973834922) (lf 3195211)))) (node (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 139653278580836) (lf 1400875) (lf 1400875)) (lf 127557309071496) (lf 13429734147099646853164)) (node (node (lf 3422773267) (lf 3441023) (lf 3422773267) (lf 3422773267)) (lf 797232803100295312) (lf 1826967) (lf 17181909224)) (node (node (lf 6241361941) (lf 15704580202) (lf 6241361941) (lf 6241361941)) (lf 8120639529) (lf 1144037465621381278) (lf 3326211)) (node (node (lf 55528894308389) (lf 138549740404776) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 127558852591782) (lf 3440943))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (lf 3288703019) (lf 663629) (lf 69826438324271)) (node (node (lf 10256524826167014998022) (lf 12080021509) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 33538661834773) (lf 52232909840411) (lf 8389615709)) (node (node (lf 2080595991) (lf 12215001142) (lf 2080595991) (lf 2080595991)) (lf 1116994424628641944) (lf 141302345474209) (lf 3326221)) (node (node (lf 1368103) (lf 12214550582) (lf 1368103) (lf 1368103)) (lf 140200551866551) (lf 15638257893) (lf 3522871))) (node (node (node (lf 1679493) (lf 3375473) (lf 1679493) (lf 1679493)) (lf 1433647) (lf 7449731147) (lf 131407411994799)) (node (node (lf 84626873552489231146975240) (lf 15704342533) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 34638307581975) (lf 68725718605853) (lf 14093884496544365527102)) (node (node (lf 14966841503) (lf 16107315312) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 1876069) (lf 3277079)) (node (node (lf 127005338443943) (lf 136351925076026) (lf 127005338443943) (lf 127005338443943)) (lf 1441185969377509408) (lf 16175145129) (lf 3547567))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 62128917192783) (lf 7583965233)) (node (node (lf 50031738707987) (lf 12080701492) (lf 50031738707987) (lf 50031738707987)) (lf 31339772813353) (lf 53332690034767) (lf 141304224751857)) (node (node (lf 2617548835) (lf 128653061865496) (lf 2617548835) (lf 2617548835)) (lf 68723570810909) (lf 61029942616163) (lf 3195173)) (node (node (lf 89462576903014139050622984) (lf 16107044954) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1468216364241534982) (lf 7584178277) (lf 3178833)))) (node (node (node (node (lf 565253) (lf 3375457) (lf 565253) (lf 565253)) (node (lf 10994520702001000833058) (lf 138553901154406) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 50033081278531) (lf 62129856929895)) (node (node (lf 46731190542357) (lf 57349) (lf 46731190542357) (lf 46731190542357)) (lf 3557187619) (lf 8120967253) (lf 140754200363192)) (node (node (lf 14832345243) (lf 16644104312) (lf 14832345243) (lf 14832345243)) (lf 101717107974313) (lf 6510338081) (lf 3482023)) (node (node (lf 88255274414894044026257412) (lf 12080283700) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4228309023) (lf 62129454243941) (lf 3227955))) (node (node (node (lf 6198790635083801870468) (lf 3539303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703013) (lf 13758980293) (lf 110621361578709332567638062)) (node (node (lf 100615985504407) (lf 12482723845) (lf 100615985504407) (lf 100615985504407)) (lf 11363446580124630417428) (lf 12765696389844770185242) (lf 17181941980)) (node (node (lf 6375596055) (lf 1187924) (lf 6375596055) (lf 6375596055)) (lf 94905178124558541550665770) (lf 9445746397716005126304) (lf 3260687)) (node (node (lf 56628003282983) (lf 128655075131446) (lf 56628003282983) (lf 56628003282983)) (lf 140200551833759) (lf 132506789404841) (lf 3440955))) (node (node (node (lf 918828892453732484) (lf 3482023) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449485359) (lf 100949364644900102929465414) (lf 140203773452463)) (node (node (lf 6789122479188201341064) (lf 16643981317) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437233557518980268054) (lf 68725987057741) (lf 140203773386943)) (node (node (lf 6509830175) (lf 16912621692) (lf 6509830175) (lf 6509830175)) (lf 8389107771) (lf 55531981545509) (lf 3244315)) (node (node (lf 127005875298467) (lf 15033172052) (lf 127005875298467) (lf 127005875298467)) (lf 5033746499) (lf 7449960547) (lf 3178821))) (node (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (lf 16040452263) (lf 15101206735) (lf 1153054011731804336)) (node (node (lf 102815008792731) (lf 12483354682) (lf 102815008792731) (lf 102815008792731)) (lf 3825655833) (lf 69825498701855) (lf 1157564759124410608)) (node (node (lf 3422871587) (lf 139648178307096) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 56631493189671) (lf 3211559)) (node (node (lf 89464347826477860678582280) (lf 125359358771296) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1892551) (lf 8389484645) (lf 3391829))))) (node (node (node (node (node (lf 286739) (lf 3211609) (lf 286739) (lf 286739)) (node (lf 128105521160357) (lf 138553498501216) (lf 128105521160357) (lf 128105521160357)) (lf 14027382921) (lf 8389533797)) (node (node (lf 1319057) (lf 3441021) (lf 1319057) (lf 1319057)) (lf 7583703087) (lf 132506252353741) (lf 1007715)) (node (node (lf 1946378261) (lf 15033171975) (lf 1946378261) (lf 1946378261)) (lf 3825639465) (lf 15101321423) (lf 3162371)) (node (node (lf 11476983971) (lf 11275026472) (lf 11476983971) (lf 11476983971)) (lf 851282596235411612) (lf 13208337187768711561254) (lf 3457321))) (node (node (node (lf 73735) (lf 3539297) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 139653681234026) (lf 102816082649251) (lf 102816082649251)) (lf 12175328513094859710530) (lf 62129856897103)) (node (node (lf 99516339658901) (lf 1187845) (lf 99516339658901) (lf 99516339658901)) (lf 3959840803) (lf 189124053729304) (lf 8523833451)) (node (node (lf 14832345237) (lf 10200743953) (lf 14832345237) (lf 14832345237)) (lf 136901614297241) (lf 123710025212113) (lf 3211529)) (node (node (lf 125906229436579) (lf 128654940913716) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705583) (lf 66527500754985) (lf 3473717))) (node (node (node (lf 630813) (lf 3195245) (lf 630813) (lf 630813)) (lf 499757) (lf 1695823) (lf 140203907735783)) (node (node (lf 1253401) (lf 1089626) (lf 1253401) (lf 1253401)) (lf 103366442524836) (lf 53332555817037) (lf 2089087)) (node (node (lf 12819112095) (lf 15301640209) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 6778806339) (lf 3178773)) (node (node (lf 88858040197222780681601030) (lf 12482936890) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1144019320927797406) (lf 16175145189) (lf 3326271))) (node (node (node (lf 9961593105864873607174) (lf 3473779) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468967) (lf 14966972619) (lf 9372026984762097385646)) (node (node (lf 828750302635262088) (lf 17046741118) (lf 828750302635262088) (lf 828750302635262088)) (lf 104465954168998) (lf 139103322218701) (lf 140203706269886)) (node (node (lf 123705863954589) (lf 100065759117336) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860061) (lf 128108474179749) (lf 3490079)) (node (node (lf 8486322024707362447494) (lf 16643981396) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55531042086981) (lf 61030076801067) (lf 3227975)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 8560118005452542083208) (lf 131956697071716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1044949476048404616) (lf 8389533741)) (node (node (lf 1812111379) (lf 3359103) (lf 1812111379) (lf 1812111379)) (lf 91882494582086001678942224) (lf 6241820693) (lf 2039929)) (node (node (lf 4093911069) (lf 15435874311) (lf 4093911069) (lf 4093911069)) (lf 66524279119913) (lf 140202833862815) (lf 3227907)) (node (node (lf 55528894275619) (lf 128654135607336) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022027194524) (lf 131407143297191) (lf 3244331))) (node (node (node (lf 1122439) (lf 3457381) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 138555109113976) (lf 837765199746654370) (lf 837765199746654370)) (lf 1679437) (lf 69826438324327)) (node (node (lf 30238247673875) (lf 10201636888) (lf 30238247673875) (lf 30238247673875)) (lf 31339638579237) (lf 52233044189211) (lf 8255266875)) (node (node (lf 2214846487) (lf 12080021521) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 123710025113761) (lf 3244301)) (node (node (lf 125906229502117) (lf 139650057355316) (lf 125906229502117) (lf 125906229502117)) (lf 96114251522628260181950494) (lf 66528037642281) (lf 3408183))) (node (node (node (lf 1679505) (lf 3285391) (lf 1679505) (lf 1679505)) (lf 11879686309) (lf 7449747535) (lf 140203907735727)) (node (node (lf 3825410071) (lf 15301910628) (lf 3825410071) (lf 3825410071)) (lf 1499191) (lf 68725718605909) (lf 1720444884831944766)) (node (node (lf 14966579355) (lf 15704342545) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 6913024035) (lf 3162391)) (node (node (lf 100616656707747) (lf 126456320278586) (lf 100616656707747) (lf 100616656707747)) (lf 1441185969646010416) (lf 15638241449) (lf 3440961))) (node (node (node (lf 1302663) (lf 3375481) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 16040845519) (lf 7584210993)) (node (node (lf 50029725442067) (lf 11274616839) (lf 50029725442067) (lf 50029725442067)) (lf 104465886920854) (lf 138553499295900) (lf 141304358969585)) (node (node (lf 1008894837821505680) (lf 123155503644696) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8389107757) (lf 15369535652) (lf 3277089)) (node (node (lf 31338833174565) (lf 15301640282) (lf 31338833174565) (lf 31338833174565)) (lf 125358017388676) (lf 130857655943338) (lf 3244363)))) (node (node (node (node (lf 73733) (lf 3277151) (lf 73733) (lf 73733)) (node (lf 58827831877675) (lf 128658296356966) (lf 58827831877675) (lf 58827831877675)) (lf 1663051) (lf 13429788193594112835628)) (node (node (lf 10109040946669330530323) (lf 3473791) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 1080961229026328720) (lf 1630359) (lf 140754200363192)) (node (node (lf 85837127663781805736280084) (lf 16107044871) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8120639513) (lf 1843297) (lf 3350935)) (node (node (lf 55528894341157) (lf 139649252048936) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 1071984270166769830) (lf 3178801))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (lf 3020251173) (lf 630853) (lf 69826438291535)) (node (node (lf 10256632912558071889926) (lf 12080685108) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 29140480991253) (lf 67626341195803) (lf 8389369917)) (node (node (lf 4228112411) (lf 12482723857) (lf 4228112411) (lf 4228112411)) (lf 1116994424494424216) (lf 1153045214564942032) (lf 3162383)) (node (node (lf 30239321546787) (lf 123157516910646) (lf 30239321546787) (lf 30239321546787)) (lf 140200551866543) (lf 128108608659625) (lf 3178809))) (node (node (node (lf 1417373) (lf 3408241) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 6375989319) (lf 140203773485263)) (node (node (lf 101715631349911) (lf 15704563818) (lf 101715631349911) (lf 101715631349911)) (lf 93694038668630720082395158) (lf 53332555767885) (lf 141304358887647)) (node (node (lf 8191210140627843104918) (lf 16643981329) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124085) (lf 7047258211) (lf 3424537)) (node (node (lf 127005875314855) (lf 138550948364346) (lf 127005875314855) (lf 127005875314855)) (lf 1441184869865881632) (lf 16712016041) (lf 3391811))) (node (node (node (lf 1695903) (lf 3473785) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 62128917192781) (lf 13577312605488242360368)) (node (node (lf 10404224882845128286226) (lf 12214255623) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813337) (lf 69825498701915) (lf 141304224751841)) (node (node (lf 2885984291) (lf 131951596797976) (lf 2885984291) (lf 2885984291)) (lf 95509714816837451367415836) (lf 57731273482279) (lf 3227941)) (node (node (lf 89464347826477860678582308) (lf 16643981402) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1468229558850871302) (lf 8389533803) (lf 3211601)))) (node (node (node (node (lf 1122437) (lf 3408225) (lf 1122437) (lf 1122437)) (node (lf 10994736874783114616866) (lf 139653412798566) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 58829174300739) (lf 69826572574827)) (node (node (lf 46732801155093) (lf 1105925) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 6510256153) (lf 8523849851)) (node (node (lf 10805813397) (lf 16912449543) (lf 10805813397) (lf 10805813397)) (lf 101717107974297) (lf 6510321745) (lf 3514795)) (node (node (lf 99517145063587) (lf 12080332852) (lf 99517145063587) (lf 99517145063587)) (lf 8523341879) (lf 66527500755045) (lf 3309875))) (node (node (node (lf 237585) (lf 3391851) (lf 237585) (lf 237585)) (lf 4094042157) (lf 14832738507) (lf 132507192090855)) (node (node (lf 10671562903) (lf 12483338298) (lf 10671562903) (lf 10671562903)) (lf 11363464594523139899412) (lf 12765696388745191309338) (lf 17181941948)) (node (node (lf 6375858207) (lf 737297) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550665754) (lf 1153045214564843680) (lf 3293455)) (node (node (lf 56628540153895) (lf 131953610063926) (lf 56628540153895) (lf 56628540153895)) (lf 860289795624386718) (lf 16712016103) (lf 3506491))) (node (node (node (lf 253969) (lf 3539313) (lf 253969) (lf 253969)) (lf 3154468903) (lf 14027448523) (lf 9372026984762366017742)) (node (node (lf 720660063086346376) (lf 16644087928) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579666835849238) (lf 68725987057693) (lf 140754603065566)) (node (node (lf 2214830105) (lf 17046683665) (lf 2214830105) (lf 2214830105)) (lf 33539064504365) (lf 7047258181) (lf 3277083)) (node (node (lf 127005875364007) (lf 15301640276) (lf 127005875364007) (lf 127005875364007)) (lf 6644392003) (lf 7449960523) (lf 3227973))) (node (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (lf 16040583343) (lf 16174948559) (lf 1085498367650955440)) (node (node (lf 10604478619) (lf 688135) (lf 10604478619) (lf 10604478619)) (lf 8120639543) (lf 69825364451407) (lf 1157564759124410592)) (node (node (lf 6644097059) (lf 98967321215016) (lf 6644097059) (lf 6644097059)) (lf 139100906021037) (lf 61029808136231) (lf 3227943)) (node (node (lf 89464347826477860678565896) (lf 126458870415456) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15503843527) (lf 7181475917) (lf 3424597))))) (node (node (node (node (node (lf 548883) (lf 3227993) (lf 548883) (lf 548883)) (node (lf 6789194545579406164104) (lf 139653010145376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15637995657) (lf 7584129101)) (node (node (lf 1450129) (lf 3473789) (lf 1450129) (lf 1450129)) (lf 3288703017) (lf 16175079633) (lf 1007667)) (node (node (lf 4093878299) (lf 15033491552) (lf 4093878299) (lf 4093878299)) (lf 3825639449) (lf 17114603743) (lf 3187075)) (node (node (lf 93469629776035) (lf 123156577386536) (lf 93469629776035) (lf 93469629776035)) (lf 1135011022429913260) (lf 13208364209916567142438) (lf 3522857))) (node (node (node (lf 188423) (lf 3375461) (lf 188423) (lf 188423)) (node (lf 129204361715875) (lf 136355548954736) (lf 129204361715875) (lf 129204361715875)) (lf 129206509478091) (lf 62129856897071)) (node (node (lf 85772108734596) (lf 1089553) (lf 85772108734596) (lf 85772108734596)) (lf 3959840787) (lf 189124053827608) (lf 8523833435)) (node (node (lf 14832607389) (lf 10201735192) (lf 14832607389) (lf 14832607389)) (lf 101716973658265) (lf 141302345490653) (lf 3227913)) (node (node (lf 99517413531813) (lf 131953475846196) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 66528037642341) (lf 3506485))) (node (node (node (lf 9887797121271134814212) (lf 3244397) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879686315) (lf 5436465227) (lf 132507192058063)) (node (node (lf 18143619768341) (lf 15033171973) (lf 18143619768341) (lf 18143619768341)) (lf 103366442524820) (lf 68725987057755) (lf 69826438225983)) (node (node (lf 14966595743) (lf 15302008932) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 6778806307) (lf 3195157)) (node (node (lf 88859811084653856798556166) (lf 12482986042) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 4228358193) (lf 132506789388457) (lf 3350935))) (node (node (node (lf 1302673) (lf 3506547) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 16040714443) (lf 9372022478413690945710)) (node (node (lf 1269787) (lf 139271) (lf 1269787) (lf 1269787)) (lf 104465954168982) (lf 139103322218653) (lf 141304359002361)) (node (node (lf 123705863954585) (lf 102264782405656) (lf 123705863954585) (lf 123705863954585)) (lf 4094074925) (lf 15571132612) (lf 3178785)) (node (node (lf 8486322024707295297670) (lf 16912449620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 11953868503918561476612) (lf 109412288176132714901618730) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034123400) (lf 136354743648356) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127556637982856) (lf 8389435469)) (node (node (lf 3422724115) (lf 3383707) (lf 3422724115) (lf 3422724115)) (lf 132503030849709) (lf 5704818709) (lf 206716307046456)) (node (node (lf 6241394717) (lf 15436144742) (lf 6241394717) (lf 6241394717)) (lf 66524279119897) (lf 17114587343) (lf 3252619)) (node (node (lf 29140078370853) (lf 131952670539816) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 130857454854342) (lf 3260715))) (node (node (node (lf 1237127) (lf 3506533) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438178) (lf 139654620758136) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5167996997) (lf 61030076833839)) (node (node (lf 30238650343447) (lf 11274616837) (lf 30238650343447) (lf 30238650343447)) (lf 31339638579221) (lf 67626206978123) (lf 8255135803)) (node (node (lf 4228128799) (lf 12080783412) (lf 4228128799) (lf 4228128799)) (lf 833265998702641304) (lf 141302345490593) (lf 3260685)) (node (node (lf 6641602578041397330052) (lf 102266795671606) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 105015911309487) (lf 132506789404901) (lf 3424567))) (node (node (node (lf 1286277) (lf 3309935) (lf 1286277) (lf 1286277)) (lf 12685025453) (lf 5302214727) (lf 140203773485287)) (node (node (lf 2214797333) (lf 15435874309) (lf 2214797333) (lf 2214797333)) (lf 34638307680295) (lf 51133398294557) (lf 14093884496544365527102)) (node (node (lf 12819095703) (lf 15704662122) (lf 12819095703) (lf 12819095703)) (lf 103366643761306) (lf 7181459523) (lf 3211543)) (node (node (lf 127004935774371) (lf 128655343566906) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969646010400) (lf 16712081641) (lf 3473729))) (node (node (node (lf 1433735) (lf 3408249) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 8781650092566125297862) (lf 62129856716849)) (node (node (lf 50031738724379) (lf 11275395112) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 138553297830044) (lf 141304358969569)) (node (node (lf 1008894837687255184) (lf 125354526933016) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8389107741) (lf 127558718357668) (lf 3293473)) (node (node (lf 31339370061863) (lf 15435874394) (lf 31339370061863) (lf 31339370061863)) (lf 1630279) (lf 15772237994) (lf 3342667)))) (node (node (node (node (lf 172037) (lf 3318163) (lf 172037) (lf 172037)) (node (lf 58827831894059) (lf 131956831289446) (lf 58827831894059) (lf 58827831894059)) (lf 50033081294923) (lf 13429788190295175299116)) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (lf 3691421747) (lf 14966907031) (lf 17181909176)) (node (node (lf 10537361557) (lf 16107233392) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 6510338141) (lf 3416479)) (node (node (lf 88253503491431971867082756) (lf 100067638165556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341883) (lf 130857387475110) (lf 3211569))) (node (node (node (lf 9739988966106397196292) (lf 3424615) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4094009387) (lf 761933) (lf 69826438291503)) (node (node (lf 10256632915856673923078) (lf 12214255621) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 11363464596172608782372) (lf 12765696389844770185290) (lf 1711436586065559612)) (node (node (lf 6375596059) (lf 12483436602) (lf 6375596059) (lf 6375596059)) (lf 1531963) (lf 1013431976714698912) (lf 3211535)) (node (node (lf 56627600613411) (lf 125356540198966) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866527) (lf 136905372803303) (lf 3359035))) (node (node (node (lf 1679517) (lf 3441009) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 7449731143) (lf 140203773485231)) (node (node (lf 101715094462601) (lf 16107044869) (lf 101715094462601) (lf 101715094462601)) (lf 11437260579666835947558) (lf 68725987057749) (lf 141304358887615)) (node (node (lf 1318945) (lf 16644186232) (lf 1318945) (lf 1318945)) (lf 4094124077) (lf 57731139264549) (lf 3162395)) (node (node (lf 100617059360931) (lf 139650460008506) (lf 100617059360931) (lf 100617059360931)) (lf 4765294659) (lf 9150666052579048063144) (lf 3424579))) (node (node (node (lf 1695919) (lf 3506553) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 12396644407632502292496) (lf 141303419363561)) (node (node (lf 10404368998033204142098) (lf 12214919222) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136309) (lf 53332690034719) (lf 141304224686305)) (node (node (lf 6644080675) (lf 136349643374616) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 61029942616103) (lf 3309861)) (node (node (lf 89464347790445215167578120) (lf 16912449626) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1695943) (lf 7584178253) (lf 3342673)))) (node (node (node (node (lf 1220741) (lf 3440993) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 131957099724906) (lf 102815948431523) (lf 102815948431523)) (lf 58829979639883) (lf 62129856929871)) (node (node (lf 46732801187861) (lf 1089543) (lf 46732801187861) (lf 46732801187861)) (lf 3959873587) (lf 8120868889) (lf 8389615723)) (node (node (lf 12684894365) (lf 16912539772) (lf 12684894365) (lf 12684894365)) (lf 136901614297269) (lf 6510321697) (lf 3547567)) (node (node (lf 125905424130211) (lf 123157382692916) (lf 125905424130211) (lf 125905424130211)) (lf 8523341871) (lf 57731273498665) (lf 3375413))) (node (node (node (lf 368657) (lf 3441003) (lf 368657) (lf 368657)) (lf 401453) (lf 14027432133) (lf 140203907735787)) (node (node (lf 12282175639) (lf 688133) (lf 12282175639) (lf 12282175639)) (lf 11363464596172608667668) (lf 12765696389844702937114) (lf 140754468700348)) (node (node (lf 86441664369572614550798358) (lf 1187930) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178115550791936065562) (lf 1153045214430625952) (lf 3326223)) (node (node (lf 56628003266595) (lf 136351656640566) (lf 56628003266595) (lf 56628003266595)) (lf 1144019321196298414) (lf 136904835915945) (lf 3522875))) (node (node (node (lf 385041) (lf 3359091) (lf 385041) (lf 385041)) (lf 4228243499) (lf 14966989007) (lf 9372026984762366017710)) (node (node (lf 828750302635278484) (lf 16912449541) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437260579116744491030) (lf 68725718556749) (lf 140754603065534)) (node (node (lf 6509830173) (lf 17046839422) (lf 6509830173) (lf 6509830173)) (lf 33539064504349) (lf 7047258149) (lf 3391773)) (node (node (lf 6715398561535624495238) (lf 15435874388) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11880144576919061954627) (lf 7449960491) (lf 3342661))) (node (node (node (lf 401425) (lf 3375485) (lf 401425) (lf 401425)) (lf 8781505959783715651750) (lf 132506252353743) (lf 1153054011731607728)) (node (node (lf 12483526811) (lf 1106004) (lf 12483526811) (lf 12483526811)) (lf 31339772715033) (lf 69825364451359) (lf 1157564759124345056)) (node (node (lf 6644129827) (lf 100066832859176) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 13208364209916567371846) (lf 3375401)) (node (node (lf 101716168335497) (lf 128657893703776) (lf 101716168335497) (lf 101716168335497)) (lf 14027382981) (lf 7181475885) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e60668afb116e02e45bb470f913a004c0ed8010827321cc3c140b995f622dc06680cb0156000444d8b21027202e43a8870f0e722c8c1c78b131166228c44d839f072e019445d844515760b9c0d98323115e2cf4390888d16821b2431488d7169a1be44634b4189fa230a59ec019002e00543bf879f03e60f1c15f4b2196422d044714b21967a2c825c5c15304f20f0a5adc32316b3175434c4b3d95520c7c34c85990366227400c801500262e2c45781f90f061c643e683cf06a60b14598c18100212bee57d8b31071e0e7447186e10a0e2cf25a4c5d5115d2cc606680cb16922d6257dc0cd019602ac57d839d16472cfc4714afd948e1ada57dc019002e2bf44718b5b16621bb446788df11ae2bec4578b3511660dac1e78b65057d2bee00c801515f606f45914afd95fa2c864598b4d118e1bd437c88df1642235a57ecb8b115e2d3446386f911ae0a2c1e987c90e42223457e4b8b8036006456c85990ba2172c2df88d71196233c31185410d96223439088270ac52e265ad8b8791c61a9c4614ac1966a22bc3438019002a06f416b87ab0e421dfc0fc8b250b462bec34988d711c61bcc5604ac5803600645624a47948e1e8a5c2c623170715042bf4b818a8216125bfc5410c46166c2c04b7d8bf6232a5bdc1d50b212de61d9834a96ef006c00c80150d2e1a4c19185990b9e16f42e488af11ae233c465828b0a8207f42b18b7596be1e025b9c50f16e3196436e4b6f87f6163a5b6c27900f12dae2e1869296d316dc3494b67863e1a5a5b2cb630f95113622686c8964b006400a85990baa2c925b1c8830f412d165a286c896c3121c2e9868296bf220c4144b5d9482188c5694b5b917e1274463850716a12d6659988db0032005434985990b9e175446b88af164707e4145878516460f4a5abcb3b0d1d2d562e7869295fb2bf43668b53919e13c45a8c3fb09312d3e3168588969b127445f4b4b8f56223c3e44b498d262ce60d98aa316712d1e38c8870968b2b445204b438f2a1d5e43d875696832ccc46d8b3f8dde2cf645f849d118d2cee43888730f992ce646785d5037a22ba59bc66d07a52cd62ea8ad89667127c45f4b318dd61b9c46384a111b52cbe36684590d951d6643e8758965b166400c8015037a07f4467828b0b6e235a594cb290f3d2cae31486c896531c8444686cc964f0dec1a54b2583f222ba590c019002e0dac15f879f16421e82591c71b0f9d2c863908717111a1f2c3658b1f8cda0f3258ec1ab163717342b44b1990ea2c5e5378580962b1bdc35d4b13863e0b9a588c35b0d6d2c3e38d8784961b1bac35d4b0b8d161e7c447885e96131bac46f4b0789e21b22582c6450dbd2c0e35b8b0190de2206441888095ff07e453e888c95fb1be4365862311ad2bee2cc85a311ae2be6376869295ef29543cf4af58e2e20d2579c4f50d992bc6243853c95872b0c3c24aef86f61af2576c1ab0ad12bae30c85908f531c7c3d44ae98b8e15a2573c50900f12b96390888d0d952b8e43788830f420aea570c31b05d12b7e38e8800905b1c5c41485628fff20b442d87fe95bb200441187a695b7220c3fd4ad986521a6256bc6750c36185a56ac6eb0d792b4e3658ad190da2b3e447888c959b235c30288ca95972a744364ac990e221cc42b4ac7898e1ada562c5410ac52b0e42d887495831a7446f4abf8dea1af23bec86b0ef92ac62d28ab1119d2af619d87b78e421eda55dc2ed114a22741d883af00f12ae614c8ab78032005c15d4ab58b621a4a559c5090a792ac62cc8aaf87f6164a3f2c86b0fc92ab62a4868a955729dc3d04aa9863e0ba2553c5b7154b1be43494aa387f616f42c9478f8eba21343c74aa185320d8415b4a9f852e0bcc0de82bb0b0a1e7c54ec88f10652a6e221805a95331bbc34b4a97887a1aea54ac297111a224c39087190f3e1f243d782b9079e031c16c4a9384aa086a545c46b15152a4632d846b00f12a3e11585f0951b073c2df8592951709f403c4a898dda1b72543c5430bcd2a1630d89fc95070bc42cd8685051606f40c98581150307d453fc83314fb223c3bf4345868a27fc35589ea94f717cc5004a798c961ba436e4a77910621ba53ac96d013a267a539c2d70b0229c63d88a6f90b620e2483c90711920042536c3b70a221b92533c72914cd29ae35089ea94d306f416b43459192241c1a2822b0021299e30480468e6f17543494345920e250c5328a07068a1cdc2f5434594ca281c1a283b706a10d161a28a6701fa046c4f586a10d822812533c9eb0d4e281c1db8348868b27ac3508a050d4e281c48388c906a60d1408c837b133e03f40a680110bd6186431f864f140227f45338a030dce1b82533c6870d0a0c242d0868f10da21bc390871710661e842c082b7036606240c34a658d4e27aa39bc6570caa01e2395c7370e17011c385872a94c7186c2c04a618be627fa52fc70701322976382800a94b7002c023870510f61ca252cc2d714af21b452ac88f0f55294e03284770e6a21ec3f94a5187461b2a527c1c10386293600580650e1221f439b4a4b8e6e0192524c6051401291e38c8884948b0c840714a43839e164a520c5a10d1d28fe0ea8592947b169c3474a3b934616844d34a39862625fa51bc9df0b42278a51ac2fd0612265a519ca33141e28642cd8a26946728cc50485a1141928ce2ce85a7142d) (q (ReplayFast.packedGroup 6 0x165a5dcc1db0b252ede1cb8af2976b1ba435e4bb38dd21aea3e8c3cf0e3f1c7c3e84bb18c5a15fa5d7c29f05b12eb618f82c49757021c04181d5040d2ea63168580974f18642c04ba583d60f325d1c39105b12e860de8584973f0d4c1624b9d8dce1aea384c87d0e111cae395806497330a5c16c44238bce10c42114b8d8d4a18b45c64b9782b60e6c1e94b9386aa0f3a5a6c30905320d5415b4b398b82163a52ec1d505d91ca639480468e0f1c1c52e4b2586d61ada57dc09d0571213e03286390e7a205c4274219842a086425d84b701de03cc210841914b52b9e1cb86ce8fd321ec3f4438988760fb21c3c38900aa0e1a55dc5410a86286431e8a20957307541074ab183b2164a452c64903b21642414c4e50d751fee54b84288f430ff457d478588860fb238ec56b11991c6e1fc858e8e2f2ce415d470f969a1e8205cc8bf0156000424d88c7105202e4459871d115e0c4c387868d0036006400b801515621a3c592833110de21d446b87170e36121c3d087fb0f0a2ae424881f9117613040d98abb0a0a14d244ec6a50d9102e605c80010e3a22bc18980ab114a2274009882915ce233c1fd88bf0932126c00888c70a0a1424592807911ae19240ec8b8f8b721642573c71d115e00040558019002a2b9c34788b710ea1c6c1748785100306cc0fc40b9817222ac000831d116e1c7445783130156229444e882915ce233c1fd88bf0932126c5928b97118e163c40088d695cf000438e88af003200540de81f9158b1e1438d88750d1d20a638e88af000202ac452889d0b3216b42d288bf11ae233c24d83fb118e163c24c88018c92191c573471d815602e445580390e3a038c070811d002620a4054471d817222ac00088291166006400b82ef064222dc14b82bb0f3e1e843d387210e2e1c74446886f100222fc24d88c70d1e02ac4618ac5093213c428388e316a71a9c5a04ac58b321c3c00083fb07ee233c2d088d7114a227400d8017090e1244260853f0a6a051c03c868304e219e253bc19f0ad120a600088bf1052126c4634829800202e445580ab00720c9c0718167171e16642e685c11196233c56288290e2e21bc5a98a770d1d2d4e05c88ab064e02ac5a94b8f971e10442968498971f229444e8013171d2dde0e5820c96a722740098011166307341744a7785fa22da387c70f000229dc18988ae96131414570c3f7093129de00088bf0936231c38782ef017222ac05588a5113a004c01c80e314ee14bc0b3849900220fdc17e8079116e075c570470f80022c243874afb8c8e163a387c001166222cc05c88ab0156004c45f849b118e230c5cc870f14ee00e44578ab10b5a235c37b8afa956300040558019002e0054347886f10ea1c5c38d87a10f0a0aec0fc829703662dda53bc0e301c20474054470f91862cc45a988af0e1e00045c98a770d1d1c3e45780010d1a169455888cf0e1e0cc25c9c0010036005c3fd8491099a2e4a5a9c0ab1186000459888b3017222ac00d8019002e0c8445b829705761e7c3d087a70e421c5c38e888d10de200424884cd11be1bac37b88e311ae2d045208b52961322fc24d88c711861a9c3508b0911c52e6e0d9859696632cc445f80010936231c4618b998b32006c00b868f10de1c5c3fd88290922133446f86f711ae2c9445785cd0b822cfa5cbc599000202e44558327115e2c9434788d710de17142dc87171196233c4148ac4972b06942b44b9183660b5a5becb7d11a52d26128805a96632d240008b9116612e4e46f86f7164a235a5c8c001017222ac05588a5113a004c45f849b118e00e4071852f02ce12645c7c01107ee067403c821104da08325c6c39d0d952e260d985909693000405c88ab064e2cc64578b2511ae22fc24d88c70dee230c57dcafb11bd2c9600c80150b5a0a2c3478ac303f92bee000889d0036005c00984cd09221fec38b886f0d1e2ac42d588cb166215a2572c32b0d2d1ed6177869680032bec46d800106320c145a4431985de1a620fbcacf10fd02d63118ae48003236c57d82ef11661a642cc80b90156006400a800111362c9445b80b515521d340d987070f6a0c642e788d7051607dc3c0871710522e1e2cc85c90b7a2cfa592c2f9166a22ba57dc8db15f62c92596c3530d792c9605c88ab164a22cc34b8019002e0c9419688b7115e0a5c15d87a10e2e1e045968692951318fc5444b2d803200542cc8b2c969b220c3c04b39852e22da57dc8db169a02ac34c8afb03662ce45bbc2e9116d2d3605c88ab164a22cc00c8017064a0cb445b88af052e0aec3d087a70e2e1c743e58801169a231c37a86f90dde237c46b88e306d60a2c1ce83cc969b006c00b88bf0922130c4614b41873a1b32596cb2d03f12c9605c88ab06561a640558b41116e2aa40d98afb8b3217242de8afb16492cfe59f88ce968302e4455832b0d32166400c8015166a2ce42e485bd115e07e457dc8cf15f6232a59fcac511952cf60d9858696670e0435e4b2383562ba2226c44b08991cfe1fd84108e2b019438a873e96430d8419e4ac18c6a1b22451c29705751e1e18f8698817302e43c340cd86f61b0205cc0ab01722e2446780cd018a006400a88a30d262ddc56085990baa172445b88af11960b4c0fc8afb96ea2b12560c6970d262ddc2ea88b715820cba451cb3f170d02e605c87879666236a3c1c71f0f0d) (ReplayFast.packedGroup 6 0x78601881e087db008c1f641b1804206c20d7c021035d328600f8ca08713008c1c447058a82152c2a6800b03321c1443d877099a7058418383ce99a301641c64aad87fa165a446c88d0d95218644188611559333e01c841090b702ac24c484190b62102666c3fb0811332e60289e2999313c429b4cc7856e1e8e43987a2907b220c41e4cc58b321a62661c14d06951cd639a80649983110c2b64cbf8a0e1b8265ec57d05ad32ee26e8cb986e61ada65bc26704ca0b5a65ac3ab196713ec3664cb182260ae2657c18306911cc602388170e6132b626389d898fb31f44ee4cab8b961a62654c54113b9329e2fa89e68e131c240054ca587de12623eec86b0fb9328e11483489943045c0544c9f89821b0264ec1850691326e30c86e4993317ec4f04c978b821a6264ac1c10a9a1602649c3eb0add324631686c8991f08ac1a44c899912278a645c3e107de322a646c5f313c1322e238840a8d2b174434a4c898c0a279a602c5f513c120ce6028832990f278c63f89e6990b11c42084c8387d6159a640c2730bd51f8643d87e098ff18144ee4c7d8c0a278a63dc1d505c920de43988370b0131e614f83a306790f060ed82ec877f0f0403983be98531a1c3448c290d95304e2c38839906e20e4439885b11261ec460986ca98ef261c5008a0713920a2c1cb83cc98eb0ec45454c7395560ada102c4e509ce016a101c2050406104a638c05700b20e12637c325017e31c4071840718de1a5a638c11d02da05141734c6f89320b9c17486d9171531b60a983c298d716743478acb0b0931a616482c50246029a633c35b139d319617c8c63853e31861c882d698bf21843454c5d8dda2d5262dc6ed16d12db60188b6c98b30ecc1764c578c9a0ed436f4681852219343404c5584de19fa629c299052e26ba628c3bb0a221b82627c5410a8628525bacb7503f11cd643d8734989b0a6415b4c4b8dce1b72624c4c11621311e11585ee8ffb21cc3fe482b90e620aa3aac8730ea930a66148894986f0a5c59282f1186d31162e1869898031a5c6008698988715042cf8bf4988315243168718986f2214617c7af05b11ece3e987b2985329bc2bf4bf18d4a1b2a5e5c2d90d0e1b2a438c6cf011202140418049009a24fc5f88947127613ac277853d0dee30a461786b912a6257c4ab85a70d4e30dc62086cb112621cc438849f0d1e249c17782fd179603945e68932988301ac0268bdd88522f7261fc6e91877191436e4c3595a21b22616cc3d0d9930460448087182130ae2cd8b8517c61b325eec61917b9309e5f186c897e301240268bf109dd2c065888b010d1d2fce1c7839717e52fc66138c2b12a617145f84c2b986a1ae46168957127e1304615895f0d4e24ec61c8c37187616cc2e6894b1256188c18986cb187b2b443474c3b81120214041841108260fec1f0894b0c46127c49386cb112621cc3fe88710922290404b82ef01c930e604480830b3216845f2cbe5082130ae3678089010a01240268c2a986f0e3c0338049072e24dc07e834a986b1b3c04480850092013429e84ea986710542f44c2d8b9230b2618c8950cea216642d8858985f1bd429e4c2d8092013434986f509d5309e0448083184e252c2d9873e984f309c3678089010a01a4024806b009a15c43328c2b89d630a6375853c984f1b3c0448085009201342758c258dee14f25f6c089010e1bcc5f64c2392560c9c4974c21872e1b2a60fc68905ad1ce639c8064983b16bc2b34c1b97ce0b62410c8231041306624d893a982f16c42b44c158d460d8435b4b118d462c42609c68705ad2f065e0894e9823186433f4c0f8d9230365f18586974315045d04c0b8c0a254a604c6b70326301e44587a9056d22364468c05911e214a601c1f70d6d30062e786fe97ff02140418bfd817e0c940714bfb8c3615242bf4a7d852e0ada3d5c29703ea29f43d54bf9965a0ada3d5c7ab10660b5c2c08bf7871e186436f4bd5810a020c17782fd062a2f5449946cf809a0124367850709d52fd60c9856297e70d2c49b4bf18112021c33e4bef8112021c37985b70d012fb62e186828d9f013402486cf09d52efe3528bbe97cb0fec4a54bd18112020c5e1c3fb0b7a104257ac09d05751c660de85808d9f257c49d84f10982149c49f86a717a2255c34b869317b2252c367892f0b921c642ea892a8e332f944a589470a821664311871912660a5c390c1bd0d16160457a88608e33188c0448083064a249c04e86c9111a224c39087190ff220dc2488bc30afd2fae1ce8b4117d30b5c5f3c8930f5f21cc3d746cf96ce0ca4499892b0d9e17244a346cf837a0e742cc86a70a821b3c5f2c5cf12a51b3e31186cf0b022f8e4498be190e620da5ecc5bd0d252f464af8bd117b224ba5efc68b10be1c843cf88270576123c2b14bd9927e1a9c49d852709e21304044808706122f64390880b111a12dc36484150c3219fc4a98bdd8c3a2f6e2f4894e97a324fc49d84c112be1a9c5e8893305fa13c45ec8721111a2d025eccbcf10da1fe4044808501061a3c2cc84110826125c1f080dd17af025c2484bd1810a020c5e8849f17ab249c5e9c0bf01c52f4618e8bcf893e249a5e6c049115202fc0534bcb810a020c177831501c6249a5e4c3530d6d2f1e0de8bc5851607ea5e1c3e107de102a5e0c63f0cfd2efe30e86c8977b0d4c3604bbb83b6))) (q (ReplayFast.packedGroup 6 0x1e8c14c839706aa0c1419e8c4d079e0cec1e68ab701de03cc0c5818f00fa0a2c141821d0f221e3439884c5096e1d941ee870d121224542e18d46918b226438f889317c21ebc3d18299072e0d541828cd3079a31340f8828b03d62ea416b86930d2e23142d885c3142d35fe3da819311261e8c5968c4c9af7260c6bd849b132135ee4c28983098635ea6bec49d12c135ee27a88ed115e0a641cb83550d9a224c44888990f5e1d943dc87d30e3e0cf419d84b719a603cc078817f07ba2584384874f0d2e02cc177832505b225fa6bcc397062630b25fccb6317f135de30a8047109535d60f58d009ae717cc4c74d71929224343954d6f90da2b3c66f4d6d90e621ec4bd8325138535ae6b185689ad3153c3ea4d67837606dc5264d65965a0ae26b1c189169930d661a868e9ac3341c3474d5f9a26337a6aecb4d03e20f326adc61916dd35664c88d39144d355e14583cc9aab02fc173435d86ba354e0c782b69aa30a2c4394d4f9a46270a6a6c5e90d761af454b8d449a971eec4078219067535261f081890ad5351e35d86bd0ace110c6a2c12709d5350e38887529a831c7c44c4d3f831215a269ec5c30ad134ee2e486929a730a2c18283cc9a6f1d243ad4d3587460b62699c5490c5a34c63ea88910d9134be2d8858e9a5b16cc2b34d2b874e0e943954d2986a61b0a693c3250d2d34960798a5a927f24fc00787c69a470d54690c28b10d1347e1f4800b0fbd34763d982d69a370a643ea4d198be628a268bcd0901e93456386875a9a271aa435789f89a231d4439c4d0f99b234363ea88909a1706f458b4b29872e2ca44414d098eb2292a683c313061225f2441c3551105341635486a7138d340e3548cda9a030a7c16b4cff9406131c4fa4cfd88be11a42084cfb87220d6c1e64cf988ea11cc3954303860625fc18b896486070c0c180896099ef26ec2fd89b699eb053407e4cf3940e131c4fc4cf1942616ac4ca4cef84ee09ec0c34ced83b2165a675c22b0bd533a62dc858e99cf1a8c34f89ce99cb05842914ce38d421a7c4f84ba98a922ea2670c9ff098e27c266dccdb19bf0e5c3664cdd944a17ec5094cdb968226ba48dc91b143e17ec5064cd987461b3266bc9cd13720a7c1d1833a9743284c4ca8a1d1742270a62fc021003e0b225c2c6a30d3a275a542ca8513fd248e2d485ad141d247e48f897f05f6258248fc31105f2259248dc5f50c0a282a48bc605141d244e4fd84a112dd243e4fd84c713d9242e35086a3138d240e12385ea91ff1f1c263890691f718144d048f7806600c42cb48f3937e21340c282e490d7060c43548ef8b5a1a3a475c963064a265a470c193154123562cd898a918b26dc192896e91430b2416382510361223e2de869891070a64182887d83260ada43dc39105f20f32439c16106220f52435c249035d21a614f839105f206f416b8b4b0799219e2cd8b8480232364008486591822192431c8b910c5217e470885e909b2374426484591ca2112411c8d51045205e45a8816902322b4408480d91a22032405c8cd1015201e45888068fe322f43f847c7918a1f1a03cc8a900f100b600e802c8077007401d403780f6009401b4079914201e2007c00f00f1004648b801090cb23fc008486391ee004242fc91f0021213648d8010908b248c00848239226004240bc8f3002120464758010901b243c008480b92160042403c8ef00211fc647d80108f8f240c008406f80de0042036c06d002100ce0198010806300c4008402d805a0042038c071002100be0178010808f1f1c023400b8f8e002a3e2c7c70f89019640b80648edf205c3b7472f909a1cba389c84d0e251c464268710855321ac154470d90d61c323f5c86b100d1dd643587748ea321ac3a8474990d61d22393c86b0e4d1f6643e88448faf21f43f5478b90fa1e2a3b9c87d0ee51d1e43e87468f8721ec3e1478990f61e223bcc87b0ef11d3643d874c8ecb21cc3b2475f90e61d7a3eac88318bd0f7e44183de822b220c08a47d3910620323dcc8830f711d8e447876288b7223c22d47bf911e202a39ec7d30e7902563e980948f3b1f4c3df474390461d0a09fc823027d1cee411873a8e67208c399479b90462042345c8690d151e4e433868a8ecb218c345476390be1a2a3b0c8650d15116e3f8845a87bf1f541ef475f8fae0f7a3a1c7d907bd0aa63cd82a88e831e7415442698f2609a209fc765027d04563af81148e7b1d8c08a473b8ec2045204ac74301291cce3a0809480cb1cf4032472f8e760192023c733008d1cb639680468e271cbc023400b8e26002a388c71100151c36386800a84331ab410c4a9585ea2a52527c029149d1c1600c870498d715046354ae78d522b9a5a7c549169d31d60198c74952300cc54840b3804e02ca146c07f0519058e03e81628147005c0514a518d5229420cdc0190335065e00c8196833300640cc40b7804e02da0e3c029038d071601481c4839300a40e443f380560fca1fac02b07e90fa600d83e887cf006c1f34477810211da01bc015006d028600b80a099ab1a743654a938b921a623c2c0230f0912260448488814f007c05340a9803e02a2149c087052505ae042816a807700b401d416f810a05ba119c23315252a2e0198a8a818700bc06141e5806207920efc03103bd0a56043829482db02140b641e38062078a0f3c03103cd) (q (ReplayFast.packedGroup 6 0x280c186868f0b3216ac6b589fa9c0715b443585ee9be321ac2b44d5f898a02546af89e5132222443e986a90532380c4fa84c30faa12dc20a85e11652288450785ef0bd221ac2b486770e01357e4498b471be20c3424d8d5e9c1b1e2410e4d938992364a705ca210a86283a703c35519a535761aa8d5c9b2703bc25d4d8d8e5e1db266fc1d705c90d7e2d281bd0d1e295c68040b785320d7a04ac6a91c0e280c66f89db093e13c44ed89eb09fa13fc35489871b1a27ec4b6830d1282231c48282991b261a3c437886d10f21f5452a83970d96186470489fd0c6e15342bc854b14961ce416b87090ea203cc04c80b7012938262d98b6e9c0f380c702c6a919bd380e27a8e0193b232c624d89f486bf0d7c6584dff886e1c2a6feca4b1bf71e2c10e4df9893626c26cec2991b3937c624d89829a4721d45378586898b0cdc2628b851a4626b44cf899d098e37c21b1c36304720cea69ac29f1a6937de1cb8d4e9beb17142b44df38b4a06f452cca590d1d37c66f8899d176e267a6f8c89111022c426a7c35b02c20f3a40bc92f001e205a691c4c51a4626544f48d4f140d348e19b84c5170a37c41828d22995b135c6564d23898a0cdc5c28d231be3261c6f6c985072e37aa691c4c51bda0e5c6f889db13d60a641b084cd182a348c4424df193d60cdc5c28a0313b6133460a888510fe2d1c567868f0d9616642d2861916de27f26f6c337098a2e146f64def824203926f6c29906c20e5c6f588c3120224f44ec84d7182a21fc3db8acf06761b2c3668b2f04c213ec6e44deb898e13d460a81f70d99239e4ef862313c51fbe21287ef008e239c0054de9864a2a4a6f3c5410b3e158a6f2c29906c2305421b8abd1bc60424089833d05721e8c3dd4de389c61c4c4094de1801e201a6efc00f10992af614c8abc9bbb18b450c4ddb8bc608726ecc0bf01c1375e25089189bab31341ae8dd38316296a6e8c29906ba0ae4389808d0eba03da6a7c30509ae305444287a305320d8424d82b911c228bc04e8a131a9e25ea691c7a3057223846914dcf85320d84315863704c228044fe833b0b6e1eec3d18c4d11c206242b489fa9b9b0a64442887f0f461d943db833d067605fc2f2821d0086063c07b80990579372614c83610e5e1cd43ae8dc9182a137c2708729157b0d7411c8abd0f3d372614c888510fe1e8c3db8dc90679372e2f2821c9b930a646cc82b9013203da6e3c60512e937164d386231345306e0558c1a9b8712744b14dc18936267a6dfc5b916dd36f62a385450e11348e4fd809d1a4625b26ddc62d13fd36e61aa83970d520a643cf87b7159e0cf419d86cb0d9a04dc13084591b6f1c5440c85009b6b280430e89fe9b6712744bc4db1830a08b26d7c727036e00dc0fc4d9d86aa36726d6c391138536ae0ed80309b5301ec03f81fc9b4f096c13281f49a230b6465b8d11016536966cf821c9b4724cc5ff89268f1f03dc3c7821c9b43283430e8a0a9b3f153c3b24d9d813a334c6cdcb650571366614c835f1b2f027c15c4d95894225e26c8c4310bcd363e3ac878b043a0cfc04680f69b0f1e2c5254d6590d617aa6a3c5af0ad12c1e2f98a26898b344c26289ad133625f44cf8b07093626a2583c99f133a13d44cd87b5093a1a4c34b88eb0b7a0a7c4d181bd17d5131668984c513b6281c50289871b0e280c1868d8d13f6351c3cf87a9159e21e434785990b4a127c4fe896d16de364c30c8b069a8f344c4c3830d140e0a646c88d6513d613fc27e84f113b6261c6c689fb061a250446389050532026404e896d1b2a224c6c9868f10de1f546c789ff1a9a351c30c85b30d9627f41d2854b0a9a29326c7c4ff09fa35a46c74d939b26261a6cac987168e1a3c6c9c5990b4a16b44fe8a0107f62dbc3248593093215a40c080bf03bd363e2a887091b1e292a6c8cd1313b6261c6c689fb140e337c1868893168e1a3c2cc8d469b1f0e9431986ca9b1b0c344a088c7120a0a640c985ab0d1e21bc5b187d51afe0aec2a285470a82150c04f809913fa27fc38387290c0e28046c5c3fb0b72362631e858e9b0f13146898d871a7627ea691c6930d2e16c42e1832513fa280469189b49b0f261c14c88830f3e1d8c2a08bd913f935be4fe86231401131668984c513d235bc24d8a2e9adf27a44ca8d6f1426353c6bdc49d12f5353e34986970b62170c1928a1d1a9e28aa6b7c299093a25ec349869705de0c944e1839111060d543cf8b630ec61f2c2a083cd143a0a2c2db8a2a898b344c6bd84c51ade13d46c0c49b13b1135626c84d50e1535fe186835d85320d726b7c49b1af60c346b78d5f8d1e16642d585a513ba277c1fd85930ad2060443244c59a2613144fb8a2d09ea337c27a88990e3e2ca450886930d2e170c177839706aa0f341458a28898b344c2628d5f09ea27644fa8d7f1b0227b26c2c49d12d5360e3118a509b031a4c2d885c313de27cc3118c209aff13d449e8901118613e427d8299093a25ac34b82ef064a26cc610839711060d543cf8a550f6e1d8c16c8cb7067a15142a38a4b01221c2257bcaf71105131644887d311260a6419b84c513ca27d426184f50eca12dc20a8b29141e17845108d4d0d7a1aec2f78127049609dc275822d0886060c2b644c5898a13d446288930f46220a262c4c51652231669d89ec898b35fc46288990e3e22443e987b91126) (ReplayFast.packedGroup 6 0x28a2728ce511c8f0c147234e538dea34ea728c6f50d520a641cb8355060a1b3444988990f461ebc38f8c4d05720f340f58d01137a349c4ba809d13c537f612585ea8edf1aa4075851511d624a44768991131e341c1cb876f0d9a2f4c3658b2f0c321874311898d131637f46ba89889bfb0d5414c8a3d10de2d8c3dc8b4d06760cf40c68195026e37f23b7c3550532224c44888990f462d1c3dc871f169a0ae451e833b067a0f3c0ba8235020a04ac067819902c61dbc3bb4e4d8fe611da721c9890be626326e6cdcd1ab935e601280291212064c0fc4c2f810201fc33a4bd38d520e9431586ca8d9f36a40c989448a7f393404280890d9e14fa475c0eb060a23ac6178e43072e2f4a475c30511d6391c51348eb860a391c18286a9072e35e4366889311321e8c4754e4f8a861d8a399c299013203cc3994e4d810a022429e4e4b8e4600da724c477008e1fda52fca5f0e51391e35483971aba35043664bd38f522d8c43c87cb17a5390e61783970d52392430c861d0c46390c7234e498d96224c44c8b470e3e2f4e4778bd29c8f23bc5108a19110635d45074dcd8f9a1f2c3e487a30f722b3c1ae8c4d067a373419d4e4390f21c7c6aec3551aad356644189dc99f3220c4f64c2f8d520a6428a8a27122a2544186839706aa33e44ba8c2f0d1e21bc436887916c61ee4567871f05720cf419d8b2f0d960f3c085813704c23632617ca27061a0e5c27886a9053216642d28a1716de0fec30c84990d9602ac05f8893185e26f267cca27093e278a475c71f11d52f4e1aa8d5891d7357451340eb97a626b44cf80eb11d60e5c354899f19f21b32708c5b70d3137de28f83ce9ba30c446fb4cf99122220458884c7133930ae26e83650d6d131612d826503f503ae5e989ad133e13144d58e430de6269c07588eb89ea2672075c97d133e23ac177899f072e0a2c35486cd11321c7c44a885911221ee44498be1105624b447888b3111e2a4c66289a31342188c71e8c2b0a82181c5bf867503da18246f383d701d6056c1e883590e521c1c153876481d711cc0dd8cf91ace0d6407582a7067923ae1cb86a90d9a226438f897d05160f4c0ad83cd06ae0d64722889510b2224c09c892d11e222cc6e88e470d52168c4d1888f11d60a7c7088bea9c8f19d423a8cf90e161c9401b81fb037206ec475888f1345374649688f1116618ac3148dd114962684303870a9c8b0c440b083d29c872f4c4cf89a91c83126c4cd4e3f87de2cf271ec54d036e16026e8c6190c3a188c4d289a31aeb16cc6f885ea97a702544ca8bd3060a35d26e7c2ef152535d64ca8d751426373c4704d759aea373e3d4888b19e630526bac995061628bc1b08a0705322a844f484d71c5e30544bd888511161ebc38f8a93064a270c6e883911ae936e6385815b0506292a185c30b140d2f4e04a84c5146236e45e98a069adb06cc5574bd3932a1bcc515828b060a0d546e78a130326220c2d487a516c62c3c3e581fd10f621cc1ea8d6d006a270c5e9897a9b9f26543798a2b05160d546e789e9132a1bcc515828b060a0d5414c8e2f12f637443e68a930f5e0c944e1839105ae21a40d98aa31439373e5b187cb1b9d37464ca8dcf9ada2a4a412c71f104936e604a8c77940e28bc185c49b13d1086604580b2812b0a6426286a9012a086448288c71282261c63b8a0506c238f41cb830513b637443668b2f0d96373c1858db9110a21fc44587a30f6e1c7c6cc833d079e04dc6c6cd8d02c536e64a08305120a30542668db911062a844fd81891a79374618283610532224c44888990f4622043dc871f1b32305419e83cf099a137c0958dd09c7b0864262809518ee1bfa185c36105320c2c717879f0f521edc445833d182a04dc2668dc89c771d743c88e3303120af404c80f70eca018c6edc17f1bb538e63d182b89c6f363c4fe4e35940228143028a9313f537b630289fa98ef261c4a089050d520a6419b86f314020e5c1aa830518ee1f343e587c90f461ee4567835d189a0cf419d86cd1b9b2cbc365818b026e0984525861d1bf5086635482191b9a37b26f5c6051311373610c83610d520a641cb8deb1c6a135c60a887f0f6e2b3c19e86cd165e1b2c09b8901127a373271ac6a91bd627626e6c29910fe1edc19d826100ca1cbc3c8875d1b9938ce2e485689c63291c60a4e2f86162bea716ca47057138ae24e89389c530c94713c5cf0d313896302896e9c47020467c4e218c0a282270fc5b10d312ca630286231411086659489830432387627a89849b3b0c1c6ce421986aa0e5c47688af12521aa414c86cd11221ee43e9833b0426261426184b7043210542f7898c976f0384071811d02d92ca604a84c5176e279c37f8b291c3713d44fb4b29860a0e5c6ce897906aa1aa459486cd1422224c44c85c30f461ebc38f8c4d079a07ac6808e199382385e19286989b1f16f45b74bb78d520a643798bb7072e0d54182828b079a1f343e587c90f461ee456782b9189a0d7419e86cd0d962cbc082818b026e13d4315861d120224f46c78a4a9c2b0c944474bb78d520a644f189f3122a235c4a88bb709ea130c1cb835511221ee43e9833b043212dc1098a1f082a17ba709c7e307e538460d98aa29c1f062460b4d6b872e34e61aa8d38976f1aa45db89f297a7055c5e94d5f8e92028a04ac09511261e8c5a38d5f130e)))) (q (q (ReplayFast.packedGroup 6 0x172c1974e8b91823a2c06282ab001a1f1c2668ee110bd3a2e0068ee310be0dac06288b9052e0bc404e82b90f46221474586ef1d562392756c60511b2173c7564e8b8556003434b8693065e173c7454ee3818a0aac770c6f50d2e1a4c2ea832e9dbf18c439a4edd804600842cc856a87570eac16c813b0d993b6e04680f49db30eac05782d89daf13d435386cd09760e3c76ac0e706951f0638987c09da70b6405580dc9da300344324ecf97b22342766c5430a92233455a88d09d97126c4604ec9893e230238ec599004600842d3871c9d8f2f241654ec58d1e3b0e3b1886c963306f41808b1911dd29ce0de8a7305de0bcc760cc5f11693afe30d85490e413af635483a719653ac675883ce821b0f4c08683cc9d771bac36e4bbd977a0f3275ccbbd079d3ade00685430a82208c32788d09d0f008c0108e869d13008c0108e889d6b1664756c4871d5932de1d48cb70d953ace11485ea9d63055c055801f003a032c06e88ac9d5f0e7416b4c218d523082756c023003a104a755c69d16493aa639280369d4f126c4644ea5890e104a751c50b14f1036e00f801d02ce053c06d4ea18c9a192c03c4e9d8baa3a7274ac04f003e007474a4e9f8a8a151c3834e9d80a20074010820d042209b414a4e9b865a1a5a74cc00d0df23a4a745c5cb1d15376600f801d1bb13a5e145887a9d2b0394070814302d938ce71988cc9d2718140084e91813e3a3e1f283e314b53a3614588069d17004430288cc9d131814743c56d11993a163b1887e828f051c0b64e8387020e0c02d4a9b8d7a1aec1c0838315352d2635e86bb0ad2049c5a44e818f661a2a73fc25102320e3273ec193132939ee1a5824b06a139e61ad8d209cef03f467a81410a6d39d612e8179043539ce14585ad0ce939c61b7815d07a939be34482b69cdb0ecc1a44345868a1abc4e449079286003c4834e6b8a8e0a6c3b24e698a8e0a6c3ea4e67863e0b92732c02b0e163982731c1490185398622a8e5f827a292a72dc2d904c60b6a531c54914c539662d5868e9ca3003c0174e4789fa2b0271dc63d0b2137ee2d2868e9bcb09342b44dc98df22d526d2c4fd0d91361e24f896e957b21bc34740b5816a000c4c783970d52260c55e89911b0e1b2c30c861d0c4626344c58605131217ac2d88df09b0f22bc49483610532224c44887a311021ee460a860d06760cf426684df09c2181438987311c76262255ec8ed12520d8435482991b0e3694442887f0f462d1c3db8acf06760cf45e98b2f026e292c3b98d071579369647688af125239644c24aab95560ae26c3c9830d521b344488881182a13344c24d5982ea08d410e4abd947a0adc0ba8235033123ae2d38988911b127c4b0435d82ee0662001c0b501d623ac723835d072e0c144468da5157a3564001879f1b0d000e60a84e10d52183426f87310f220d842fa84cd05321edc5678dc906762f4c001821c9b0f2af46fd8c14957b35644468abc9ab30a646c38ab6911b18143548945111a25242d88d590f9a1e8c69f8aa0911b168c311888d185d2af628a8abd1b4b222c38f8d58957b1aa46f288fd1cb10d76723839712a2235c48a89e3060a0d843548299157a221443f87a30f6e2b3c55082b906ba0cec19e86cb165e062c04c813704c21ce4032870d0f22369255ec3610d520a6460a84df09c22af4398870b1092394430988e10f3e1edc567833b067a1b2c597813704c2292a728c6a9053239443d18d9f057202646ea4e518d521eec4498e509c8f391c72d4e5d8a961d9272dc3610d520a6448a88d712a20e5c3668893112222043dc8c1506c60cf41828109086e1cc4424872d0f460d8414c88e115420ae4309818b011a367c3864e5989fe13f41b086a90532305430684ad09a2134c19e870b0f3a292c44c8bd29b930d8435482990f6e2b3c19e8bd3165e04dc6e44e578bea2882728c33b0bbe1b2a6fdc29906c2373624682b88f6b13442698d2a8edf1e74445474d8b5a23bc56181fa82ff03cc07780a2816b03ac3b780b51326263c3a686f511da24a435482990a2a0e5c1aa87b5130a13f427f89831b9a1e7c5b187b7159e1d8c3e5833b17a61b2c0bf83cd149618741448dfa9b9b0d541cb88ed12521aa414c82b91b32027404c89611a4e25fc6e687af1a220b6436580b311321d4c38f872f1c5f0a141e64dcd872e1f3444983cf17a6363257dc30715f51d361aa83970d520a6436688910f720cf444c871f11261ebc3d186f50a2a1ed415c83cf020a02340958983013a25840b18d270ece25fc3a680b305b102d63b786a9053203ac72880b5123a2564514839706aa0c146e640b59cae1bd43da80b51b0f2d8c3e58d59872e357205ac6f50d520a6405a84fd09fe361c6ac839706aa220c6ae82b91c5e24244a287cd0f9202644b787af159e349c3658d11136d361e27f84fd06ba1bd43548299156a0e5c1aa8d5d189a1f343e587c903161d943dc8acf06762f4c36585e50c46087448689491b0d02d63548cf9072e357455a87c9016a27ba72bc30506aa0e5c4a889150d520a644f984fd09fe395c3cf8b630f6e2b3c3e5833b0d960f3413082870ec6292c2f2817f1bf5395e37a830506aa254446b89150532220c62682b9141a062c55a8a1713c638bc04c89751a4e26f443481bd0506340452587ad0e1239562a587d49ca31dbc0758e511c8e) (q (ReplayFast.packedGroup 6 0xe74472838f197d317e34f886096d322e41ce88e50dde33d216ac2d511b3013c45a82ef18bd0b5602788b5003e003401082d50f5a1ec43d787b315b629bc3e688791aa6237416482cb06520cac1a9880710220f3c1e6828305160a1c0ac816102ba2364464823b0df23ad45b4880d16d623342a08865114e227c00985850b02115c525870b07ca10dc06784909a2b34a440842d5801a0b543e68b471a2a21346a9c04f116a007c006802105923b244568327100e1a3c2d58edd119934a624f88649a2b22e416b81b3009e22d400f800d00420b241948807037a2a8c4684c1b899a1a8435b48bd8de62da216ac8b905b2013c45a801f00420b2c1a98eb08477013c45a88b9003e003401082c905960ca41a98807079a06f414588d1154e23620a3c3671aa501e61b382b704760f32029c4d71829014631f8702809f3a2c456807900a602f403988b905e20aac028804f0046007c00e800d004203740ab8147028a050424c83ef1a2a239437086e50c3222f45c98d290fe20d441a582d5045e0e3443a863f0c9e15b47728a6f101a23345198b82917b014c74588ad017a007400f80dd028a013c03c81471a2a239437086e51182232400687c70986050403988b905e20aac3e687cb168e220416a88bd182a217c3738c1a85ab0144027800d06a20d2c117838d0c7e193c373801105aa2032694c8b905e200341e78b9306a63a8268ace8b115a01e402980bd11822324006801d003e03743e384c302ae04a445c829705e2227c009839d0d4e13d45a08893112222643d187af0eca1f4c38f8d9705b20b5c0be84b709762e4c1ee80911a2a03d206dc4d71d55014e02988e5001a036c35387c69a3b1bcc5aa4c378b76164206dc00d1172014c472839d00f22324027816d1d1622b414b82f1003e007406e80ab05b21ebc44986cd09ea1f1a029ce8b115a01e4027816d01b6014a60dc49b10992e96114835085ab290442640db803e007424980dc80a7036c03c804f00a60b541a98ba511ba1b9c27586be974b230403c8ea695131dd40cc42d581b601e4027816d1192003416a8ee51d96213238ec4550afd0b5603c8e8b115a22e414b82f1003e007476988c9001a1ebc3e683cd05aa003462e8e9500220cb474640db80f2013c0b682ab00a2003442f838d186e01e44648e8b115a007c00e800d1d2a037405580db05ab213424d886481b70dac03c88c91d1622b445c829705e2003419688c1100e135c06d8b250d3e0b6441187af15121f346ab801081b70a5c178888511161e8c3d7871f056e2e9416a407980a2013c1558079071a036c47285071d1622b460d871d186f22e4028800d071e0e443f883491de21b9260dc01f003a059c05e80dc8e3b003403c885f0e3a22a635087c68e3b22e414b82f1001a01e442f836b1d1622b438e80ab05b230dc3d68b631b9a230238ec36b003e007400680dd02ae23043e383cf099a14be3e5852991022c9206dc00d00f2217c1b58e8b115a22e414b82f1114e227c00f801d073a1a7406d82d9015603740ab83cf0f9a1f243d18acf05721b2c59783ab0116344206dc69d06d6229c44f80130f5a1ebc4408b630f9a224c75582b71de60f3c36686cb165e090c21b810f04b604c439540799d1622b400688b9052e0bc400f801d01b623941ce807909e21f1c35385290a5e2d0460d80dc8a671a2c0de8d1c8a53036c472800d00f21f1c35384f111720e7474588ad052e0bc400f801d1682224c44c87af0e3e0b6405580dd02ae14a469483ce80f322e406d88e5073a3a2c456800d052e0bc400f801d00f21bd437b884d00221c74347886d10f2295438f82d9015603740ab85331d7101e645c829701b62394178839d00f202ac16c87b310f21eb4454800d092a1f1c35387d51d0e1504468858f0b321a3c6c788dc80f322a474588ad003e007406e80e10932055c0b38e3307ee01e2750c34b0fe138ce06d88e5001a1f1c35388b9073a3a2c456829705e20aac029807704a610a4719884d066207a47508eed0d1d3a86453889f10de21b43ea8acf14aa1b2c59782d7075615e439c817d0efa071a719c8e505560034196880716aa0044145800307a61fc43e687651d9a208c11485f0915322e406d88e5073a3a2c456804f003e007430c8ea101ba1264454815702ce03f4235807904ee38cc1a88899117a1c7c5c94ea181b622e414b88e505e20e7405582d90f5e224c30c8e33801a1f1c35386ca94e709f41e240db9d1622b400688b9052e141c37586dd0dc233d413e8a73109a036c45480d5017a3b9c29e48a99152007c00e80dd0932059c54540db917209f474588ad001a0a5c178801f003a038406d80ab00f23a8416c865900221ecc4068879148129ce006802115320cb44038a731d6e38ca67ac8b9009e00341c783910dc21b7c3f8850b0a1a33d2539c6ef0d26166436e861914e63b3a77bc36b073a0a5c178889311323bd63d187af0e3e0adc16b81eb1de70dac1e64dd3831e374a6cbc3691b2d2e4e178839117253bc613b80790caa08ba777c61d17e13bb638e88d91d4b008c00e85d31d493bae44286b69dd31b345978db69d1700347458ec910993b9e230807891ff003447f4e8b9d16232424e88c09dcb22e4027800d071e0e441ce87f111ca1b9c36f86e10a1e144467accf500f209dc1a84ee382ae14e2770c6970d26) (ReplayFast.packedGroup 6 0x2f3608783ce8197032c1e74bab86d60a5c15c493789a61344385473f86de013627086b680933bec4af8bab12b61a740268089010a020c03480670096012403588710a6e24fc27884cd179a1cfc5a086cd126602fc18e80dd071a32845f9473f9756256c0268efb12be1a7449b8957010a0224438853700ce01a4035893f099a2f345ea889311222d1c440873f0d1e2c944a585a518452f362788089010a020c07280e3012e2f3424b89331682224c20587fd07c2124249bcefb12be013449b839d17fe24ca49bc0851756256c77d895f10e2022429b84f10d3a1b3444887d3110224da76ac0850106012405480e4926f02144388089009a14dc2788efb12be2eac4ad869d00d2019c0358bff078a24fc2668c1b162212ec1a98ed5126d1cfe044808317aa1a3c2cc873e9dfb0bf416e48d1850a234277dc089010a21c477cc5070a6d3bc661984b69ddb18ac1d48cd497b7027415f4bcf834a0b2a29fc63719a901365d5895b00d201ac0268bcf12ae14fc37786f912a62f4433284290bea2f6a40cc0471031332605382ca9757022404288710a7e1bd437b86eb12ae33245d54e778c3a308251fc5b5147d30e614583d497bb2b445f84bab92be254c035804d17560e5c49b8c391cee2f743644e7780d2019c0358ee6987321c44a9806900ce01ac4498b470d820dec40b830918712eae4af8e77128e254c043808300d2012c0358eed11262f845a38c3905de0bf41898309126624ac49781ab04222eac16282070b32252c332837b036636c45d485eb129d3bb6034806700d61b34773c6a7127d30e661c868e9cef254c43885a701120214034806700d614dc49f86a717aa1a3c43a886d161e2b3c5a086cd0d9224cc1c783970c4624dc4a5849305da06cc0ea892b051607d473b8193102d39de04480491cee2c9a772c49b12853b7611f83cc977b19b45de4ed382b20f3a768c8d9079d3b3e5f186ca9d9b1aec4ad4bc18112021c2fd8bc097230e3c5c84ecb8ac61a2415d4c0b9816256a764c37b06913b1e38f83cc9d830ba446e82e686f30b141bbc37706f2016a75cc6b70c160d943944ead86520cac01d4e9d8976225e3cd88969d33121c2dc83fb199a3a6474e83891d5a3ae469485090a6e050c24c4eb98c8e14142374ead8c923a962ca826d0cf93a7674c85b9090e1e146664e99926616e41fd8487082238243d085930c9234a42848499017a00ec0e7802c9d071aec102837d0d79345e25f84b7026a042468b4e5f90561e8c73785629ca3085c2f34dd9890e14d26d5c9bb0bea26f2694c933001e218a68ac6cb165e239412d8a4a98c3275463089c098e71f1c150870c98d3011c425861296ab15647374b498746294416b861917352046493800f10212a6e14b82f105ad23fe30d89a491ef1abc3ea48d185121caa006c00d153523360068e829193003472848b5801a2d22458c00d1b5501be006806e80db0034036402f801a00ba038c00d00e100c600680308067003401948ad801a23da102c00d040921360068c6880b7003402d4807824e046c1a6443b887610a234ac2490459008600680208a5b046c07e404f85ee0a5c639868e8047112c72f40218c32188c47b880c803f063414d82ba803b0304173401386461a52006c04f001a004c45a801d063e0c7468a884c803b3b04009c01305de003447f83071021004e0278023003e00740068ed11162213424f849b115a232405f80dd002623441fd84990a5a102a009c021119a0034458884d1da2127c456804f1bb20c8440385ab03261a3c4378b5f0026123c6f348b19da2013c69488c916aa22c41918ea51d3934a6027849d115a0c9447f4b5596aa0084466800d0d2e1bd46944b55804223340c98ed1009e00341928811013a3a6440680130b3e1e043e58eb91d5a217c37a8b5500220a2c0fe80d107a93ae6006835306d62afc42f4eb78ba22a92718ce3115413ad63298eb29d63193c36f4ea78dd21b7a750c4870cf93a662de8023003a3a561fd840e9d1b1bd4349419586ce065415f4191850e06440fa4013804223340c98b5f16c6379c15f82bb048a0da400948a782ba026c39e489f86de134c35b4013804223344538013086a0f8c44f87289d1713fc3664e8981820bb2640c1e104f63202743c62d17e138ce140867c913f227c009829d05361c1a6e6c1b318d5354e1f78c6a9a533a6442f4cf587421caa5b4c6e90dc123fe6ec804e91cb04bc09886cc852b09bc14a46778dca19dc37048dd84f20782419c8330ce9236644087ca918306cc1764021804600842b648b98d3e1ada12bc26304ad1fc60bd8173056d095e12b83cc8f8f0a8c3ea42d58116296a11dc491093e0282027c00d009e22d445c82d5053e1fc446c885f0476230426687c691b3007c01088a986f60b2a11dc00d10ca0b54343804f116a007c01088a91d8e232446c804f116a22e400f8021110a222c3d78b470e3e354c46e8b69059608ec1a98eb105b922a600688d9009e22d400f8021115222145a38d5311ba33d416448a985aa1a1c02788b5003e008476342d5809e22d445c801f001a008416a83910fe22394165837b10be23fc45488e5009e22d4006801f0042230446482c911b222145a38d5311ba33d6195849d102122a61a9800d11521ada472c8b905aa0e74472800d19ea1bac378885f1d12004267ac2d51172))) (q (ReplayFast.packedGroup 6 0x15040de82c5031207d43c0877f16be2a7452a85630b0a0b5c303860907ae1cb43438bec9ed32f8c5de4ee58c463b945bf4f67873a1b427b2cf6314621a844fc4f638d3a1a9c4fb4cb194521a745154381809232c435d86bd07020dec10289c51ec62722116c5ef0bd209dc1164f63893612744e98ae512cd3d6e24e89669963012435d86af0d7a0e0410289d913d63d6c6584f5d8e8e1d3a7adc0490d760cdc68986af0d7a0e04466843d1ebe3d6c7ae86e10dbe11b432b8511127d3d760248353066e17bc2f482771eba1954327800f13de0eec4d98d21130a3d8619486969ebf18fc2f44f5d84ea08b27adc9d10d5e27ca7acc049190622d27abc46308513d562df8590955f17045574f53833e33ba7a8c5af0b213d3e11185ea9e9b16744d14f4b893e266a7a4cf45134d3d1e31689a498e7174c6394f459e4226827a1c35b18353d062a18ec29e7f1de43b84f3d8be6268279dc1bd0382065a144c36d05120f3279cc5f51349383643c871f10da295443787b911021a8c1ad829f16221834680833d067610dc08485f50e52095c0bc8e0c9db712f425b81371db53cde2858f358c961b72799c24705253cc604980f49e5f056c7114f2d839e0832795cacf18413ca60ee85909e4f0e8c792c7d51e4722443694f218c0a26aa78fc1f71c093c7631688389e3717ec4d24f1993320a7c4cb4ba385e22e8a78bc9cb0326260278ac14f07793c4e4e8860513953c4630289a6919301244644ebf97de27f247fc9a711fe268a730ccad13b613344f54e4788ba10e42444ddb83a20b926d8c32306a206140f04d9384ea17aa6aec88316ca35726b3c3b91acd35c62878d698caa1b726b3c6570dbd34ce13e866090bf0124007885e9a33103c208843f07d9340e23185e9123533660a78a8a98f30f842074927924e26da639c039041d30ae13d804a983312744b2404b8092012a38dc71b1421304e0248511001e34a40188bff805e0bb25f7c49d12e12d2614f8b488cbf168c75f400383d2000a05ac6c50169025615580948cbb012408b805a89db197403b865e89d313a402b84ec97db1a2463940038d8a000a58cc5a5163102d615580b486c71a8c1b140958d8a02525eac6a51a652ec60148d6696db233c6b84b07866e340a0a3c305028d257e3518c2a92b71abc6c949578d5635a24a9c5491761008e0408022929f1a9c723494b805639824a3c6a919b1250e3548c789277193c2cb42398472376a499c2731b611a560c18694925728542fa8a16901b0124007880c924f18144de471b9a32288a044c71b010502165838a208107012400788ac80d30544176406780922db2025c00f0061012602489430096251c03385c900d101ae0d7856c80cf253c024894300ce01a660c895680cf24cc02489430096251c042895b17da254c49d806b00d2019c5ff881705e20224041849d0822249c1f783fb1526252c69d832d0dce24ac4af85a3037a0e745f78c12810b01ac034806717fe205c02589470092250c1b585690ace24ec0c483e109ae2f544a7893305e20a5c53e879f0f4e295456f849b12ae124404b80849e1f0f842b74f0d871e1b2a785c3a31a012ffe02589470092250c5ff8957127612744938f0986562a4a783c1a510993b361b58a7d85e229f26d1c4c716212f461d982e4965702fc18e82e881cb13e45954085924e021404180dd01ca368c055832d17a20b6c49581bd1295302e04e82f50571301e2e58870978313e45604aeb86d6301a438c32d0d3109061ce8a9a847b090411e81f4840f06cc575404b90e2012c5e08ecc8097081c025895f0dce1bb46054f0591b23a5a781c18303611f0604b80dc86eb1f041ba4f01839a0b925d7c391175d2f06025895f0c0a2f044a94259879e0f5412c828c9dff06044264efb852e0b6a5c7c645171d3b9e31b8cd504c62ef2772cbe30da13b5660186ca8097012c4a7c94f040d304611f824507a92ffe0248c1912852fce18e82c497cb1c2c7544bbd8a8216024a7c2cd17e6368a043c3131cb1012e499804b12560be4043883912962f444ab8e5910da2b3c5f2483985f20e742a0859f037a20e42c04087810e24cc025892b05f2253c4498b471cb2255c5f78bbd12952fbe31189530de630425dec0871266012c49582f9129e224c5a38e5912ae226438f861910e20e745f78bbd12a52f96033806900d601245ff8942929f019c034806b0092250c5ff8932810f24cc025892b073a01243628089010e256c34e86050bf6254c4a78be50cfa19fc2e786fc97cb186431e86cb1296224c2a0859f125f06f441b404b8112021c0258953125e18645f289570ba219f25f2c06700d201ac02489431266012c4a9892f0c320bf45f2886d159e2ffe49f8b5389ea2d4a5f2c68f0b3a36fc4a5492f92660224041892f12ae0bf45ff8893168e1a3c2cc859d17c92ffe499839d00d2019c0358ee70d9524be025895312660e74438892f0d961a744ad86f30d7524be02589530ba224cc1ce889317fe2b644974bff97fe24ea611c5d115b12ffe3d787a3010e020c1788297153606cc105820f03120cb457a89268097012c103c93b12ae0124772404b8cd201243628087010a020c034804b00d621c45f98927065a039476a8ae515b21bfc2df86650be6253c2f586c105860dec6d8820697e724ec5eac049093a250a024c0491275) (q (ReplayFast.packedGroup 6 0x127c4b950a98936261a853c14f119142965a58e449be70c046f950a3940e42866bd89e8a13f049409382caa13b0c6c164509b84fa1b7284cc9c513d202d44cd5097863a0b2284acf1313a9424e0079092a11f0d5484750939d26217a1afc9d51382286c516835f1325424658889ca98ab09f462a4ded9bda2812847c9d51382286c5148d21132542361bb82caa11700bc0198498a1130bf4347508797c63a1a842c7f11e7d41d683a8a30a10741dc5185081939a188c4e8507f93a628bc05a89a8a0fb17d44f1507b85320d5419e507981d6275a83bca2520eb17d4515507380ee0ef2838cf1713313d1e7a389a2a0df0c8c34b4dd19ba238127e6cfcd142941b619382c6a0d706f4531506986120bc44df50678be62742832cce713aa1ab451150639cae28b2830c9e70936281282fd04513b9417602b80590715416e1b589a09ba335046e85059844a061a82bc3b5076e003a82acfa90d1d414e4c48a09141626dc7438be31881409e8138a16a0a31bec29a504f810e2652826c9c52097127c4b34d9384fa364a824ca31208f284c3028a2aa08b126c4fd504387760ee40075041939617ec4e7503f81d62752590c2991641329e4f08ca713c540f607080e3023a02a281dc5490b01381e4fe89cd1346381c4b8503993a2269c5008d9d12e940de4f0854913bd40d65168a291446264c4e08a1b0c3640ce2a48b18a06317d44ff4f779eee261a6cacd95140940be5108a0f0bf628b26eecddd144140b6505862d1411337666e8a30a0570ca416250299422286c4c989c113560f1e14b83c6984f1a9461350278be62852627cc4f141615245044e579cae289a812c4ed08dd408e53089faa04327744f0901f8be6278a80ec9ab20373ce44d3501986120a5c6f9501792361c6a79ec9a71e7a269280aca0f144e18145164e939d26202a809c14f02920d42808ca1b099a27ba807c193060a07e2806c59d177a402e565868e8c5f06ec3178580908b1424282800f1089091e33f867904d6091c2e382929e5b06747965009844217ba803c64f0dc940160d585b50ad1400e2f989bc9e5f3cbc1e95001937a18144e04fff8b6a1642692c0ef1a493ff61898d569ff314447fc4ffb99ee27027fcc50f00953fd62838c3e9827261c2d68a008db73fcc28786db0db21b54609849783ba0bb45ff849719d91b6e7f9850f0a221b6c36f83b901051b6e7f9850f0cb61b6c6094ff39fe63fd43728fe31fef0f0401882ec9feb0ee41dd86d71f9201c40414ff38dc21b741dd8fe3151612627f8c0bf093232fc36e83bb15153a9e3268ea69fdf07441764fed83a20baa7f2c3211fc93fae2858eba9fd3279c7f3cc9913b93f961dd80bb05d530de3228c369fc703047df4e8987763a227f0c36b079d3f7e1fe8c75075e0ec40414fdd8b2e191c324800e9fb718145184fd79fae28aa7ecc46d02a609f40074fd7944a17cc5094fd58ca619444644fd3890a23343614fd18eea1cb27e7c0c107760f040364fcd8bf62822763cec711153f2e18d8c7a9f93076c007865915593f1e08f816a9f4716b44c54d4f86b6353c7d187ca9f7319347dc4fc58be628227e1c03b08213f0646483b918561b926edc31b1bb506c642680a700aa06c2044c59103ba02227dfc6590cb623227dec3b30dc937fe321825d852219f211ac17304ba08d46ff4edf8c663b7a7ddcc570dbe3ee632588c89f6f02941634fb583aa0ba27d9cb0900cd3ec626684bc9f5f06cc0de8b2b136d3cfe1b58257079a0adc03c81eb1bff071c79f819885ab1a741ce85790a960b5211fc36b0d3a1f3444288931de60f3c592823f1a2a043c6ff4fad8936277a5b2c3cd16ca0ada7d5c6eb197d3ea618a82fd12c93e9e18a89729f4b1ab435589c685ab0dac17882970d96224c44888990f461ebc440871f05ae0b64592807905721fc4089843705a9309e3168c2717513e8e4408ac69c8b0a2c7224fa186a6067416249379106150458547b58d5e21bc4368881159e2f4c49b87b50c5236923dac3a70c1a1abc3da87351d7124de4368acf17a621bc440860d0d5e1b3459784ff0e6a292c49b8eb89ee70e447b94227844e003a7c3c5491f0d3e7e32d86de9f3b0d3c0a580fc9f370d241a783b701f93e662d980889f2f0dfc1be805a9f2b10643954f938dee3a0a427c6cb165e213a76ec2451db93e4617c82a1036a3aba7c7c68f15a23082563c90b158d3ab675689890b4a2822756c59d0b56262a024c0491d590de602483789d070124741400d80920032466c049119922d602488b4801f01240074c6f809231ba63ac04918e90816024820495230124548403b809200ea545c0491515016e024805a8a5b0d3c1a4814b0a593e362dc864707f216527c5c30914813e2614c83091f0f3b0c5204f8586a23e0e08c80fc9f030c846aa4f7f8de232fa6efc0491bbd3df636f8c2b05d93dee1ce8a2a9ef31a2416d4f77936a06f44fe4f75873a0b627b9c2fd1c1a1a3a201c507197e1b7413e83bd1e2a051424c84030a790dde02483769ee31d1c3b44de1809237827b7c0491906233266cc04905d2164c66c85909edb17d450a4cc3876a0d2413b86e496eb054c66147a996ea379a1e3c2f3037a167c2a081930ac6209c4188a550f061ea416b81f5078e0ada7b5c27b03bd2fb61458e4512f20cac2d483cd06a604344ac891d11be) (ReplayFast.packedGroup 6 0x3c744da4af7931e274450b8a0d134e2bdc9075039a072278a6cec9cb1342284c4ee89fb12de0e5c6ce52358dea2d9a919c9cb1302443c4d7523193f6281c4c3910f1369423e84789d4a45f0ee466f522da1d628aa915ca290c4628c2914ca0d0c46284a863c075218d489e0f2827b0bd543368668a12a44b42b430d8a24a44706942b65221801e004290fcbe705b948760c08030a18343044e24f479e8e26b290dc9e10c5a27a290cc3911b39485e3dd833ca42b068c2b65213969a2692908ca17241f26f4632898ea41b28544dd8c65131942760d5909ca4170bf44dd507380ea41ca904c3b90dc91e3e1e683cf04aa04ac3c74df99bf226d2903c9b5183226c2902c9a10a82268a901cdfd0d79480650f8e73131947fe03a80730cc147f68448d28a3f717ac125838a9ee7232c4a28a0d13963dcc4db51f9828a053c07151f78d6e0d6c78951f587ae15fa8f6d1ed143147ce26b89dea3e3434c8f7c9c5229234044d851698d4645a28f6cc65137d46f635691bc9f770a7c3ea48e1861a23827bec3b31f763df2168c58505a21d8a8f5c883130547a61dc86dea0cb4194633890f0bf633825a1c0f716860a328f3cb11139147960968162a3c3477c8f08968a3c7127c4f051e1893625b28efc4a1093e276a8eec273030a079a8edc6a91a35476618489a2a3af28048eac49b13c5474e4e4849b1389472e8e589e2a3a312844ba51cf9b0e27728e6c2f71731472e24f8974a39308ac0c351c78612258a08ec11d023e0b1a8e2c967162225e28e1c1b32019470600282a502ea0cec19f839501ed46fe13a834aa37b0a643b14533853e14ca8ddc7ad05ad32463528c90a3730d5418483cca36f272414c899ea36b043c12c4263977a098c36551b3962227328d8c12500b546be30c8cd4a35b1f941f951ab8d3a221411f8cf5873e33d28d4cbbd234f06cc17251a587620ebc6ef51a3806e07f28d0c4a11249467e03e807f07a5467646686c0a15342a44c1519b851a04328ccc13107a5465e49c849b1281465634e84f909f6292c385919389ba0dbc35b5191837618dc5de518f893e25e25e6c8790e3e21bc440836f179a1ada8c6c02b005216128c5c49f12c5462631b9187873e1b2a026c37300993c0e1248f0299eb1cfc67a5185800e0fca8c1c369079d460673a85e6a2ff262438c89b6a2fb24ac50d517b942e2ea450f517986260c544b05177939a18b44e75175984227128b9cc21133145c627084df0e5145be305870aa2db067c2b6516b853e37ca8b4c36105320cea8b3c30d062e258a8b2c15d0e5532c68b18cb10d3a286c4e086231ecd458e36686c9223a188c88d5161a15a1b2a89cd139145d457e3d78a9aa2bb0ec41d7800ea2b706f4620829714e23aba8acca2317f628a28a7c5f5224d39fe73f8350835f21ac8a781aea2af364c6515155929a2444469823f1445454e50d8993145a270480c89aaa2a309441c6514f84a20d328a6c36b1351452e1cb8daca1ff43fc5175149930606f44d85147944a3aac4d25141a28227ea8a2ca1d132a28944e189d720d629c46325143a042126c530c9fb14c228028a0c5fb13fd44fe2368662a27b279c6d98a04a26b1b243169134a1df43bc364513b9336064c4c15139873a26fa89bcb41136d3c6e78d89aa94730bf451c5135968226ea899c6ed18ad44c678d89a0a25f262c316898ca25b42b4364512b93d244a624f897aa24f0e744dd51258d4a30d2891c21f030d44865098995135a0f1c4e1511f945626544e1865f852e197a858d0b1132544767bd89bca2370e744dc5105a20a278a61cca1f1872263288cc22b06a1414e4db839d20a533de1ce8cf6a22f003c0eb9058a22b2884043898ca227277c4c189e11e3a26c282cd059001d444650d8a111452264c4e0910f8c4620e273cce79146144360ee82e4a217188c2c3510993762854690898c9cf3275c50e8a2b132a39e44e14bed87220be43d787cd17d9441e1c889b89bdb37b450051059452135c500510385960b1419580a69e3f3c7c5885101970a1ada87fc9d321fb2c440fb8c20a1f72e1435b835b13ae3aac4cc4c65837a319287cc6b706b62c944cc50f786b60dac4cc50f59a82308285ac9fd216a2722879c10f07a943c64ef849b13f943be36690b30c5a439a876c5f512e543ae4e880b5134d43a64e780b5134936b66d689d6a1cf0e5c4e650e5861226b2871c31b0589438619d813501ed437e4b48d511305087619f833d04be087278cc6a31e31383649c88bf138a278c4d890d31c1943760eb82eca1b727fc53189fca1b3274c4c88a19144e39e44df50d79fa2065a86ac3911379434e1c889b0a1a30a2c4c44ced853e26fa456c08319da22b2555caab0d1d419e83389ce991b32344ee5003a00626ea800d001136d433e2f482770bdd43364e58a51136d432e8658623137a251c4e850cb939a251c4dc50c98396061a863c0730cc93a4e0078e92949329244fd50c5873a26ba78cc361067d089e11385ea97c72f8c6104c5398a63c62861c2e705ca00bc0eb88c8a1830e8c4d850bf97c61b4a85eca0312ee12744f250bb93aa0e8c4e050b9872e272a85bc39713a942d63168c20a1670e5c4e750b1832626aa1afc9d5145a264c4e0830107220d7a857c9e1093627fa633d0910d6e17ec63350ada15a188c30e8a14a15b285c3168a1ea157))))) (q (q (q (ReplayFast.packedGroup 6 0x426e84d8cbea6ab196c36e4acb8afe2b2c84453538c9a47a29a8c1df269f06142f5534d8f4629f2881d09f220534de69b80a0a69716bc2c752b98c96405a92cd2b9136130de0e78c369c0f441c7035171a4b227f236dc2cd0db5345630691711a29014637280510dc12a463138a90a69306140ef5347837a07ea9a2ca231452168481d525f81ee0cfa797c10d1e5d09260d5925f21c508be124822ea65306ac7f2c32705892a460e18bbc947f28fc0ea8fff1fca2a427ffc1d51ffd4c6605d9318924703dc3ad85f3151123ae4758a2726522832475c92311d626429a0d343093627f44da934113f54d0e4ef89b113ba4d062ce9088a67f358c4d1533d93920e444da533b8072079a99cc9fd0b42280299bc3570e15468e14591a29e0b0d6c7824fed85de3fb46835315a62a272299ad1bd10d94cce0a786e4a6633ab4347420b8072082a997c3ff0cf94cb61dc90dca6570c8401c82908d9f24b43678928a65316ac4c74873941a27ec4b7898921a221ca993ca111bce264a992c6570bd54c8e5088b8314354c868348a3513514c7e8ff814b0dc92b8e571868ea63b26ac02789c0a637288c2a18a10881b175c01d840ca6330c741734fc59f8a285a0d1c1a30ad14c5e51485a714214c5663189b4a627057c1e74d5d932628444ea8d5d13554c4614c8b64a61f0c144b0530d86d64b325a5c2d916963f82450c1d50646336463d41b183622282985c32b111d047608e816ca613276c86f89e2a60f0a4c33e53058f5e2e62452c8a5001d300e34e8c030d914c0e1ce89c088d311a4236858ea53b4a741a8426d84e209b42c853018a561a4a97fc27304ee1642976d2ed13c536866d08a1299a3015c66852fd936a2a6c4cf52fb9dee1b2a97cc21f069d4bde97480671516164297ac27d0cc500c601880330b254bce641805aa5e3268414b89b6a5df164c2c7827b0cc54bb630e89e09b6b36d450352eb873a2fa2974c5931856163a973c59108d6164a972c3eb1f2d4b8e1958a98a5c31be434d52df98164b469688978a5bb0a5c68652db837a188c5f452d984da19ea76ac69d1da94b5e94189d0a5ab09c413585eaa5a71e7c53e511f944a447c4d64c0b852e302a968ce2512e94b3e47283cea59b0a5c1788e2ca437486c4ef52cb91a624444a6872aa593232c48489450e552bd64d589c1052e26ac4e0897905eb0bd457a52b1817e0c949588d5485230a440e8820ea4b349644e452c78ba221c2962c9e1258727fc24e8972a37f46fc1a752c18d0619e41388292a57f03044644db39b66279a95ec9730bf625ba89ad13522361b32907c96913ce266c1b58a9489130a5c907443f8822103c21f8488a42348444e84ee5a18227748a48ee4a19727244ed896d133e0d5457d4b07a1962c1c86286d0a57725a417d89b0a5732e644cd52b79552019c5895087a10e254a95ac2f105f225f25ccc2f117314aae955911b2556324489352b38d621a746018cb0966302fc59852b180ce0ba25f4cbe90d9538b671686b6a32b3c0c1a4502b835640aa65ac39d0d3a32d45a08a4b232a1c2c445815f06de1f42957c2a30e194ab65048a0d142626242d19052a55742b436852a98ba21a62953c1a52391491e92381f4a54b06b42b452a386564a861bb8379058e06b4052805aa53f0da4385529d9cf608ba94dc399050a0f4a94ccde913814a5e6f489c299570c8c65542d5852e0bc416a9236a52b0edc37052938e621ca442487070c2e0a745ea52919e2226aa947d05710154a362ea88709b630b9c6d882eca5171b24944c61919d548de34e8297073a0bc491b52878d461aa45184d0f8cea181c23b42118d520a7c68741e783562e54108820d04da079a942c32919554a0e30289d4a4ff0ee493f42d585aa3aba34dc5d10d354a0657d896ea4ff1bb432686dea4fb186c4f0527b86aa0a6457d888312c149e62e18af8a4ef0fac02d4ccf890e333a93ac7290e5a1c1c3ba809905720af41828198a4e70e5483d520f86d6483a68ac60d1a29353e19b8d4e9f8303047e044978772125a938c5c51eb13dbe2e28f6ea0d7168c83552258cd24892937c6f71d732ccc10286ba81071b7428586df02a6364c0414cf58d3a33d26a5c6ab1a9534563518eb885ab00a416a4ce780fe3452633cce718cd1ea62cf87a8a2b70c148ad44978cb6125a773c59d1dcd000e1558002a4cf153493351918b3e4642317c5490c5d2bce3538af29f631a847d84ba3852e2e8a912c57124493c6614c8f1896431a8c5904ff18a0e3fc28a5c337229521162838844a4db1c2c3948a4b24ce1c1a935c29909ae1a8c7428c14a4d301f403f83d4a4cf189c0df8580a4cb189c12b8580a4c71894525421d811a087281cd03913a1451650e91450b462652930c23519ad497e64988cca0730e5c81c525d857246f43cf525b8dce1a4a92cc9b518ca261a92bd031140149560d590e2a4a7110c2b352518c5a317c4488bf0a49f12744e44c1f8b4606f417c8c1f0e311a6e196869aa47b0e5c91e524d85e20bec4b1524b849a1a0a924c7b1161e07d2923c78310b9433e86786950bdd49161c88964a48728c4514922b17c6219a920c6ef0d2548fe1958698a47b0d6c14c920e9b8f371c91dc49d12dd371e24e8dc6a4730a7c7408c64a46f1d9411f520f860e027471cce39047d029e08b80a69e3b27ec503898713fe) (q (ReplayFast.packedGroup 6 0x13344f453db83aa16ec71d53d993d213344fc53d793ca13344fa53d58c92191c00753d3945a300c517530193da16a44c252b1942216a44c9528193ba169c4f1527d863a355293dc6190b2606cc5f452218c8a36fa8fec6f10a0e1b8a68bc2a105461c342108d16902300e440846c398e21b0a0b5c16b0a694516288850f001d440e01380291df623d2849c6c904ce1b326b4c00f0a1635a245ac4431169422e4de89b70b3626e27cec66d07a93bce1dd800e9d270aac1aa82b71d2649ec89d4cf999f22612749d28113b9378693e89e29bbf41cc36f846d0dc135068a28a2a976f0c7c163452d819a0dec2968bb7220534a61bd832b058e02945d88cfd858a2ede0c1806e80e303f48df83c5069501be038806f00da003a5d8c37b1f3a3b22551ccfd087d047691f811d017e101c24c493f89ea381249bc507213524be560863508aa161a483c68905360a743868bb10e7218dc2c048c98dd62c349b786bc90cb1aac43048638dd63a0a42fc43109792116184823e90470dec92a4817899a2c0a408c4870ba61042406c1bd0d962fa4405c8930d1224ba3fdc6cb1a823bca3d5c299126d144e02c92c080971d8c43f8b24806710bc68f402d873a0bc414b8e3880431ebc3e683d2801f003c4328011004248846e4800f0022422c62e851280430084007801121164c04019802d009619a442287fb120e144c24e8811087e2a8c94685c925620cac348880d1bc2202c6948817037a0a2c2a081930f551fee422800f0022422c2838669006600b40258aa30cca217c34985c91016424c3fd85f31045217e348852b0821211633480110d2e211437a885f15263a4a422c00f005a2324483849d176e2042010c0111192012c17782e91a522d6417c8de080234c0400788c90096377c4318011211613c4432893f0936241c42280210d4e1b2461a889305de2d1c17491fc90c7377c980800f006600b49e988650936241c84585b90b8a174c9eb893f09e2211440683891bc21a9c464800f00964f5461a82ef06020ba443153d7890e102a9eac6190c5a208e2f48822a7a7377c0078033005a4f4a980c00f006600b42cc93d7101a4c046ef85a127a94c062cc800f006600b49ec843f08224c0484553d9801e00cc2cc802d0822121c4648af90a2612629ebc599001e00cc0258592a7ab48849e9c411090e219424d8906a7a30c9469386d905cd17462e88696a79f0ca470853cd873a2f2c36586d101561a142788ca515954f2e37f8bd88ba31a642e886fea7930fec68c537780720c9c05e937700654f1e4f484d71461318663089d5053e270252fc3050516064c1ce8b41052e2fac4498b65036a1e8c3b2836706d2181c15d854514bd4f161a98c1a97fb384418f88bc823b0cac5fe8d55028a04729e1c60513ed4f061fd8bc31b1e11849774d2f9a5e3dae7b58592806307542da92e71ffe00c41e08f53257d4efe29a853d02d704840b54b0396061a3a9dec15f020e0f529ddc9b91386188c27a86a70d91316e3588c339c220ca418f8c5b18654ee62388bc2a76f13d478f533786b24cda70dce1b14614ed67ab85e8a6a33e344644cf399e628c2850cacf16a522f645e8c338b6e48fc9a88f651b664284553938f274a16dc91f93b512ca25bc4b584f516a622442fd87d3186625ca9dad3a50b6e12744ee85fb13c20fec6c453b3893a279a9a8caa7140e16dc55389b5073a281453293a513f64e3c9a8887f159e4ec636593af8c3236fa9a8d1e70bf627fc31e8eb526a21642619c4b70c7a30ca9d6c34f0692052c53950c5871e0d246d6cdad229643129d5c9ed13ee17ec4f853a9873a26ca9d3d14b1a014e962db8d47034a00c29d1c5070a69366e14b8d9a82db3d94518922b0d91047e08f814102d94c165a0839d260a224a9d0d39f052e3dd29cfc9b509ea26ca9cec9ad13862eac5184d9b86aa366c5c9539b93a2272c43389cca733308486286caa72f1a9435389f094cf181c5335395835a016a9c9c1d5155d3c3e3d187fd060e27a4605809d13860afc0c489f9093a281c5ad89950326284c2e48e8d146213347878490a7230f5c1f9538f9cc227dc50284c313cd4e3637a8e82a7170c741bd80cd0d7a2cac16285270302422a9c4cb630faa39a415f829d0e0e0da439453878aa21f5271cc36b1c7131e61f78c78914316fc4505165879a0f3c1419164a70b324c02d538393da4e0630289f2a6ff289c50c8a6314414df624d8deca6f7120420593798f0a14da9bbc19d172a2ddc00783f71a314dd60ce81cd04194dce230846d0a794dc6149826b04de0d22540c2f9037a2a0438c4eb98dea3ae29b7c4e511994db619489ad13d20c8c4e18297065a25ec4fc90a1140e3a345188f6506d62bec3cf876315b20c8c4e1832d05de1a4c34289ad052e27a44bd809d2142281c37a8a3106d6133471641f799b607dc87d452f86d60a2c29783cc9deb0dac1ce8eab047e3bd4445536b8f5e08fa9b4c6d50dae0552116c56d035a0694116843d00b52f761ce8bdd21114d9e24d8a36825b04bc09682d895a342245688f66a6cb0bec4bb4903920619ea9b1caed1259482632b9208a377317c8dd4d8d97ae0b22081c12b020636329b0c967181626629afc6010c061cb29aec3b30dc147068e081989047003c411535b8bc60cea9acc16307a54d5e14581b91b1a0f4a5c4cb8905ad) (ReplayFast.packedGroup 6 0x5aa987d43f261e258aa1fc307062225f2a1ec9f30d56287a79ac50f1e6943e648590f8a87725ac24e89d8a8731aac4fb521992f227044d58a0513ce48644ea5437936a261c4ff865f1401089e113806ea86b195432b800ea7674ecc50240fb81f60d42a19d04307fa2eea71bce3713d150c690e8568a85f1b1439b542d89ea324239bc7370dce350aa15c5cb285329dc0374b738dce2dca546c3fb151a01baa13c4f3096d44fe7fc913e9f2b107c7ca54258d7a31c46a2542387224e829f5d3eb13b1430686089e8a84326b4a0fca1313ae265450e8d130f55507603a80730ccd3a8e7518ea726a63bcaa0dc397138d3a9e753850b16d14d864d793611389506636f81530db9505e08d834aa82b275c14c89ac9f4b3e944e786af13e1504e1f6840890fb265c4db887d12fd22d645a86baa5b309ec96c4fe397b216f41fd86ff0daa1a6424c8fe31f7e02f41974bb186f622a41a7811717613b1e1a98ec7183550462e28c82869b1a8444087d30d6e12ec1a980e70699503e4c685fb13115036138800e9cef263c4c08e7713193dae7b5858e8f7b0d043de84bca817081406654098b664bba724c4471c9131466b88d6718a2003aa03c6e71a755016675806e9bdf02946f75403954610fc24c807501852f0e2e48bc307f63824230843e912f225c25b4d458d76351435e5401806a102a286c0a50a193f4e37b82051fa64b029ffc2051619143618e82c6845b2bbc35d86bd001a049c116450b8a1614329fecb9500dd37c66f88348a72b0cac70f4fb7a72a0b126b2c32b1f6d00ce9fe8f9708521b0423380331ac94ff62f790cf10d63e5c01986c09c072a5c2218e02a7f70c7c1648c6f10991436286800e8f7b1e6c3de53f982a2003a9fbc73504b31e5412c48d991b20f529fac5670ad2433c43593f38876119c2f553f18456159c9bd93ef8876311a9f6d21d0b1615a20cac6410c86003a00fc1950576007c15f829d06d23a3a6d7c59f0e5a36bc7475389860a064c2cf854116be2d8c2b18195057610d41f1868727112e2e1928d5516562e2c08e53e98dea349a8b7c7cd110a0a2439f916ea7873b542669382a7430a7c7408d00a6f717ac23385ee955b1944556414ba2ae052c16282c71e06029c1a7414b863e052c731c22b00dd052e1a4834f21fe052c731800f0a1e195424c84630be14db696e8b40a6671b7436f8c5724cb054c0074bdb86d62f6a5d2c3af1749480614585a903e9435e03a8077078538de26189f89a8717549b68b588fdb15041f183e500362f843538b7f0c46219c3b2918d0d9205ec44887d3097612dc049844f0e1a1fb42f98424855b05ec2cd85410996133c304872d1d1e1df42b190d7056205ec86b8297055a49940e249178c0a27b2379c4f527d24f0c4f944e9a78627b2019c4e90a5a00cc4cd899f251a370a019c4e90e6e1b9c0f489171a8624144f58345140e00cc946896d060e1bcc44988990f461ebc38f8b5b273e4e8414b839d05ea3abc056876500f21c140d98aaf13f91bce6a184e90e6e1bcc3738033140e28044f5834516b64e7c1ce86cb0c32188c71b4033a51a00ca84dc2b5092100ce48b8d4313d613a439b86e7140e1bcc5008345118e2414260896d013a2d6c4da8297260a2d0445680ad112622443fc879f0eca1f4c24882f502ee12dc1ec855b0065350e48b928d1e6e13042748737122e4a343738d7b2136127447488ab0d4e2d645ad82ef240e480414b9305112622445f587650fa605f425b84bb07ba04cc0488d43016548065a08c18a13713d46c24917a51a276c4ec84e90e6e1b9c4f484f50d4e1bcc4f184c1122e206c5678b530d9226c4311909a922f25a418389db02c213d435388bf127223f4672847508e62d6c4d8839d16a64c1444c80af0e3e334c48b83d2a3c317cc4f650ff869e0d240a583c4992f0cb464b509b9142277a828c43d1ead3cde6c289ea96e72dcc79b8f55876e0ed40074f3796e61b847cf8511001d346632b9144922f0da446848ad873a2b3c52a86cb1536186431181b31eaa27f217ac29705e905b60b68a1a913b28744e1899518ca275a35fc22b069d198e31b83a50d9514ee3788f368a63141c4b584c1099a25e43758ebb21361afc00784611f8e14ea181d0ff14590216037891707f642f4042806f0a6216642e08d190cc6126458484f10a12003c4568c2b0ca609f430c82ed06062272331c3fb00de14c42e0866303b60604199884c8cc7124c1fd90bd010a01bc29885b9239634642e085990b2e198c0618fd50c3200ec828847108c2480400792f505de4432828c40b0f0a478482852018d1e21d442c92010cea17cc8684663807601bc85e807500e603040a1814f0292198c9bd911908520ccc867884c9a330fec03785310b7242f42838b511a3224ec2cb8fbf029e3eac80b4d1983b6162c99980c2810b01bc04289178b662e52042c06f010a14c668c8593039e00ea042c5b90b8200ec513808516a2245c51691e10816120446686bd0a621b028f0c3ed0f0a4dec36081431f8d02162828509001e4ba49f688ad0b72283c3298084913b1a3c4368acf23c2127c4f0889d13d147864bd896b0d4e30d285ed1e121794fb62d9846925d14f869f089eca7d713d44ed53e9942627ec27a89eca7cf194c00753e59366130c4da53e39a0a1b229f0c5a713e54f7e30e8a26a7bb))) (q (ReplayFast.packedGroup 6 0x1abc14c90bd060e0d5415c879f0f6e418c1c782e320860cec23d8213030e067c01d84110aca102a831cf7f0dca3eac981906291e70b341d988f31f05435e86b83c304fa089aa32ca1928c3277ca00c49f12e108260cf85cd0411144624c85110a1e089a9e8c47126d7055c29b535594821a3c2d2898ea607195c32a8010a5ef3d94518922b250e1b2a971d22b0c32326c36f85070e054b6e953806e948b00e45224aeb93f2270c4f484cd052e0bc4575416d9c3605b2840c6c91c0a4202966c07112e94ade7878884a52b261496d89eea50f4c0c5185195a6aa265a882c08b1df5122646b891512a228a45158071134e25d44de8f7b0912278a13fc22904fd43268a2903da52a003a808ca0502c225e27cdc88502722f126b4cd67077635a2748c3911a9d39ae5148a0113a225d486a8d4f13e538760d281869b73279c4ec89c512d2353c4ed4d779c3a261a694d01113bd345e328843e997f3c040374af78892161a54cd287170a275231dc19f21910f1e51486a113e501c694683c700e227cc694838f0c76131c65f8a008c77263c97b8a171aee28342cf83c715ee26f4694839907360e3c03889f30d422a640de83371812269c19589e30c76306c1a99195058918ee2a0838f13e61b144a8891511ae221443f8be10eca1efc5de8b810c32115c37287150e7213c44288d170c75302617c8c089aef2bdc4de8d2907320e6c1e3807113e61a844c782f915320cdc97b8a1712a2245446b85530b923c2492089a714020dac14b84c7259a2c9457e888510fe063c0c587a30f7e278c6cb80990eca152c93a870d0eb61ce420b8eda9a530f1c03889f30d42263c97b8a1715ee26f40de86b11a52269c1b58a9b0f5a22045b18a7d032628342e49241220a2c92694c3c700e227cc3508af7137a2a644c792f7142e254448a88d706563c249718699141a28042cc84c71aee0ddc1bc8d651a5135de02b842d19120d4c1628d299e063e6a644c541037a0be435b888511162f8438f86110e322e041e783cd08ae057c6dc4071931e4bdc50b8af7137a06f417c83c712a2245446b8a2b223a01c44018f09134d200e9b58a9a80e32bdc88e83c70d6228ac4c792f7142e26f454c868d018a254448a88d7141a20e431a863718da269c19589f318021454644880306a60b146b28f0300e201cc87f4803899a4acc27f87351006129a636c2f9052e518257bc98f078e37a457b89a713e61a845068193060a0dac97b8a170b3e1ac44a8891511ae18446448c1b099a221457e87a31cd6397c14e8bf79d220afa52dc4bb096e04141ec8a5a95ef2a641e386b125ee2a7e19280bf24fa3b041d9915d1612300254cca9f14562bdc1928bf7134e2a6405f93d102392fde4c789d115ee37a450683c70d464bdc57fc7ab142d2bde97b8a9f14562bfc50092e32482172457b4affa5ee48443d6888113e60f1c4e8835b158d2a7e1e389d1016a269c19586c506b61a8c35892f7018a48fc6008515153e02fc59582e716123b040eb8c6d256e126420391f8953f27441cb898f142e254448a89bd24220a7c17c81bd17d21eb43d786350c6e1ee43e6833d02060f3a1e3d2f714524a344c783c7134e2b9469486e70dea27445c58a2b14021aa44de829f05f22a7c27a89f2878f28a41e386f514021b9c515928d131e0c1415589f30d4e13d45fb8297137a02fc1928de905ce0ba481e8699141a0e3c0d980350b32064c57f86cc97ef28a41e386f514021b9c51592f713e613d4353928d131e0c1450b8a9f017e0c946f482e7141a0e3c2a087d511221b3254fca2b142e26f488e91630e1f2f9c53443c794524a344c782ab25ee285c69386931a7626f42cc8a0d15ee2fdc14b81bd03220f1c1f08a290326150418285d913c60f943878d97013e1af43d28a9f1f2e1aec58783ef08825004807470f92a2235c6bb4191860a051c3878190a8c71a9c9b6546183265182969c29703261d8c9694c0986d60a5c6044afd95fa0adaa30c23f06d6331a97bce15192e223c177832b25ed2bae5758b24a5ef26f497b8fe38b7a2f645b792410dce3f8a97bc9a7052e27cc5158f7b0d4e49ee2de83fb24f62dba0a9c15325ed517e2f586d71ccd51762de8bb987f62ee4037545b893a278aa1ec3b31aa950e64fe8dbb9b76281a2cad3d50b2949369268965060e265a9aac39d13594b0e01d8bc2a07340e4515469f9f4a456c5418b730d3d47863708b7126aa39b61db800e9507338ca1c8a228d3f456ca03869f22b6285468e8fa50dce23144dd852d134a50f45058a83131a4e3434f915b0dce278474d92c295070a2c0de85a305e21a1c541469f9f4a456c3558d1d0dce23144d989ef287a39b434f4a8383262a0c0fa86190efe1b7c52a838f14d139b6a1591e0918b0ecc9ae86df08da47fc33082771cda0d441bf80fc8d3f1aac4c2861b0d3e27dc296899d150623128add397144a1aac4fc4bf79a3a269c4f9898f143e4ad414b8865037a456c2a487ad106a28ac53485810dce2fdaa2cc5f513e1515e115937aa8ab003ca29c0bd093132fe3778cbea8a319a497580b5037a2602975c62325d520362b8897d135a37141ce880ca89f0e3c370544d8c7e512e28386dca8930a5c77ac3051de9511e14b839d16c9511611590fea8871f4c7784f8386a23e0c1a4544180de089c7ec91191f06323a0b5d37308c2) (q (ReplayFast.packedGroup 6 0x23644d78e151eb5202e46c89af138a37a44b3880b15b21bd4927480b8a62202c4eb926d0dde2f62936c8d9135e37a4936896690171b144ea88d9135e37a44b385310b7a27144058787133243ec04e88850ffa1e8c96bc4911a922f6a68bc5bd1c2a0fec6c7803b1a2d236629885bd0a6223644ea92d726c30fec70493ed0b254b5e6d78f1291b3271446c89671d1a493a46cc8d905e24b5c4ea8297059a14c434986e713ae36b4682927aa5af36bc78986b127920a5c155880b21ee0bc49594daf901614c445d893511f216dc68e89d51b5e4e949b7899915f249b44eb896725ae301ca2489809b5f34744ea85311b5e316c4cc4daf8a624d844b392d7139634749e489d5101630246d752d78a6216dc70b89aea4db272424e89c4a4670e6c0ac83d29017202c4e24daf992e260256ccbd90a61202e40584c3138d202e29889c90b7a3a344ea84cd138d14c629889c5138e172440584cd0986275474689c8901727144058967249e202c4b3926d0a6217244e693572482275c3118daf0f0e26bc6d6939905f6224c3d78be121f22b644c050f98b463b8653486890e3136be29885c92482275c4e6926d0c464d5c4058967138a22ec49a8999013a0c1c5498e8d1dc2275419190f7164a26046018ed51c5a221444585a305160e7c3448be10e3e39c4306860b1cca15fa405d26d251a26042988de9135e17244e6880b2482275c68588d9a47e2662405c80b24da4a344c0828b0a6237a44d782f90b92271c4e484f50a3648fc4eb899928d2275487c90f711b1202e2988de9135e49b4334928d13020be42e489c51016272491f923318a636bc4ea93c921ee4ace69f8afc901714c46f489af24da4a344c082f9139a06f42d185c926ae49044eb86231682202c975526d8a6217244e389c513a2347493689d5099a4acc6f48c5d13ae48fc0fb52b3938a4acc4b34ee18a624dbc4e8896726ae27344cc8ee10dea1bbc96b90f713a94dbe2e18aa49a17188c2d18d0aa5af26bc4eb8dad0c462a5436545d186461742838c31f180114c683889af25ae259c4e2849d139214c491a8dc9212914c696b8967138a266404e849d20e226bc29889d71a0a27344e389cb117624d447c8b5b1302167c9c4883510aa22448c8894f26c227448408623051613fc33a860714a54d864e292b3893a4aca838d2d712ce14c44eb8d05139a27144e58541059a493c9b7899918a61d8c3cf82f526c241c42ea90f71d1a27529b7cb351b92260488789d0a5af14c44eb8d05138e27344e5854125ae4dbc4e484f5251a4db44c08999221e48fc2e789d0a6df27342a088bb126a23e4a288981221e274468e86f913aa2b9491b8998a5af14c44d7832525ae27547138f12a5af34749f489c9171636bc4cc45318a62272c62e92d68a63272c9b789cd0a62519a9b7c9c5139a272c29889c90dce2b947ad45318dce15049ab85311ad21a4c35e89af0baa0d4c4c092d313324dbc35d5451a8a2275437a8e9aa8a31ac497089d5180e3c4a78bc5cd03cd342e1828297073a06f45348be90f621a146854daf93a2145415589cd138e51a44eb8d051e2e224c6d7928d139626046f48305135e314ca2854698556519e37394249e2f341427a90809b5f271406289cd13a2166c2a08553117624d447c882b02721e8c304928d13023c5c182860722ca158c6d7809f003d511e6298f86a79f174c34050678b8a19e2298c6eb0a0e3eac49b85311d46121c1de8c25828a3092298c6eb1f5624dc28386dd279e259c833853113a54f3e7f89073077a478c3305067a0ce394c4e550679a3a419a9abd3c926ae3e929e4c90b13a94d5e68289d70dd64d5c10284e50d7a4f249e6c24b0caa10a42f753579a0a4d5a9e4c90b13aa4e9e35e8dfd27fd480e31f86bb240608129abcb0d13ad4c7e31193cca607116412d8734a5072cd401d85bd279148ce4e889990a2a12744b3928d15ca0cac9858a93139a272c91986e7250548ce4eb8b8b246549b693692b39b922722936c4f518ba275a0d4c1a90409478e28480bd16a1461e39f86010e5233d476f86ca84b3043c12c472b8c1e3b9c39551678c56461a6e6cdcd05d9459614e8099057535a63758d679ad2359c8b1c50b0dc1432e4db85a713791dbe3b79168a1871b9c36f506585f24d5a831d18d24d9296e00b8a5a970b0c448b248ad94ca22b20fbcb8503ed200e17888029fdb1b149594e079c0e27325a5c29716953f2635890649f731b148b14f8585e2511a297c3050a5d366e1788d9a9e0f0b349d348bda79e22f2780c14d263d2ff68db90ca8cc71aa43314bdb860e2f6a51acfed14692a469e78bfc91e7166c54845658c9e17a20c3c96912d6306c4bc416b82d60b9c174806f265a3fe4570904282d701bc060816b07662f440c28f85193905ae0c3806f017e3c1c549816b209914c624f89c482d7030405f849300de05ac3728f0121863efc7dc86551f4a14c47a58fa50a620a64187946526aa159443789f310ca287a2b2c30f05323e1c8f1453192c625c44b0897512e60a648b38f8682d701bc1c783b920863f242b2896912c625c44b586af06aa0c2485e853b02d614c44ba89790b422c0a0b5c6eb02d63aea2b2d0bd093e3d2c29d89e313be28dc184829914820d545558879019e1f420c3c06f017e3c1c5498495092603044fa897713ca26a4479809d13a6) (ReplayFast.packedGroup 6 0x1a5c2e789a7221e26b43738f209e53487c5a9480d934625f436289a70b46203261cc49d2599294e2fa866906d61ac454189e113e226344a689111e52306c182852f0516168c443887f11162164567871f187204bc7e6922520ee19d48b38c03129e182c27a8a529f9b1ac4541866913c23ca44c6830506d627c460d888b0e3e30e42d18b03144222143d18605123621fc488894d11a6100c96289ff02be37a44dd82971d9a051c3b1818b0a960dac30592749f1b3aac6658f29899a51644f94c1fa10636ac8a790ad22c2224c2fa87af17c2285460f898c99ef51140374b31966201ba66ec117158120364d18997256a2032662cd0b14292df631392628ddf09f4853440396fa1bbc2838697080601d423d8b0926e603549df44038a0e4904377806f0dc2415c821840295ff2bfc4c74cb38dbe1b741da850a98cf3faca0c91e9001d2df6377944a96ef17cc4f8489f88fe4efa422c1431421206679486e28f2f25ac04e89d88edf06f4a1145018ede30520a1c6b1123609648178501257a20643588259205e1e5c66e81430a024af466285fb129a24445be891b073a21148988c6d18cd21163588259205e140495e891b0b9e48fa40cc5cf1c2e3fea3cbc6b104b2414c81745019fce1ac412c902f123612746e4914084b31ac412c8cdd12363f9c24d91410de2141c49b8f35001e1ac412c8cdd12361bc4243849f0a7a059c95e42598a02050c627891b0d621a745bb886f10ea21b44408a6f159e09642cc85d30e3a4eaca0788d9113e206212cc91b108a45042438b7710f21c7c4368acf10ea29bc34e85010286313c3588259281e493c75687970e3a20641d088e519aa0f4c30c8e3284b3096418a8f8d25792116280869d16ee21b4567918910de2204a3a8bc108a2464ca284451874232ca12cc5010d3a2ddc4368acf231221d4537886f107a050c6278b7d28ea09642ce8a0b128a40b43018e87192230841d087970e525144732878908a246045a747978d3a2ddc43788810e7e3f9a12cc1e90a021a745bb886d159e462443c871f10ea29bc0a18c4f28ea246c334918d0e3a1e5c1d0825928a24af4021803d06de05749fb47978a021a745bb886d159e462443c871f16fa51d448d8669233e2f3476e870b28a21e5c472947884b33f340f4825922623b4467b425996ee21b4567887514de1a740a18c4f0a021c748c6918910f21c7c4378881168e2df4a3a891b0cd20dac5929269108a0e84a288735008609627e6cb7710da2b3c5a385010d620c841938ffb19ee44c45c6915496ef050c48d86b11f9a174c5bb4fcda49e4cc25bbcfe7093e4af42808143189e2df43588f8d0d1e1674484894516ee0c841938ffb246e44c25bbc91b1fce126c8a08487093e4af401c8413199e0fb402b868d0022125405480e080230fdc01c937701c601bc0b3819d16ee00427c6c6b105de0bf41848ffb22623b4601c937500dd09962c282650afd3a961d092ce999b3b4435b4cb98dda44cc79a90c898cf4b1ca074b898c0632447438e6512a520660a18c4f0a0246345be947528a249b43178a0a8fa3134c65c45019f9a050e358946b1ff6246c280864519ba18640a1902f0d3e0e7436587d122620dac77b8a95281e325c95e47d18d62246c0a18c5b205d117e850887e838f1bb48f0845f2665050e358946b1ff6246ca3b914102863374322877920820e4448d947722821ac40a18cdd0c8a1de4820946b1ff60a7c17e81c70f9a1ebc5a390890b322e220e3c91b22821ac49d5877905fa071c2cc868f10de220463384cd1fcd1de63788c570a161b720e3c91b0de219ec33c828108fe33ec9999040828751dc8a086b128d63fec17e891b0d3a33dc0e38bcd211216640a1458d86de335476a8899021e1f420a1c7a10285071ea358cf70d623fec40c889311322d1c38f90890b32071c2c6849f1fcd163603194772282246c2438b7d0d6251ac7fd82fd233e51d476e870b0ed24af40b183d31fc20a0414191310cfa503c1938ccf0b1a31ca0e3c91b199a04a49ea8b7d28d633dc3588ffb05fa206444c871f233e51d476e870b0ed21ca43bc8893168e42242cc87af28ee45042b884870cfa0a0491983d319f60f348f2812d20820d4c77e82a10366071c7c681e9001e0a3c9b84ccda8d61ac47fd881928ea224c5a390890b3251dc8a0891b28a211140a1c48707f633340a1850927aa3a940074143890e36fc5a893d502864de2a3cc28d07a52066a358cf719aa1864280cdbf123502e609d80b910321402a3bc49b1fcd22963d088a4a8eb183c3008a0aa8e71ad41e654718a0a1424007546f977601baa36c7850a6911f623e8410a8d7246ca34c5b91771414e62e891a998b1a348298cc5065a51a2829ce2912353316a0786b1205e282448d8ffb198a06f4195913120a6317466e50538d623fec4a288cb121233dc4014cc58d6240bc48d8cc519ba1bb434b4cc58d6240bc6629052a8d3389c48d546781d614c29c3c2a1270d290e521806ea8a34fb4505861125954fb630185fb259149b62fd8611129a1cac50a524f85de405c936924f132549b6a0782ef202e493e1898e27205d1b8e28586e29583052407e471d958218d438e4cd999b20b927adc2f7052e0eaa6d7c39d1089236627f83a10d99202e1b58c1a8a6336bc40590950a62236456cc6f517b123664e489c50a62)))) (q (q (ReplayFast.packedGroup 6 0x215c3e685a3178250b46488c2f0bf22404461899d12d613ec14591671aa2292c33a8433253d103e01d8a01128224144ff89eb130e276c53a89fd0516168c2078c9f90ae224c33a894f22ce36942198e4c881f15243fe8be10afe0fbc208840f087e11e41f08f97193e1242670c56910d6159c9f985ee98132bac2988e5301d52bae2e493fc82a715a4867856708760fac03b8695165900ce5758a0702a627a40198f091af500ce60481530b92338468b85690ace0fac575803327e9345e0a985c9181233842b4856707d6345c4358b2c9a2f054c60485c90ace0fac68b8de926164a8c73c4c0982a630244d685c9247e345e57590a298133474518815315d60dac6798f65164a2214787897b252e0a5c829415382a62bac50389e9142628744ca8d2f135a30245188d1d1456338418290791af6345c71bc325214d345e4ca828b1426167c4d6819312ba238c49089c3224206f40fa8781091e4e22604ca071c6e27a450e859f12ba238c49086b11eca2fde0c9830506d62c9457e88850c220a7414d87a317ee397a0a9c995142634bc4d68aeb140e054c68e8a3113d233cc7b28c09138638546bd415399c228ac69789ad132a0c142de8a1303262bac1fd8d1716de164c7b58651214606cc6159201017a1e0424c8b6302a6053444191190a6134be6978d57a6164a0a697caeb142628742a08d2f138626540de82f921460cac600852d0a62344ca114d2f863e2bac6008d1d0a5a33845c5806f1dfe2aa473380c121ad2bae69786f914562bac50986f51fb534be5758a130d26173c5158d2f135a3ae47ed4d2f9a5e2bac34985cf20924e34a0f4aeb8b921a4c2e486f5146215a44f481891eca27e42668d5715d626b4850c1a500dd355e2e487871bd226b44bd836b256e2c92697cd2f154e28ac50985bd1d1a3f6a697c5bd1aae26b43c385bd0ad206941fd8d2e9aaf16f47468a3106d6355c6f4897b1e1e27a44428c1b13f1355e55385bd1d1a28c48248f651a7e2baa596c5eb0bde119c2144aff9b921a4c2e485bd0a62100c6898aff05de442459690a095ff283457f89a6965b188c5968397184202d444c897d0e3e355a884cd1322125082677ccef0cc947a62c981851ed5464e1a493ad21fe09e42c8517d8692447e1d883af001d442605a880ca0a74dbc2e48af920a648fc4d650538b922be45038d1d05e20dac69e8189278e3d9457e4c1fa212414c4fb8ce100e21dbc6f4869f180e307c98585f5223d307e34f8c1ea21344244f3511f9376449c4d292fb131944266028070a0eb0a5c5ea505399c201c482985f51e123384829876f1bd21a7c94c89ab052e4a1c1788bf11122219493d917ca0a71dbc6f48a23099a449c76a836b1e122692234c1e919c21a7c2348de9060a26cc9d4829724f64a52234cde920a633842a986b10ede1a7c06b84c309ea4aac449889111321e8c5f087d30e3e12ec25b846910ca41ac20c84210a92168c8c6829b126222dc14583050bf24ef49494469919e252448689b922360a5c1798be9051606e45cb80791b2e3e5206bc5c91c3e0fec9e092ef01ae11a4570505383d2338434f8de9060a50dc4da89fd052e0e7493d4f6da86e27f2670ca251eda338483a8fd720a6350c8848de92145442650e869f1a8214b488f5053945628942f98a132146223c7048bc307f6035c977846d09313db683b8a311d1a33862e48fd68edf44248aa9053229e3384899876f24b533867b6869f22aa414c8a78403150a33848f488ff0c36464c4b986b114a60cb45499016a3d3414c30d876f23d248fc4b951e9a2aa414c8a78403150a12748f44f6d9eda414a670ca8519c2131c30d89eea05b01bc2c7902d0b21464e4d28b25060e222444588210e3e18641b581611fc20f541c7866f0dca13c42915053a59a45548298a2aa2ab42b4884c6191b1d312e4f9861d13e11dbe3b785bd21591dbe2e485bd22aa450430c86e71ff614c462591930ede01c474d8ae511fe0d542f991088edf16f46279155228218643738ffb0a62312c201869f0baa247c8f486bd06a63afc912898f0ede26f2912c61b221147a66f089de989745548a0861918961b9c8f49144a3c31b9c5b351939412282c30d8a0ca3030d545b25155945628948a785b10be636828a7d225143945062e49016a267286c514861b144544c69158a1a98db24344a488cf1372446c63650a7817e3554760822b22ba2b847ec84650be1428650b8b5b13160a2c9f48e8d0dea48d42e489a3261e28240c986bd1d060d4c29890e72621420e4de89bb17f626e282cc63d0bd53b4e1f18562957301dc0e5905886e30dc41218e6e8ff7170455c4283860a0a0c1cf86330ff534260c5818f060a0cdc35883c712a2235c48a8d0909a2134c6e9872908421e2410d8da51122226441e871f0bce3b7c1d08ed29b4b236439a8edf1b4934264a888d7122a064c506818f03120c1419b85d90d620f1c592888510fe222c5f08b47159e1efc38f88d91a1239c40f581f122f61a3c60b8a269a133e5425e84b701ea13f468450538806516c500421d8146001410e50438d4e18a427e8c34a0834bfc799867ca07b16c49fe406b80b201aa816c1d907fa003a7fdc6dd0dbe0ed48a24feb8a1640f27e6c6ef16a13d2e4b18fcd1e9626a27e6c32f111e3f327f3c6a710193f364be899713460cbc54989a10d32) (q (ReplayFast.packedGroup 6 0xaf404c81350faa08e419e430f954222040bf86690c0a1a8c30683610bea1adc3dc830f06c627a4001833f02123c6462f817515121e3219fc01911021a8c1b0833f0d6d0d8e18780191102181435183610d6e10dc30685f51cf21ee45b18299009a345439887570f121ddc62f813505720c340cc800502ea438209ac8810d4601343dc829901321f5407b813506c50c3e44086a306c205fc35b84370c1a17d473c87b916c60a6462682bd061e005c08987130e621d743a58791043a02643ea836313f208e61d283a70472497a1b1d16916420d8c11c4aa191021a8c1b0818702fe19a435b84370c1a17d473c87b916c60a6460d84d327ae27a445f87130e621d2c3c880031542313415e830f04392a8644086a306c21adc269833f886e39e414c8b5482ff061c73c87b916c62204351836105320cdc19f86b7086e31141848ab715420ae405b82430e261cc43ae874b0eee1e447ed85f518be02347f680f7183605fc47e87d5018a0d744778dd51c1a152c36d94649fdb018c1ca8d5922d13f6e4f98c1b13c5317e351836105320cf478c825f1ab131160c388810d460d849eb86b696ab30543ea437191021a8c1b083710d6d206660d88fc86e310dc73c86a306c20a6462287d4867f220435183610d6e061c9eb88810d460d8435b8437095a1bc43348e790f722d8c14c8309169a1f5455b82b9016e0dc45aa81770e5a31a42ec8c5f0a9e178c0a1833b067e0e3c1c8808d0e1a243447a86450b5e2062622c6a30aa2180c6224fd193ba3e3626689ec949b246446d8a4c9e1f18fc2f54ecf887615b2256c8810d460d842564d1b98a226ca622c7b912ae178c692833e982b090c7e8835c830f014c4408361030e27e460d89e8830f22043588403030d12b673086b686c7018c07b4187a71e3052029c7b90d460a641cb9169042612b41b185530286014c82c89df0a821f52029cb6311020d8414c805315f6306c5b1888106c21ac467c89eb25c2061a1b1c881095a19a414c87b9072e0d8c75584371cf22c840848b63188a2adc39888490c2645a42f18cc58d46346a622c4ad05de0c146628c451311331625682ef255112b64408eab0f720e5c5908109086e45a414c83631cf22d8c3518361198a005c04687310e5a1ca43bb87910e921d5c7678605095a313418380a31e8603dc03182390fa912b60ba84ad03313b3e4f18afb259912b67558109072e0aac19b81e921d617d469c8d590f92018c3158acf01ee12b45734cc585720af41828307003205d496687310c0a331273cce7912713afe30289509cf3220460a84cd12790d762ac835c9ca7134c5814e498e461c943ab870b086210d476d849097cb182c5f28bc49be30d6c5814d7d893e27a26bdc033132a0c345174d77862a25ea6abcbcf00dd34be1ec83e89a2f0fcc2278455096d34262a382a50ec533163bb81988c4317347ac426990f21c7c5a3828504ae0e4c310821704d1327e0c985ad061a182463cc72d0e4e468a618c0bf1fed2e264c2899d0006271a594c6011711105e2a280f31a4a36f420b8a4a953f0a0c54f86ff15ca321c6f68aa3893a4b4254fc2831aae14547b282830066321c54f8aa316521b244498891112a2f8444087d310b230c446f891d12b2264c50889f714364ac4991828b183e19d43038609089211dc3f987f50e6a1c2c26780e9097530c639f860b0c0a25144f68a091312232c86884cd0b46183433a8e49096d2ca659491309547321c019807113e628a42668f1f0a622a8c30c915502960d4c7f6831f109a302678185ea954728a40198f1f0a6228340388c030bf60d4c0a58a1e953f0a0c64380331eca2a8c48a88d712a2263c50692cd13e628a450b8611062213fc27e84cd0c1e307c39a8729181244743638a9e983f464431b839f1d9d30260ae836f19992a8e2788283154638841418c8700663d94311860513da262426685a3153e40041ce82f9037a1b2c97588930d122f848bf4a9fa1fa14c418f806f153e3bfc733838f27860d4c0a5901695470a0c0198a1b22220c7c0378aa30a622a7c4268eff1e06399c8ae937b0e352a8e18f8a11066e490c38d83ef093202fc0608a539dfe435c73346f38de637b232fcc39140112064c98a291356288c32f89c085072bac20780d71a761bfc28a8aeb087e00ec2e480330d3e4554240901d0506237c48e8959132627dc51489e712f2288c50d828b013a168c2fc8aa317c2294c8ac862f099e132c1f78729082236942388c30954728a44c985a30516256448e8c9e94a71ff45f0849118f24562141d30f14a6263c4ba90eb13c627cc50f8a1705060274266836b1f1a15247168885053a1e8c6848bda94a717d45298a1481930b740648490890317249e0447993e213344f0446989020fac209443f9e12035c60f840f8b92338206bc5c900662bac7298c0919c21a7c2078de901ae203421f898b1aee25fc83a898c887f035c0388de90d3e10fc2348cc5137510fe54982ef133626c41ce82971a1649ec4ef440f9526172467091550d3e394c01d832f1786103c23c89e313c2260c4ef8d1717c210fa23cc5c91ca6338434f915500762f0c2078d7d0b92394c670869f22aa2a4c01d8bc3081e0cbc6978be1258a30e475f843f8a92168c2bf83ef15461264208843f05c211e47cb8df09a5f224c5f786c909ea27cc4f88d179126) (ReplayFast.packedGroup 6 0xc7c0fd8559837a24c208ec319125a034c4a8805d00be00fc030803d0082061c5b685a300fe01f404087cd103e215c33a86190c46257449e84031282131c29184f10dca0e3c72283d3124a0be408e89308633034c4a88605128a172469f8318874b0dac934431981a6254430289450b920aac02e805f007e018401e8041030e2db42d181e900fe020418c813910ae19d4670876e861f017402f803f00c200f4020818716da01fc03d82f3268d034e06982ef1c4d034e1d2892d030e07a40699269233e0d4c1ad838f126a0c3c498839d19722572187cbad1cce06040f0807704e645f2069c3a5125a017402f803f00c200f4020818716da01fc03d87cd0272034c2cc859f128a34f43c38189126206f40f940d382721d54496805d00be00fc030803d0082061c5b6807f00f601f46d481fb031206cc0de8931063e2aa416480ab012e034c18743a580ba017c01f8061007a01040c38b6d03d20aac182836b24d21f3409c83a52592167c36743a586d60c1493487cb11021f343d186b11a7a062415b8687059f2c946e4938e830f0e940c38955059e062401f804100ba017c030803d259216ac18984e2830f061c01f804100ba017c030803d074a4b2401f80610082017c01e805d259617ec4ac8d1d0be6254218cc3191b510e961fd82cf0b660dc690e859285a7478c9ea8e08859f0b4c4aa82cf125a0dc42ac8951007e0184020805f007a01740c392cb0b660e921b8c37112a21566186803f00c2010402f803d00ba351c96481930b56138a1b8c30d007e0184020805f007a01740c392cb06e20e96030805f00ba010401e803f0be64b22169c03f00c2010402f803d00ba061c96582d312b234743bb42d3807e0184020805f007a01740c392cb00c2017c02e8041007a305c9f642cf830e0b3c4aa82d305920b2c177832b06a6249493488130f9e256442c8c5b074a2542169c2cf12aa07a404b878d124a00ec409818712b2316c4a883a510ba1c7c42b81390eaa01fc03d807d0622034c934919f06a62eb4498839d05a625740fd84030ab1204e1678955030e34742968951126a0e94188885d0e3e467c1b18391175a24c21d2c03f00c2010402f803d00ba4b2c334876f185e17cc2cc83a48f1b061c1678955007e0184020805f007a0174965832b1c221dde4a885f3182e25121b1c35324d10b3e189868d007e0184020805f007a01740c392cb00fe01ec1b18777259216ac2a18e5910de21d443c8b0f0e3e07ec04281b300fe01f45958931127a1aac3ea82cf07a51dde04285b308af029495292f286c70d8c2cc85ab074b15a44a243638596062e1a98b5724d1061e0c5818712aa0c4c1b1894506e2362c4a843719a7e115a1b1c37112b23afc03f818712aa0c4c03d85ab03160d8c043418786e2061c4ac806100be0174020803d007e316c4a8874d074a0dc44ac818703d2316c98592c28ab319a42d48bc312890e960c3818b154e254418c83a50b522bac4a243a5830e2a9c4a8840312ba062c1b88959074a49a48cf835306b60e3c1ce893512622edc70b80a70695061e1b8895900c2017c02e8041007a00fc2ac8951030e1d3630292c88c2701fc03d830d0e99061e0c3818b0ad115660c385591a8e25122acc92d06e225640c58e3b036615641b58b0f0f9e0c14934458f861a39622acc19300fe01ec18281f2830f07a4435818906e22564496818b00fe01ec03e836b060a41644a8855907aa25543e687cb02721e8c0c381f31d9a24d40d989310b224b9c2c9917d18ea39fa2acc30d08af16b422b88ee89c71a3c22bcac31b510dc61b889450316159c22b92a502a60dec0668443040a13ac0928d5688af07a40c5837119c225121b8c18b08ae255418c845712aa0dc44a885a909c63ae44a083a524d20d4c2ac893c874b062c03f807b0f9a1f3c09c885907491566296893500fa020436086bd09821b9c01984f5072e148c412919e89c7062c1b889510b52154c0f486cf161e04e43e7885724d230bc1a986190d82163c82885e888af0dc44a885a9031601fc03d8313147a21d442c8b0f074b30bc10381fa86e334744aa85ab0626062c03f807b0d1e0d8e43a8b0f03f606cc71d426b8bd619ec481826b0525062e0c5836312a9062e189818a86c7062c17c893106223854492418b831616f44aa42bd849608120c5c2bd10ea2c3c0c5433f81823f52187cb2b12490af601f804100ba017c030803d0b6639649644239947a2cec934418b8b3201fc03d81fb036616cc0f486cf0d1a2ab449c8085093625041fd91e327ce165a0bfc97b006635f4517413580060c3455e41099c7a06dc5c0845707e502de05b84d309a21cc205bc6b706de183c39840339a8600ca001c187055605fc0848a2f016e03ac28a8b6306c20a646bd82b9026a26540c58d7f11c2248400c80031cf2220435186b7086e044c3898c6910260dc466284e30a9e49d205bc0b703d208e205bc17f0212061c5178b6311021a8c1b082ab0d6e439405b410991021a8c1b086b7086e04d41218019000639e43dc8299072e45a459081090e6221243ea82430ab2178c30942398d460a6473c8135003222041b086b7086e2d5209acb6305320d8415e88810d461adc2468b63169a061c4f24003910239e40c3830f11b605fc33489e51a2a1e243ab86a3009a28bc55083610f722d8c14c8003067e))) (q (ReplayFast.packedGroup 6 0x24b4492893100ba256449c809d1b3638ac18c893480bb01ec494803d12aa0104194892d064624c414b832d124a0bbc1b583a50f9a1e8c57d8938808300f44aa807b16b224a201fc2f1169500f601f804100ba017c030803d01024b2403f859d12920fec2cc807b148624a203fc0d30d1e01fc43c871f0d0101fe069868f10da29542ac89510e9a21e438f895d061e0e3c09a864500fd04d609a80d324d20d4c0c591dd06911d3609a81b3031624c40698c6312691566069803f0082017402f8061007a0204964868f10f21c7c2ac86190be625343a6894900fe1a044ae407f826a01ec49481d301a601fc03e8777071e0f4a3bbc1351ff21b923a6c03f0082017402f8061007a020496485590c3204d40c585710ef1020609a818b01a6018402f805d008200f401f874d12a21ddc5b685a101022534520887510b230bc30c8779a3ba17aa040c74d12a2017402f803f00c200f4020877716da168409a81b300fe020430d883314c51dde03d8929026a073e0e7806e8e9b465c03d89290b8e04d40d9818b1262034c03f807d0eee25743bc838f07a61f343d78c630e991dde03d89290b8e1ddc9b147798de24b648b14777826a06cc0c589310d020e748af87cc8e9b138c49a46cf8d9a1b443438cbc8d03062c49880d300fe01f41ce83d2826b04d44a4807b155e24a2309c6eb116a34b22acc0d30b4e28f45648c2e84bb4f5412e800e875b02ac5a84135a32e01ec49481350ba6062c4988487075a256437b855912ba0e74187859d1eb225122acc13500f624a42e98487075a256437b818b1d4e1a0427183bd0a1630921d6c0d300f624a41d687cd0f961f243d78b4711022b3c347855912ba1bc434084e30a1624d462485348ab316744a2818b126201ec494839d19aa15dc54d936289c71bc43bc8c570c963faa1d6c18b1262034c03f807d07a633ec1c7839d126a25743788c5722c504d6069807b125225448cb83ad12b2290443c871f074a181409a892c875b16840c5893101a601fc040830f14820e441ce8875126a257442c86eb0cea1864659430f831624c406990891676467a0c5c18b00f624a411cc3211661065e0cb8562833b21340ce806e83170c3c492418786362cc209acb1d1289034e177807b12520c5417e8925166224c203dc0d312aa0c4c02e805f007e018401e8041030e2db406989550b4a04d40c589590d1e01fc03d8875161e07ec0de8931036621e438f89390472127c492423996560e944964135826a017402f803f00c200f4020818716da034c4aa85a503d225443118c2f10ae2d1c9aa418b847224b40c5926f1281062e02e805f007e018401e8041030e2db406989550b4a2b140698955047224b402e805f007e018401e8041030e2db42d2818b00ba017c01f8061007a01040c38b6d00fe01ec06989550b4a07ec0de89311b5206243a6423980ba017c01f8061007a01040c38b6d01a625542d281e9055608e443a8b0f1b521b3c1b1c1891be90c3e24f89388473034c4aa805d00be00fc030803d0082061c6fd8b6c826b034c4aa831300ba017c01f8061007a01040c38b6d0b4a1a3c06989550626257409a89510472256443c871f06c62ed211cc0d312aa017402f803f00c200f4020818716da169411c83130d1d08e60698955062608e449688790e3e21d4587813512a2257402e805f007e018401e8041030e2db406989550b4a01fc03d807d03f606cc0de893107a60e3c172831d124a3dfc2508940847321e438f80d312aa0c341d2413592ba017402f803f00c200f4020818716da034c4aa85a500fe020411c8959061e24b41868613026a17d452081b3037a24d44a6887512620ecc42c867505da18642f585e91f7a08a423293f8861f0aac06989550472256402e805f007e018401e8041030e2db42d2807f00f601f41898a4109c621d443c8b0f0e3e07ec93483d30c0a06dc0de835b03360eb43e187708473257411c88c9125a1ac4187423981a62554358805d00be00fc030803d0082061c5b685a500fe01ec189830f0eee07ec11c85588eef034c4aa83130cd2017402f803f00c200f4020818716da07a4587887526a908e649680d312aa0c4c4a086b100ba017c01f8061007a01040c38b6d0b4a01fc03d808103f636a40db81890472066c3ba88470eee0d8c3e7885915ad1dde4a080d30e9a255211cc0d312aa0c4c11c83530e9b0b1418e91a0861f034c4aa831300ba017c01f8061007a01040c38b6d0b4a01fc03e80811f1621d443c84e310b22c3c38f81930cea0c3c93483d30c360d5430b83ad0f8a212a18cd38d1281034e06989590e9a257437383191a3a1ddc30c8d4d0edd1dde06989590e9a2574373805d00be00fc030803d0082061c5b68d1d12a2168c0f48c2f10ae04e45f08d3b2592150438c89311a4e24945b3943f0d9d1d3606989591a3a07a4362874d050625123aac4f522591d3602e805f007e018401e8041030e2db406989591a3a254431185a3185e214c567885717c204e40f485530a822dfc38c81b312621d3449683050d9d1d362968e67126a0e3c35486ca8633034c4ac83191d7224b218cc0d312b21bd40f4869708062574155811da71a2bfa069c11d02720c64069895100ba017c01f8061007a0104549874c86330c64496805d00be00fc030803d0082061c5b680d312a2168c03f807b05de) (q (ReplayFast.packedGroup 6 0x463441d803f11da0e945b388f4874b00fc0c38ae511d21ecc3c18029004a009c17f82db05ba0a7c2988bc5073a245465c892085bf20ec3c18187007e00a401286930d2e170c2e582ef122a2f144764187874a23a448c818705fa0c4c47a823911d9061e48c8787074a23a448c82df030e248401f8029004e00ac2838ff109c623d447c83911dfa1de43d8891d14de1e321d2c9190942241448c818712420b7c7bf8919007e061c49082df062a0314480838f074a23d41dd83b3077223e48a2800f14f224746a7889f12090e9648c83a5004e246401f818712420b7c18a802905ba1ec4537802b0a0e138c47c8779123a1e3675d92030c3224442a485888ef3009c01482dd0f5e1f343d6888116220d6c2608ee3079d0e96250890485bf061c49089150b420b7c1d288e90eef0c5452043a5830e248448a85a105be0e94476831326a90b7e01f8029004e00ac43a886d14de29545fd85850b0e2444344861918a21b7c47a838f05bd0e960c38921122a168401f802900560e9443a8a6f17f6161c48886190e9b1b7436f8d9322890e96844823911e9061e0c388f5074a245417e8778874b1e341d287868c830e7416e43a5830e23d401f85710052009c24383a50b3216942ce88ed121200e4320839d05ba1ebc4498f590cf246bc48e464191ea0bbc17b8f1711e10e961d2887521110e9601f8029004a00ac5878a6f1702161c48486190cfe19e414085c711da0c040fd41878f0e1e3405f803f1612061c1d2800f02ce14245228af10e9a23b21d2c78d030e02fc014802b074a1a3c43a8a6f00de2d3c86e8d9312210e962cc85a10b4a245499588ec847b121c833418785de02fc01f8b09030e059c28480e30a7a101424c4187817e003c0c3927d1469061e0338b2b074900fe01f8919047a24740c385a1122a1bdc3c34187807e24640c388f505fa207a0c3c641030e23b401f823d123a1f0c37586f712421d363a68914830f2064484877711e208f448e803f123206ac871837b11f2061c48286eb0dee248448a862317c61f120c3c77711e2061c474803f1bad1f0e3e18918903300fc48c8029005631ac3e1c2ef062a0c4c4748b3111d91e1e3e18904847b00fc48c8029005608f43c38c6a847b00fc48c823d0f0f0bbc18a831305fa23a44768b3111e908f648488fd007e2464014802b104a23d411e881912021a3c35084cd10ea2c0c537835b231a161c47c85490c323ef453689110a1e510211ec03d0eee23c4484882511ea23f401f89190d6200a4012889b0056248437d869d0f0e211c347886f10ea2b6c4408b0f14de1cfc5a78b23120223b42668c1b03f208f41a98c6903120b2c21a8bd6908f1ddc478803f1232169447681ab10670c6c598884c904b00fc48c877711e2207c2cc85a515da23b240fc03f123200a4013868f10ea21b45378a551ef2463240cc03f1232168448a86f110251dde01f89190eee248440c85a1122a1bc4320c641120920663bb8921120200fc48c83090d1e21bc44088fd101624743758813893624123e2c0290056168488547c3893623f23bbc03f12320c2432089050f0e245437b87768f1b23a424f88fc8f0f00fc48c8779805200ac2d086231a4629023bbc03f12320c2448e836b0eee21bc440881912011dde0158029007e246463589090d1e16642d2856911da067c037464191fa00fc24d8918859f1864a02403f8052009416789090c8224843bb803f122a166c5bf883b0f061ecc807824111da2d6c47a403f8eee190416789091a3a1be4482891d124200a4012802b007e2e0441d87830f66403c12088ed0ba223d201fc0270b32167c4768699251a0c8c47488f502c20e7401f47778c8224841678909005200ac4788777122a1be448287870c5a24443bc8b810b3e2cd44764779924229bc44a877911f224fc48047799a3a247434e806f0ef24a2a3c3cd1d123a1a742a080290056162453788950d921de627a89008eef190449082cf121200a4302862316fe2474537852d112a308447c4681923a181448a46418dda0b3c48489150dce181448e42cf80520094a1588ed0d0223c416789210dce100c3768901123a241448a86a1098e168c1828f9b16490b3e340942b0eee247434e88f111da00a401583050e9a24542e182cf169e24442b38d3d10d617ac2f7864108750b3e478891d106a2204167474d8052009401586230b461d323bbc68111e250ac4768029004a00ac68e89150c46168c182874d8b0e29fc5e24681a85623b4014802b0d02247468e86e70a5a245449088f90c46168c6068c208d0350ac4768029004a009c34089210dda24542d18f0911d20c445e2877f0b922a7452a8787231a3de447a4681a85623b4014802500561a7434089050df2245431185a30b0e20ec5378783112a2f14365831105f20e3c474927d11e91a06480869d0052009c27a86810d321e1c17788f5073a3ca2340c029005616642e189150c46303a006c1ab001a15ba2acc03d0d42131c35b84b709760914218810718d10e9618488f0863324743028908861f403c47641cf85424aba0c5c5fb084904d67b6899e81a73cdc4ec408192161abc4fb407f9402261c7bb8bc480fb0edc03dcc8f00dd01862cc85671465017e039807522fa43fa02ec9f31a3a27d2020c5bf0c9e073c2c8403d807a255403d892900fa0104194832d0646) (ReplayFast.packedGroup 6 0x32d669d86c501a61be43cb82829953230c4d993a9037a200a3cbcc9f13ee230c9469285133a32ac4d987970059327e3628ac5a856347414142fb85f639142d18ac50f91324e1d986df08da49fc7be8151029a36c2644c5f513ed31e614f83a3252931b67b28a830cd2003c6b8865513661a3417e870318da29047cc89ee98db26cc17e868710da295416c80ab161131a6a2b806e870704941c182c698bf1ce43be81c485ff0bfc534494992921ca2626cfc11ccd311650d89fd12e237444c54c2f92da25944b88c0d12d5309637c8b66982b0ebc66f4c0f8c32188c8618032981b06f45f34bf7926a0cf246acbf70b5223525fbc98f0b3e285a5f3cb5317ce3aba349c6930df244f25f2cde50cf92f8e01780dc87730ee47794bd782060f3a5c2c7351c992df64ce8ec9138d2dae3b78b6a86f30c6c24f8b3112e50cc60d5831b19260de20ffc8e3119e18b446940df81be03740ff833096db28bc509900d14392dae9ef8a20816f0ba417381b3016d2d5e75d8fab0cae19547364b55863a00bc7604b4b86021d8a59dc6030c021ca2594c00f00ce09d470e4b218e1a1ce257fca690e092b5e1b49312959332a44ef40b7871e02da562ca9d14aa3b82561c2f1047e2af63d782d4956f1c1c3944ab5941a34745084aa98e6a1ca2550d38d0a6120de7f3899c8e9b3f443a646818d0228220e7c8930d1220da05bd0bf1779009601281ce807b00f405b4a4d807a293253fc03d1829299e01e8c6894bf00f47244a5b807a2f92527c03d193d292e01e8c78882f009401e8416946b009401e8dae92bb00f45944959804a00f47744955804a00f46d24951807a00945fb40b9807a02e24a6c025007a2df24a5c03d004a3e524a4c03d004a4c0a395c03d004a1caa4a2c025007a296a401c025007a200a4a0c025007a512249ec03d004a322249cc025007a461a49ac03d266d0ab6012803d055924c601e8a66925b00f48b74929807a00946e94925804a00f49c4401f807a009400f4907807a00944834921804a00f4747402d804a00f4016491d804a00f471c4919804a00f45c24915804a00f477a4911807a009452f4103804a00f4081490d807a00948324909804a3cba482c03d26bd240e012803d24e9240601e906291fb009468f48f9804a00f465a48f5807a009491b42d5804a00f416a48d1804a00f446848f1804a00f491e48ed804a00f48d548e9807a00946db48e1804a00f467a484f807a0094427489f804a00f4692423f807a009411f489b804a3a7a42ec025007a3b7a3dac03d004a1ed21bac03d06e9214e0128ce6804700940114849807a252a423c03d1cc9135601e84d4904b00946de481f807a00946ea4819807a00946954813807a378a3e2c0251c451f0e012803d1a21002e012800a8e2300943884709804a1c223c6c03d004a352a386c0250e191c1e01287068f0f009401e8a4a8e73009401e87388e6b00f401287348e2b009401e87148e5f009401e872e80cb009401e80648e2700f43894731807a1cc2023c03d008d1cb601e872c8e1700f43854729807a1ca2382c0250e091de601e8a4e8e9b00f401289a1136e4bc446589891dea2842340c9a3131631b450d430f861e283a320ca391be10e96623843d16590d0632691fc863319fc62a8292861f28642a0830f14310c5e52a9170861f274c4c89239137d0c0667689d285bb2ab49f3408181024f2211bc5ad03f3169450b4089807a00943dc829f14a2251c1d18d35196e0eac22c8d1100ca02443c887d512860d0411b8dca807f27cc26689e2805714249ea40258056243401281f311d90096015890d007e246401285ab121216649b04029a7aa0222012c03f123200ac486802506020c5c18688f511d223c4013c8b11655009601f89190d1e00ac4868029004a21d458781f90312009c4788d79178a351c48a402785ba248401388f90d5200940148875161e21b4567802b121a2f141cb93b11229009e01388f510ea2c3c01f802b121a0c3c93e8084861f00ac4868029004a0ebc1d8800f178a0ff448a93d528dd009e014886d14aa0b7449080270c810b7601f891905ba23b418788f5060200ac4869221122a16b4347803f123216b41808029004a21d45878bc4861f23f401f89190056243440982df8a0e3fca16ec02b121a07ce2e0818787f6290a01fc02b121a2f6448082dd0dce24840c38905007e00ac48680270d4e13d42de81f3250623c49828bb911e907ce16e86e71242061c48284f50d4e00ac48680271c2a4c2c0f988f485bb2474015890d05ba24543768c5b124223c4480869d030e2414015890d004e131c27a8eab260a222447a88211c2a2284474803b2772339216ec03f0631061e01f89090df21bd4340403f805624342d88bb90056243455a802b121a16c401f891d1d1a241448088f5004e1b9c49086a7030e13d40f9d30511e100fe480803f05de07cc47891030f5a220440588fc83e700ac81e890c830f00fc19488ed005624349d2891505160bbc0148025004e0e7416e87b1161e383c0f9403f8056387c486402b830e00fc01585990d2500ae0c3803f005200ac18785490a82244448482df0b0e18643a689210c462dac48a430f805200948c6883b0f060b7c48483a5061e0e948c6883b0f66061c3bc82ef0646440a3bcc187007e1a5a1d2c187007e23c47b0818711e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d942d88c0d032349ec50d402180424a3417d4021832234ec376802105f63c24670877f0d22286c34f84808f9f37a46d9419198ba28443488a1b1452166c01084030efe2b8c4bc928d0d320cac0c8477f8042100c34c832522791c6e3848e128d230bec2c8d30b17b21bb49468fe28b0b193c2c885838bd60f5e139934880934a0c34c8049178500862e485cf202e00842ea89930b9e28a41458583138216f450d85c9142215042cc8403140a06441eb9405271e279c30c8719150220d42b0818915b636321ebc9c105f206f42988bed18c106464c989c105f228a41458a1b037a28442a08a0511be26ac8588297150248040c886250f021dfc587902916c62a7452a87cf14fa0aec2c28efb172e181c1b483d70116240217dc403227900862ea89930b06270417c85cf14520a2c2de8a1b037a1724508859908062814348871b15ca25e480880210c32195c17d9145289d008636f8ffb071e0084630471b932628a414589c1143615044d590b1211e2a0430c8ffa85932e245d682c90e36048c1d98bd116260784560911897133c0ca2f8b778302078238dcbad0592048c82e91fb279a0e2a2c1c5830b9e45022c1c71b0d22160c0378b770daa1b5c32a8c4d05cd2dde2ea85c9080633ac60493fa8b07173c51485bd143617542e48599080628142c186190c4a189c5bb940513a92dde4c989ab060a2844858828b066e0d544418d5d0f4a2d8c1ca8b0f0f961cd40fe8d511c95160e2ea899313560c142e48a1121621c6c34885cf14520a2c2de8a1b0b32100c50288df0c12160c2988d5d06aa220c1ca83930f4a2d8c42c87cb0cea0f540af87c48b070a2c2a090a717a200ec0d992010f021dfc09c8b5f153a215c2b18583191619d238dc5cf0b92314438d4ae388064eca55fc7350c1a1ca2522c78b0f0d046608c8ac0927b0d4c1ad8bb70a620ecc5bc8cdd162523e604c809f156d237617e89bc8df3344c68289d6861b0c3437c44838ba6120c209447d8e621e621fcc3f908f91be62d5819315c509360a0814901c5083e106824d041d02e64fc839d01a627d418985150df21bdc4f9828b11de21d4436887910b22b3c52a871f07a604c405c862b0c5223a205cc31305160e740868e7317963b74219844b0171229631190f88df314544fc839d01a627d418989f70df63d9437c89ef037a1694347886d159e295459791891dfa04ec47446f993f20e7406989f506261be44498ef7168e267434780850b3201bc8f188a48df327e49d78cd48b8702fc93e831d165612647ef82c511ba069408b4565817e174c667932b148a059c1fb800e89d3174c76841cf99663d92069c5c313da13a44f98b7700ba23e44fb86e70d7a0d4c27489f30df22614145805d080623e44fb86e71a8a2a5c2b289ef01a62674296853110d2346a069c5c313da017447c89f70dce100c6a28a970aca27bc2a0835309d227cc0e786f9130a064c49e89b31a4e034a49ec30505160a5c5408b65071e303a47ccc9f09d3317402e41cf8b861be498089f300ba26144f686ed0b3e2f644f7405d839e27ac5c4805d039e27ac2e189ed0c0a2afc4fb405d86a613a429881cf13d61be44c285c313da1a3447c89b3184a017449e8e96984b073c4f585c313da27dc3028b899b9227ca47cc35311f213a4019941b0a62073c4f586f9130a170c4f6868d00ba4fa4145896b06220f3449ec7cd0f46220c75c899c91f313a41c389f7039e27ac2e189ed184a4e02274c1cf13d6372447c84e8822f0b1c1628f03069e017c08b80fc91f3073c9c689ea917b00cc7b2938d1a09073e0e789d88f2f18a43c347498e6a24c20e7c0330d1a1d2402e85c30df21e5c4d989ed130a073c34f8d050a5a26740c9828b221e3e144f783531b1e194c67b41cf80661a343a4805d0f2e26cc37c8985039e14b429882f91b0a4c2c63c41cf80661a343a4805d0df21e5c4d98985133a0a5c17993a924f6073a3a4c03313ee3d9428a938f0f2e26cc2e189ed0df2261446193a912820be44ce84e9117a27bc2a0859f0c22307c41c860f0c5a18d449e89f111f20d4c1ad836f11262244298872d0ffa1ebc3e3814b0e923e4449080c5014212423cbc79713ee36142e189ed064a1a6430285cf13e51e5e28a87970a5a2e2c6c247979b0a3474346805d00661be42e189ed1c2a0c945c485f3214e27c237cc9d90df24a344b544e993e6170c27446f98df21e5a654cf690d951be62e189ed1186027424e89eb0baa100c746803313ee00b44d9906f0df24e0264fd3830b8716c4019840313d6170c4ce8f0928751e5e59a899c8b8716c4019840313d627646c28c070b861a7c155840e8b8734ec2d880330b8626cc14b82f10dce27dc1b58403271e2bf40c48cc51525170e2d88033080627ac6f4943a8b63230c3628c9f1eca27dc3cb8985196a16c44f985c319da32a49d2899d19ea385c4d94cf59dee200c36581b30c323d42654c5b113e6170c65a8797130a327c4fb89ef247e1a644ce8325195133b670b93a88b6316c46e78cec8b63327c65a89f71186186431189ef0b624e542c88e17133a06cc4d993a9100533b664f86c5196a1e5c7b28ced1bd2073a676ccb50f2e261464f89f70d8a3d942d893951c2e26744d993a925f5339e3858022998b1a442b44cbd863e2a4a0e7c9ef0c4626142d189b3275206f494a81cf0d95) (q (ReplayFast.packedGroup 6 0x1a840b684d70b922a4c177856f240e17444428b248ba31e8c69f8ecc8adf172406986a1180e103c6d5829706d64aca1ecc16d01a60b2422f856f0b22174435084d71412232c4db92f107b20bc4986849d110a21fc44580990f5e1d943df871f0a961534384870d0e9e1d6c2ea84bb0d0204b41cd8fe08d0302cc5d182f28bab1d3c27984f70f0e02cc72d45d182da181461c459198ba041a2b7c1071342181462e89a68ab3103c79c445f951a041c164845f0076125e2de8bd907f61bb4a01445f8b22041a217c6ed16090b261648107085e125c8a2442f820e3fcc16443c58c9e401c192d43300dd0b260838c5d020e0c941e286b116b610bc18f8b6712360b24917806e885f034c0b684d707b2222c38f8c3911f60dac302887287b31a8435b8b251e22416a192c1071a4e0c9434c80bf078a4a340a190a718de038420385110daa12621e2cde9078a05b41ec849d19564b3420790ec87b3041c18f816a878b49e408342ff8dda324c9ae4107820e1ac4838816d05fe041c1e2849d1c52258a1e2c16d09ae00cc06984f51e3e14c43588f6509ea135c3588eab06d6221443f8c030ffa2b3c3df86cd2126236425b84bb1dae0e3c22980e719a21cd43c38e7b0fb61d643eb805b05e6040424880f507b210bc14e83e91c9e109217fc2ff020e1ac41e286ff1a4d0f160b686b105062a8a17fcb5b020d0bce046810501e907de07b87590f0d045e1958116820f05b417f845f05e6173c334803301a613d43588f6503ee154c54982ef078a48fc0838ce12269041e27a84d7112622443d788810fa6306c25b84bb048a10c408385d109ea0dac1ce88b312fa268c53485590ade1cb22e8cb25132d0f160b68c190d6207dc54982ff02da117c179866905de00cc06984f51eca135c1e28f1f0a610f162a984f509ae0f1444888810fa6306c25b84bb093a0914218810711562584533872d185e15be2108024878b44d417dd28b00dd07de0b682ff08be07dc91d816d05fe117c0fb8bef02da0bfc22f81f70066034c27a854105f60f14108853116a622440a18881278a052a1e2c16d05fe117c0fb8c1885f705b401980d305f6370a0fbc2f30b9e00cc06984f50d623d9426b923f0d021d340fb856f0c6e18d41e28017116e4c3445943c58a82135c27a81f7078a1b348ca836b183622143b2829712fe167c4a843c589ea135c44888810fa6306c30784bb048a0d4c0738107069646fc38583c502521e1a2b7c4f50d9222443e98143096e1054294cc4700dd0bce01980d30d620a0c54f90011e920a5c6e380711bd60bcc6068e2088bf117c2de936088bf16f435883fb279636240a142ff82da0bfc3588f6509ae117c294889088bf07cc0b6803301a613d417f86b1196200cc96382fa85ff4a340b68b351b850bee26b8eab08be30620b6c2ff133e0bec5358e6102da301c53a930d16b626d20b6c2ff05f605b4500840f20610bfe57582fb949205b62e78af90d6205b42e889870d320c7c4cf832514ea25b40698e61101622143fe87a309222f6c1f08189032615bc4fd416d936a0bec14f85310b9e1a640b6899f0652261c57c8a9113fa00cc17f89fb1e3a0b3c41c42ff8b9e05b49fe899e85f7173c57c816d133e2a44730869906523ddc4c389fd247e25b401989b5073a0bbc5358be905fe36ec3d688810faa479c2a089fb03234fc4037416d8b9e2be401989b5073a1a641778a6b118e0aac0168297100629d4946927b1eed04765e9895880bb008437a8ad91d1a175402e8ae527d234742018033106e100c0198d1d016a2a8202ec02100ba48d474685d50dea1a5c201811d0065017637a86971d1a175475c832e804301740b68aa7032228140108e1a83234ecc4bc8021146201740b68a9113563d9417d8d8b1c2a4c6c9b689c082db01746e48a0513ce05b424e928d12f105b60c882ab0042281470d89e705f6284450d85411eca28c481f816d0eca12745ea889312f2288c3668e37250d05b60b6819180ba173c4d5923f0d2505b602e85cf227a0a5c70c405d93ce0bec5088021146228a40c88a052796286c0b686f31626166c02e938f1126264c54f90b110561fb46f34b13966a26ac5ad89c1052e00840c88a051eca0bec5088a1b02da1504686419196262d6c5898b35135600847b282fb142228c44e09287052e0bc40c885411a1a4bda589c02114523d9417d8a1113262a7c95889ab1626270417982971712286c89885410e412e264e080211eca28c4943927a962751740108a9f13560bec50890b114524ac44c989e700ba14547b28a3111be286c8988ae316be39a49938af58c12181c1f188f912492b8e2a0883510aa224438e91910d9213fc39a828b0fe6343a552cde7091e2492540c6090e15240646c90930f0d226e3c386070e151f3e3e78162837318ac0dc8be88fef226c2b147cf8e5e1db2348c477008e1fda2d8c08d09751206383893085f7008417d85c90d320bbc2a98a3111be279c7b2828303d2301c191832913824a1c4d582970b621a4426784cb09021f243cf807915ea1cb43ba81990eff05c403746918b921a6417d802105060c8c19489ab13ce301c4bc809d1eca12043fc879f0922352457a448194624a1c56792f70d96356c50d42fb8b922a9450287cf0b922a9401089c1250e1a4c78489ab052e4a344c98021146228142e4869905de) (ReplayFast.packedGroup 6 0x158c417883115be1e0c24881fd013e00dc3038a810e490f962d4819305160f8c1f28af50f021f2c0fe80370e461c9c383916501321e9c304872d277a057c1b4873a836f064c14d81b724022fe43c04591936226cc050805d27ca270468e89bd065a25fc145832b132e0bbc45b89c3273e035c4db81930b5217b42c8878d06ce0da43d282bb091e26c405089c11a3a0cb402e82ef0656270c9cf80d7136e291c2a389b327ca26f44bf828b132e064c2f685910f1a0d4c80185a9128a158a523c2ef0656265c4e1832d12fe26c405089c11a3a01749cf80d7136e064c2c888b727ca26cc4de85a9051617b43c6836706d21e9415d835322ca400c49089450c0e158c2a288f8928b26cc4e186a71362028402e939f27ca209c3df887d89761ffe07386bf00dd1e968b2829b0566248424887ff1d951e364cb897f136202844e08d1d01ae26dc0c991651386400c35389bd00ba26d443e82bf05361e349dd928b0b7a0fec7b5478d8b52064c44988911cbe1f4c3038609128916464d880a100ba0cb44bf82ef13821e7c56785908bdb265c4d78dad18a646022c8c9b3136a1b1468e89bd27761e9458785bd03d2035c4db8d6d2401114e3538b25148e0dac71882bf097612dc601810508a61642232c6ab0eca1e321a1c3b7076a003c3258a7908ca17b41a186bc95133cd462b90c894eb0dec5da485f9a8e16bc0d68fd2901f1a84407885e8733070c1cc82d694d729ac26884cd117e1c2a535c8c313b2137c3854a5f90f21c7c4368a55073604b41e74a4b8cda2534097c3cd025e0f520b9c60d0b021cb40b98a88839f1ac47b28ce30de218fc0e7495b95121cb24a8c0d313ea127c4ec491ba0b218f482046b38e720a8c3a880b284cf0c4c2d281bd0d1e295c77e4015862623bc14588790e3e51cc189828b11de21e438f861f0b5a21d442c860b161e005465682670c1a39cc38586b30fea112c23b46b386260a2c47788790e3e21d442c85ad0c3e099c35a83d502ae1acc73986b1186a4f64238938f09823be230fc36f21e5099e2d6831311de21d4305828b161e005443c871f04ce04bc35a83d488f349f44cd4015802a00640fe426784ce0e3c55f86b1271e1894314861f1a524f6423c8507200d23ee0b183d490e70bf414b886f16c60ae443c871f10da295403c91cd19a61cb40458d5e906f0bf41ce874d0a2e2d023a6c8990e3e37da3a5c03f00b904e64ef80a114361b9c062874b1412285c5728e9b1a4e1a5c4c588d513720bbc09c87cd0516277c0508a1b0dce100c2f98a150d7a35141a98c71079a3fec68c944e8273268c14b898b1412064c46781390f46181c0a38d9714951d2ea038a1b0142277a37acf9703531b040d485688d2721b452a8acf10de3c2c0da80888b233aac43f87bf0d3a1b341d0836b12021d6425d82f31c5a0a7407a403f8142277c2c8803f0d251bce4d891490b970e74401403f807e02842e5936f13c5172e2018669050500fe05084030066172c9b7803f0c461bcc65589b08de7028434e82ab0d620e743658871241d1a4e05086b10ba91a0646c894f0e69164605086b10b22154c2eacdc9190d164620180331d5621fc56780a113be1a744ee936f13c60a0c3118cab0d960e744d8456f81160b62244c00f0a0a4efa164c1670176038a0c8c46b1a05028606986b10142100c164936f07b20a0c5ad84890b9213342b790fb0bea06448a3456f8142100c01986b11eca0b242e4936f05062d6c1ec84cd251a15bc2448591073a028420182c926de0a0c94680330d623d945ad83d90b9213342b788850f461ff44b285d1813a4b5a2c8c87f159e22143d186cb0c4607cc4dc897106d6302a2b7d1950ade21fc56786cb03e637122b7d0fb0322406a1eccb35153d0b260508dc90d6202840b680d3099a100c01982c91e923aac1b588850f462d6c94692df2001078e0f181e504f633aa164c1430d6202840b682c90b7a0fec5dc869916de164c197865123c630aa164c6b1014205b406984cd08063d9401985151e923aac44287a3059201c44ba8a0d131e064c5ed42c99d5621fc567888710b237ac14586050a5e282491483a1073e168c4a787350cea182c726416d88062cd46e48a9e814305b42c880a1187107ee59a810780de08ac91392a681430f64575816d01a6041c1ec80a1166a0b240fd445f8036005c24841fb89ae1a8435b888b0e3e146c30289b721a2262417c83d4820f1814164845f07b21644050835b0a620d4c5758b3502da26dc4c482f915d626dc5048b35131206f42d190d1093a14644b7810706560b1433a8189248d02860b6849d014103ce05386be814303cc302896f014217242fa819112e503ce30280f2820f1864a02876e81e703cc1ec923f0b320cac57280a1020e117c16480d302da4a340fd83531aca0b147818349069e1b649478ac115c107ee4db8a09131206f417c90d111960cdc35084d70d6e221443f888b0ffa04e43df871f03f612ec3068037277a297a079cf0907b102860b6859107b20aac22f82c901a61a8426b8531093a1814306860b0ade48fc0508f0923ed0286442887f10561ff43df8b87096e12ec4ad80f30e261cb43a587dd014234bc248456f92ca25c459a835b1a4225822acce9112c10f6608383d924f215bc1ec89a70ba2301c2ac45d182da370c2b7c3d9020e49e41ec82c901a6))) (q (ReplayFast.packedGroup 6 0x30d42d685a513e600ac4f7403181a627d40a8861909e200c44e393e32836224c44c8b470e3e01a44fb85a90d1e0d6c1e682810ce22d844f940698062271c07b899d0d8a0544034822d24de401427640698c32034c4fa84f100624f8c4498b4717c2271c07b899d13da01a44d98fcb063627bc2ce91a880d3034c4fa80f7133a422493793e08063034c4fa81510c3213c401889b327520bf43688893168e05d42cc806903ee27dc7ac8a7913da18f449141f78b3213c430c80d313ea1b4444c871f11262d1c3d181f713de18f417593e080d3054401889b309e218649d486d111262d1c0ba859911321c7c3d1846d00d23a0c4fb93ab05d7034c4fa857105fa230c2a981af15da26720d7c36b10060a5c842417581a642244fa40698d8a13b4333827116c100c606989f50d8a11b430c84f1035e3d8c2d486c9186a224c5a38175006201a44f786670b3a27b47a9806e80d3075403493d482eb07dc0ba89ee83ef16a406989f5148227cc3219470835f0544741403181a627d4276803127c1054606989f50daa149c17586f91eca054418480cd1339054636a82eb1eca1bdc4f989f9272e1be4343846d0c3213c453c886f10da2d8c5678f67136608740fb8665001e26140a6815116ea2c9c88c81af05da0d4c4ce858b056e15a40c989ec94f327cc06989f50d1e23bc2cc93e1130a192664186f485d71b544fc861909e21b244498b4705d6034c4fa86f713ee16a434794710c9227bc2d2898513b2127c4b581e705a70b4c4ce42eb8c32034c4fa86d513f213c43648893168e51c413d8a5b211230d44d982ef062a0bac05f896a84fb09f49324a5b93e6034c4fa85ad0b42261455789ee948f25444b547799a6a3b640568778947f0a5c65b41d393de074c4c249eb8c162aa2491c59d13dd223e307870a8b53034c4fa83150b5225aa407c0d31c0227aa3c4c5410e3a1caa356c4e313f11a8e28587028cb7168498f4339864e173499d4261837a296a12ac34906a20dfc560421d84ee09ec5d2834902320bb20fbc6190cd213c423686c922b605d43328277174a3fbc08c834882eb11b40ea865327f20bb2081c6eb1ad232cc46286e10cb6142a07bc33703ee21bc00189f701ee0e3ca0d89f91f56040c07b839113660984081833701ee506c4fc8391136605d406989f50b5a223c4c2417583ee21bc12a89eb02ea03dc1c889b3066e506c4fc8393072a034c4fa8b63169a0c2414c8355057221e438f887510b21ee408188c307aa042c0b08339130a051c3e28675043a1b6c4f7421d8532051c18483550572186c52587470f16126c10e433987aa05844b5810b0aa6230c0f48a3f13de090c3e2867514961d643b991c084ab03dc1c889b303ee21bc5b1825519f10986145898504ab27ac06989f5094208e44b5417581ee034c4fa81f710de000c4fb8337283627e41c889b31f4a35a46c089ea81ef034c4fa81f710de2d8c5a6818906120a641aa82b910f21c7c3dc8103079e0f3469c898502ea0a1435680f7163627b207bc10b06aa0a6446182551ab20ce4095808d01ee1d5c498425591861e24498417586aa034c4fa830903ee21e438f83cf053221bc5b182b90216040c69c8079169a1ee419d907b02ea04ac04689230f1d07de08180d313ea0c247c588ef03e327bc0f989848207034c4fa86a313f20cdc37c941b03e230841aa83091c0a2cbc0fb8103079d07de1aa82990f9a1f2c3d187b905720cec83d8261026e023408281f68207034c4fa86a313f20cdca0d86f903e22cbc61083550612239440781030f960f3412d895882070d5414c8b630f720ae419d907b019e098408141f186aa0a641848893112222643d18b470f721c7c5a682b90d1e0cec83d83cf00f20f340f8810b04aa04ac0468b428d471a8c407850713d525162d289ee8d4727cc3518157101e27ac3788af08d47034c4fa86a313b2127c24d896b13d6242e3788ff08d47034c4fa83090d461a3c4d98b930f96000c4fb86e9187e27bc2ce927113d91a8e437887900061c7c4fb8b930d4626ca447c66901a627d42d093e113de28fc418c9d9105f127c4b5480f81a638023d2c6e926a64514351cb6914f20ee20e7c1cf12150b4e35880d313ea230c3478599007207cc4f785a10b3a27cc4f68487199e11a41fb82d313f21a8c007932b13661e3655e8a348d47142405e81670a6e037409284ee85a7121c3788507279e2bc40b3800e83cf034c4fa85a90d1e16642f682d3130a00e40f9832713de079c2ce89ec85a7034c4fa868f010e23bc2d289ed13e60b4c4f745ed81a627d405f8b2b24fa0c745988b09130a019c2d291e313dd16a606989f505de0c4c17e8985166226ca2c8c35b0d46034c4fa85ad0626005458143e5a49a36e490c80a121790cb67cf850a84cb15045c0826518bd07b6268880e836f26c4050805d136a30640db8697065a26dc4d880a1138234744de805d136a22dc37389c307ca26e484586230a8226cc9f2939f0d4e4eec94688931122225444c897f10561ff45f087ed0fa6216438f828b1c7a17cc2b1849116fe219c25d84b70c0e19d4304808d03da11241ed93bd0fdd0f960db888e865b2a4c0dbc9b1014227042c886e7036e34ec4db41b7936202844e08d1d137a0cb44bf85a90656265c0c985910dce01749f2828b05de26d406288b717b226e42a081b707ca) (q (ReplayFast.packedGroup 6 0xc4c477887510da29bc52a80151366047405c89ef044627e49d488a48447047405c81e7002a034c4fa898506260544477887514de26cc4f7906b13e2078c17589f70c0a4b6c4f6411d802a26cc06989f503ce2614189815111de21e438f89c7023a164474b89f706a62b5205cc0151366054405c89f1044627e464482eb86f62b52111c9f1039e034c4fa81510cd2312c5ee40b9802a26cc0f38985039e034c4fa802b044627dc5ab8e8313f202e4037928915a1088e0a8860513da01bc953822b172a162c2f5401581a627d40f3898506260544477886f110200ac11189f70b2200544e385f513e20b4c1e2827d1eca2f22169c0d313ea27640a88985062623bc00a85f513e216444e3887514de073c01588c313de0b4c4fc8fbd0c3250d474482eb03660d4c2c0868516050bae1d98c8f19010b4e18988ef10da2b3c43a885910de220434e860d0c46182c39f86cb0d92459c6738e728447079c4c2802b119204741bd85c3044627b406684e7040a06b4664427d80de076c1158aad22f9088e0f38985119204741bd81510be6088c4f8937b22f904764e380d313ea0c4c0a888ef10f21c7c4368acf051614544fc86f92836047447283d283cf09f40d5883302a207cc4f781e7119201a44fc427d83ce07cc4f781cf01a627d40a889ed04fa271c2f989f105a626cc844886d159e360c46489f885a7054406989f5047235a44b589f90df20c54a0d8b5c84fb079c0d38bb1044705442f980cd13e207c61118204834f069ca0541e782a227dc58e8916839f054406989f50b5a16840f8415193e6034c0f389b302a227644fa89f90de23fc4417415193e605440e785a901a6079c4d9851513ea09f44f882d30d1e21d44368a6f159e51a44f7854923123a1c648871d074223a2169c1e7136627cc169946913dd0b4e06989f50b4a261406981e7136627644fa8239105d09f617589ed02a216a406989f303ce26cc4fa89d9075a27bc13e8885168e127c347896b0b4a17b4169898484fb27cc0f389b301a627644fa827d0aca20ba13ec1e71366034c4fa81510b5227cc17589ed075a27bc4c285a50d1e09f40e7886d159e462443a8a6f0a2a12141c783a1280a18640ca86c911d20304460892e890b034c4fa81510b5227cc0f389b305d627b41d689ef0b4a1a3c13e81cf10da2b3c16786ca84fb21e438f886d159e27cc0a881cf13b21cfc2d489c728360d6c13e43ad8c7a16bc9ed934b123612149da42eb85d626742d480d313e6079c4d989d9005627d424f896b165602fca3481b30932354c4f742eb8b52034c4f981e71366276401589f501ee271c24f896b017e51a40378b09093227bc8ae83ef1b9905460a889f684ab121c9df415182a227ca0f3c9f304aa079c4ce427d879e0f3435b8edd14d6214a0f3c0d313ea276424f896b090e079c437888124de27dc13e89f90d5a1bc49d18c49138d09f693789f7039e276406989f5093e25ac0f388790e3e21b452a8acf05fa14541ce8cd5168218646df89ef23122564472813b07a6099c77e8281130a06cc1938c7284ab27cc07b89c704aa3e4c4fb425581ee271c06989f513e600ac46186ad073a28d43c687af13de074e1d68b9882eb1dcc0cc41519f26271c07b817480d3034c4fa89b305fa29044368a55159e196a018c31d164e029c454402b89e251c428485070a0a27e401589f3006221b45678e05177e271ca2089f0806327cc2d480d313ea1a3c4778a4103a6296a015c15113ee16a406989f50a0e27e47b1802b09e201a42cc803113664ea45a0889311322d1c38f825506d626740f3883084ab0f3414081dd8cf614ac33e403182a227dc2d480d313ea141c4fc803109e2145446181dd138e506c70280f706b63c7c44c899d086e1c7c93e83cf1dba25ac24f815d1025077603494710062095406989f51fde0bb44c281dd128909562829471006209f2034c1510b52141c4fc850528e200c427880692752506c12a827d84ea08940374275a2fa046608c835084ab141c4fc81510b5200c4a3884f100d24ea40fbc2ed03a3075c0374175a4de26720a8c15102ea267407b8f93138d05d6937815181a627d428389f928e200c427889f302a2271c70280f7112626743d78b4702ea26cc17e8c630366296c347417581a627d46ed927d130a45e4477415193e6034c4fa850713f251c401884f102a226cc0ba8a5b05ca0bb41778255045227c4625912482eb0cdc06989f50366077413981d113de3b245be86230b423e2c6838c3510ea1a1458b4151866e034c4fa850713f251c401882fd073a05440d9827316fa2a6c3d9887914f1054628389f928e200ac2788a5b02ea21b45678f6703ee08a46254031805613c406989f528e209e413a81510a0e27e452d803113660bf461e81f79ece17ac62541518a0e13c4a3881510b3209bc0158ea082a3034c4fa89f9071e00c44d983bf05fa3e4c034c0d313ea3d8c616403181a627d413c83af138e03dc702899d11262cac5a3896b062a1a3a015c46d04fa054401589f90a16193432b89f313e232244648e83133a03dc4e3402b82a2186427880d313ea00c44c28313005601a44f985ad0d8a30d474186f880d3261401580d313ea0c4c362861909e201a461a8f930df101a64c280d313ea16642d585a513da27bc2438d4724964b02015c0d313ea0c4c30c84f11ec6) (ReplayFast.packedGroup 6 0xfc34f8033189e0e7479e92dd22c1041ea158a9305de041c00a803f000a1a7c10e81b7065e14b40b68021271e028445f89e113be260c4ed85f513c632e4019921b27d650b460686031806224415082a306de071e3e98407096d041e0838c07000a08740db868d1e12035c010938f014222fc4f0898313360a5c48a85f5083232e44f14107980e100c9b7843e81af3474020d40701ad00fe083803f01420102083c03f0142008468e8107043a06dc01980050a5a005419b868d038e130c27a800105063cf20e3c03f0142008468e805d08ce041c00280d72045041e019942b0b7e00fc0508021000a347402e8a6101420084296821d036e005419b868d098613d424e800110e2258a01fc005007e008468e89e3020e071ca158c8c838f0a0c8104107807e01065b98020807f00144f0803f20fa16dc32286ed038e19e201fc6b1000a278400a869f043a06dc019803f13b64e3c5a985f51122278c4408a91164a266a01fc005007e4dbc0a1403f999600160028041007e372402e80a1080600cc45e938d043a06dc1ce8e1f05de0f644cd829724f500fe01f80050082100c9b78282807f0104002805d01424a1401f408b87ae17c2020c00500ba02849c685d4800b001410180210142041c65c89e3043a01040fd8c7e8083041c3279404800b080c01080a1020e32e44f189db117e0054350938f043a06dc19b868d13360a5c592836b05e24c34442887f1112222c57e87af0f7e208438f804113be0e6408b830d09e61ce43c387750eb20bcc0028765097a05dc1ee870c800b1ebc17882970d42001404587651df615040de860d03310c362d883a5061a33940b0847508e60d9a186c30d01450e9608284ba861b1d1c40284a48297266c178925915ae023c66980a31eba02ca08bc12d07363332020c189008244ec60b89dc820f080c01080a1271e0054350821d036e00cc9f58b4111222204592899b0d6e0d4c1868c5b020e308c08b814a820f08748158106861b008405086ff13c6181469d89dc8407080c03740018d4e0a5c1788b41260a518c5f58893112200040be87a30fa612ec25b809102660f74386875b05e60c3407a4203845614b468e8015043a06dc59683a5188e33ac9bd86bb087610e430c86e700661a9c23684f5133e0a5c1ce82f124f62fa46778f7704062d62236c01504560e9435d86e700661a9c623841526f633ac68e928b11221f4c25f80e72232364c7ec86ef16a21992230c46d08c214da2c5d43514e511e60a1802088a7049c1c64119830a046464e442f9a3a409a17fc0211a3a235455a8a090b46262210ec21d0042028417f816d133651743a542ff843a008417f803316b602844c18015271e4fac217899b060a3aac43f888b159e1efc38f84530b16062489d89e31a7a2772217c21d20e20bfe10e802101422d6c20183b3271e0bfc4f1842f11161c7c2c5899b08f224f4984458b8142276c302836b13ba37a486f442f814200543508b250d6e24f44cd42ff876610bc17f453f8142301201fc03f1335119e32f89e2843b14b45ad821d081e14fc5b984668a7f2b1410ec6b100ba14b468e8b5b002a517410e869f0ede313c233803314c213d403781712042130c29f86c91126224444c87fd17c21d943e9871f08be30e425d84b70126162c46a8b83089e0f6c38d458b9342282c4c490d1060a17e49de8406843b517468e8c6900de08ac675915d074a08745ce86648adf253c480453f814201744fe8a15093a25c46f480a1004234747e2452b853203c43b292168a1b056c1d083ce890b005c00c82be88cf347437388c486cf234417883d525360d9c55444578a62274a20cc033145d101e2108419156d0f168ab85ef0bd643fc233917c861b0da415c411183260c3415b811112610ed620380dc875b0ba477f8ec086871b2c3a68ed485d707a42d28335234e2ea2047c08f0add0b4e18e88cd0a1a3eda044cb2f053e022400287c2851349f41dc80bf0a1e2b82111c5b308ae355a0e7c0ab175d05463748a88823b18fc37483430dbd040e0ad8b9701ef19cc29140df853a1c32069c5810b0e152c1f940b98e5e2052034c5f70e5100ae1d4853e802b203c03480b90db600544ce80f7138e01a401580b900de034c4fb86eb1f562dc482b40d3817201a406989f502a200544ce80f7138e00ac03789b3052e073c184868f10da29544378b630bea3b344f88189200e2e448e440b981a627d40a88015133a03dc4e38069039e0c24347886d14aa21bc5b18669005602e44d9895112d6040c4fb85f517563b344f88097031204743729435017a059c06f81e7a39201ba08ec9d9002a267405c89b301a627d418481cf02a21a3c4378b63005619a407b89c710da2954034810313ee2eac04c860513da3b3414b89ef10f21c7c1c783b5076e0a2457f8c6d1d89040e5ab8fab1d7647fc1c78a8b10b62e6205cc06902a200544ce80f7138e19a41d9810313ee0b4c11c8a4680d301a405c89ee80d301a44d980d313ea27640158b51017e20ba05cc0d313ea00ac0e78151002a267407b89c713b20c24347887514de01a44d989f90c4620bc05f806f161212648ae83ef167a0bb2034c9f902a20b3405c898503e601a44f740b98056034c4fa8015133a0c244fc839d039e0544347886d14aa0a5c16c80ab1a162d444f7401581a627d40a881e7130a)))) (q (q (ReplayFast.packedGroup 6 0x402c9914041808201ba03fc3b31d6601c600286df0d461b9202ec0051d621a8c80340538e2a2142024c68705fa2962020cceb010100ce01c85d3090e142c29e85350826048422184ee80430a7c7408bae8027151c20b4005804200cc00a805d009206dc002853107221abc009804100fe028426389e3133614bc4c14021800a14c401980150d5e1b14020804918a606dc03f87370042028487b84c7158e221444587a30f5e1c7c869899b05e20ae408b814a806701240028dad00a6010429880eb251a00cc03883e5158a3672019c0490082014c0028531036e00cc075928d249a1aa46d68c5324f501c6009800500a6010481c8049006614c43548dad18a601fc00a84f5160e226438f8e070c46150479240498082014c002853116b603ac02480a100bb0084020805c8093004c020800513c62d6c84c804924b61b9c2e48c511919012602080130042329c2078c7c8027347401080a1008201fc02980050a621a344cd938f16220a6400a88850f464edc20c86ed0092031c4b4830724f2004c74940498dda347401080a1000a14c493c869b23d62772020c0410656389c020804906562a4c57280d7189e01fc02980050a62005403880a100421b9c01984f504220872038c04106562a4c06b8c8d00e101060a78b35197a010468e80c68083053c02080d10029053e0a780491412035c23c804901ae10ba0a7c04901ae313c34f807f000a14c400a81fb0142130c0108d1d0ede05b418f8b5b075a0bfc0d881711dfe399c1c7814f23c21a641e1803304a613d48408f25112622441538c2910561f4c5c384bb096e03c41ed844f164105b659a816d002907ee117831f01ae27844ee81fb1a3a407a117cb3502db012406b822f131226346b98d1d18ba05b2117c1b7000a14c41c8891f000a14c40db829f01ae012403f8a690f5a1ec44408a6f045e368c010422f989e1ac468e876f05fe1c6206bc04900fe001429880d7045e031c68e830d0506277c4b489e321a62cd44c190a523dd0a0e186804901ae08bc14181b7000a14c400a86af00fe127459a897112de49144b085410a650c3606b822f05de2d6448f40c78042031c05092ba850700142e48152845f035c024831f03f600145ac8a9323c20eb40608a53036107ee02980050a6200849c780a106b62c44445871f16b21a642e7930882db00146d68a9900a600cc0108531036e0a7c48f807f002a13d46228cdb0e1e156209cd3692869035e06b832b1c4e2a4c0388ae50dce00840508c7e81af3c2494680050a6200cc35480530656012403f8b8b050606dc6d68071053e005427a8cdb11221ee43e98139098612dc20a80d70bdd04e677289de81af084c7818b9f06750346010807f098e247c0db8053000a14c473585591e0a2c42063c0210142014c002853121a636e2024c053261616f4117804880ff014c03f816d018e280406880210c0a495c20789fa81a303440fd816d01ae031403f832f00a6031c50089870d1a0014298899f13fa04e420c86e718a234ec53040d182da035c062807f00a6267c4c380c71402001429880d1006635ac3e687a317f903460fd816d01ae031403f86db065d01fe00281fb063e014c99e816d130e031c500828b01ae0c4418689fd22e2168c3d887af161e1f3403f80d107a50c36346830d083207ec02980d7018a05b401d831f092d0c36002853103f60c7c0db829f00a64cf40b68987018e280406b83110d520c3400285310d520a7c4c3831124f50c364fe8f7725d5031e0298d1d018e0082117cd1d186507ee54980050a62014c0fd8033072e1aa406b816d130e0c4446389fb045e27f42cf8c1f050628046b7828b1842224c44a889917c2216438f88670cea0f4c08689310892056439a428380a63474600422f80a627ec002853103f600cc1cb80d702da261c188822f236e267c1aa819316ca0a2c7088a00845f035c062928283f7014c34b86ed0dce38d20b6cb5902da0084a1780d7018a0ca4002805302da00845fe879f1a3a28044cf8323036e22b401940d781ae07ec68e805312da00142988c971d3650ac4fe86e713f61be401985411ade30844498765053e46dc10ecb8b036d035e0fd80d700ba014c06b800528cd035e029896d2616035a101c7cd112604341e98b2f11b21f3a06bc1fb01ae014c00281fb1a3a4b344fe896d15ca1b9c5c59230827304e46b541fb804205b602980c78142276a02ec6e700a60014a12405380ba02840b680531336017405086b11d6e4a14643405382da017405088bf0e9637244f1805312d2301c63f405380ba001429884030066014c3e587ad06b60e5c18383cf018e22840db40c7860e34d4063802c82db017405080050a62260c0b6899b080600cc02987cb1ad6278c553874a82db0174358816c8273188c87a413583ae51c2083c183045d00fe522821a800b0014083820303f6041c01f8005043a04d4201805d00664ab40509112826b00140fd8107007e1a7c10e813920420284010852d065e04d434b86e7050504e60028071027214fc010413983f6087401f80050d3e14b409a81070d620bfc038876f189e06dc14181391e7a0a5c3908e428507005401f81fb020e14b40028c4f0d3e08740db8033101a13d4a3141fb83f6041c0029021020e0014101cd1d08f107ee0508021020e50bc10e81b7014200840028d1d0a5a) (q (ReplayFast.packedGroup 6 0xf1a387c29924b91c0e2dc8cd8886710cc33a46a181a2050a13ccb2b04f249f200dc01b15e9004e07880128213167c084403d8d4200f2380c5c927391bfe358801d19751ade358801d0d6d1bf6358801d164905ce00c81728b37166c3f6469d890a207a1a1c69d06851bee1ce8ac2821300240844011864e0042168ca9d05a1045e343811685ef0bdc51f41b9875206e237cc68915fd1bbe3528954803f006c00f46ed9f4a43ba0b6c16d08ad15be353856e8d031a9c34046e7a68a0ca236cd343063d1b567b982748b7716ec5d04513802e23e2198c5c50661110622085128da31a9c46c44e9863a13a2362c01912511ab600d89208d47006c47e469fa4260d4234dd06106511a66827841887f316e41fc42f185e22eaa34bc01914fd1a360398ab884f709ec89f4685a8d23a6233bc6451ea119ce46e832e86bb090c1ae46718dd6319a32fd0cb068d190e3748ea28c83472c197463fa5020c7a2f8d339075917b68e984568baf476414645d5a62e0ca22e7d20b06a1172687284188b873eb414645bf98260eb22decfa706a116ee67884188b6f244c13a45b1946e0c7a1c0ca3b061d0b261c0801c852300e416481d500720a42107c0390b82083a14ac3090b510a462e08fb5041e0a449a8420f83aa1fec107829518f516a618a89631a0e164611c852c8067174c99586f1006515662dd8b7a8a7f26ac18483288a6b16842c04533865e0a341e385a308d914c635486cc85d705e43c74005800a0baa297c0051bb914b600293208a1f001447544bf800a2db2256c005169512960028c76860300141804497800a2932030c00500c1124e0028e0a802300140084479800a4b8a181c005060511d600293d2810b0014042446d800a4dfa028c00500a11036002840c88cf00148d24461800a47b221fc00522a510f60029138887700148a64439800a41a2217c00520290d7e002835e882f001488a440f800a4362201c00520fd0f96002903487b3001455d4333800a0cca19ac00506690f5e00286fa878f00144c843ad800a280a1d2c00511b50e16002870086a300145104347800a26fa197c005144d0cae00286fc865300145164323800a1c0a18fc00513c90c3e00289a885ff00144bb428d800a286213ac005141d08be00285d683630014519416d939a31ac4e5411d800a03445018a2d13ca106426b811d13a64edc00a411d800a279450180d1145a007400a841909ea0bec20c84f509ae224444087d30d6e12ec1a987fe822f12dc25e81371e61034631f94050cd2034408b811d02da06c4117825903d2007400a8275268221bc436887916be220452a871f0506167459f830f05fe18444e4933d136a00f41ad829f05fa1e641e6839905190c3e08b80d1023a05b40d8822f04b2005413a934110de22041418541003a27547dd89c0861b3b74a3c42ff822e03440b681b1045e096400a934110de22042638b1123a50a0e4fe8a1b098e46ca13aca111396243c588888504e72d1c9a04259800a0962117c005022e04740688a0f036205b41178005145a33fc00e800513a62c4443f8a190a822d2c12cc239217908be31f9404836318fc0d8807700e6089a10ec01d1d5a12848bc89791be2259a0dbcead1ac106c6002816d023a045c068801d0c7e451437281b107ee3d541dc835f036e16649c781fb0c82474a0fdc005061d06de31f81b11ebe3d5c02c8439260d06c6002863f022e01bc67581b10a2202fc85e41b1a28a1b9478a851082db18fc2f58b8f030a01ba0a7c881002a43dc56389c9095a267a0a6c3f707720bb20a5c3f7282505268a286d9194504765da86e90d76052408e863f024e37f41c241498dd218fc35e86bb119a10f42f44119800a3ea49b289be822f1bc4a2640d18c7e501431f80d10dca364c78786951be9034631f85e90a1e10ec2e28566817700145f08b470d1e4dfa017c0d10176034403b802f076609d413b8fbd017e141c08b81431b29045e002802f205d0346068802f09263ef495c92be81af001481740d181a245141d982ed03aa00bc7de814301ab28440638a1a81a300141d982e705de0bb40d9802f01a207840c28f8306a205347de8619205e313c9988ead10ea29bc2c08259143503461d98ff6805f0ecc01782ed01a2327403740d1876600bc17680d1030a09cc1a3929c81a303441d983511f063f3c78040d1876600bc17680d1228a19dca1840d1805e02ee996806e80830bb40e6806e805f00bc1d980bb044a010205dd0131f05010606083b302322f44020831d01a2142c7de8183001e02ec7e383771982118205dcb79014e2f3a020c0d10a163ef410f83b302322f4406b80bb01aa010400740d7800a060c1d9811917a22c6c19a40d1817e028600290bc8103001472b404188c2114ca0b80fd16f100765418f6500820204a1a83b701ae3d940209435029201bc0028f650082195404080150d42193ca1a83b7003a2844623843b191e0d4c50d8a2d0c7e0f1c2d0856d031206040d282ed26390076068801d000a00543508f650082193c50d8a2d0c7e0f1c2d085530c320fbc05040d181a23d940209435022e053424c411781023d940209435076e035e88c806e81a302047b28041286a404c115806c803b00543508f6500820204a1a83b705de034400e89c081a3001417e8a2c818f001430c8a2d05ce0bb417791c28143) (ReplayFast.packedGroup 6 0xda407c81150f9503661a8855301ae16a407f831f043a115c20c830f019a0e0c07380a11152025c06684c10aa60eb418e832701b20d1c1e387850ab2224c5a980148ab31ff45f084910aba310414685b91d2913e63528bf10c6613e2073c457061e0dec1a884190d4a1564073831d0141039e07384c108320eb41a3801509ea3a745a94383843a115c2a980d7019a0dec07f82c50706107407e8559869e46fc08344f988a22cbc3c3441d80e6041c02f421b88ae10641a8838f087a028410d830f06f60c7467e8ec884370e841cf838f0d4a0eb41d2829b053a02fc7c08d5505da0f1c17781b30326107431884f90d92224c44887fd0f4620f410d84d989b2027c00f8490883b064c0628735092e1c8c1f1803728d21ea4146421b8e621ca43c8870704361074543442386f63b2459380a7058e0b2c18d8f0282f303fc20c8559051a08741a886a50bfe150c3b288931d0e10641d68351051a14bc5ea84f909f6150c35287d5106a1d9441f85b7073a0e7c3c387390f161f94211821b02f200241f98b4e88471e1c3eb86a50a862a1c211800907b6254c5a7859f18bd16de1d684f517a915662a9835101fe106435285a90a860eb400a84f50b720fec6748bb90c3210f4792416f861e1a941d286cb165e117430c863303061ca40b7918288bb1a94228885d0d950cb620c826f875a089e27a801484430bfc11c83c6843b0d442ff80ff063e17f420c83510a860eb41d2801509ea08720fdc3ad074a1aec260801509ea07ec49f421d9c0a130c0fdc057112107861808f268307057c0ad8aa882df0c3c21c83050ab20f1a09cc0ef155103fe1a880150d56154c06b85a90dd202843d28a891e6a03fc36e86df28324514033826f171e19ec2e981fa81ff1ba479a8a890f4a19343229145001e07ec5b480bd007205145d98bb501c6037409383270151035668b889f17ee1f8a02bc6ab0fa6015c21084b680af1f4c3ea84bb054a227a018c21d00fe00c413c8057119203542d48a6123a216a407f85b681ab01cc03b8657044d015e80b8c512412141c1914031843a1b6c03f8031202e03546288057047249f45958b550dae4d3a02bc031228a00740d8801500ae3ef478981390c0a0cbc4ba89e3062a1334580413984ea25bc4ee835b0659015e018901718a200740d880150c321954a1a86d71d12030417381b305de0c6c0f08b77030a17bc214805719920d4c09c8275102e277209cc605065e403450b4031a28a00c409c866102de2324050416f88d602fc24c4139a28a1b941dc8139017e2b8209cc671014103fe2f989ff094225ca018cd6918a2060c32a94350dae3a2498c80c105ce0c6c5bb81e1006206142f7842900ae05bc07f8138830745143728fbd07724dec03785e90d2a0884213805b213e467206ad1450db6087403f901701aa19547de901726f601bc2f48221030624cc1c4846308ba2cac426831b045e102210ec6db00fe03443d2814301ae1e94068802f002a279c30983b901aa49f47bf8a050986376c10e46138f4a3cd4378869a81ab45141dc800f0dca030406a43258772196419245a986a20cbc2f9827481071bac0414585899a332a196c315102d01fe390899f00fe269c37880330c8a512a03fc07f03e600ca041c32d0dc101fe4be830f1a0e020c4d086690e42267c019801511de21bc44085b3133616444d5901b1e86193c2c2807f133116462d986128107154c3348f3d0e42267c0198f210c9e1bac04142db815602f416d8fbf17350dc62d983fb06e100ce019873684d30fcc3f187e70e12499c38a403384d203444d3803313420c3c3ad8a3d10de164490280151ad216a44cc8c5311ed16a6431859184d203444d380331e8909a601989a11e360c3c4d18033134216743ad868f10de269400a88651e7a1ba41348a89133109a619b87a518a500ce4d1830f04d2164439b878d0b52266c4d590f7061e266406889a50a92005435584cd0e362c0462985a512fa127c01989628f1b1cdc378899901a226942a480150d56190c5da93ff132e093c91c8b6112f916462c882688eef1f4c355938710ca0a8c20381168b23138c39b426984d226ac80d8591133209a44d5830f134e268c00a87770a5a290443788811336306c1a9877b80de31a47aa8c8e8eef16444cc826913560c3c4d389a30b522904437888113360ecc00a8c1b0edf0d4c03d459184d226ac1878381002a266c26685a9160109a62c88721134e0e044d1899f0ede269400a86eb1d06266435786bd06a60c3c4598b0d09821ddc1668269062a3fc44b142698d5e29041348f8710de21d443c82a5054e1f4c42c8a6f0e3e298c5fd878d038a1dec384842107e212dc25e813718bd1e361458e73086604bc2248b848eef14b4a23476f8dd61af41a98e83133235a44cb8d210c4225f22c8c721133e186447f85910dd64e9a2c8c30f134e268c3ad859114811d6e2d4830e8b2321e438f89ab0b2213c447f89a71346189c3128619061e1b941c7875b00fe43dc2d48b1e8eb7186427886e5071e21e438f8b4713560074459852d133624b43c3866d2331164647f86190e42267c4d38381134600542838ebb003a26ac2c8886f0e9a266a2c8c30f0eee1a3c6b0859112c51d3626694428e97159c2b685cd10d51d1e037932d22891cde4cf87219c820c3a38dce8518350be651c834705f2))) (q (ReplayFast.packedGroup 6 0x401447a830e842f050c0f78419063e133410b9005087a10ec76a421783de0c7c26680d9066e0d4414681fb8832180c1a383a5087a3b545f8836f11222cec3ab877683df020406c84e3008d06d604684908357367c3b285510bc6178444f87bc82e31eec44981aa81b30c0422b8fa5063e0d1c0238351074a0e440b8830f0a5a0d5406c85a901020cbc2a983290bf217dc0da841916d63bbc5f488930f46367c6cc87f1120506d62a98457061e0d541a38391063e0e942c8828d0a9248e48de870f27421e7c04f81c112b629f206cc1710a5a0c3c1a3845707220c7c1a881b501ae0ca42a980030f9622440f780030f5a180c2a98355068e0e441d28a9b036619dc14684610a9207048de870f0f3e027c06c8ecc83df0ca41a383a5083208fc74387a3035d06d600a845702e20c3c1aa852d068e0e441808fa5063e0d441d281b503de0a342a48865095a14ac3878765274220d43cf809f0f76070c0e08a7d0676062412185df03f617f42af85130e5215fc1f8873483f72ba413a41ef836a07a422b8171061e0d54296834707220c047d2804706a20e942b88ff5083207bc8ed91bd0eca4e84448879f0f7629f419d8243046a17f40d541ef88ae05c41878355068e0e441808fa506a2124c2f18d47067606249a687ba836b115c0b8830f06aa0d1c1c883011f4a0d441e381b501da0a346a3818914fa1e7c3db935b237906d61e3845706aa3e941a3827509264b4a0b8c04702e2035c93785a883570cf419d80f101de177c10b87290da613f439a417188ae3e941a881ab036a351c0b88b23078d06d61a3845707220c047d280470a2a0d44040832f065217e42fb88c908323bbc449889111321ebc6cf871f036a4014430828c836b0d1c22b839106020e941e382f905163e440fd41ab868e115c1c883011f4a011c28a8351074a06ac0d683c705f207bc040832f065217e42fb828b27fe10645b58eef17d2224c44c81b50f5e367c38f81fb9eea21ec08683d3126a1ca43b48707015a47920f7c1ab078e06940d6830108ae3e9418f804706a205c42d7885f183a0ca41ad80151ed613341ff92c10de21c6c2ed830282e30d1c14680ed8a9248e206cc1990eea241205dc49d0759018605f806f15c24cb433083b90dc9011e06c80bb002a0d4435581fb051a1524006832f0bf217dc1d6831f098602041948275074a21943b187930eca20d442a87f90f3620fc0238491012e018427b84f300de05c40768069013e0c3c9118bcf037f0fac46640ed8c36152435587570fc21cd407684bd0842144c1f9830f17f62c742d183c681db1aac2598e5105e5018600a84c30d560e9425b84bb011a04143bf8406808f0d44146832f0a921aac3c9879b0ec61e7c261861b04ea0e941f0848f00c212dc25d8421083e0fa43ed87df0fc2011c1f980e901da162439a81bf0d4501861a8828d065e186c28c806f244645b4030856d061e0f1c2998675031207bc15d41bb858e0b2c0d58332801b0d440fd828d0a9206ec20c80150d56036413a825f06521ba45d98bb5024e13ac3d28a89068e115c6389239078e171c006425f81b202ec0fd825f04ea17141878351002a07ec05d80d904ea09b415880a105d32e545aa42b1861e2bb413a426d8c060eb418f828d0a921aac1d287930faa1c6c3cd87ad06a60dbc59d826d26520282136c347063e130c35583a5078e0be40de91bb07320e6c39a894b284d097e00a831f06a20a342a486ab06d61c6a10dc5b514ee3ffc0ea865907722ffa0fdc0d9046609d20efd0050b5e351c33b86450ace06940ef934b04da4cba0ddc0d904ea08cc0dd41c78ad2159c43588b508861ae4275811b069d06ee1a880bb051a152435283ad0eca224ca168014807f097c01f4179885a05e46c840ff91c23a1a05dc0a1063e036413a8233037602ec1a38301052e0c3c07f8329010205be2e293fc81770eb405f82390176045418740bb878e0a341a8829902de0c1422b832907661e94176832f0366168c145861b0a6602ec41d87cd10ae1e0c33a81f50a420ac41ea41bb80de106406c8275075a08cc1468351037606cc0c085690b32089c61341bb81b209d420c83ad046614bc10d828d0d120d441d281c70b3217342e283c701020cbc1c283290bee0a2c0fd845715de0c3c14b8305002a0d1c27a942d017e309c44a889905da06ec42c871f071e242433a41c782e2106434383ad074a068c2b3856907d6067c0d2805b061e03ac0808297053a115c1a380bf05da0e3c8ae8e8715c2005444884f10986071a119c5b326c1086e20c80d904ea0d442fc832f043608cc157c3711a8d08ce2fc832f0b8a0a3474388990e3e3b74177821d017e50c4174421d8a5a0ce417c421b8b8a0e3c21e80bf28620bb20bcc2131f2e0d220b7c6b10d1249ac14b8457005e0d1a08ac31d02d503fe06680ff014a01bc2758443244503fe1bd8d5680d317e403440e78d0e13d474e86c881b305e410e831f06a203fc20c86a50aa616a406b85ff0bfa150c1d683a50436036414b829b053a0d1c0738893112222643fe87a3107a1c7c08a82b3055e027c289850d079a1cc4394885d0f2208cc2f38421002904561d681150986005208ac3ad093a124417f8561003e03e611c8305078d039e15586a5074a3a1c5f88451165e1b3422e84f9051a18cc0c184f50e521d6426a816f013e) (q (ReplayFast.packedGroup 6 0x139c10f434188ee39ca19cc8ef0516410c892887510da13fc42c8acf086639cc8b38b84866749f421142e585ca02fc19a423187fa125411843319eaa1964659407980f21be206fc29b01bd0c9635780f124e50c86068803e86330e4c717400b82ee1c1400587090516212c4a684330c2d0b2e4ff8a011e8228f2160c8f314e20e6205cc0b90a050ac61b489308527272c72c859d130207cc4e6428f87de099213bcb41136909b618a91c6841f0c84107425f94560e5c4e84251a2f628aa123d0d513a108d603e94351e9d07de0fb90b513fd087e10f92f900be03f2118d15d078108a634384bc844b281c4fd89b5130e27243498086842f27fc503943903f72f744da41f789ea1bb20f7c9c91b6a30820f5c3131329078635384f51869075e27b878683a30c2443c871f15ae21ca0d6c34703c2115a0d5c3d90bd505c61d48637038632a20b2c229264904d68a28d191d65042e72e870c81b318ac3cb408f8a82188c69840778072173420940758b4616841e34073938200bc4ea4059a29e28aa023c01d0652286c514853f168900fe01f85a90162011c047803f0b520204194805907ee141403b807508f62c2405f803b0816104424483eb0b661bac215902480b30d4401f832f0bee16a40408329011e011c06c805900e50406886810080b30fbc02b841916d60d441fd828d00b20fec14683ef0a2a16642e683c70832254c5f0885714de2254352832f0516459c8438c910cea0e842258b8480b310642b4856707d60164843839708ae3e5c657806e80b301641974073808e023c01f80810652015c2d49409011e00fc04080470652015c276808f007e16a4040804701b20ca402b81070182003c08d841908ae0e5c039410785da126409a806e82034afc17340d9807e011c04780810652015c1c7846725ea01ce01f841916d60d4419785f70bf216a404780470a2a0e94704828d1d0e224c44a889917c2216438f807308da254c0d980b1078e100c1458b2b0cea0bfc224847706221fd4086870a81631734a1440738b3201662d19429078d015e1dc8faa807f00fc0238b1501ae015c6fa8047011e00fc0588351162a0ca43018601051a01bc0c4810b08320694187831f088a0e9406c87a317b60bfc05f8b0880af02c4023808f0216106429780730dee0ca4080800f02e21714194810b083215a4083816508ae1074809825100ae01620b8c10b0832119c0b841018dee0ca4085841902020ebc0b8c16508ad040637b8329021605c420c40738162011c047810b083214bc01f83510d760ca4080807302e3059422b811b80de089486e81d719be02fc08d416586b630844488881002a306c18f407380e6042c20c86a5071e0ebc36584571122000c1878b2900dd0406080810b8de214ec9a983b922c503ee2848536816351a4047405980ea0e1c1c6846701f5015e16082e6807f011c01f86f700b2023c07f8057008d00fe023805908fe023c06b803f00ee191c2d78fff0cfa2f94149403f86a20a342a480b1083214bc19486010c06035c023805908fe111404783a5063e036400a84c10606171420c86a5088a01dc02a8765007e0cc4149867d08d61044204803b07d60c74950403f8652106487e86a5061e10ec755829d053611d476a888709fe0e7c420803f092e10842f340ff80ea2c2405f825481b3221444980fe8163011c02c847f00ee023c37886430c96035c37186790b8e015418c4059808e016402bc5250a4e13c42608351074a005428394710a121aac20c80b1040a08c4147867f0d0618649ea828d0a92171413a85fd00ad02c662a8419011e0d4406b832901b20a342978c91060622441a68277048d015e0858457072e015c79140598982023c0238351074a016406b82750c861bdc00a85fd0bfe10643558f9324de1af422b830f06a60e5c14c81ab02e10166047804700b202c4a3486f70c860406333823c8163023c0238073040a1bdc05880bf00de07dc24c921507fe3152058c6f704a9016604784c1008e016400780d901621064297830308ce0744080411b9c3a18ec19a4101801e01bc1129117100e45f470e915080b3011c047832909820d4403980c100b20404277844302361bc41dc86e082370a341948351083214bc181846705da0b9c0d9811b117222145f0903b0b3250c208dc43b06362ddc2b64101825213041d2810102ca046c59d815508ce0eec22b841910ba43f202cc08f018204a4023832909820d441d280590202059408d8b3b02aa0e3c233832508ae10641ad885d1da901662d7925309dd015602c805509dd03662d7802881630ee41a0408f802a036418f8347008e14541a883a5011e0ca40f785a9065e218c20c843d1dde224c3fe8069061e0334260820509ca06b4846809709220f842b640699dde226438f86ab11224e1c44987af0f4617dc2fc8297087209045cc87d512ae365c28980690e160aec38387690d2e07ac05880ad26b107be06c808f0652042e7c98046811f085c0f78419063e13341a8808102861aac06c8337074a10f417c808f0a5e177460e83e103f62cec39f836f110a33343fe810b092107ee31986ab10ba1bbc27f8896811f10f420c84cd0c061aac1a383a503f63b545f8828d06de224c4488c1d16761ff43d787d3270e0f843ab8491011e101c76d421783de10640a1834706a20e9410b852f0bb6) (ReplayFast.packedGroup 6 0x144c45182b18312079a0e9c1d313d1069e4ca886f0a821f5414b849f135a25ec1bd81a71fc90a46167801e83a70dec0d382c5064e44a205cc62510de1f4c56d894d01721d2438484cf07c612ec08284908393040450989e9003e0d243478875161e014c1fd827d03e626b44ca8193240206cc2cb82dd23c644a2080c01f002a0d24347886d159e21d453780530bb2145435390430da2459c39c87e50202074c0e489dd141248a45ae80d3071e06cc17680bf1b0d0726166868f10de2d7c59f886d159e1a9c8b390430da21cd43f987390efa21d453788590a2a0de4365838f06660ac414882cd0efa072434742b18d1e21bc5af8b3f0e721f943be887514de2b244ef899b0a6a219c088939117ea0ac21bcc68f10de2d7c59f904310da2b3c35391670da21ce43c387d70fa62b6c30c862311ce0de41ef8045099e12ec25b8105084a10361f1849086f30b34347877d09e20bdc0e4c9a30392262c1a0c23928010bde19983b1075e003c584847b07ee02fc170846f033a0e2420641d38d1e21b452a8acf03a626dc32d8a0883a71a3c4368acf0d4e3ee44378b5f167e459c82186d10e6a1fcc39c877d10ea29bc42c81d30d960e7488d82918a820d045bf41d391ce1b1c347886d159e1a9c8b38b47093e19b41014101803e005435383490d1e21b4567827d03a6097c30c8f0d0201097e1fd946e83a7007c13e80150d4e0d24347886d14aa2b3c12f9137134226dc278839d03a5097e00f81f304fa0fec02983490d1e21b456780150d4e459c368886f04be186436486cb073a46544d888b706f1097e2c1859680a7014c3398313062a0a42029ca0d1456007c1a4868f00a621b41b8825f159e2cbc4e883710bb21a3c437886d159e2954365861905ee285c2a0841d069a1504347886d159e1b2c31b88790e3e21bc5af89e311ae1ac43c387d923b634243ea89a7054e1c241f185631dba062430a842d119a2fcc320441d93a23eec4de42f787f62d240378bbb1379014e00f80150d4e0d24347805310da13f456782fa80a7014c00f80150d4e28343478c3510de21d443684ff16be29bc56786cb071e3dec88e839f06661ce44d3877d0fca0bdc50b854117062ef43ea939118860ac217bc3fb020251ba029ca0d13c6235c00f861908161a3c17b886f10ea21b45af8b0f159e0d340298a170c8208e44c790a7063a269c20bc1931549014e00f8619081628342ec857104fa07cc02989a7131e064c6d3440b8b322dbc0d842f7937a447450689e30a2a1a3c43a886d10f229bc5678a550e3e0d3417b8a170c6e019439a87990ece102c24f830d02c6010c8cd440b84ce37cc0de80ab0d0e2e047dc83ef09e2126217bc01f0bb215c400a827d00a61a9c17b89a684af0a1412b8369070d10261bd81a721c50ffe2e081d519b10ff618882fe86831f543a482b1008a0d021f4c30708720c141f482fe870f10cc1c343e9841e0f1a1efc62b0c521d221dcc3a516be2d8c7349165104a3b4c24b41c9860a064c43788751cd22c3c0e4920086f32d8c3048adb0b4e15c400a90430f0e1c5439c87e707ea0de434488251b2e459404c870b0ab6132c248437995b62d7c3ea80df07c60f7c2b184a921350ac60bd81c483fb069c1624111947a21bc5b187350222317c15887f0806b260c89d9200803f007c01f8fd71f4a07f401a8a0d2172272c4d08309016a2d740f98a08806b0d2401a83b907d226941bc89ce87d317cc01a43b9a15a18740f990e8806b269c4e8803506f30c247c741fd83fa282c4ee8da1139630844498b47093e25bc1a48bdd0d1e26dc1898239131107f60fe83498362087e0f9850e83fb3e940fe83490be6273c859821f10da2b3c52a8c2122c218641fd81f300de39dc5dd8313169226ea1a4ca1f13a200d46108bdd112626f45a3849f010e0a464ba8239131d00d650f8543215a0a444498b47010e1a3c01a898e852342b41fd861913a23e9470284f116a207cc03780ab1cee2eec1898021137907f64f089e325da45d44498b47147a0d2418a896883e321b430c8f2a806b0bbc3398315052225d200fcfd70a2a07c401a8c4f036242b401f90211e7a0c24347887510da29bc5678a55003e07f45058a1510ce196c1f789bb093e25cc05f806f1612457408341fd8d1e21bc5af8b3f10da2b3c43a8a6f10b21a942f98bdd224a2fc41bc916714120e840f485810e3a23a439c8c5f10ca002406f401f807e06c4347886d159e21d4537886f215a313c50f8a0d142e007c12886a517ba2fc4734918903d21c741d08c5e806b14541fd81f30a1e00fc8108f3d1ac2341c437887510da2d7c5b18859161e2b3c00f83791416263430486070516064c90081fd036600d42cb86191ce611c420583e10ac63b2c2a385450a250de6352861d0be617dc777916721a20e8433a844d1709007e5b18b5f0a1e287c506898f0d4a17fc2a181931cd245942b186ad013e007a10fc9e10d1e105c1bc85ce83e30dec10f806e819b0dec06681f10789068603786c1040a139c0d08cc884fb0dec13e940500de08ac9d643a985fa318a13ec37b04f9040632986510202003c6188335018229721c9c6cb071b1a9c00a43878d2219d21c1c313062a0bf44c4896f047226da1b8c6a926ad0d3e4c1823912d10d36368801480a7014c31c434993ba021c5ee8983047226c210fc6c1040a))))) (q (q (q (ReplayFast.packedGroup 6 0x14e124805300b2014c124851504ae42b41348a410b4221d4436885914de2b3c52a92ab0cb626ec4bf90830c5e3bbc739828b08aa0e842198b8480a7084c12480531456270c5128a1d135a290414b886f10ca0052029c257049207a4109801f00d229042d0887510da29bc5678a552556196c45b89bb21061a945318eef08aa459c1d08c5f0012014a034c515142a26e446789a3223601a400a4257849242b41098a1f223a26f450b89a70d4a152496e86ca8493006c69683eb1f2e0922109c01b06f600541248b1d0426016651589c3144a28744ca80592065084e35390ad04ae09a452085a116ba21bc43a9043224e43141d0839f107a29bc2a48bfb04261ce42f383db235909a650a89b9131616b45ee4257a15a287c4de898f142e16945ee42498b660fec0f991e9232509062e6824884530bbc1bd90a1058908862e6864883a7173469f41cf886611da079c45702a62c742d98461078d03c67a785eb040a1d2c97286c08173006c06685b31a5a15a41f58f970dea21ac1e24053948221b45678b5d22ce449c8ca873901be3e1a00fd0ad13c226c42d88bdc8037145400f834900a60e9420c832f063e09d400d80b9059a0cfc14686230a820564187801501e61a9c22b8c2111262f843b28b7f0366182459583fd01e105661838305044102e600d82ef00a609d419784190a5a0be40f9828d002a056431185410d4e0c0468693988037014c13a831f065e10641d2801f0692145405c82cd067e0a34311854100360dc422b8c211126224444a8be110b2219c5bf83ef0366182400a91db0eca0c3c59580f103d20a2c117803b190a19d2078c2a70c4630844498be116fe219c44c871f112a216444887d310560ab4078401b84ea0cfc1468541063e0cbc1d28349002a1a9c079830f00361d940478763112613f427f879f22ce365c3a4401b8d4e150431185150536073c571801b032620b20e7c29d05361a9c16683a50a2a0f1c11c82ff013a073c5bf883514de2b6c44a86d1129e459c3a48497099e10320e7c29d0536188c0d388931122225444c882b0ffa2f843e988590e3e182443382ad03fa124412b8c5f09fe166a0d3c6a70da2253c8b38c5e81e70dec1998467161202fc170806f01e60b1a05cc05304ea0cbc20c801f087a0d1c05c837108ae0c040d3828d0a8234346c141a78602115c20c8371068e069c3658be9112606cc3d781cf0845069e30c80e9883a07cc2c140b980a60d1c21e8275063e0cbc20c83a5003e0d2400a86a701721b2c4498891113220ac5f087d30e3e069c1468541221e05c44338b7f192a1d943e382ad0c120a5c0fe819709fe12dc25d83db01d212020cbc5410e6a09a43b883e3032d069e029843d0832007c00a86a706920cbc13a834701721b2c44c871f11261ebc3d1831f074a14540f9827d078e0c3c0c98911052e365c12082f509fa13fc48640b988321864311828d03e609f420e83c7061e06cc145819324920902029c0b900a6007c1c18313062a0bf41148291002a069c0f5823912f5069e1a7833f050a15041a485150c46074c1b882dd1842224c4488895113220ac5f087650fa6216438f8b3f034d0b764c0823912cd074e19f81d2852309b411c8d0683a70ccc0e98c75075e51c424c82e306f10a1616e8970845302e417e831307060bbc02983490a2a270c29682f9136222dc0f989b9002a188c2a086a702b24e644d788931122225444c882b17c21d943e988590e3e069e4338b7f054e0ab430480f183fa069c27f80f1097507f635384fd089e12da0d3c2a7054a317c134828507b60e1c077822882b30dec0fe41018b06107205cc01f06921a3c08081a713d2284c212833f143a02e425f8015036621bc2a089d70d5e1f54a0a8b2b225102e60d3801f084a0cfc50e810113ae284c4f480530692005435786270a82275c471868f10da21bc28a82911a121f544d682a7017204a40ac897b24fa09e41e14159872a1a3c43c871f02b22cda19fc25f083e0cfa212c101034e275c509801f06921a3c4368a5510de270c14f8baf18c602ac0d98423143a150447b801488472d4420e841f8ca651c220ec3fb0b2d069e080801f00a6069c1a4868f10da2b3c1b8887514de107461086c922ea13c419f939b07de126405f904a867f097c19f8b50883b0d24347886d159e0dc48b38b470a2a1864311825f11ce439c00a849f040625c414582dd8472262a0d3c37106921a3c4368acf1b5a336c9cc84f106e22d741a4868f10da2b3c52a886f168e069c4e688e713720a7c1d581c9893e02220d3c61906e2459c28a83fb03e62d442cb80ab002a06cc77e89b112fe0a2c24f82028203014c08089e90392069c16e84bf081306cc89483df817e2c2488f82ec86f30ccc20481d316560ebc117803b0cca0bde23d841085bb287450989e911c600541a4868f10ea2c3c4378b630c32074c4d682910d0e365c16e8995124a181c04e8a4e85bb08e489442918c4e1504471868f10f21c7c43785150faa39a414e80b9093e25ec11c899505162494159812e83a70ccc17b83af28e1069e0808a13039228742a0801f13d2238c1a4868f10da295443a8a6f10de2d8c02989c311e60a4425f8b830e3206cc30483ef132a069c34381d3135a365c16e874902520e6c16c80ab1612510424c42dd8d1e21d45378b83192a21bc5b183f10c0e) (q (ReplayFast.packedGroup 6 0x17e45f88bbf22ce2fec2a48aef071e0e8422a8849052a267c39c878b02f239d442385e71b2e0f6c06f40ff84b2260a078c21701db09644c340ad80a6006c25280ad01da126c4ff8db503e616cc5dc85bf03f503b64ed92ed03e616cc5dc801513060be42d681e0815b006c8eb4053a286006e00d80ed007e006c076805280f73b4c4834069a1ce27344d1884f0d96096c8dc405380f6006c37b805313d202b424f946900d225ea056c0530036284c0e08a1d1f263e944eb926f015a26b2034c4870b8a08f405f8683283a2c24a06405380361bdc029801500f603c47c981a9034201a42cc8487047a1a0ca0e8271001e51c407f406980d21a3c0e48d6080d321d44368a6f159e308416689cf139a26648bb8e8717520c241c781b300d200141764107862637ea078c5af0dee03c2029c053002a070403d801b035207fc0838ead093e081c2ce856512dd081e2b28970820f1a9c627849f040e084c4378107134a476c4e74213836e072434741078c5a21d44368a6f159e254c3658c2107de0e3c4b380bf020d081e50a89a30bae273499a868e83ff27744ef899b243616741848c3d22e9073e2ce9086838301eca34801a80f7006c076807b007d06fe31887c280f7006c076807a815b1eac056899481db49bc37b8f930d7a03b46388b2c82eb1a9c5678a5501724e647ba82d70afa15e42bb82d081db1bdc35d82bd0d7902e65678a550da232dc427407b8036014c6d68fa50172005403d89e9138628944eb8a1d05fa0a7c07685490ec61a2c4ca93a100421e7c3ce81c1015a154c93789ad06aa2d341928afb0e1e0cec10c821502ea1d3a056c9e900361bdc24f84870ba625ec40880390022104c1f687850d8501ee00d80b900a63e946d6807b137626e42a48e8711261d949378c5280f7006c0df807b017200540298fa51b5a1bdc0d48c53015a1a3c2cc81a117d24e6444987a30eca15d42b4933f1399068630c823c815b3e94437886d015a2d8c56785c7273215a48bb8d631e8d02b67d28dad10de21b40d08acf14aa1a243689399165e3dd416b8cb722ee07fc044817d0e724834056854f0e1906fe05c80531b5a006c0df89b7137626e42ce90871d0e0fbc4498b470d1e415440882f8837f02e400a80530352314c2968c4f1f4a36b40d086d90d1e127c05a82930faa1d8c9b683550f5a22443cf84fd09fe0ae49cc80990f8506a6937801a83433e94437886d159e4e647dd91768173014c7d28dad00361bdc05c89c3144a275c0d481a1142506a617e854300424e8405581b30b720fec5a885090b2902e637b80b9034316bc078c8b5183902e6937868518a614b47d280b90d1e16640d08b630d1e16647d280f1093e1f543d081a912de0fec8f192e88353150c2ab869f139d0686629852d0f5a224416b8207273103c64ee80cd810e07cc4c140b99f4a21b456793af273102d67a689a080f749bc29640539f26006e00d8053016a016401f80b90162100c07890c700de31a48ae807a817309040d040b580a60cbc20c801b087a0d1c05a828d0c4602e4187852d052e342c1e385cd072615a40d4889303120d4c66340b980a60cbc20c80b5051a188c21e801b01720e4c066889308ae054c3d784610b9a0f1a05cc053007d02d6119801a80a7006c02980b90426016400a81a12132341c91680b511c628744ca89d7282a26b47c585a105160d543578aab1f1221bc43a809f013215342a58b630f72216434e8709064a253421940b59a0e14541b881bf0b42188c9aa8b5d208621d44368859159e45cc05a8981073e1a041458e730fe6073a0dfc9cd016a268a0d0c059044201bc0d081bf2445001605f800484430b4c5aa83eb2445084e058801a839308e4136413d80722f8a05cc01b00a602e407e8dad02a600542cc85cd05f21a3c437886d159e295444e921106e24e648408b5d11ce13fc4dc81c9139903f670485b31a5a19442b483eb0852433a05cc0531b5a006c2a98fa5046603f40f480b918a614b409e8a2b144a3e1c50e413d8a5a314c7d290ad0d96224c44887a3168e1ee43478381027a2d744dc89cd17d22d341aa9260827b42b47d286cb1122287c4e88a170a92476a07ecdad1a820be47d290ad0d96224c3d78b4724224d5409e40b9963a006a029c01b00a602e406680f1218e01ec6c98c690cc901ee110807b1f2e0dfc1f5806b01fa446209ec98b22362b4c47740d3a23a26f44c79019142d014e00d821300a608a468340538426006c029801500b2092406989e91456289450e8a410b4221d4537840914c5034e28a90ad0d4e094412b8a410b422d7443a8c3520860e3c09e8a6f01a606cc17282ec81a7034c3f3839f0e2909468568a1f131e285c2d2935510ea21b45378acf04a22fc40d9838f07be0012124c2130036014c00a80590a2a09244f4938b225109261bd82ab059a0cdc85686a70492095c5ae838f24fa2c9c0538d5684af1a9c50a898b0b5a0ce2124c6a7215a287c4c78a170b4a4d5461a886f10ea13f427f886514de1dfc317895300ca1c543a087e72309084e00d8053002a0164411823904da44ac0f482cd215a19043539461148216845ae887520860e841cf8a6f0e2a1f9c0698c5f001205f41f9857e80d31a9c3478c3510de21d443684fd09fe21945378acf05362ea48c48c5e80b316cc5dc40538036014c2968b1d05f1) (ReplayFast.packedGroup 6 0x261a012c29713b6277c5f394292291004e0128001000a003419b8012804b00140068001003617b47b78e630789003600a8001000a006c04580250d5e00341d68419063e09d41a384f5098624fc1088095112100368a5830b001a01ae17e8df8801b0cdc2ec86691bf2362c14f800d00d605d4436408b81160eb420c831f04ea0d1c1878b5309ea130c353889126da02563e983d91de1022e18586a7011637e46c58b4111262d1c047c06b0db1022e29685d90cd213d44ed89fb136a267c14b808b1b1601aa045c39d0d4e21bc43687d50a8202e2012c015000a006c01283ad08320c7c1a3845709ea130c3538b5306f622443e9887c804b006c2f6801b061600940028015003609f40298273112501ae844849b13f616744fe40538d4e00d424d8276804b006c18580050556005400d86a709ea13f427f88c713b627ec4da82fd073a09f44fe859d0a821a3c0b8886f10da21e43c3873916be1f1c3ea8a550e3e1dcc3a8802507c6477c2b180b31dba3cec77e40138b8a054a006c9db1362277c36c839d05fa21bc4368879159e295438f89c522ea1aa44a38c650cc63af422c80890e6a004a002c00100360034002801b002a014c050830b215e096405f823304420a54035849b130e50e44fe81070b4a21d48928a6f09e232944a9406b93b6260c90d89df0b4a0782029c015000a006c18590af0466014c353849b136a50e44fe839d17ba1b2c2a485a51126261c3b28b1d052e1cda029c30b0d4e08cc85789db2436277c81b89b109ea2f742d28983163a4db439b403593b62d4c4d8401f8b4a260a009c1610f2a0c32002c0010036003400d830b0036417c035801b000a00543538013093601ac00d8087003e00d2009c08700a6260c0098259136101ae00a801b000a42bc00d886d159e3244035849b13fa1a9c00d886d159e1b245a0861904be26d2035c86d159e1a9c3648c91168218644ef825f1361014e4f089dd13be486c2ce912517ba0c4c07f89b080272d044498b470199001600d80150d4e13d427e84ff13fe27ec00989fd2872167410b8bdd006a21bc43a886d10ca29bc567903b1d0e07dc8c481b302f60e3c62f82ed0666001201ac9fb13fa167404380f08027005427a801b13f6276c4ff86a70002004c02989b5006a21b45678c210d9627241c7806f03b608c41e080c11fb900d624f8087006a25b2029c9fb17ba16642d58187130d004e27a89fb09fe13f435386190c661c5439c87e704be004c4da40358472261a009c57113b6231c0098087003f07cc4c340138a8621bc43b87d5004a0f8c21083f50e85000600d84a5070a007c01a83ad063e004c11686bd0d760c3c2608053066e00547cb84f5093a2a5c221800105fe311c0358239068d014e00f801b070a004c11680350c42100a009c03500260a34045831f065e006c1d683a5003e17642528275012a005435384c30d92023c449889101ce024c3fe8be10b361f4c5bf8867092212dc303860902f607f408283db0fdd004e119801b094a0e3404a805311221f4c44987a3006a004c1878275063e006c1d6801f002a130c25b841503e60f1c441852908ad02ee1c686c8812b006c01a832c8027022c01a8275063e0cbc00d83ad074a007c1c284a50d760b2400a84c109ea025444887d3097612dc05d82ff04fa07cc22b83c7004e0d1c18081ad0c12004c17c81b8812b006c01a83ad094a007c00a84f515ce09f422b408b806a0cbc00d84a50c32188c137805311221f4c00d84a5003e00d4146838d063e0eb400a84c3096e10541fd841d1672097c04540538036129401a838d04de007c01a801b094a014c1cb82fb08ad014e00d86cd094900d600d8385003e014c05b86191eb2166411682950d1e21b456786bd006a12940bc8094816f1aec35e81270bd617a41258a9700b502566b78c2113923e5c54b852880a700d40d8801b094a014c14a80950342006c252803500a60a5404a849b11cd02560d8868f10de2d7c59f886d159e21d453789db140229944fe8d6f13f6267c8b38e690a8240345ae871d0d920e841ce88e90e92069c04f892480a700d40d8801f00360e1425282c9002a014c27a84a10936239c4ee89df12d22b440f089b105de02fc05b405380360e1400f82c9006a12946b780ed10da2b3c61086cb13920e3c1ce8333136900d600d8385006a16cc7ac403580a6025401a8893168e126c4ee863f147a021c84482ef13060ffc4d8403580a6126c029801f0036129431f803522ea09f40d0c29502f3078400a40358c7e277404a80351362186412f40358c320bf4844887510da2c3c52a801f003612941fd841d16922ce40d989c504fa00d204ad1d500a7007c00d8385094a014c11686bd1eb21aec4cf85b5012a27247018f9680a7006c2528a6513b605e44368acf00a61b2c1c7839d136a127c618896c82f328044fd85a713b6127c043908912da261c10789b480a7186412f801b1402129430c89fb0b4e007c4da839d21120bf44368a5500a602b60d9841c80a7006c98a827d25f9007e01f801b015a05e40769367003602b40bc80ed00a61294347849b01420a5400f8241044103b64fe85f12112041c07689b482f321b4567801b094a02b40bc80150d4e1d520bcc01b094a02b4856886d159e308443a8a6f10de20f45b18385118e27fc4ed8a0114ca27f42f890db03de))) (q (ReplayFast.packedGroup 6 0x19d401f83c907de0b6405580878a22346424c4083903a1f2c26184f7020501f614683ad063e02841d2807f16be01f411c8417078d01f6146807f0a820c7c00a83a5068e14b402482970faa0d443578457002a150403f82970faa1abc5b18d97058218243e984c300fa1d2422284f31eaa1dbc30389310eae0a5c53e82b9031a0bcc289841b097101f609494352809015e1978275074a1b6c1f481f307f60d1c1e3850f052e064c14580570f0207d40d9893b007d015e0c98b5f15b62d8c30384d9028e0aec8b28729091e1fda024c28d068e0a5c432401b800e0004002807f052a006c05082590f4a02fc36d8ead0d1e21bc43a8b5f16c62c3c59f80910936277489d898313c62d3490085ed0366316200dc005000e0a54000807f002a015c06880a11bf20a5c00d849b068a27ec5008a3d10de21b43ea8a550a82021c4fe401b81a218fc844886d14aa0a5403f82970142021c4ef8399159221bc5b189e313ba21dc41089db117e477c00a801b0faa0124041807d02be0da402782b90312023c27984730a45023e39c875104323bec0d981e68107422443c871f10ee20844368a55002a04a427b815b07362e5ca1a8523173219bc0558acb07de144203ed08910da295414b839913c618244ed88bf0c0e1f1443b882110ea2164385807d129a148c0418674809342244378b5f0c1221e438f887514de21dc4368015086e12c425784ab0a3e1474264870b0e5a023c094839b172e04fca1a8049050202ac0d9851107ee3d5413f800e811f1f741b3894d08b62ef41f881b307ce0ac42b140878c9e0fec16d851081070f241e581d080af0004002807f000e37e414b8015215e1aac02b8c4f0faa21bc0474057800a001c14a800100fe00548578df90d5607cc14b8057093627ec4c3854305964b4c0a883550bd9015e0038001002a42bc35580870bda05448104007801a000437580070a0e3eaca258d710b1601bc0a288290a7210a48048204800f001c00086eb0042141c7d5944b126e377c69983bd028a2bc2010c8630001006e56488f71389004e4f089b113be278c35582971f0d001e00086eb0106038483985071f9a512a002c001002a0aac00280070aa6232405080c5163a00841e3828d04420d1c10e81bd00ae0344197801300ea0a2c22b80f310d21abc3d8835724722c3c2a68bc503ea00dc0cd87730e49001e000801b000a09d40008015063e0e94155834700ae0344464832f075a130c071828d03621504073845706021abc1c892390ec61e4c3b08765104e206c3e4879b14de1eec47986070c1203ac64a8b8301aa001c1f883db032e13dc25b40d58d5e0352075c6250cda19ac0c1852307a224d403e40e78002004c02b40e38002015c32780e881c31bac1988082819b47fc536407d89e6075a02bc03f000b0004002801b801a0a24050400d80021bac7d58ff100ae24dc1dd847b091100160008005119202846fc800d163a008400985ed02a60e4414f8599012a422424d831710d900360008005119237e417e80d1014200340d8908910da21e452a871f003617b41c8829f175e02ac03e91710936025203ec3270072038c0ab806f1f420f3a00dc00d0002001446480a101a20dec03e94351ff60524661806f001e1afc5478427046a1974723906d045e052a006c001000a03444648df90c9e004c20e840b0bda06cc8448a57075100160008015000a23240508df9163a008400685ed07220a7c04a849b00361eb48b8409593be37cc4c1400d8002232458e90af001a022c24d89fd130e28042a48a851631022e4ef898313c640dc6f08b18804334b41f588cd044500160008015000a02848578df90d560bf404a8c4f011617b41c8829f019a126c010942313f602ac0d98f770596174c19380390dd2083407082c30d790336050800113be40846f986e913061aec5998327007237bc02d84430905022e002808a812b0bf40008015215e1aac04585ed053e021c24d89fb0a860b2ca1181b3171d021e14f81f313ba260c2a18ec3010d022e857808b093627ec0068a7a81170034810401b93fe26d44fe89c9053e2192009c37b0ef5003653a8000800b2324000c01b0002001400a800d002602541d68419063e0c3c27a849d05fe02fc6c58239051a03ac1e38457060a03340458274819b0e940c980cd112622444158aa4819b167c0c986a7183e1b44366894f0ade1a041c783b90e460bb43c0803710010256009800d002a0004002801b061609646c580eb0bda0254045c5c5038e022a04ac6a7014202fc12c91df052a3ab40db886f10ea21b45af8b0f159e2cfc368809109ea2bcc24d81e121260e3c4cd89dd1306277c31a873905da1c9c0d98037201d02465af89db133e27ec4c3841713f9022e36094111f2d004e00680150002001400d8013075a106427a86a701422cac93e81b3071e362c11c828d16aa0f1c11086cd030a09d444981ab0bd6167c5f08ba68027006c185800d0036004c18982592151004e00680050002006c0508259063a02fc5959469214e3b0411085ed030a4cc40f885ea801b005400d80130a5a00341d283ad08320c7c1a3830f09ea130c5a986a7052e1274982936d11222f9c0be87d3096e12ec1ee809102661c44012c7530165003600d830b002614b400680150002006c6fc8737046617141ce8297004a126c4fe8df32852) (q (ReplayFast.packedGroup 6 0x3403c8a111342416c184807b03623e34581408b8a9a39cc0e2407b843e000400d8a11012a2c0a03cc00d0a2a01e40d8807b002a01fc184868f10de2204405801b00021a3c4368a29143615047c4876313aa0a5c24f89c112f2141c1d980bf018e3ef203dc00103623d24184868f10de21d44368b4716be29bc5678b3f00f6181400d86111456022c50b407b8002006c0d88f4906121a3c4378b5f167e21b4567887514de39a48988a291462286c023900d0d9615048c4871d073a0e844748111034e07a403d4079801a01e403f830901aa00042ea868f10da295424f89790a0e0fec16f8b5113820a5c16d4079801a01e405480d5843e0c2434780b5816a21ba054c001003601e4184800d11be17545148a310d1e21bc4368b63159e295430491670152270494382971eb62cbc6cb889a815300040068a290be60cfc511407980020034948404980361e22006c0010092003408e803e80930a54000800d0092266c4ee89e70152000400d89e713b622fc03c89df0b3a1a3c437887510da22045378acf0c221bfc5e084510e5501e600089e71b163262024c00d208a000400d800d1b82126c502836b0092281c00a9221099a27f42ce8b028093000424d88c7140a01e44c381f304b227f46fc8541052e012c016400d809214b4006830f060a0c1c1e3856505fd012600683210092003413a828d0a820c7c06a800100360c3c194843b00962c2c15c404b8036123402540d5801a09d406a855d001a012413a80d5061e0a342cf83c7052e0d1c2af823900020c7c19482ff012a02745ed8add09210356187841901aa000414d829d063e122c24783290c2215843568373057e1e8c06b40d5861e0c7c06a841900020c7c194809509221ff406bc8851d55035600d80010652123415a82b31cbe3baa05bc01b06e6138404f8e2c812b133400a4083803618dc131400d800200344ee804913be279c4cd8095010602a635089e881071674347886d159e21d4537886f002a000400d89e71dce22fc44086110c1e1f4404140958612266a03ec01b06e62c0c0898aaa801b000403e80d1108a01f4068814300360004243807d0de2034403f8a23011e141c5448dd90a7a27540908299093e13bc00689790886264c01c8482811f000429f407d8002023c5088a1300922824465807d01523ab424f896f012a1eb42b282d5136d02d6440809081530c24347886f012b22040008a110123202c00a408f80fa012404780c5012202a4756859d0b56081c50e88cf012a26e43d1855f1d9902a6024807d011e024418480a9143a150400d868f10de2d7c4408e690c2201343ea8297053a270c35682391cfa158a054c01b06120124347886f10ea21b45a38b5f14de2b3c59f861100f2022c04ac0c51316081c51a89b8812300045188a1b003615042ce83090d1e21bc43a886d16be39a45378acf0faa006c2a0871d069a0a5c03d81e9051e204203dc0010a82237c4c990b100f5023e03e804922520084047859d2801023e136801b0d1e21bc43a886d168e2d7c5378acf167e184424f89710117150438e860f11d901f6000801b134226b402480b5134626ac459807d0a5a265c347817110de21b4440860f159e005460d82450e7e020e340872880fb00044d180b5240a26b44d088b313560054148801b0d1e21bc43a886d0c2222045378acf0e3a1b4439f872a80f3006c2d581930b1e21bc5af888116c639a4308804d0c1e459439486ad0fed01260248061a3c616e49ea902c8093362c01f80491b1600047f440499b16050c010c001231d007600080d68037000400e4013911a260a006c1930b56150c5ef4007811626c2002c27916ee2caa000c007000200345da8bb3024e0014275815118e10036009801b000200346b4808f0142096405f8087029a0fdc640818503023b3c2f7400d8002004c00680a10db602fc3a38060801b0034009c01b0002001403f8013065e0d1c010807908ae0d540248083051a348405883c680930d1c1c88355002a0c7c1d684c3052e0e941a88233051a01242a4807c80f300040508005003602a401f4021800a000437586bd004231c4048802101a9004e002852d0036000403f8015016e314c0708df90bda0e441aa8013010601e424d85b1012a074c027407986aa1abc1c88a0113b617c407689fd1556013c437886d10f23e2404c8b6314aa1c7c03c40138142004c1fd85b31c12164c32c8c2b04f6514a070c0b7000a000437586bd18e2024405b80d581aa00043758fab2896377c69940d58036164400040b7800a14b400d800100fe008405080b7002602a60b2914500de33ac634877b286a3d541be837f017a446497980a90932047c1da40139bf20a5c00a90af01aa126c00940d58d5628047c389fc816f08cc00d4091816e4f349ff408f80360014000864f043635d2041c01b0002015e3278e0880370004002807f002a001c00d83a5063e0eb4261805701a21e940a8835109260d1c22b8c5307220d54910804900fb11943e5851b1725015e1d6831f014209d403f832f00ae06c403e8781010608e405f83c7060a064c14581f5007e06cc0a68086810720743e5828d0a820054261807f068e14b414b808302be027c1b48d9707aa1e7c3d387630e7612d407b40838c120a5c1608855106a20743d6801509860e9404187c50e9213cc31285231706) (ReplayFast.packedGroup 6 0x3a1c14b8549030a224a00dc01b099a039c00b81ff116d039e405829d0df6221443f854917c206145678b4f0536253c3688c5e803722fc37d89b080070a1428a8003061e0a4c20c4003824a0054142801b143a04444d689d7282a43dc001886f020e26544f4817f099a059c05e80390f82081200dc01b028e067c1aa8299036e047c0b08125050a04bc24f82b3026614241e683cf02ce02f40cb85a501ee08e401c83bf01ba32840aa401b833e005414290f700360e5c00684870b8a266c2668c1b21fa222c30c871f1c660f3200dc19f024a04a400a828521ee145433480e70346000c44887cb053243dc4ef90e70036133413e8c210bca14020d1c00311220a64331894f0e5e202425184cd183608144428889002e08620cfc015050a07744cc4125824a115c142830f051a106428a80b7063d04f66bf80f6824b00340d184c1024a04444d682ad13ad0496142800d0b8a068c1588161028e047c079812f053206dc1aa82b3079e0f3424f8157050204cc0cb85a501ee204401c83f708d2003c0be8125027a072c0cf820a832f0a643478aab10de21b404c91db04462b3c2a68709032d0ac614281a30982005415889a31332266c87b90fb043643f444285a50ae606144be849f18a615944b142b1801a0774156c3631c61086600188910cc6086439c40e7818a127c07342198fd61d441b082990432128c399827d0a9a042a0eec2b12099068e1428487002a068c4d681471332266c87b84cd072e3c7c156826283470a1400a81a302fe0034826829903ba43dc001946110de1a3c07384cd04fa15cc87e40e780061f2c14c88bf12d20e5c07341a3850a00540d18a1d0222275ca0a89e921ee000c266827d16021eb42ba85a51e0e26542b289c28347003414280150562068c0eec2990b8a121c08f81b706aa0acc8dc83cf0502055c29b84f117aa05440ca81dc85671f343e48b47030a2b3c34785731841068e1428015001a0ac40018891034613c470241a38b8a121c29b816900de068ca08805a856303cc4e688bb138a43dc266821b0df616944d7856513010ab6278936a853b234c37d89ba85270a3418f8457016f052400188910f960d8414c83a5016e23c41cb8c2100f60f3c0c386370f9d0a460e98b0110da21e426f8acf0e3e3b747438a66851f27340838980850b0a14119800c850b0a1c1858285001a154c334828f052227f44cf8113130e0dac2d2809504350a46334800d0aa60a1424d828e83a308b40e8428f933604bc45f89db13be260c1b581070b4a21b443c821b159e1c7c26e84db0a2e147c6488c1114cd0a161428287823a00fa142c30b04e227f44cf88c70226096437d89b484e3126c12c899b025e22fc4ef836b13620e742e58271068615dc10d4283825e000c4e2417189fe14c2028cd711ff63d5468c805080d317ec1a8401b803601a205cc01b0171011e00d817080030004023410b8036042a02ac00100a9089600d822484ff006c3e8427d80361c6a13dc01b0e990476000811c84ef0004141402f800200ba038c00100e10176000805c8407006c10142738002114a044c01b011109c600d883684df006c684426d8036345a135c01b16b909a600d923884c7006c666425f8036256212dc01b0e39095e00d8c1e84a3006c8c4424b800244c2124c001226509060008cf2847b006c57e42358036459a118c00125a108be0008478845b00049434229803624e2111c01b1ca908860008302843f000423a421d803624ba10dc01b1605085e0008700842b006c9cc421380024562108c0010dcd083e000931a80a30004028420d80024252102c01b1c5907fe00d930c83f7006c5f441f7800217520fac001200107c60008c8683df00046f641e7800247120ebc01b23ed074e00d8bcc83a3000421f404d803601320e4c0011961071e000842e838b00041af41c1803630d20dcc001217506de00090b6835f000482e41ad8036213a0d5c01b1f0d06a600083e4834f006c76d40e5803603920d0c01b1f11066e00d873e832f006c429419380361f1a0c7c01b0755063600d84ba830f006c597418580361d920c1c01b0fa9060600d8cd682fb0004277417b80362d020b2c01b0899058600088de82bf00041eb415b803612da0a9c01b067905460008a22829b0004195414b800227020a4c0010651051e00089aa827f00041914133800225e2097c00113cd049e0008a28823f000450d411380022812088c0011461041600d833a820700041c540ff8002284207bc001132503ce00089d481e3184444740eb825e23ea073c91d019e3f82041c00105320a5c4ea89c11ace00ba032c01b0b3a1a3c4368acf10ea29bc041860f0c2221e438f806511ca0e845e6847d0619019600d859d0a821c74041804900ca0dbc3cc91b51605038e00d859d0d1e21b4567887514de038c1b28e5281c7006c308859d0a821c74307872b10323a2a070c01b0d1e21b456786810e520dbc729407380360004511886f10da1f548de829700e5035e000901681ab26d41ce823e818f2b3c00d839d16821b2c597813b0f8502a61ce81ae80f301e40a140a3828618f42dc826a80f318f42f585b9090e19f496a8f328087010c0c78287028e0afc1ea829d02c63dc4051400d8002003403c842e80f7006c752407980020034643800d00f200049be40798002003464380010036)))) (q (q (ReplayFast.packedGroup 6 0x13845b1885914de22dc396870b108e1dd4011857f1ce60d74737408f800214b404181570006285c46b86fb1379022e1b5852d0b423e2c306826b043621d44368879073a29bc567871f116e182c06a40018006000408885c9135a287451585a106d64f6410d404d9f3a292c087870a8003000c026811f049604bc000808f0006049c13581471f1621d453784f1071e168424f8133017e0bb471f8498809b0a54166804d000622cc1c089a3134e37144cd868f0c1a09ac1cf886f10ea21b4440885914de2b3c305819b11c21cb40b2825b043a1df4045404d802e02d407280f910de21d44368879168e220442c8acf0e3e183406d88cf13be262c11f836b00f6182c026828b0b5a238406c81650ce9036e43788810c1a21e438f886d159e21d4537885916c60b3428a86230b4209ac1b586fd090a10dc06a88e10336059412d8e7301b5039605a800301ca1a3c52083410b61039605a801701ca08e4a3040e590de220430688790e3e21b4567887514de2d8c0f482cd0a2a1684135836b0dfa121421b80d511c2066c12d80db8d2e39ba05ac003142e02d4320823926a902d600180b513c503561b5807b046a188c2d080e101aa204c145861e81ab0384409807d0d120a6c29a825b18bd034e37d8346802f000c2528017065e0a3431183ad029210ec18f84d7044e087a00bc003094a0a5406d81570106005c46380ed168e035200bc4a5052a036c0418271002d020e001822d0105005e00184a5052a036c0ab80d301f221bc4368b4711022d8c567860d002e072406a86ff09f608d407241578006268c8ca826b134d036e0508239094a010c14a800301b60e044cf8dc502f1036e00190a9046e0a54001868f10de21d45a3888110b2036c306860b02ae231c6b789db1ce6070422588ec82af1a3c437888102f2000c0ab40db8006280406d89e282af036c47341558292181413a414f8bea0d4209ac29906c20812096c3a702e1044e2d9806f1c120fec5588659228a5152072c0e513d5006682189ea802f005c00c8716809b1834305804d0e1503e64778a411315027612481351935020e08f801f84d6049a001c003003e0c3c041801f061e000c07c852c81070c1c17f407f839a082202ac88112be3af4024401f852a000e00f8321000500864408c1b0041007e001801f0de2141c61d800300fe044c00f86f1151203cc1aa808301a20544283800d023e152409791bd0e1e1e7c04e82b7026617146ec8af1031201540b493848227000c00f86f10a0e044c092c48704aa2acc0a28f7e8227000c00f86f1151243dc283807f001a3fc462985c51bb22bc4260805502d208f40c49384803f000c910801f0141039e26389da8097152413e89db1306131c2d2821a803f010c00f85c313f9007e00f800301a242bc2a48df9000601fc14b801506d609f44ed84c70dfa0614442401f800601fc0688239003e054408f80f70a9201cc083401f8472000c068802f00fe00540a7886f051e1a3c87885a5003e261a021c12f0077126c089401f86c2131c24d801f04350086141899a8007003400185af050a006e030848707f607cc7e14003801a000c00d803f282201bc6348429188d006e00a8285001a006c0108a1d022226b41b58111090e17144f484cd0436127c2d2897b00962652010c01b00060a1400684870b8a0084a30804b00750086142800d0b8a121c00d80030086008401d812503a10086097804b0041010e142800d0b8a121c00d80030086039c01d8f4b024b0cd402f40e79336012c8c54043850a003400d8003002a0dac021803b066a017c0aa84cd043602f624f815680bf03041d882e680771714243850902ce02f429b849900aa09cc01d805f080221ac2b540438b8a121c02580410086039c24f88ab0df62592073c36b12d222fc4d885cb073a15dc54a8cd480870dac347821b099a010a020c0c107620102025c50902ce02f401c853700aa00ee23491b101b9006e00d8a1d022226b41b58015050a00344f484cd1016127c10d888512f616943d18995024a159451289c3042e152414b804a8037000c19b8015003622cc0a389a31336133401d897d0b4a041c10d886f10da0db41b78adb0fa62b3c128894f0da201de0708787086a10c43ac81a7092100ee142800d0036266c4d181251e8e26948c58549002a0a14006899b028e133445984870aca204403b8997232a0fbc1f08b8d24a23b542c6889305460a841b689050e1a101c3af401b850a00342e284870006005400d946101620cd401d841107ee003c09681d102aa039c24f868f02af16944b04155917e1bca096cc1500dd04a6010812e824b17142438df5032a37fc2f4867d001e118c1008410808722fc437886d10f22204567871f04fe1bf412886810982134459d872913c230446ff815728e214da00dc285001a000c00a801b0086233c08f89df131613344a081251371010e0068285002a006c0018043024a0742021c00d050a005400d80c50006145402180e70d1e169445786fb12fe049605f8b09001e0ebc08d40e7899a21bc44086fc808722fc4c1836b0b4a041c10d886f10da21e42688b63159e1c7c12886d10086038200dc0c50b8a121c0f4856510220fbc1fb800f04a637fc00d8a15119e047c4ef911b137213341b5823f052e00b41318ed50f5e026409681be8037006c116814b02a2) (q (ReplayFast.packedGroup 6 0x50a48978983099a43f202ac001001a2c8c02a4017872e21bc4368879002e2204567871f1622253c743812d0cc63b7421b92ca80e300043348015001a154c2ec8b2300aa008434781070b32260c2b4849f000a2582010c39706b621bc43c801711021c7c60d8b11117e008202ac015117627141478981099a21bc4368b470b4a086c56d8acf06da0dbc4a786d104a2038439781ed086a1d740da80f4809f2b3c52a82151d0e15dc8bb83a9137500ce1cb8032808b07e44c74041916e1ed44de403384d61a3c580886d10f2005c567871f1d0e008676e843714cd005e1cb81d2801b00cc0228dad001a282450989cb119627741358041141a1664756849b13f600044ee849f00aa25ba006c033008a36b40068a1d13d2275c4e185410b3a0d6c14f827d0d1e21bc436887903a61ee40c98a550e3e18442fd810502a60bac680400d800200cc0228dad001a005c46789df009e16640d88ead21e2008402ac0111021005e0198045001a36b42ce868f10de21d44368b5f14de2b3c52a8b3f0c223b9c00b8055009e01c2006cdad139a22ec4d7859d001a1a3c30881bd04ce21d443681d302da29bc5678a55009204ec36740719362430414f818f04bd00ce0198045822203cc0db800b01fe047c2ce868f10da2b3c743826b0a8221d4537825b0cc621e438f886f15b604bc0b08edd002a04b4340826f03061e1c3a28843054e1c2430a83e3008a10dc11d40338066282450989cb119642e44ee80411d5a08e46c3404184d60a443474033806628744f489d70b3a025458040338066010446789cd21ce277c02781b11d5a127c103404f86b61a3c580886d10f2074c26f8acf0e3e18447028c2100f625241e640418b3a1a3c43a8a6f10da2b3c773886f16be184459f860f01c20052019c04304b23ab4998886f16be220459f80330082013c2f680e30029013e4eb8241160101064879090806727f48f991b2805b07bc24d81f080430d6c2ce89b912e20a7c01087ad0f96032c69a40218aaa060a00bc12d01c6253c4db90cd053e0e8c785808904461de2006c20d139a22ec4eb89cb0cd20192005c2ab000300341198000800708d400c40018006000400a8033002e002c0a4843b065e0a341a38297063e133413e81ff0a961534305860d0a25002e00080170a5a0034010811f0006049c2d0812f00663e2c020855302960a5c0d5886f0446060c03e8f8b10ea216414b85a102c2013c52f8aab0132090c0054021802e14b40008033002a000c1b5802d142e277c4dc94611016133414b8885043607fc11e87af168e166404b849b031203e4076803900de01c44e6868d0042033400783f705ed00860008033052e005c29691c903660b5c77d838f0156008488c80dd028250d2038c0170a5a0004019802d13720a5c1b5801513be133411e827d02ee202c445871f110a1ebc3d1800d0aa6441c79f83a8805b0004019836b002e14b40068553002a01c42d08f8b0c16086c437887510da21e426684d316c629bc52a871f117e26c43068ecd05e20a5c026802d04461b140de910480e30004019836b002e14b400a800311ae278c4de880b099a127c14b8885043607fc13e87af0132152c2a685750e120b5c77d874f073602ca016c69702e500860018eb300e1005e00b828d00060cbc0a4800100660054006831f101622143fe87a3005a0084177816a805b00540a484cd0b3201d411c85d105fd008600180170292020400080730a0e005c0a48033002a0c7c405888517c20a3401084571f7a1864016402180e614540018017029200040198015063e202c445871f10fe1edc44287a3099a0a34197843b074a0a646cc8135064a09f457d80990a9a0bfc08582390ed600841e34073802e000c1978149000204fc628814e802f000400b8003024e047c2d080331f160104039807d86a60d543bd80f280e700040018017024e047c2d080331f160104628813f0a0e21d4537807301e60ecc7de809d005901ce0018001002e049c08f85a100663e2c00a812f0082176443a885910de1ee45b18161061200342a9829903422d341928223093e0ae40998099047204f4005404190ea29bc08f80010066000c1248213042215ec0394021851623ea00bc00100660c2400a80170042277ca30880b110a2d1c11c80f88043005c000803306d60c2400a85a11f16182c10d886f10ea21e426384cd004229bc38f89db117e18341d9802f0a0e0134372802da86a3a2406081b30b0e0fbc0434017800200cc18480b4800300040a483a5061e0a3420c80d300020c3c0ac80010832000c14681c7061e005c28a815f063e02dc22b831f00060cbc3118149087600b4442887f11161ff43d18be1159e1c7c05d839300f613c41c7807d00ea3e0402093bf08f6046c007407d80060cbc311823502920c3c1d2860d002a13344a787870e72182c3858d97013e1a2406f91f5092100b618f814901220c3a000c003000214b40068553005a04444d68a1d1456238c4e185a11f160dac14b887510da21e452f821b009e01f442c8a6f14aa1c7c30683990c160134396870b192a1dd43c38199037a2bdc739402d811e0004296808302ae00342a980170a2a022c46789df1372446c14b8a35005a127c3d187af013202a45cc80c70f91022e1b5852d0c4616847c5860d04d6022c0e0821b10de21d41ce839f09be) (ReplayFast.packedGroup 6 0x124392911b131606b401b84c50725013600f8035801a00c6000831d1656355405f805f1f6500a675684cd09a222fc4c189dd00fa277c308825701c1007e185814d0036005400f80a300da28e47569331043621bc43a886d048a2d7c5378acf167e00d40299045093613fc4fe836f0091007e000800d005216e400f402980020c7400690a70285007e01483b12631006e006801f003603fc01c85d3090e00c42098151071214a200fc0430037004411c830b0cd207a400d806b0936231c4fd81f3003d00c6000811109d20134408822d023e0fbc0e7401f80ca27f200dc1e9117e27744d882fd00ca07cc4ef400d80020034177801b22f2046400f909d24aa048c081824f00fe01ba00fc00b001a006c00f81188037021c00682ef006228e40b5801a810f000458e8031803600340188071147100c6006823901060224006823901061a8400d401f8062006e006801f22f228e400d8027804e000200dc00d003e010451c917905de016400d401f81620034043801f062a08c2044c67301120bf432f40898c0a1b52043c001001a08e400f82fd163a07d202ac5a11f4500ee24f81f0803f007c01d800d03e628e200fc0010076003400f802722f100ee01d800d00aa046451c8011800220442e9801081070bf40a5405580d6003201dc00d05de00ec02a805922f101f6189898280b30004002827924fa02fc84b82c528e20f0c0a291f9093202940d7840502fa03ea02ac00d00aa0c5411c813280ab0084006823900aa0164006823900aa00540068d7703d20b34177831512ce25bc4b4839706b615042668ed5220209f478f86350c5a221415284f109fe16f45f0826507de126406090d7197d01662ce831512dd015618a89708077003412c803b00830c4c07b403b84b2006e00681eb002a01b400685ed1e3e0c4c27a898680270674000400d8002003400980550035004e009800d0036010406b4013802603cc006801b0db6052c14f80d1041e03fc0c1886f1cb203dc61b806e8037004c08880f3001a006c2d9803b029606e414f83fb1c12164c30c81b303f500ee00680590037004c00d812701fe28f44368a55159e0444079800d0076052c5288f0b0c3202b201dc0130036049c07f8a3d022221b456780f317a621e438f8161001a4e4c07b81b71c0a0a2c0c383d3021a04c43a4401b802600342dc812f003600ea03dc633072501ce368801880db1334073405582260212009c001001a004c2d993fc8097401400040138286004c00680418c9e1b6c0744013801a012c00983fb002a010434785991486143a025c143002a004c00693930a1e1a3c4378881067e012a020d04710da2954567800d1e262d240204013800200340098084809f4a94000401380260184006404d8002121c2dc832700723cb41fc806d04b9007e00081d506361c0a009c001001a004c068801f03be050a00fc00d0db6004e009800d0b720fec6c582af001a3f2443f8acf002a0c2c2f691df148624fc1124013a8d20036009800d0251005e07784cf06b2229a006c001001a005c009811f01e6049c038814b053e29040e2886f163a060c2a080fe802701cc02a80b1003e003428380150026013c07c886f10ea21e444088590e3e0134266849f03cd013602785ad0c16007c4ef88bf138a0d6c1458b010c1a01341ea84c127a239ca027c017002a285c4f185a5099a013a039c00100aa2c740628017001a0054038807301f221bc440807b1e8601f44ef407b802e01cc07c8875161e21bc44089cd117627144d789810b42066c3058bc70c1a1c2c7544073942e2744123898f22d626f202ac017002a06c4347886f1102075c2668c7c803f007c050404f9602274200fc043002e015400f800d21e24d544368a5500e6013a02ac01f002e0054998886f1102012e0eb84c71491007e0008017002a2c740d8820d0d1e21bc44081d7099a01ea00bc01700aa012a00bc01f023e005c07b804b001a03440a8854901e6242c134814a802f012c006801700022c8c025800d0de2121c2e98039279e104c285946c80e30a24000404b8086007e025801f00ab005c006404b8142007e000800d003e01540258599163a01c2025c055003e00340688001001a005403990f1163a16944c0898d12fe0d6c14f804a80ab0154006801700aa028203ec9831362434c8b5407b9b46276a039c11500010156000801f001a171458e805500e3121c378850727462bc4220812102f90156000801f163a171400080150d1e21bc440827710da2954174804fa2e2126c8f885ec803f1a8400640178a0e1bc4092400d802e047c08881b7003e0034019c16f000100862e39428802f005400b8021143a275c51585a127ba2c02010c001002e00540068021119e273450b87b5163a03e2010c001002e0054006855300420e5c13588d70066169458e898e804322ec4e885a104d6182c306839f01c1005e00a800d002e28744eb89e9099a2c042cc85a52852265200bc669002a01c46d68017139a26e41ad829f13be133460d827d21fa21fc3db80b90bca060200bc0711b5a0054006805506b6008400b868f009e21fc60d89b113c20a7c928402180020d6c33485530bb22c8c010810712fe260c14f8c1b02ea21fa038c001002a003403889cd13be13345808599093e50a4174897080e30054006807100aa005c34781070b32))) (q (ReplayFast.packedGroup 6 0x6343cc86ad0e2612443ae80cf01ea018c1864011809e004a007c001002e0a3413a8419001e145400883c704ae0c7c00a8031068e20e430c852f0c6a0004062801909fe1ce43f584a68033000c0bd827b11210046008800f800209d408e800e802f0004001800b00320bfc13a8419051a005c1e3861108ae0e5c1ad831f0c1e00542668c1b04423c7c445863509fe1c7c48c40198002005c00c851508ae09d420c80c50042000c000828d078e095c1cb835b068e0be423088390f5a1ebc31a87b90f9a2f5c4a14021809a016200bc00100420a3413a82ff002a000c0058001063e106422b835b099a306c1108f1f111618d431b84ff002e001a010c00100060c7c22b835b051a09d42a08239060209f400a401b82ba098a00cc001050d003e000806900050036000803e801700041d2400382920006001800100f9000e0058003004a000405e80188017002c00185992851002e001800f0b3a0062001c00102520034005801500060004013802f00364154437888100420d4c04380a706960edc7aa80c316120282010c5850d6d002e0008129001600040108029004f009c0014021800600040109178805316f42fa831512e9002e000807d0036000c013802920ee000c013892b005617d446b800a8057000c0138001215500a600d8003004e332a005c68f10da2b3c005886f1102066c43a8a6f12b9009e006801f80de31a49f78088803700cc001400b873e01ea001c003000204a2001c00100fa000c00086410c0a003a001c6a10005001e078878680070054001800122f2002c10d8245266221bc5af8b3f10da2b3c43a8a6f06de003c00c8007225500660009460801f00048e7400b80524f72003c6d10091000e0a1800301a2001c0008641093e3892003c00301a231f2001c001000600ec118400383d200043348007023241544378b5f167e000c000849f12f625bc0328970800700044b489e913ba000c4ef4007809e00040094003862a0192000c01b0002049c00381f7000616b402580f6800f000400c80150036002c0038083001a1a3c0078113035200160f18004803302c4005c001003203dc00d800701061a3c43c871f10ea29bc07f814b024e003406b86070c12002c1c7822d004e007c08f40279d6a017200fc541045e1c62005c0010036049c1458161001a0cdc7fe810d0015006600d80d7000e0004041868f002a003c013800c801f21b45678b470002052c041801b024e0314088822d046a2d4c1c9866d0405001e000800d0036001c088804d024e01dc6aa838f0472010413588b1023d001e026943c8007006c0d880b10005001603c806e80030014119801b000e0004001c055008900060068001000a00c400a8007001e28e410d83530006141c661806f03ca01fc02980892246018493b4003801a006c0008031002a03140038a39001e086c3478875161e00644378adb08be21e438f87d3048a145400f860b00060dbc39687130e4e1db401b8035253600ac50e8bc7132900ae347886d159e01ca001c68f10da2b3c4e1836f0da2000a00fc00d0036000400280310aa6007c5154019848a22fc4f189b11306277c1b78260801f28e400085150036031426684d109a61ad445f89e31362260c2d890890c1a0a2c43c87130e3e1db407540078162001600280010036003406b8eb523c631a40074005803606c40028015001a035c63e84cd003228e4493821b06a60914003877b208d001e00d81b114721a3c566886d159e00ac368836f000d006600d80d7001a0064013c043007201bc6758655286a3d5412691188033006c823801b000a07d400680d703620e74844886d159e0b3c1c940079dda0062002c0010036003402680771aaa02fc042805f00ce51c40c88498800300041198015000a000400d813f001a035c5248051094a07cc51c850f03c218640804005804e000600d813f001a00b40008005094a0144003849b0036495a002c02d000228e400d808b11262d1c07c91d501d9000600a806d005a001400d800d009a05ac6aa8001094a0e3c02d90a706a642b476a408b803637e41ce839311ce126c6b7402d8162001600d802c800300140004089a4460002043c1bb0001021613c800080ff355c000407d810a000203cd2a7000101de59580008017002c1ba406b80160aa2030c0a50001016e162800080a70694000404f86360002026c31d0001010e1938000803700040b7800d0036138c02186a10037006c00680010b8a013ca08837700b602946ab403582c604c4095818c804b260c2d289de803f002c347886d159e21bc3e9888115b62d1c062800d066e133422f8c1b048a1b440cd801f030e08a453381ed086a10c424881a7011a34da00fc68f10de22040cd886d159e1b4460d8245099a2b6c22f87d3001a0cdc1cf911b129e01da00dc01f01fe006c02080f71cb221b4567886f022203140268035045a052c0c380150da2018408f82510a82099c397819300490136021801f803e006c0068337002a013402988e314261a644f4886f10ea133444087d314de18440cd80790c1e03c450e85bb0e261f8c2a0875d04da060c1ed811680a719a403c802b800228e40628ead266200a4437887510da2d7c5878a6f159e29540a18b3f0bb2014c4c48a09136e3ebc368802b129e0e7475786b31df9014e51c821b048a0314368836f01e2) (q (ReplayFast.packedGroup 4 0x5c28a800f010202c41e3828b051a01d4009860b0c1a005418f84cd1e86221c43f888b10b21efc38f80190002000c00580090cea0d6c00a816b00e20bbc17f8e7106320f3438583870046111c0ad40198012000c00584cd0c32189431385e9082a3ec40ad81370271005e003800100060204009813f18a1004e0008009063e0a3420c8623001e001c00180010102005400f84cd04410046058800f801200040aa4009800e00041974007800e0abc000801d1b16001e000832100660004001800b002e0cdc14682750a82106400782ff002a001c1e3859f0c22095c188831f099a183c0088009073a06f400c870b0e521e1c34080af243d002600580030a82167c26680110c1e0c4412b86110026006438587290e5a1e1c3ab87e90d0213fc4498891030a1f4c0c68117012601ac004818a8027002c00186110a820e8447087870e722214445870b0fca2f840c2836f02ba026c39e8093021201aa008c94f0c6a224c4488be10fa607f42bf4007800200540078017051a19a4000800303d20bfc19b82750a82106418f84cd00220d1c08c843d002613fc27e8007008e18dc0e183930aba224c3fe87af0191001e001800b099a001c00cc00306de006a009c003001613340bd889311222264308860f0ffa061444087d303261c7c150803d0336) (ReplayFast.packedGroup 2 0x68005001e015c00480050002000c00883c70516001c007801500de01e4115831f03b6076487f843d05f23b1a003c00501fa003a002c0070002000c0408011000e0004001800f00160014207400b800e000c000800f0102002c00f84568017001c00180090002)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h54 h58 h59 h64 h96 h100 h105 h107 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,Z4143,Z989,Z989⟩,(R u100 Z1829 100),(R u54 Z2761 54)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3874,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1163,(R u100 Z2048 100),Z2910⟩,⟨⟨Z633,(R Z3961 u109 109),Z633,Z633⟩,Z1384,(R Z2404 u43 43),(R Z3315 u96 96)⟩,⟨⟨(R u65 Z821 65),Z4034,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1525,(R Z2616 u59 59),Z3509⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3762,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1037,Z4159,Z1037,Z1037⟩,Z1869,Z2810⟩,⟨⟨Z442,Z3898,Z442,Z442⟩,(R u57 Z1231 57),(R u44 Z2242 44),(R u57 Z3111 57)⟩,⟨⟨(R u70 Z674 70),Z3977,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1409,(R u44 Z2453 44),Z3341⟩,⟨⟨Z876,Z4056,Z876,Z876⟩,(R u32 Z1544 32),Z2652,Z3564⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3806,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1074 6),(R u70 Z1946 70),Z2835⟩,⟨⟨(R u107 Z519 107),(R Z3918 u106 106),(R u107 Z519 107),(R u107 Z519 107)⟩,Z1306,Z2329,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u71 Z714 71),Z3999,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1454,(R u57 Z2490 57),Z3408⟩,⟨⟨Z913,Z4075,Z913,Z913⟩,(R Z1583 u96 96),(R u100 Z2683 100),Z3602⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3835,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1126 7),(R u71 Z1994 71),Z2855⟩,⟨⟨(R Z577 u108 108),Z3936,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1354,Z2348,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u32 Z758 32),Z4015,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1488,(R u54 Z2560 54),Z3456⟩,⟨⟨Z947,(R Z4118 u106 106),Z947,Z947⟩,Z1693,(R u54 Z2706 54),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z999,Z4147,Z999,Z999⟩,(R (R u100 Z1846 100) u108 108),(R u54 Z2766 54)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3878,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1178 32),Z2061,(R u57 Z2927 57)⟩,⟨⟨(R u6 Z642 6),Z3965,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1388 32),(R u107 Z2415 107),Z3319⟩,⟨⟨Z845,Z4041,Z845,Z845⟩,(R Z1530 u96 96),(R Z2620 u59 59),Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3776,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1045,Z4163,Z1045,Z1045⟩,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2814⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z3902,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,Z1237,Z2278,(R u57 Z3118 57)⟩,⟨⟨Z686,Z3981,Z686,Z686⟩,Z1416,Z2465,Z3372⟩,⟨⟨Z884,Z4060,Z884,Z884⟩,Z1552,Z2660,Z3570⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3816,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),(R u7 Z1965 7),Z2839⟩,⟨⟨(R u44 Z531 44),Z3924,(R u44 Z531 44),(R u44 Z531 44)⟩,(R (R Z1319 u89 89) u122 122),Z2333,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4003,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2499 57),Z3415⟩,⟨⟨Z924,Z4082,Z924,Z924⟩,(R u32 Z1595 32),(R u100 Z2687 100),Z3614⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3841,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1132,(R u71 Z2002 71),Z2859⟩,⟨⟨Z584,Z3943,Z584,Z584⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2376 u106 106) u109 109),Z3292⟩,⟨⟨Z778,(R Z4021 u106 106),Z778,Z778⟩,(R u32 Z1493 32),(R (R (R Z2589 u113 113) u118 118) u122 122),Z3470⟩,⟨⟨Z951,(R Z4122 u106 106),Z951,Z951⟩,(R Z1716 u36 36),(R (R (R Z2747 u113 113) u118 118) u125 125),Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3739,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,⟨Z1003,Z4151,Z1003,Z1003⟩,(R (R u100 Z1850 100) u108 108),(R u54 Z2771 54)⟩,⟨⟨(R u1 Z379 1),Z3882,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1196,(R (R Z2142 u41 41) u58 58),Z3096⟩,⟨⟨(R u6 Z650 6),Z3969,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1392 32),(R u107 Z2427 107),Z3323⟩,⟨⟨Z858,Z4045,Z858,Z858⟩,(R u32 Z1535 32),(R (R Z2642 u113 113) u123 123),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1057,Z4167,Z1057,Z1057⟩,(R u54 (R u6 Z1915 6) 54),Z2820⟩,⟨⟨Z486,Z3906,Z486,Z486⟩,Z1274,Z2286,Z3158⟩,⟨⟨(R u7 Z695 7),Z3985,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1423 u96 96),Z2475,Z3378⟩,⟨⟨Z894,(R Z4066 u106 106),Z894,Z894⟩,Z1572,Z2675,Z3577⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3825,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1100 70),(R u7 Z1973 7),Z2844⟩,⟨⟨(R u44 Z545 44),Z3928,(R u44 Z545 44),(R u44 Z545 44)⟩,Z1336,Z2337,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4007,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2506 57),Z3425⟩,⟨⟨Z929,Z4086,Z929,Z929⟩,(R (R u32 Z1611 32) u64 64),Z2691,Z3619⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3860,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),Z2011,(R u54 Z2872 54)⟩,⟨⟨Z596,Z3947,Z596,Z596⟩,(R u32 Z1376 32),Z2382,Z3298⟩,⟨⟨Z792,Z4026,Z792,Z792⟩,Z1499,Z2594,Z3488⟩,⟨⟨Z964,(R Z4135 u109 109),Z964,Z964⟩,Z1758,(R (R Z2752 u113 113) u125 125),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3757,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1022,Z4155,Z1022,Z1022⟩,Z1860,Z2806⟩,⟨⟨Z431,Z3886,Z431,Z431⟩,(R u57 Z1223 57),(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z667 70),Z3973,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1399,(R u44 Z2440 44),Z3333⟩,⟨⟨Z868,Z4049,Z868,Z868⟩,(R u32 Z1539 32),Z2647,Z3550⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3789,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u54 (R u6 Z1067 6) 54),(R u70 Z1935 70),Z2829⟩,⟨⟨(R Z500 u43 43),Z3910,(R Z500 u43 43),(R Z500 u43 43)⟩,(R Z1292 u58 58),(R Z2298 u41 41),Z3200⟩,⟨⟨(R u7 Z703 7),(R Z3993 u106 106),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1449,(R Z2484 u108 108),Z3385⟩,⟨⟨Z903,Z4071,Z903,Z903⟩,Z1578,(R u100 Z2679 100),Z3591⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3829,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),(R u7 Z1978 7),Z2849⟩,⟨⟨Z567,Z3932,Z567,Z567⟩,(R Z1345 u59 59),Z2342,Z3247⟩,⟨⟨(R u32 Z745 32),Z4011,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1484 32),(R u54 Z2548 54),Z3443⟩,⟨⟨Z937,(R (R Z4114 u106 106) u109 109),Z937,Z937⟩,(R u1 Z1647 1),Z2700,Z3629⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3864,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1153 71),(R u100 Z2038 100),(R Z2906 u118 118)⟩,⟨⟨(R Z606 u5 5),Z3951,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u32 Z1380 32),Z2390,Z3307⟩,⟨⟨(R u1 Z804 1),Z4030,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,Z2607,Z3498⟩,⟨⟨Z975,(R Z4139 u109 109),Z975,Z975⟩,(R u100 Z1778 100),(R u54 Z2757 54),Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3725,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z991,Z4144,Z991,Z991⟩,(R u100 Z1831 100),(R u54 Z2762 54)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3875,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1168 32),(R u100 Z2049 100),(R Z2911 u118 118)⟩,⟨⟨(R u6 Z635 6),(R Z3962 u109 109),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1385,(R Z2407 u43 43),(R Z3316 u96 96)⟩,⟨⟨(R u65 Z824 65),(R Z4037 u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,Z2617,Z3510⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3763,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1039,Z4160,Z1039,Z1039⟩,(R Z1874 u5 5),Z2811⟩,⟨⟨Z443,Z3899,Z443,Z443⟩,(R u57 Z1232 57),(R u44 (R (R Z2245 u36 36) u43 43) 44),(R u57 Z3112 57)⟩,⟨⟨(R u70 Z676 70),Z3978,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1410,(R Z2459 u64 64),Z3351⟩,⟨⟨Z878,Z4057,Z878,Z878⟩,Z1547,Z2654,Z3566⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3810,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u54 (R u6 Z1076 6) 54),(R u70 Z1949 70),Z2836⟩,⟨⟨(R Z521 u73 73),(R Z3921 u109 109),(R Z521 u73 73),(R Z521 u73 73)⟩,Z1312,Z2330,(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u71 Z717 71),Z4000,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,(R u57 Z2493 57),Z3410⟩,⟨⟨Z916,Z4076,Z916,Z916⟩,(R Z1584 u96 96),Z2684,Z3606⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3837,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1127 7),(R u71 Z1997 71),Z2856⟩,⟨⟨(R Z578 u108 108),Z3937,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1365,Z2351,(R Z3262 u123 123)⟩,⟨⟨Z761,Z4016,Z761,Z761⟩,Z1490,(R Z2565 u58 58),Z3458⟩,⟨⟨Z948,(R Z4119 u106 106),Z948,Z948⟩,Z1701,(R u54 Z2707 54),Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3733,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1000,Z4148,Z1000,Z1000⟩,(R (R u100 Z1847 100) u108 108),(R u54 Z2767 54)⟩,⟨⟨(R u1 Z370 1),Z3879,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1181 32),(R u44 Z2128 44),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨(R u6 Z644 6),Z3966,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,Z2416,Z3320⟩,⟨⟨Z847,Z4042,Z847,Z847⟩,(R Z1531 u96 96),Z2627,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3778,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1048,Z4164,Z1048,Z1048⟩,(R (R (R Z1903 u69 69) u97 97) u109 109),Z2815⟩,⟨⟨Z474,Z3903,Z474,Z474⟩,Z1269,Z2279,(R u57 Z3122 57)⟩,⟨⟨(R u7 Z688 7),Z3982,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1417,Z2469,Z3373⟩,⟨⟨Z886,Z4061,Z886,Z886⟩,Z1553,Z2662,Z3572⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3817,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R u7 Z1967 7),Z2840⟩,⟨⟨(R u44 Z534 44),Z3925,(R u44 Z534 44),(R u44 Z534 44)⟩,(R (R Z1320 u89 89) u122 122),Z2334,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4004,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2502 57),Z3417⟩,⟨⟨Z925,Z4083,Z925,Z925⟩,(R u32 Z1601 32),Z2688,Z3615⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3854,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1139 71),(R u71 Z2003 71),(R u54 Z2862 54)⟩,⟨⟨Z586,Z3944,Z586,Z586⟩,(R Z1373 u123 123),(R (R Z2377 u106 106) u109 109),Z3293⟩,⟨⟨(R Z786 u96 96),(R Z4023 u109 109),(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1494 32),(R (R Z2591 u113 113) u122 122),Z3471⟩,⟨⟨Z952,(R Z4132 u109 109),Z952,Z952⟩,(R u100 Z1731 100),(R (R (R Z2748 u113 113) u118 118) u125 125),Z3663⟩⟩⟩,⟨⟨⟨⟨Z35,Z3746,Z35,Z35⟩,⟨Z1004,Z4152,Z1004,Z1004⟩,(R (R u100 Z1851 100) u108 108),(R u54 Z2776 54)⟩,⟨⟨(R u1 Z385 1),Z3883,(R u1 Z385 1),(R u1 Z385 1)⟩,(R Z1210 u96 96),(R u107 (R u105 Z2209 105) 107),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨(R u6 Z651 6),Z3970,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1393 32),(R Z2432 u109 109),Z3327⟩,⟨⟨Z860,Z4046,Z860,Z860⟩,(R u32 Z1536 32),(R (R Z2644 u113 113) u123 123),Z3539⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1060 6),(R u54 (R u6 Z1921 6) 54),Z2821⟩,⟨⟨(R Z496 u43 43),Z3907,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1275,Z2291,(R u54 Z3166 54)⟩,⟨⟨(R u7 Z697 7),Z3986,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1426 u96 96),Z2477,Z3380⟩,⟨⟨Z898,(R Z4068 u109 109),Z898,Z898⟩,Z1573,(R u100 Z2676 100),Z3579⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3826,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1110,(R u7 Z1974 7),Z2845⟩,⟨⟨Z548,Z3929,Z548,Z548⟩,Z1339,Z2339,(R Z3237 u59 59)⟩,⟨⟨(R u71 Z732 71),Z4008,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2541,Z3427⟩,⟨⟨Z931,Z4087,Z931,Z931⟩,(R (R u32 Z1612 32) u64 64),(R u100 Z2692 100),Z3620⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3861,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),Z2019,(R u54 Z2875 54)⟩,⟨⟨Z599,Z3948,Z599,Z599⟩,Z1377,Z2384,Z3301⟩,⟨⟨(R u1 Z795 1),Z4027,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1500,Z2595,Z3489⟩,⟨⟨Z972,(R Z4136 u109 109),Z972,Z972⟩,(R (R Z1768 u36 36) u43 43),(R u54 Z2754 54),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3758,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1025 u5 5),Z4156,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1863,Z2807⟩,⟨⟨Z434,Z3895,Z434,Z434⟩,(R u57 Z1225 57),(R u44 Z2235 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u70 Z668 70),Z3974,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1403,(R u44 Z2442 44),Z3335⟩,⟨⟨Z870,(R Z4052 u106 106),Z870,Z870⟩,(R u32 Z1540 32),Z2648,Z3557⟩⟩,⟨⟨⟨Z188,Z3792,Z188,Z188⟩,(R u6 Z1069 6),(R u70 Z1938 70),Z2830⟩,⟨⟨Z506,Z3911,Z506,Z506⟩,(R Z1293 u58 58),(R Z2299 u41 41),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨(R u7 Z704 7),(R Z3994 u106 106),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1450,Z2485,Z3386⟩,⟨⟨Z905,Z4072,Z905,Z905⟩,Z1579,Z2680,Z3593⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3830,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1120 7),Z1979,Z2850⟩,⟨⟨Z574,Z3933,Z574,Z574⟩,(R Z1346 u59 59),Z2343,Z3257⟩,⟨⟨(R u32 Z749 32),Z4012,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1485 32),Z2551,Z3445⟩,⟨⟨Z939,(R Z4115 u106 106),Z939,Z939⟩,(R u1 Z1653 1),(R u54 Z2701 54),Z3632⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3866,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1155 71),(R u100 Z2042 100),(R Z2907 u118 118)⟩,⟨⟨Z609,Z3952,Z609,Z609⟩,(R u32 Z1381 32),Z2392,(R Z3312 u96 96)⟩,⟨⟨(R u1 Z806 1),Z4031,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,Z2610,Z3500⟩,⟨⟨Z976,Z4140,Z976,Z976⟩,(R u107 (R u100 Z1780 100) 107),(R u54 Z2758 54),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z992,Z4145,Z992,Z992⟩,(R u100 Z1832 100),(R u54 Z2764 54)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3876,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1172 32),Z2051,(R u57 Z2923 57)⟩,⟨⟨(R u6 Z638 6),Z3963,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1386 32),(R u107 Z2413 107),Z3317⟩,⟨⟨(R u65 Z830 65),(R Z4039 u109 109),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1528 u96 96),(R Z2618 u59 59),Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3764,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,Z4161,Z1041,Z1041⟩,(R Z1875 u5 5),Z2812⟩,⟨⟨Z459,Z3900,Z459,Z459⟩,(R u57 Z1234 57),(R u44 (R (R Z2247 u36 36) u43 43) 44),(R u57 Z3116 57)⟩,⟨⟨(R u70 Z677 70),Z3979,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1411,Z2463,Z3352⟩,⟨⟨Z880,Z4058,Z880,Z880⟩,Z1549,Z2656,Z3568⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3811,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u54 (R u6 Z1077 6) 54),Z1958,Z2837⟩,⟨⟨Z527,(R Z3922 u109 109),Z527,Z527⟩,(R (R Z1317 u89 89) u122 122),Z2331,Z3211⟩,⟨⟨(R u71 Z720 71),Z4001,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R u57 Z2496 57),Z3412⟩,⟨⟨Z919,(R Z4079 u106 106),Z919,Z919⟩,(R Z1585 u96 96),(R u100 Z2685 100),Z3612⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3839,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1129 7),(R u71 Z1999 71),Z2857⟩,⟨⟨(R Z579 u108 108),Z3938,(R Z579 u108 108),(R Z579 u108 108)⟩,(R (R Z1370 u89 89) u123 123),Z2369,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z769,Z4017,Z769,Z769⟩,Z1491,Z2583,Z3465⟩,⟨⟨Z949,(R Z4120 u106 106),Z949,Z949⟩,Z1710,Z2713,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1001,Z4149,Z1001,Z1001⟩,(R u100 Z1848 100),(R u54 Z2768 54)⟩,⟨⟨(R u1 Z373 1),Z3880,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1186,(R u44 Z2130 44),Z3052⟩,⟨⟨(R u6 Z647 6),Z3967,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1390,Z2418,Z3321⟩,⟨⟨Z854,Z4043,Z854,Z854⟩,(R Z1533 u96 96),Z2639,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3780,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1051 u69 69),Z4165,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1905,Z2817⟩,⟨⟨Z477,Z3904,Z477,Z477⟩,Z1271,Z2280,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z691 7),Z3983,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,Z2470,Z3375⟩,⟨⟨Z889,Z4062,Z889,Z889⟩,Z1560,Z2665,Z3574⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3823,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1095 70),(R u7 Z1968 7),Z2841⟩,⟨⟨(R u44 Z537 44),Z3926,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1322,Z2335,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4005,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),(R u57 Z2503 57),Z3422⟩,⟨⟨Z926,Z4084,Z926,Z926⟩,(R (R u32 Z1609 32) u64 64),(R u100 Z2689 100),Z3616⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3858,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),(R u71 Z2004 71),(R u54 Z2863 54)⟩,⟨⟨Z587,Z3945,Z587,Z587⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2378 u106 106) u109 109),Z3295⟩,⟨⟨(R Z789 u96 96),Z4024,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1496 32),(R (R (R Z2592 u113 113) u118 118) u122 122),Z3472⟩,⟨⟨Z953,(R Z4133 u109 109),Z953,Z953⟩,(R (R Z1744 u97 97) u106 106),(R (R Z2750 u118 118) u125 125),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3754,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1013,Z4153,Z1013,Z1013⟩,Z1852,(R u54 Z2777 54)⟩,⟨⟨(R Z391 u41 41),Z3884,(R Z391 u41 41),(R Z391 u41 41)⟩,(R Z1213 u96 96),(R u107 (R u105 Z2211 105) 107),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z656,Z3971,Z656,Z656⟩,(R u32 Z1394 32),Z2435,Z3328⟩,⟨⟨Z863,Z4047,Z863,Z863⟩,(R u32 Z1537 32),(R Z2645 u123 123),Z3545⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,(R u6 Z1063 6),(R u54 (R u6 Z1924 6) 54),Z2823⟩,⟨⟨(R Z498 u43 43),Z3908,(R Z498 u43 43),(R Z498 u43 43)⟩,Z1277,Z2292,(R u54 Z3178 54)⟩,⟨⟨(R u7 Z700 7),Z3987,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1427 u96 96),(R Z2482 u108 108),Z3382⟩,⟨⟨Z900,Z4069,Z900,Z900⟩,Z1575,Z2677,Z3581⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3827,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),(R u7 Z1976 7),Z2846⟩,⟨⟨Z559,Z3930,Z559,Z559⟩,Z1343,Z2340,Z3245⟩,⟨⟨Z735,Z4009,Z735,Z735⟩,(R u32 Z1482 32),(R u54 Z2542 54),Z3434⟩,⟨⟨Z933,Z4088,Z933,Z933⟩,(R (R u32 Z1613 32) u64 64),(R u100 Z2693 100),Z3623⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3862,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),Z2025,(R Z2884 u64 64)⟩,⟨⟨(R Z601 u5 5),Z3949,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1378,Z2385,Z3302⟩,⟨⟨(R u1 Z798 1),Z4028,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1506,Z2598,Z3491⟩,⟨⟨Z973,(R Z4137 u109 109),Z973,Z973⟩,(R (R Z1771 u36 36) u43 43),(R u54 Z2755 54),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3759,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1027 u5 5),Z4157,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1864,Z2808⟩,⟨⟨Z437,Z3896,Z437,Z437⟩,(R u57 Z1226 57),(R u44 Z2236 44),(R u57 Z3106 57)⟩,⟨⟨(R u70 Z670 70),Z3975,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1404,(R u44 Z2446 44),Z3337⟩,⟨⟨Z873,(R Z4054 u109 109),Z873,Z873⟩,(R u32 Z1541 32),Z2649,Z3560⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3803,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1071 6),(R u70 Z1940 70),Z2833⟩,⟨⟨(R u107 Z507 107),Z3912,(R u107 Z507 107),(R u107 Z507 107)⟩,(R Z1294 u58 58),(R Z2301 u41 41),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R u7 Z706 7),(R Z3997 u109 109),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1451,(R Z2486 u108 108),Z3388⟩,⟨⟨Z907,Z4073,Z907,Z907⟩,(R Z1581 u96 96),(R u100 Z2681 100),Z3595⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3832,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1122 7),(R u71 Z1988 71),Z2853⟩,⟨⟨(R Z575 u108 108),Z3934,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1347 u59 59),Z2345,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u32 Z751 32),Z4013,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1486,(R u54 Z2553 54),Z3446⟩,⟨⟨Z942,(R Z4116 u106 106),Z942,Z942⟩,(R u1 Z1659 1),(R u54 Z2703 54),Z3635⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3868,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1156 71),(R u100 Z2043 100),(R Z2908 u118 118)⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R Z3957 u106 106),(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R u32 Z1382 32),Z2396,(R Z3313 u96 96)⟩,⟨⟨(R u1 Z808 1),Z4032,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1516,Z2613,Z3501⟩,⟨⟨Z977,Z4141,Z977,Z977⟩,(R u107 Z1789 107),(R u54 Z2759 54),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z998,Z4146,Z998,Z998⟩,(R u100 Z1835 100),(R u54 Z2765 54)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3877,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1174 32),(R u100 Z2054 100),(R u57 Z2925 57)⟩,⟨⟨(R u6 Z641 6),Z3964,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1387 32),(R u107 Z2414 107),Z3318⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4040,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1529 u96 96),(R Z2619 u59 59),Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3775,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1043,Z4162,Z1043,Z1043⟩,Z1881,Z2813⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z3901,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,(R u57 Z1235 57),(R u44 (R (R Z2248 u36 36) u43 43) 44),(R u57 Z3117 57)⟩,⟨⟨(R u70 Z679 70),Z3980,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1415,Z2464,Z3353⟩,⟨⟨Z882,Z4059,Z882,Z882⟩,Z1550,Z2658,Z3569⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3813,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1086 70),(R u7 Z1962 7),Z2838⟩,⟨⟨Z528,Z3923,Z528,Z528⟩,(R (R Z1318 u89 89) u122 122),Z2332,Z3231⟩,⟨⟨(R u71 Z721 71),Z4002,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,(R u57 Z2497 57),Z3413⟩,⟨⟨Z921,(R Z4081 u109 109),Z921,Z921⟩,(R u32 Z1589 32),Z2686,Z3613⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3840,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1130 7),(R u71 Z2000 71),Z2858⟩,⟨⟨Z580,Z3939,Z580,Z580⟩,(R (R Z1371 u89 89) u123 123),Z2371,Z3291⟩,⟨⟨Z772,Z4018,Z772,Z772⟩,(R u32 Z1492 32),(R (R (R Z2588 u113 113) u118 118) u122 122),Z3469⟩,⟨⟨Z950,(R Z4121 u106 106),Z950,Z950⟩,(R Z1715 u36 36),Z2726,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,Z4150,Z1002,Z1002⟩,(R (R u100 Z1849 100) u108 108),(R u54 Z2770 54)⟩,⟨⟨(R u1 Z376 1),Z3881,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1193,(R u44 Z2132 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z648 6),Z3968,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1391,(R u107 Z2425 107),Z3322⟩,⟨⟨Z856,Z4044,Z856,Z856⟩,Z1534,(R (R Z2641 u113 113) u123 123),Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3782,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1053 u69 69),Z4166,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1912 6),Z2819⟩,⟨⟨Z480,Z3905,Z480,Z480⟩,Z1272,Z2284,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z694 7),Z3984,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1422 u96 96),Z2471,Z3376⟩,⟨⟨Z892,Z4063,Z892,Z892⟩,Z1571,Z2674,Z3575⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3824,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1097 70),(R u7 Z1971 7),Z2843⟩,⟨⟨(R u44 Z540 44),Z3927,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1333,Z2336,(R Z3235 u64 64)⟩,⟨⟨(R u71 Z729 71),Z4006,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2505 57),Z3424⟩,⟨⟨Z928,Z4085,Z928,Z928⟩,(R (R u32 Z1610 32) u64 64),(R u100 Z2690 100),Z3617⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3859,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),Z2005,Z2869⟩,⟨⟨Z590,Z3946,Z590,Z590⟩,Z1375,(R (R Z2380 u106 106) u109 109),Z3296⟩,⟨⟨(R Z791 u96 96),Z4025,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1497 32),(R (R Z2593 u118 118) u122 122),Z3473⟩,⟨⟨Z956,(R Z4134 u109 109),Z956,Z956⟩,Z1746,(R (R (R Z2751 u113 113) u118 118) u125 125),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3756,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1019,Z4154,Z1019,Z1019⟩,Z1854,(R u54 Z2778 54)⟩,⟨⟨Z421,Z3885,Z421,Z421⟩,(R u57 Z1220 57),(R u107 Z2214 107),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R u70 Z664 70),Z3972,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R u44 Z2436 44),Z3331⟩,⟨⟨Z866,Z4048,Z866,Z866⟩,(R u32 Z1538 32),(R (R Z2646 u113 113) u123 123),Z3546⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3787,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1065 6),(R u54 (R u6 Z1925 6) 54),Z2824⟩,⟨⟨(R Z499 u43 43),Z3909,(R Z499 u43 43),(R Z499 u43 43)⟩,(R Z1291 u58 58),(R Z2297 u41 41),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3988,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1428,(R Z2483 u108 108),Z3384⟩,⟨⟨Z902,Z4070,Z902,Z902⟩,Z1576,Z2678,Z3589⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3828,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),(R u7 Z1977 7),Z2847⟩,⟨⟨Z561,Z3931,Z561,Z561⟩,(R Z1344 u59 59),Z2341,Z3246⟩,⟨⟨Z739,Z4010,Z739,Z739⟩,(R u32 Z1483 32),Z2545,Z3441⟩,⟨⟨Z935,Z4089,Z935,Z935⟩,(R u1 Z1644 1),Z2695,Z3625⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3863,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R Z2033 u36 36),Z2890⟩,⟨⟨(R Z602 u5 5),Z3950,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1379,Z2386,Z3304⟩,⟨⟨(R u1 Z802 1),Z4029,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,Z2601,Z3495⟩,⟨⟨Z974,(R Z4138 u109 109),Z974,Z974⟩,(R u107 (R u100 Z1777 100) 107),(R u54 Z2756 54),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3760,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1035,Z4158,Z1035,Z1035⟩,Z1866,Z2809⟩,⟨⟨Z440,Z3897,Z440,Z440⟩,(R u57 Z1229 57),(R u44 Z2239 44),(R u57 Z3110 57)⟩,⟨⟨(R u70 Z673 70),Z3976,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1405,(R u44 Z2448 44),Z3339⟩,⟨⟨Z875,Z4055,Z875,Z875⟩,(R u32 Z1543 32),Z2651,Z3563⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3805,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u54 (R u6 Z1073 6) 54),(R u70 Z1944 70),Z2834⟩,⟨⟨(R u107 Z510 107),(R Z3917 u106 106),(R u107 Z510 107),(R u107 Z510 107)⟩,(R Z1295 u58 58),(R Z2302 u41 41),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z709,(R Z3998 u109 109),Z709,Z709⟩,Z1453,(R Z2487 u108 108),Z3390⟩,⟨⟨Z911,Z4074,Z911,Z911⟩,(R Z1582 u96 96),Z2682,Z3596⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3833,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1124 7),(R u71 Z1993 71),Z2854⟩,⟨⟨(R Z576 u108 108),Z3935,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1348 u59 59),Z2346,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u32 Z755 32),Z4014,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1487,(R u54 Z2554 54),Z3452⟩,⟨⟨Z945,(R Z4117 u106 106),Z945,Z945⟩,(R Z1661 u41 41),(R u54 Z2704 54),Z3641⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3873,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1158,Z2045,(R Z2909 u118 118)⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),(R Z3958 u106 106),(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,Z1383,Z2398,(R Z3314 u96 96)⟩,⟨⟨(R u1 Z811 1),Z4033,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,(R Z2615 u59 59),Z3508⟩,⟨⟨Z985,Z4142,Z985,Z985⟩,(R u100 Z1826 100),(R u54 Z2760 54),Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
