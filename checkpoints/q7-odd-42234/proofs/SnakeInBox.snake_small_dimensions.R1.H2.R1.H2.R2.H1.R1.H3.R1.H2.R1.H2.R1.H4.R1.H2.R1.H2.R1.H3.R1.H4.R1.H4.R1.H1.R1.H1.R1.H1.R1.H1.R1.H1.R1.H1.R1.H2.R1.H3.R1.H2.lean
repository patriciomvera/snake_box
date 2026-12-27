import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2446676 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 1153058410315055288) (lf 548883) (lf 548883)) (node (lf 31339370061861) (lf 105565599039546) (lf 31339370061861) (lf 31339370061861)) (lf 11806208975238779568176) (lf 16980336797)) (node (node (lf 10256632915856673923090) (lf 3391763) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4228243495) (lf 136355548954736) (lf 4228243495) (lf 4228243495)) (lf 56630687948871) (lf 7181459491)) (node (node (lf 837756402579759250) (lf 3178821) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366442385556) (lf 1695823) (lf 109412288176133265261412394)) (node (node (lf 1008911880453062808) (lf 3441009) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 105016045559963) (lf 12617996333166656798742) (lf 13503521126143666798638))) (node (node (node (lf 1417373) (lf 141304224653501) (lf 1417373) (lf 1417373)) (node (lf 828755251310133384) (lf 128655746220096) (lf 828755251310133384) (lf 828755251310133384)) (lf 141300197728417) (lf 53332690034767)) (node (node (lf 963870386419851410) (lf 3178785) (lf 963870386419851410) (lf 963870386419851410)) (lf 35737416605737) (lf 13356277897) (lf 13134550210374361710628)) (node (node (lf 1319069) (lf 3342673) (lf 1319069) (lf 1319069)) (lf 105015642742935) (lf 16040714443) (lf 62129722712165)) (node (node (lf 8338730055520019054755) (lf 3539321) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311901) (lf 66526426882133) (lf 62129856946225))) (node (node (node (lf 3422740499) (lf 1157563658807279808) (lf 3422740499) (lf 3422740499)) (node (lf 129205167055019) (lf 125358687682646) (lf 129205167055019) (lf 129205167055019)) (lf 6644359235) (lf 1008928926708973774)) (node (node (lf 101715094462601) (lf 3162411) (lf 101715094462601) (lf 101715094462601)) (lf 864788446912544936) (lf 12175256455500821782594) (lf 13208364209916567142438)) (node (node (lf 14966595743) (lf 3211615) (lf 14966595743) (lf 14966595743)) (lf 66524816023593) (lf 15101206733) (lf 110016382146554406048989228)) (node (node (lf 1026915284316102818) (lf 117657945423896) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139101174472877) (lf 16711885015) (lf 1153054011731607728))) (node (node (node (lf 10268876947) (lf 3383707) (lf 10268876947) (lf 10268876947)) (node (lf 11611234469) (lf 1835104) (lf 11611234469) (lf 11611234469)) (lf 1459221259950268482) (lf 141302345490641)) (node (node (lf 50029859676187) (lf 3473719) (lf 50029859676187) (lf 50029859676187)) (lf 12282388643) (lf 5436448843) (lf 66528037642343)) (node (node (lf 53330676293661) (lf 3408231) (lf 53330676293661) (lf 53330676293661)) (lf 12416524441) (lf 1531272257522516036) (lf 139104127590605)) (node (node (lf 127005338443943) (lf 128654135607336) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 12765696389844703002698) (lf 16577781975)))) (node (node (node (node (lf 1597587) (lf 8389615707) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 123157785346106) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208974138999439392) (lf 16980385997)) (node (node (lf 118207768879251) (lf 3277077) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702699) (lf 2031736) (lf 11879702699) (lf 11879702699)) (lf 14430036163) (lf 15369789603)) (node (node (lf 1286173) (lf 3162439) (lf 1286173) (lf 1286173)) (lf 30239992635415) (lf 7449747535) (lf 131407546245291)) (node (node (lf 3422855203) (lf 3391859) (lf 3422855203) (lf 3422855203)) (lf 855787295844221098) (lf 135804250415255) (lf 132507192090799))) (node (node (node (lf 647199) (lf 141304224751857) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 117661971955796) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545776) (lf 52232909938767)) (node (node (lf 18143619768329) (lf 3457315) (lf 18143619768329) (lf 18143619768329)) (lf 11215908654132681343016) (lf 14564335813) (lf 129757741859012)) (node (node (lf 1302559) (lf 3473749) (lf 1302559) (lf 1302559)) (lf 9076653869361651925142) (lf 8781650092566125297862) (lf 68726792478821)) (node (node (lf 1315075283132653602) (lf 3391869) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 12953559227) (lf 66526426882073) (lf 13577312605488510992432))) (node (node (node (lf 10134659219) (lf 3195139) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064430763) (lf 136353804124246) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624713411) (lf 1004422578034032798)) (node (node (lf 119307817394325) (lf 3309867) (lf 119307817394325) (lf 119307817394325)) (lf 1466419) (lf 129206509478091) (lf 135805726941351)) (node (node (lf 12819095703) (lf 3375457) (lf 12819095703) (lf 12819095703)) (lf 12416639145) (lf 1080987069898670284) (lf 132507057873101)) (node (node (lf 30239724216359) (lf 128653061865496) (lf 30239724216359) (lf 30239724216359)) (lf 9298023808194401632412) (lf 136904298930389) (lf 1007667))) (node (node (node (lf 10537345173) (lf 3178765) (lf 10537345173) (lf 10537345173)) (node (lf 12685025453) (lf 136354743648356) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 15101206689)) (node (node (lf 50031738740763) (lf 3391803) (lf 50031738740763) (lf 50031738740763)) (lf 12416606373) (lf 7315529805) (lf 62129454227497)) (node (node (lf 106113677910173) (lf 3359083) (lf 106113677910173) (lf 106113677910173)) (lf 136902151184553) (lf 1531272257522401300) (lf 8855504637150434525356)) (node (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309487) (lf 14967070923) (lf 2039929)))) (node (node (node (node (lf 17716936713) (lf 8255135803) (lf 17716936713) (lf 17716936713)) (node (lf 101716705222823) (lf 131953878499386) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389105) (lf 1135030266031145164)) (node (node (lf 100615985488019) (lf 3408153) (lf 100615985488019) (lf 100615985488019)) (lf 11745452199) (lf 15503909063) (lf 15772442819)) (node (node (lf 4093878293) (lf 3342663) (lf 4093878293) (lf 4093878293)) (lf 11437233557518980268054) (lf 7449731143) (lf 131407411765419)) (node (node (lf 11208532131) (lf 3539315) (lf 11208532131) (lf 11208532131)) (lf 855786745484361882) (lf 1108007568621101254) (lf 131407411994799))) (node (node (node (lf 1695903) (lf 141304224686273) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 126458065109076) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602263833815416992) (lf 12913148743045081579550)) (node (node (lf 84628054252200188107210760) (lf 3227941) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 132503030849709) (lf 114362498449544) (lf 129757741613220)) (node (node (lf 6375612447) (lf 3424599) (lf 6375612447) (lf 6375612447)) (lf 1515577) (lf 1513262256791076940) (lf 68726792478765)) (node (node (lf 125905424130211) (lf 3506557) (lf 125905424130211) (lf 125905424130211)) (lf 12685107373) (lf 66526963769369) (lf 132507192107185))) (node (node (node (lf 12013756563) (lf 3293443) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 138553095848026) (lf 3288703013) (lf 3288703013)) (lf 15235375299) (lf 1585320401457315872)) (node (node (lf 6789122479188201341064) (lf 3178801) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959840803) (lf 120410416439491) (lf 1108016365720846502)) (node (node (lf 1318945) (lf 3514795) (lf 1318945) (lf 1318945)) (lf 106115288719513) (lf 5704933395) (lf 130307900350637)) (node (node (lf 56628540137507) (lf 1245208) (lf 56628540137507) (lf 56628540137507)) (lf 35738356244511) (lf 136903762026649) (lf 1666398938913718322))) (node (node (node (lf 1237015) (lf 3293453) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 131956831289446) (lf 15906349229) (lf 15906349229)) (lf 15369609413) (lf 6913040483)) (node (node (lf 102815008792731) (lf 3277119) (lf 102815008792731) (lf 102815008792731)) (lf 12685090981) (lf 1679563) (lf 61030211084363)) (node (node (lf 106113677893785) (lf 3342701) (lf 106113677893785) (lf 106113677893785)) (lf 1531963) (lf 1761367) (lf 1957999)) (node (node (lf 1035927981531660455) (lf 123157516910646) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 864796144299262110) (lf 15101288661) (lf 1693419987324829752)))) (node (node (node (node (lf 368669) (lf 208915598884924) (lf 368669) (lf 368669)) (node (lf 101716705222793) (lf 117660629778496) (lf 101716705222793) (lf 101716705222793)) (lf 106115557171377) (lf 1135026967093543068)) (node (node (lf 819742003801809042) (lf 3162395) (lf 819742003801809042) (lf 819742003801809042)) (lf 16040452263) (lf 127008023109831) (lf 59930162520133)) (node (node (lf 12684861595) (lf 3342667) (lf 12684861595) (lf 12684861595)) (lf 105015777091735) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 3424633) (lf 11476983971) (lf 11476983971)) (lf 68723839311931) (lf 9076798002144061472918) (lf 1080995317645164718))) (node (node (node (lf 1543675923) (lf 141303956119745) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 138552693194836) (lf 129204227498147) (lf 129204227498147)) (lf 5570601027) (lf 123710025162959)) (node (node (lf 101715094462613) (lf 3227943) (lf 101715094462613) (lf 101715094462613)) (lf 106114751766697) (lf 1663051) (lf 61029808136231)) (node (node (lf 6375858207) (lf 3359067) (lf 6375858207) (lf 6375858207)) (lf 31339772715033) (lf 132505178595533) (lf 68727060930637)) (node (node (lf 11611218085) (lf 100065759117336) (lf 11611218085) (lf 11611218085)) (lf 139100906021021) (lf 119311441764505) (lf 1153054011731837136))) (node (node (node (lf 46731190509587) (lf 3449251) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315234853) (lf 128657893703776) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 15101321433)) (node (node (lf 7969822190145161576584) (lf 3277107) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1532083) (lf 981897982156300482) (lf 9076870067985174806694)) (node (node (lf 53328528793625) (lf 3424613) (lf 53328528793625) (lf 53328528793625)) (lf 136901614297241) (lf 6107586627) (lf 132507057823949)) (node (node (lf 96218610196643) (lf 117659019165736) (lf 96218610196643) (lf 96218610196643)) (lf 34638576148511) (lf 16711884953) (lf 16510632114))) (node (node (node (lf 47832447000599) (lf 3244303) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719399) (lf 131957099724906) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 7181492323)) (node (node (lf 102815008776339) (lf 3440961) (lf 102815008776339) (lf 102815008776339)) (lf 103366442500260) (lf 15906513101) (lf 61030076801067)) (node (node (lf 864779649745649816) (lf 3309935) (lf 864779649745649816) (lf 864779649745649816)) (lf 94905178124558541550665770) (lf 12617996333166656897094) (lf 62129856897103)) (node (node (lf 22542605918217) (lf 131953610063926) (lf 22542605918217) (lf 22542605918217)) (lf 35738356260913) (lf 14698586317) (lf 136905775325369))))) (node (node (node (node (node (lf 548899) (lf 136905708208312) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 116560715481146) (lf 26940786647049) (lf 26940786647049)) (lf 11806208975238779568160) (lf 15101239501)) (node (node (lf 10256777031044749778962) (lf 3522835) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 7449468967) (lf 138554572243056) (lf 7449468967) (lf 7449468967)) (lf 1468220762757849154) (lf 15504023779)) (node (node (lf 981871590655615122) (lf 3195205) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 5436465227) (lf 109412288167125515646877738)) (node (node (lf 1335331) (lf 3457393) (lf 1335331) (lf 1335331)) (lf 105015911276699) (lf 12617996332616565440534) (lf 13503516619794991923246))) (node (node (node (lf 1679517) (lf 17249050813) (lf 1679517) (lf 1679517)) (node (lf 828759099802173576) (lf 131954281152576) (lf 828759099802173576) (lf 828759099802173576)) (lf 106115288670369) (lf 53332690034719)) (node (node (lf 1253401) (lf 3244321) (lf 1253401) (lf 1253401)) (lf 62125695672361) (lf 14564335815) (lf 13134568224772871192612)) (node (node (lf 12684861589) (lf 3375445) (lf 12684861589) (lf 12684861589)) (lf 135801968320663) (lf 14966972615) (lf 68727060930667)) (node (node (lf 1351717) (lf 3187075) (lf 1351717) (lf 1351717)) (lf 11658630518499585654812) (lf 48934106603545) (lf 62129856913489))) (node (node (node (lf 5570224147) (lf 1157561459784024256) (lf 5570224147) (lf 5570224147)) (node (lf 129205167022243) (lf 126458199326806) (lf 129205167022243) (lf 129205167022243)) (lf 6644392003) (lf 1008928926708973726)) (node (node (lf 119307280507017) (lf 3195179) (lf 119307280507017) (lf 119307280507017)) (lf 1080961229026328744) (lf 12175328513094859710530) (lf 13208364209366475784230)) (node (node (lf 10671579287) (lf 3244383) (lf 10671579287) (lf 10671579287)) (lf 66524816023577) (lf 16174948557) (lf 110016824881924623630434348)) (node (node (lf 1368103) (lf 123155503644696) (lf 1368103) (lf 1368103)) (lf 139101174472861) (lf 14564384921) (lf 1153054011597390000))) (node (node (node (lf 117108257235091) (lf 3178761) (lf 117108257235091) (lf 117108257235091)) (node (lf 12684992683) (lf 126459138850916) (lf 12684992683) (lf 12684992683)) (lf 13758931139) (lf 123710025113761)) (node (node (lf 32437539397651) (lf 3506487) (lf 32437539397651) (lf 32437539397651)) (lf 12282388627) (lf 5167996997) (lf 62129454243881)) (node (node (lf 53330676293657) (lf 3424615) (lf 53330676293657) (lf 53330676293657)) (lf 16711622825) (lf 1531272257522515988) (lf 139104127590573)) (node (node (lf 127005875314855) (lf 131952670539816) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405471) (lf 12765570287405265141786) (lf 16577781943)))) (node (node (node (node (lf 1597603) (lf 8389615675) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 125356808634426) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691421873) (lf 16980385949)) (node (node (lf 100615985504407) (lf 3326229) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702695) (lf 2064508) (lf 11879702695) (lf 11879702695)) (lf 15503777987) (lf 15772475619)) (node (node (lf 1946378261) (lf 3211591) (lf 1946378261) (lf 1946378261)) (lf 34638307581975) (lf 5302214727) (lf 130307900334251)) (node (node (lf 2886000675) (lf 3424627) (lf 2886000675) (lf 2886000675)) (lf 855787295844221082) (lf 135804653068487) (lf 132507192058063))) (node (node (node (lf 647215) (lf 141304224751841) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 119860995244116) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545760) (lf 52232909938719)) (node (node (lf 18143619751945) (lf 3522851) (lf 18143619751945) (lf 18143619751945)) (lf 11216124826914795126824) (lf 14564237449) (lf 129757741858980)) (node (node (lf 2214846491) (lf 3490133) (lf 2214846491) (lf 2214846491)) (lf 9076626847213796245654) (lf 1712209) (lf 59930565189709)) (node (node (lf 1315106069726691365) (lf 3416479) (lf 1315106069726691365) (lf 1315106069726691365)) (lf 106115557187757) (lf 66526963769429) (lf 13577312605488242360368))) (node (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 138552827412566) (lf 1417261) (lf 1417261)) (lf 15235326147) (lf 1843297)) (node (node (lf 101715094446217) (lf 3457325) (lf 101715094446217) (lf 101715094446217)) (lf 3959873587) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 14966579351) (lf 3408225) (lf 14966579351) (lf 14966579351)) (lf 12416639129) (lf 5839167571) (lf 132507057873069)) (node (node (lf 56628003282983) (lf 131951596797976) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 123709622493337) (lf 811091))) (node (node (node (lf 14295441557) (lf 3195149) (lf 14295441557) (lf 14295441557)) (node (lf 15906250925) (lf 138553766936676) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 141302345375905)) (node (node (lf 50031738707987) (lf 3522875) (lf 50031738707987) (lf 50031738707987)) (lf 12685041829) (lf 7315497029) (lf 66527500738601)) (node (node (lf 106113677910169) (lf 3391851) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184537) (lf 14564368533) (lf 9298240007368015970476)) (node (node (lf 819750800968704162) (lf 105565330604086) (lf 819750800968704162) (lf 819750800968704162)) (lf 105015911309471) (lf 14967070875) (lf 206716307046488)))) (node (node (node (node (lf 17717067785) (lf 2072701) (lf 17717067785) (lf 17717067785)) (node (lf 97318121824393) (lf 138550948364346) (lf 97318121824393) (lf 97318121824393)) (lf 141300197744825) (lf 1008926177527169180)) (node (node (lf 118208171532435) (lf 3424537) (lf 118208171532435) (lf 118208171532435)) (lf 12819226795) (lf 118211393151171) (lf 15772442787)) (node (node (lf 10478020867438799962132) (lf 3162443) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 11437260579666835849238) (lf 7449862223) (lf 129207851638955)) (node (node (lf 11476967587) (lf 3252619) (lf 11476967587) (lf 11476967587)) (lf 1548349) (lf 999917878962077846) (lf 1080995317913796814))) (node (node (node (lf 1695919) (lf 141304224555201) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 128657088397396) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 123710025195735)) (node (node (lf 84628054252200188107194376) (lf 3309861) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 106114751783081) (lf 118760544960648) (lf 1892455)) (node (node (lf 6375596059) (lf 3473751) (lf 6375596059) (lf 6375596059)) (lf 35737953558569) (lf 1513271052884099148) (lf 68727060930661)) (node (node (lf 11611185315) (lf 3539325) (lf 11611185315) (lf 11611185315)) (lf 12685107357) (lf 123709622509781) (lf 141303419347121))) (node (node (node (lf 801725406134829203) (lf 3326211) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 4094042157) (lf 1785946) (lf 4094042157) (lf 4094042157)) (lf 1017924579749298371) (lf 1585320401457250336)) (node (node (lf 7969714099905612644488) (lf 3211569) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840787) (lf 129206509461699) (lf 1071983720075411622)) (node (node (lf 35736342749213) (lf 3539297) (lf 35736342749213) (lf 35736342749213)) (lf 136902151184567) (lf 6107619411) (lf 139104127639757)) (node (node (lf 56628540203047) (lf 100066832859176) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211759) (lf 16711950553) (lf 2023651))) (node (node (node (lf 30238247673875) (lf 3326221) (lf 30238247673875) (lf 30238247673875)) (node (lf 8707709976289488486564) (lf 136354877866086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15369674949) (lf 7181475939)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (lf 12685090965) (lf 15906480331) (lf 59930565173323)) (node (node (lf 123705863938201) (lf 3162479) (lf 123705863938201) (lf 123705863938201)) (lf 34638710399003) (lf 48934106587207) (lf 62129856929895)) (node (node (lf 1035927981531652258) (lf 125356540198966) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 864796144030826654) (lf 15101288653) (lf 1693419987324829752)))) (node (node (node (node (lf 630813) (lf 1711436586065690684) (lf 630813) (lf 630813)) (node (lf 6789194545579406164104) (lf 123158187999296) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728441) (lf 1135030265628426396)) (node (node (lf 963857191877664914) (lf 3277083) (lf 963857191877664914) (lf 963857191877664914)) (lf 16040583343) (lf 1035945575865442498) (lf 59930162274341)) (node (node (lf 1286299) (lf 3178833) (lf 1286299) (lf 1286299)) (lf 135802505339063) (lf 16040730831) (lf 1062978719843958954)) (node (node (lf 15235080355) (lf 3449251) (lf 15235080355) (lf 15235080355)) (lf 68723570860077) (lf 1108007568553853078) (lf 1076488969238724782))) (node (node (node (lf 1812111379) (lf 141303419248833) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 1736788) (lf 129205167038635) (lf 129205167038635)) (lf 6644342851) (lf 123710025162911)) (node (node (lf 119307280507029) (lf 3408169) (lf 119307280507029) (lf 119307280507029)) (lf 132503030833321) (lf 58829979623499) (lf 13208364209916567371846)) (node (node (lf 10805829787) (lf 3391835) (lf 10805829787) (lf 10805829787)) (lf 66524279136297) (lf 15101206735) (lf 68727060930605)) (node (node (lf 125905692598437) (lf 102264782405656) (lf 125905692598437) (lf 125905692598437)) (lf 12953559213) (lf 15101272279) (lf 1153054011731837104))) (node (node (node (lf 46731190542357) (lf 3482023) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 131956428636256) (lf 7315365933) (lf 7315365933)) (lf 55531042021443) (lf 15101321425)) (node (node (lf 7969822190145161560200) (lf 3359031) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1466531) (lf 1053955576194228418) (lf 62129454243941)) (node (node (lf 53330676293663) (lf 3457381) (lf 53330676293663) (lf 53330676293663)) (lf 12953526441) (lf 6107586579) (lf 132507057823917)) (node (node (lf 100616656707747) (lf 123156577386536) (lf 100616656707747) (lf 100616656707747)) (lf 11732417495893935505438) (lf 9150593986187843240088) (lf 16712130791))) (node (node (node (lf 30238650327059) (lf 3260687) (lf 30238650327059) (lf 30238650327059)) (node (lf 4228259887) (lf 136355146301546) (lf 4228259887) (lf 4228259887)) (lf 47834057990211) (lf 6913024067)) (node (node (lf 120407194820755) (lf 3522881) (lf 120407194820755) (lf 120407194820755)) (lf 103366442500244) (lf 1679557) (lf 109412288176133265261609034)) (node (node (lf 1008894837821505688) (lf 3342703) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 94905178124558541550665754) (lf 103366625961301253300994070) (lf 62129856897071)) (node (node (lf 31339370061863) (lf 136351656640566) (lf 31339370061863) (lf 31339370061863)) (lf 35738356162593) (lf 16980336853) (lf 141303956054201))))) (node (node (node (node (node (lf 141841429446674) (lf 140754200232120) (lf 141841429446674) (lf 141841429446674)) (node (lf 89464347826477860678582308) (lf 117660227125306) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238779502624) (lf 16980386005)) (node (node (lf 87421443301523) (lf 3178773) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449600047) (lf 1966192) (lf 7449600047) (lf 7449600047)) (lf 1468229558850871362) (lf 15772459235)) (node (node (lf 981886983952629915) (lf 3227973) (lf 981886983952629915) (lf 981886983952629915)) (lf 31339772796951) (lf 5436465223) (lf 109412288176132714901618730)) (node (node (lf 2617548835) (lf 3482023) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 122610110881991) (lf 132507192090855))) (node (node (node (lf 1679533) (lf 16980484285) (lf 1679533) (lf 1679533)) (node (lf 828759099802157192) (lf 136352327729216) (lf 828759099802157192) (lf 828759099802157192)) (lf 141300197630113) (lf 53332690001999)) (node (node (lf 18143619768341) (lf 3277089) (lf 18143619768341) (lf 18143619768341)) (lf 62126769446957) (lf 14027382921) (lf 125909316706469)) (node (node (lf 1286293) (lf 3391829) (lf 1286293) (lf 1286293)) (lf 7010591510958326464662) (lf 16040714439) (lf 62129722712141)) (node (node (lf 55528088969251) (lf 3219847) (lf 55528088969251) (lf 55528088969251)) (lf 11658900734477227884572) (lf 66526963769431) (lf 62129722499121))) (node (node (node (lf 3422773267) (lf 3162371) (lf 3422773267) (lf 3422773267)) (node (lf 837765199746654370) (lf 128657222615126) (lf 837765199746654370) (lf 837765199746654370)) (lf 97322144410151951708749891) (lf 1008928926708908190)) (node (node (lf 88520954912905) (lf 3244331) (lf 88520954912905) (lf 88520954912905)) (lf 1080969475564880044) (lf 113813212455107) (lf 131407143526599)) (node (node (lf 12819095707) (lf 3318163) (lf 12819095707) (lf 12819095707)) (lf 66524279021593) (lf 132506252353741) (lf 132507057873125)) (node (node (lf 30239321546787) (lf 125354526933016) (lf 30239321546787) (lf 30239321546787)) (lf 16980091053) (lf 136903762043033) (lf 1007715))) (node (node (node (lf 10537312403) (lf 3211529) (lf 10537312403) (lf 10537312403)) (node (lf 15906218155) (lf 128658162139236) (lf 15906218155) (lf 15906218155)) (lf 14295802051) (lf 17248821465)) (node (node (lf 50029725442067) (lf 3522871) (lf 50029725442067) (lf 50029725442067)) (lf 12550824099) (lf 7315497035) (lf 66527500754985)) (node (node (lf 10625612834976808796184) (lf 3457383) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 16711622809) (lf 12544182333624451366932) (lf 9298240007368016167116)) (node (node (lf 100617059360931) (lf 136350717116456) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372719) (lf 12765696389844703002650) (lf 16577650871)))) (node (node (node (node (lf 13020446866) (lf 8255266907) (lf 13020446866) (lf 13020446866)) (node (lf 97318121824421) (lf 126456320278586) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421857) (lf 16980287693)) (node (node (lf 118208171548823) (lf 3211543) (lf 118208171548823) (lf 118208171548823)) (lf 12819243183) (lf 14430101703) (lf 15504007363)) (node (node (lf 2214830101) (lf 3227975) (lf 2214830101) (lf 2214830101)) (lf 11437260579666835947558) (lf 6375989323) (lf 130307900137643)) (node (node (lf 3422871587) (lf 3473779) (lf 3422871587) (lf 3422871587)) (lf 855787295844155546) (lf 122609976533143) (lf 132507192058031))) (node (node (node (lf 148439304618014) (lf 141304224751809) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831861283) (lf 123159530176596) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595480224) (lf 12913153249393756454942)) (node (node (lf 84628054252200188107210772) (lf 3178789) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11216124835161333678124) (lf 118761216065732) (lf 125909249589412)) (node (node (lf 2214846487) (lf 3359063) (lf 2214846487) (lf 2214846487)) (lf 9076653869361651826838) (lf 62128917192783) (lf 59930565189677)) (node (node (lf 95119098552483) (lf 3441021) (lf 95119098552483) (lf 95119098552483)) (lf 106115557187741) (lf 53332287332377) (lf 13577312604388730732592))) (node (node (node (lf 10403111059) (lf 3227907) (lf 10403111059) (lf 10403111059)) (node (lf 3288703019) (lf 1753174) (lf 3288703019) (lf 3288703019)) (lf 13624729795) (lf 53332689952801)) (node (node (lf 119309428007061) (lf 3522861) (lf 119309428007061) (lf 119309428007061)) (lf 3691405347) (lf 129206375243971) (lf 135805189808295)) (node (node (lf 14966841503) (lf 3440993) (lf 14966841503) (lf 14966841503)) (lf 16711622839) (lf 6107603027) (lf 139104127639781)) (node (node (lf 56628540153895) (lf 136349643374616) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244535) (lf 16711885013) (lf 811059))) (node (node (node (lf 14295474325) (lf 3244301) (lf 14295474325) (lf 14295474325)) (node (lf 12684992677) (lf 1867876) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 9445746397715736690848)) (node (node (lf 10404224882845128286226) (lf 3277117) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685041813) (lf 14027432139) (lf 66528037642281)) (node (node (lf 123705863954585) (lf 3457387) (lf 123705863954585) (lf 123705863954585)) (lf 136901614182553) (lf 14295802005) (lf 9298226494919463764140)) (node (node (lf 1035923583082487970) (lf 116560447045686) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 864796144299327662) (lf 14698504347) (lf 206716307046456)))) (node (node (node (node (lf 11342651529) (lf 208915598884972) (lf 11342651529) (lf 11342651529)) (node (lf 101716705222821) (lf 1523770) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744817) (lf 1135030266031145116)) (node (node (lf 118209782145171) (lf 3490073) (lf 118209782145171) (lf 118209782145171)) (lf 16040452267) (lf 127007486173379) (lf 8634112179769926238370)) (node (node (lf 10805813403) (lf 3195211) (lf 10805813403) (lf 10805813403)) (lf 11437260579116744491030) (lf 14027448523) (lf 1071986469458690250)) (node (node (lf 12013838499) (lf 3375481) (lf 12013838499) (lf 12013838499)) (lf 35738222026797) (lf 1108007568621101206) (lf 1080995317913796782))) (node (node (node (lf 13825851550) (lf 141303956250849) (lf 13825851550) (lf 13825851550)) (node (lf 129204361732267) (lf 131955623329876) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 123710025195727)) (node (node (lf 88520954929301) (lf 3162407) (lf 88520954929301) (lf 88520954929301)) (lf 132503030849705) (lf 118761216065672) (lf 57731273252903)) (node (node (lf 4228112407) (lf 3490135) (lf 4228112407) (lf 4228112407)) (lf 35737953558553) (lf 14027448525) (lf 62129722662989)) (node (node (lf 125905692565667) (lf 3383707) (lf 125905692565667) (lf 125905692565667)) (lf 16980091067) (lf 14564384981) (lf 132507057660081))) (node (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 125359358771296) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 12986944728738332016672)) (node (node (lf 7969822190145161576596) (lf 3309873) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11289668611578869858322) (lf 129207314800843) (lf 1108012517094375590)) (node (node (lf 53328528793629) (lf 3375461) (lf 53328528793629) (lf 53328528793629)) (lf 101717107875993) (lf 5839151171) (lf 139104127639725)) (node (node (lf 10846928735012546469922) (lf 105564391079976) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 35738356211743) (lf 15101272217) (lf 2023603))) (node (node (node (lf 30238650343447) (lf 3162383) (lf 30238650343447) (lf 30238650343447)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 6778806339)) (node (node (lf 120407060603027) (lf 3375425) (lf 120407060603027) (lf 120407060603027)) (lf 12416491669) (lf 14027432133) (lf 59930565173291)) (node (node (lf 123708011454621) (lf 3211631) (lf 123708011454621) (lf 123708011454621)) (lf 33539064487963) (lf 48934106488855) (lf 62129856929871)) (node (node (lf 1384489) (lf 126456051843126) (lf 1384489) (lf 1384489)) (lf 860289795624386718) (lf 16980386011) (lf 141303956299993)))) (node (node (node (node (lf 630829) (lf 208915598770236) (lf 630829) (lf 630829)) (node (lf 828759099802173604) (lf 125357211287616) (lf 828759099802173604) (lf 828759099802173604)) (lf 106115557105825) (lf 1826911)) (node (node (lf 963870386017198226) (lf 3440925) (lf 963870386017198226) (lf 963870386017198226)) (lf 1450033) (lf 14027382981) (lf 13134568226422340206660)) (node (node (lf 10805813397) (lf 3211601) (lf 10805813397) (lf 10805813397)) (lf 101717107859607) (lf 13893198023) (lf 1071985919098699946)) (node (node (lf 12013887651) (lf 3473785) (lf 12013887651) (lf 12013887651)) (lf 68723570860061) (lf 1777753) (lf 1974385))) (node (node (node (lf 3422724115) (lf 1157563659344281824) (lf 3422724115) (lf 3422724115)) (node (lf 102816082649251) (lf 119861129461846) (lf 102816082649251) (lf 102816082649251)) (lf 5033746499) (lf 122610245099727)) (node (node (lf 88520954929289) (lf 3424553) (lf 88520954929289) (lf 88520954929289)) (lf 132504104607917) (lf 58829979639883) (lf 13208364209916567371814)) (node (node (lf 10805829783) (lf 3490139) (lf 10805829783) (lf 10805829783)) (lf 66524279136281) (lf 16174948559) (lf 68726792429645)) (node (node (lf 15369314469) (lf 105563317338136) (lf 15369314469) (lf 15369314469)) (lf 12953559197) (lf 136904298930391) (lf 1085498367919390896))) (node (node (node (lf 1243008891927830546) (lf 3514795) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 90673421238059478307651620) (lf 136354475212896) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042086981) (lf 17248821471)) (node (node (lf 1269787) (lf 3408183) (lf 1269787) (lf 1269787)) (lf 1466515) (lf 1053962173398221003) (lf 66527500755045)) (node (node (lf 35736342732825) (lf 3506533) (lf 35736342732825) (lf 35736342732825)) (lf 12953526425) (lf 1744981) (lf 139104396091597)) (node (node (lf 127004935774371) (lf 125355600674856) (lf 127004935774371) (lf 127004935774371)) (lf 11732412989545260630046) (lf 1794139) (lf 16712130775))) (node (node (node (lf 47832446984211) (lf 3293455) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449485359) (lf 138554169589866) (lf 7449485359) (lf 7449485359)) (lf 56630151012419) (lf 6913024035)) (node (node (lf 120409073901723) (lf 3547567) (lf 120409073901723) (lf 120409073901723)) (lf 101167016476820) (lf 15906480325) (lf 109412288176133265261609002)) (node (node (lf 1008911880453079196) (lf 3375473) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 94905178124558541550600218) (lf 12617996333166656897046) (lf 61030076833871)) (node (node (lf 26940786663433) (lf 138550679928886) (lf 26940786663433) (lf 26940786663433)) (lf 35738222010417) (lf 14698586269) (lf 140754200477912))))) (node (node (node (node (node (lf 1335443) (lf 8389615723) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 119859250413626) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238511067168) (lf 15101239453)) (node (node (lf 100615582834835) (lf 3227925) (lf 100615582834835) (lf 100615582834835)) (node (lf 91277957943850287122169894) (lf 138555109113976) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 13893165251) (lf 15369789635)) (node (node (lf 981886983818403986) (lf 3342661) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307680279) (lf 6376005711) (lf 131407546245323)) (node (node (lf 2885984291) (lf 3359091) (lf 2885984291) (lf 2885984291)) (lf 102816351084699) (lf 122610110881943) (lf 132507192090831))) (node (node (node (lf 13691617436) (lf 140754468831420) (lf 13691617436) (lf 13691617436)) (node (lf 1400875) (lf 1572928) (lf 1400875) (lf 1400875)) (lf 7121298999747529801888) (lf 53332690001951)) (node (node (lf 13745439023113) (lf 3391779) (lf 13745439023113) (lf 13745439023113)) (lf 62126769446953) (lf 14564253833) (lf 130307497435301)) (node (node (lf 1548445) (lf 3424597) (lf 1548445) (lf 1548445)) (lf 9076653869361651925158) (lf 16040845519) (lf 62129722712109)) (node (node (lf 55528357437477) (lf 3375485) (lf 55528357437477) (lf 55528357437477)) (lf 11658900736126696652828) (lf 53332287348761) (lf 13577312605488510992464))) (node (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053937981860438178) (lf 131955757547606) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 1008928926440472734)) (node (node (lf 101715631349909) (lf 3260715) (lf 101715631349909) (lf 101715631349909)) (lf 1080969475564880040) (lf 120410416455883) (lf 135805726941383)) (node (node (lf 14966579355) (lf 3342687) (lf 14966579355) (lf 14966579355)) (lf 12953526455) (lf 16175079633) (lf 139104396091627)) (node (node (lf 56627600613411) (lf 126454038577176) (lf 56627600613411) (lf 56627600613411)) (lf 16980091037) (lf 15101272277) (lf 1007699))) (node (node (node (lf 14295408787) (lf 3227913) (lf 14295408787) (lf 14295408787)) (node (lf 11879686309) (lf 131956697071716) (lf 11879686309) (lf 11879686309)) (lf 15369543875) (lf 17248821457)) (node (node (lf 50031738724379) (lf 3359035) (lf 50031738724379) (lf 50031738724379)) (lf 12550824083) (lf 5436448837) (lf 66528037642341)) (node (node (lf 10625756950164884652056) (lf 3506535) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115288604825) (lf 1531270608053633044) (lf 9298240007368016167084)) (node (node (lf 127005875298467) (lf 1376296) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372703) (lf 12765696388194831515674) (lf 1117028512710705334)))) (node (node (node (node (lf 1122313) (lf 8255266875) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 128655343566906) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744829) (lf 16980287645)) (node (node (lf 118209782161559) (lf 3277079) (lf 118209782161559) (lf 118209782161559)) (lf 16040468655) (lf 15503843527) (lf 15504007331)) (node (node (lf 4093911069) (lf 3293511) (lf 4093911069) (lf 4093911069)) (lf 11437260579666835947542) (lf 6375989319) (lf 131407411962027)) (node (node (lf 87650737709102135901454371) (lf 3506547) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 846779546229620890) (lf 135804116066455) (lf 131407411994831))) (node (node (node (lf 1433759) (lf 141304224686305) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 125358553464916) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933327044768) (lf 12913153249393488019486)) (node (node (lf 84628054252196339615170568) (lf 3195173) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106114751783085) (lf 972891882010476680) (lf 1062975421309026468)) (node (node (lf 4228128799) (lf 3408215) (lf 4228128799) (lf 4228128799)) (lf 9076653868811560468630) (lf 62128917192781) (lf 68726792478797)) (node (node (lf 11342749859) (lf 3473789) (lf 11342749859) (lf 11342749859)) (lf 139101174472891) (lf 66526426865689) (lf 141303419363565))) (node (node (node (lf 12013723795) (lf 3260675) (lf 12013723795) (lf 12013723795)) (node (lf 3020251173) (lf 136354072559706) (lf 3020251173) (lf 3020251173)) (lf 15235342531) (lf 1585320401457315920)) (node (node (lf 101715631349897) (lf 3440943) (lf 101715631349897) (lf 101715631349897)) (lf 3691405331) (lf 129207314784459) (lf 1108016365720846534)) (node (node (lf 8191210140627843104918) (lf 3490145) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719529) (lf 5704933443) (lf 130307900350669)) (node (node (lf 56628003266595) (lf 138548666662936) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244527) (lf 14564368537) (lf 679987))) (node (node (node (lf 954848893111279762) (lf 3260685) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 15906218149) (lf 128658296356966) (lf 15906218149) (lf 15906218149)) (lf 14295867589) (lf 1859683)) (node (node (lf 10404368998033204142098) (lf 3309885) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12013838485) (lf 13758980293) (lf 1925227)) (node (node (lf 123708011454623) (lf 3178861) (lf 123708011454623) (lf 123708011454623)) (lf 9150449853405433495704) (lf 118761551593620) (lf 9298240007367613317292)) (node (node (lf 1035927981128999074) (lf 117659958689846) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 864796144299327646) (lf 122060489179290) (lf 206716306915384)))) (node (node (node (node (lf 11275534473) (lf 1711436586065690684) (lf 11275534473) (lf 11275534473)) (node (lf 97318121808009) (lf 116561118134336) (lf 97318121808009) (lf 97318121808009)) (lf 141300197744801) (lf 1135030266031079580)) (node (node (lf 118209782210711) (lf 3522841) (lf 118209782210711) (lf 118209782210711)) (lf 12819226791) (lf 127008023044291) (lf 1876069)) (node (node (lf 10537361557) (lf 3244363) (lf 10537361557) (lf 10537361557)) (lf 105015777091751) (lf 14027448519) (lf 1071986469458690218)) (node (node (lf 15235063971) (lf 3408249) (lf 15235063971) (lf 15235063971)) (lf 35738222026781) (lf 1108004270018969750) (lf 1080995317913600174))) (node (node (node (lf 1204243) (lf 141303956250817) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 136353669906516) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 123710025195679)) (node (node (lf 84122774184073) (lf 3211559) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607919) (lf 118761216049288) (lf 61029808365639)) (node (node (lf 6375596055) (lf 3539287) (lf 6375596055) (lf 6375596055)) (lf 66524816023607) (lf 123709085573325) (lf 62129722662957)) (node (node (lf 15369281699) (lf 92369177608216) (lf 15369281699) (lf 15369281699)) (lf 139100906021037) (lf 136903762043093) (lf 141303419117745))) (node (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 126458870415456) (lf 4094009381) (lf 4094009381)) (lf 46734412128323) (lf 1585320401054597152)) (node (node (lf 7969822186296669536392) (lf 3227955) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1499315) (lf 129207314768067) (lf 1108016365720617126)) (node (node (lf 35736342749209) (lf 3391845) (lf 35736342749209) (lf 35736342749209)) (lf 136901614297257) (lf 5839151123) (lf 139104396091621)) (node (node (lf 10847144907794660253730) (lf 116559507521576) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 34638576148527) (lf 136904298930329) (lf 1859763))) (node (node (node (lf 47830836387863) (lf 3211535) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719403) (lf 1884262) (lf 3288719403) (lf 3288719403)) (lf 1026937276964839618) (lf 6778806307)) (node (node (lf 120409073885339) (lf 3408193) (lf 120409073885339) (lf 120409073885339)) (lf 12684927125) (lf 1712333) (lf 61030076801099)) (node (node (lf 123708011454617) (lf 3285391) (lf 123708011454617) (lf 123708011454617)) (lf 34638576050203) (lf 47834326425623) (lf 62129856929839)) (node (node (lf 26940786663461) (lf 128655075131446) (lf 26940786663461) (lf 26940786663461)) (lf 1581121) (lf 15101288605) (lf 141303956299961)))) (node (node (node (node (lf 147339658756124) (lf 17249050861) (lf 147339658756124) (lf 147339658756124)) (node (lf 792726454291169416) (lf 126456722931776) (lf 792726454291169416) (lf 792726454291169416)) (lf 141300197728433) (lf 53332690034775)) (node (node (lf 963870386419859607) (lf 3490077) (lf 963870386419859607) (lf 963870386419859607)) (lf 62126769446959) (lf 14564253893) (lf 13134568226422340206628)) (node (node (lf 12684894365) (lf 3244369) (lf 12684894365) (lf 12684894365)) (lf 105015642841239) (lf 14966972619) (lf 1941613)) (node (node (lf 15235113123) (lf 3506553) (lf 15235113123) (lf 15235113123)) (lf 68723839311917) (lf 53332287348821) (lf 62129856946257))) (node (node (node (lf 1812127763) (lf 1157563659344150720) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 123159664394326) (lf 129204361715875) (lf 129204361715875)) (lf 5570617411) (lf 122610245099679)) (node (node (lf 119307817394327) (lf 3457321) (lf 119307817394327) (lf 119307817394327)) (lf 132504104607913) (lf 58829979607107) (lf 13208337187768711561254)) (node (node (lf 12819112095) (lf 3162463) (lf 12819112095) (lf 12819112095)) (lf 35737953443865) (lf 132506252353743) (lf 68726792429613)) (node (node (lf 15369347237) (lf 116558433779736) (lf 15369347237) (lf 15369347237)) (lf 16980123837) (lf 123709622509721) (lf 9445818464107209818288))) (node (node (node (lf 86321931657363) (lf 3547567) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 138553498501216) (lf 11879686315) (lf 11879686315)) (lf 1459212463857246274) (lf 123710025179345)) (node (node (lf 32437673631771) (lf 3424567) (lf 32437673631771) (lf 32437673631771)) (lf 12550856883) (lf 1679437) (lf 57731273498665)) (node (node (lf 53328528777241) (lf 3359079) (lf 53328528777241) (lf 53328528777241)) (lf 16711688377) (lf 46734814781461) (lf 139104396091565)) (node (node (lf 100617059377319) (lf 126455112319016) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 52232909905947) (lf 16712130743))) (node (node (node (lf 47832447049751) (lf 3326223) (lf 47832447049751) (lf 47832447049751)) (node (lf 3154468903) (lf 1917034) (lf 3154468903) (lf 3154468903)) (lf 56630687883331) (lf 7181459523)) (node (node (lf 120409073868947) (lf 3424579) (lf 120409073868947) (lf 120409073868947)) (lf 103366039732372) (lf 1941709) (lf 109411845445267746617638954)) (node (node (lf 1008911880453079192) (lf 3408241) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 105016045559979) (lf 12617969311018801217558) (lf 61030076833839)) (node (node (lf 57727649128487) (lf 1490998) (lf 57727649128487) (lf 57727649128487)) (lf 35738221944865) (lf 16980336845) (lf 140754200477880))))))
set_option maxRecDepth 524288 in
private def p2446676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2662630c39310312b6e56d8c5098bf07341538208971f1f7c5c74c5d977a2652496c0790af9218603c8861125a15f262dc2a70f5131662a5856098af065c3ec4c558ee21aea629c3630ffd31462a58562989f056432a4be197c21a7a626caf30d3d2abe3e88aaf0fe1312e0f386d89893079c36a4c4789b617ba47dc6950fb1217e42f88fa988b2e7440d4c4385960c3a558cab112b131061a682d705f130fe36e87ea987b0d1c21841f98aaa2112057c1f9015d30ee03c83cd061d30e60e686be986f153c2a88aca8e5719cc395845d0d3930d641487fe9867201c39488169863203c16587d0985f19cc39086e70d3930b600288b7109326944244c2b82c221de43b802c985301e42bf470584ae094420444e58e0a1bf427284c09697056c1ea840690d321a400f4ab395662662423cb4b0d3921164238844984f267c5a7856290b321644cc87ee984b205442bc8571351308e34e8c219566256260fc229045a17942f080e701d612fc25d8aca9227268c4894c1d889213bc23b4c1b83220c7417e4c19906230643068b509833209c60bc60f17112e7e2a28b9e982b013c04c4c1383c6088a5a8c3c316a1304627c84f50d51303e1a78326981b18245b788270c162d425e8c49917a1302e27f80270c161db2604c0970069301e0058497180b1b3c601c6d50f1a07aa600c4fb08ed2ffe3c687c097fb2fd45fdc76315b12fe634186ac97ef2fd43af8ad897eb209c1e08ad897e729342db8a3a97e304f40a4842c95b3180456c4bef86ce05dc06c4bed8baa19b25f5c3bf05f52fa624786ce97cf16e42cb4aff8f1a2bfa5f2c12117112f8e15f842897c32bcc3f54bdf8f860a3c3dc4bdd84de009a5edc94b0ca1215e42b8bd9932e1faa5ebc1af17ab07641104bd38c7212342cc4bd18f161b3a5e7c71f0d512f363f98bcb9692265a5e4c26d004d2f1e33781c30da12f161b2880097870d943ff4bc1969215a25dfc861125a15e2498c99b12612b6e56d8578977b26d44964bbb84da0bf25dcc87b12ee23c25dbc7d3176b06f43554bb38d0a1f625d8c1bd0d0a1d143554baf8ada0bfa5acc35b16b124fe4d1893e975b0b641d482f897570d6c15f842690ff251c42ac02d10aa21fa5d4c0ff0bdd249649289ab12952e9e1a68802974b03fc1c84ba38eb2009a45ec99b11792e8623986a8973f1d643e14b898eba2e225cecab1124d2e6e33886ba973319c435f4b7987be2de25cbc1e30da12e564ab88ba972712443674b91852e00d2495c85912992176495881910ba26c25c7c34d10012e361af8800971718cc2ca49579356255a5c4c75f004d22564a8889491b7236c4da88f4970f2a9c5c2c859133122664d18898970726644cd88f8970305341f94b7f8e661b6c5894b7d857e10ba5bdc3b507152de616f832896ef26744b286bc96eb11d40134b738fbe0b5c1a68328917f0e6440c485b90b622fa5b8c63d09aa17ba5b7c763004d2db61b487fe96d7125c2cd4b6990322d9e4cb8b65935626a25b1c7dd0b7a20e43fe4b618b6e200a5afc35f0ffd2d7642b896096b70b5c1a38328963f2c7c1034b3b861a2cec46d4b59857e10c25abc4d70bdd2d56492885716a7265c3f74b518782009a5a7c85d12552d364168800969715944adc95b130a24a25a4c9ab12492d1e1b18802968b0d6c0de821c96871aec5a0cb1713292cfe4cc899b13012cf63eb82f8967721844ca87ee9173264c45c4b39905a2cde1a987fe91cf21844734b3589222c8258fcb1f117d2cce3a68826966317343fe4b2f890215e428986ba965b0d7c41b87fe9657124436a4b2990f224364c9890c964f19e43e84b258aa618a4591c4810af12c862da8596963f216c4ce87f0963b0b5c3ef834d06552c6e41a87fc9633120433c877d0d75231e44d8977118d2c5e4da895e962b13ec0134b138ce21a7a588c2ff161f0ef4586c3bb004d2c2e2db8594961309dc1174b079226268c4804b058d5a1aac27e875b004d2be62928af89607090c38e4b018ce61c8437e4aff8f1600d257ec7db0fb12bee33987290df525a64da896895f30a6c01a4af78ce61c1257ac6890fb12bce4ab89ab132d2bc603f807d15d52bbe18686bd15db23844b2c98512c92bae0e881d3156f2adc0024ae980aa158a573c3e307152b964ce869d15c7216c4ad4ae180f20c3a56fc1cd06192b6e56d892c95bb1a2c3ec4adb90c2248a56cc5ff004d0ee61dc83b7004d2b5e1728ad585ce0032569c7170e3a09c4279802695a30a5c0d0487790ee21ae00f884b909621aa567c7730d7921164228004959b1a4426b871a9597001400f8845134621a2564c30d158f2654562c9b511b52b0e373869e958321d44d1891a8ea71d543a98026957f0b641d4838a957b1f5c3ea8aa4957712442c84ab989a2114a55bc02d1092269443b4ab590ee00b2559c815156321644d64aaf930e26d44ca4aad8896112438a4aab88f21afa554c08f0b2d2a9e37087ec954b078c36a4aa38dce1fb2550c1af05f92a7e035856e953b0cdc3f74a9b8dc21faa549c1bd0d592a465488a93037a2a664f58a978682274a54aca310dc228d2549ca9106760cdc0de89d495230cc417c4a73952229a453986db15012a465488a630dc2299a548c6dd0dce29c2547ca410b4a2952546ca8d151e28a42d28a2c951f16ac2d08a3e951b28dc524859f14b9) (ReplayFast.packedGroup 6 0x266e12f8716932716942d889c0932301ac06a498f94ba29242d389cc931b23ac35f85778aee0c424c5c6ed0fd9261e2f485fd127a009a4c2c2fd05f609b40e04977879a0ccc200495189ae114a4a2c5cd100524f638a82650e3924ee0b1833f081124e616583cd0666073418688db080124d60d38b12922b20cc606490f8d1a301a479c2891ad5007e479801e800b23cc002488b91e6222a016c945005921464a2885091ff2514487486f92ee21ba429c97710a5213e4bb884e913b264c44e484d93262132458c9931161221e4c9888690cf264c43348fd934a2452461c9a5118522be4d288ae9183268c46048b5934622d2454c99b115111164cd844491d726ac66c488193562202023c9ab008d23a64d5893a91b326ac47448a7936a229a46bc9b51271097647e825c90fb23f443e487391fa21ca467c8fd11d5225e47e88968227254408948cd92a224f2465c9511269220e4c28882831f26140c747d193221f42455c98f0fa122a64c587d0914f261c3e8489f931a1f42222c8ff08890b5646c82d4913b235c16a4287919e0a1a12ec8cd04b9220e465825c831f22a40c74881914e063a43ec8ab031d044e44f811290f7227408940479102011a439c883008d00b643e802c90df21ec016401f90e6007a436c86d003d214e437801e800b214c002485190a20012427c84f0009213642680049aeb13fc0134b038d262c0a60fc80f183d2fde4188bf699cb19c46724d4b8d0a352a60dc2e1183535ce1b68d269a470db46914d698fc635a267cc7e319f133861a88ce096f70b645bd4cbd8fc632f25b6c7db16d92bee4038afa87db1f741f64d29905a34a26b8c35f1759344e1ad8d12966b1f8459a4b09849a2c22669c4ef19a535be0d781b9048d35b63e682cd03521a7a6b5c25f058935a616f8cf89acf1a143a786aa9acb005406c4d6389aa1c6a593c4990db126264d58989164d35863a388269abf149c28c87c09abb1eec28d87c29ab71354345878f0e29356600a84b492db26144b64d57892216ec25649a993521fba6aac01501b5354e0dd802697a31f845e84b938fc22e4a6a8c7e10fb125ae4d5896a9a9f119c2294d4d88e21ac26a5c74f0e2a13bc35449a99352265a6a4c1470715351e2a98a2897cb2f944134d458e921d2c0134d4384760e2243ac8750059350626487149a7f09941234d3d850a0a0c1864d3b95ae34dc1c54871803e25144384d398f961a7269bc0f9001934d64038723102d34ce3dd84f90f8134c60a0842e97732ee4016484990920012425c2a9003e212c4694d2f803e117c436890593262412696c27b04f20c32695c2410711240e48e89a5120534a61d788269a4f17644024d25802a0342691c0150bb20362690c809102926a64d589a9102d347e0e8867d0d7934763bc877b005a2ee41ed4ac1958200b268dc243071134663ee8c7c9a2f1f744014d1588ce1aa2689c1bd175934462448590822b04ec08a817a9a1f14ac2574c918e66340a4afcc9112bd343626984529a17052c01a4d098aa628aa683c83b1a0b151c3e04d038f52205c680cb6512fd33fe23886a897470e441c4811915a51d9e3ad8ba28ecb1d94012876699fb201c5804cfb91a224264d1890899f3078c1934b0b8dd2316a1f7c02300421da21f6c149029a2c2a196c3ef005e0fb2192c32d0faa0c925cbc7e3172d33de4d6894d1032043c3284c498d1e1f8c6244cf587d62be2679c60f0c1a009a678c6090c16009a677c6250caa33b6282857899d7106c207832699d305341f84ce78b3e3162672c6dd0fda2d0435f4ce385fa0be4091806e99c30f9c04583289443283c1cc8a2099bf0ccc66ec2cb19b70f341864cd993121f4266bc1b10d552bbe0e68aee99ab1f742e087fc98cf19c43398a6e986330c4633892c90eb268c43a4cd38892136a4b9c7d118ce15e2447c9a312e50206016808110f625dc4474cd18e6e1a7a667c0a518a1333640387291029332e15387ac99931b6c34e4b9d902a2e742b049279336249a663c7c51029331616f87d892b3266c4ac48939336224a661c7130bdd32ce2da8cb29983019c17d48e591fa239265fc1bd043532f63418cbb85ae1f6265cc367084d32ae4d58caa996f0f2c2034cb582c6195a659c7e1157532c62bc86bb195f25944994cad8fb61ff2655c9a91029260e4c2898299531fac5e5cbcb0ac1329e16e87d8994b1a0c5494ca388aa1582650c9970fe1327e1878af1061921e643c802c96872d0c3f5492b82c6194449587f2929f25444a74c9d900e1c8c40a4c47801203fc6234c9b96ce20721c3c4d7159a0e1c2f74c998aa624b264ac163125a325432848bf901622fa64bc7c7103132565de894899272a8c3998ab2987319c461c4c91936a25f2647c2d90715323655987ec970f2e1c4d64c8b90060d4c4204c898ee619e435d4c8785be0e2262ac47918a9321603382fe97cf023c5f34c638b62318a641c06b06dd2f162e28bc4990316ac3f54b29965200b263fc4910b8212d263ec5c1100531ee2d58a9a98f316b463bc1630ca131d60e686bc96bb07343e886bd16ba262246fc99b11bd258e4cd896296ab2d542b14c73811e0d4406c4c71811e0362637c5af06861fba636c479177d31ae49a895111c531a600380090d29319e49789ab13113196227844b0961318e1a181630fde2666328892b9256)) (q (ReplayFast.packedGroup 6 0x9a79ec1cd0cf60c4403e884c9e770d9479cc06b05f53cde01180210ed932be2bf8caf0d7d2ade23f8481156d3cd61e283c7004d2c5641383c5078e2c525e4c8270d56049c5e44f33876e33ca798c8e50fa13cbe2fe8a5280bf017c0064f2d915226b440b4f2b8e8a1ee2794c54709693c9e223849a9e4b154c4544f2388f212ca790c11b071d3c7e00784b29e3b0e2c13183909e370e6449c4f198f4e2cfc3f6427f84fe062c1174f17991e0e3c1498d3e9e2b0a9c37687aa9e270b940064f1192ae25fa787c3a102ba1022786c30f1dee0f5443a4f0b89c6117a76aced50d393c260de87510e9e0be417e8123004d38163458e049e0f0d341934f0590d63bea781c35d17593c060a180989dff1a3477ec68f00193bee2878ef982722ad277bc30f05020c4277ac837166d3bce2b7812716e92c366d68b0c959f19e45674da38fae368a778c6eb0fd93bbe3c286d09ddb1b943f64eeb88ea1aa2774c54d0bc93b9e15e87be9dcb16847084ee38dce277249bc5a10a9615f462e87ee912f225c49b4ee19072376276fc9a711ae1782467c8cf13653b765a788aa9db70a7c2004ed981060c3a48ac60b12293b463058ed09daf18ec31c80349dab2b8c44f4ed393061e9a5b7c76116dd3b4670383c119e13b3e43180109d9b14c4765c01f12413b263398ec78e421a72762c68317252aee2dd8aba9d871f6c4014ec19d763af44348ebf8e72205275ec39d103139ce1708e729d770e6c39d8816999f24c44938ccf1c2139964938931129e31447328e109d730cfc0b184069c730f9c71c4eb78cfa071c35e4eb590ce21b2759c86d120a1182758c52f09d61e9a757c7e10b862aea756c4550d513aae22a8ea98a9a1582753c67f114d3a9633f884c9d4717ec6df4ea19cc229da74fc1610ca13a76343868900193a6e2fd8a529d3309ec1044e9796ca237274ac5550af13a4e151873b0f513a462a585789d1f1764401444188821212746c5c115753a2e3ed89449d13145c2a44e8788f2114a742c4731d071d143544be78fca2f9a740c6830eae1aaa73fc2e11cfb1a4c3ec4e7b81ce179273cc14700a539de0b2886f114939d60f486d89ce707941934e718fca023c7144e6f8e9a1aba736c2270e2d39ae39f89349cd31b940e68ac90fd9399e1cc81630805399605286509cc716945264e618d062e8272fc12101b5397604787e50651396e2e68e569cb304e43128ab49caf11cc2b74e559362253c3284e539562205a728c0390aae15f2727c2bd0f8537661a98dd89c9b11cc3584df78fca37da725c557007e15f2077c89b01dd392644c88689beb1f7c2e28df49c8f14442bc4e4580b602ca5fdcbfb104d390e33b86751091390609b830e9c7f153c2a888489c7b21d443c884d08ae21a271dc199048938e61f280349c6f00441034e358c021d4c5fa4e338e9a1a143554e3188aa32a2717c54b149938b651383cd13fd37463ef8dd09c570b84171800c9c53170c2ca4e278fc6023c712c5c30922165a711c4990069388613e8283040910ee21d88ea9c3f21d4434845d0ad1115e2a784570ac138763f28df49c3716ac3f74e198b8232b2463c0ef118e08c2400c36b0fba200270bc5d9195938562e084b69c271a4c11c87169c23152c2be4e0f828210b2706c6830d55382e39a852f0f4d38262fd8a3a9c0f1d4c4134e058f0a1b3a400c5c51001380e3e5855f0d41380617187d89bff153c2a888449bfb156c4264dfb8e86007c4b84aa98fca2aa26fcc90508bd37de2dc8df5811e16526f9c67f1be315644754def8396071c55b4ded99662cd45c98527029619126f5c2a7080137a604783289bcf24244804de58b6e378e3ee87fc98db31b43f74bbf977e2652636cc6d132937862ec89d09bbf1f6c5984b378fbe2cda6eec6830fb61b3a6edc6830d5137663ef88009107069c1ca82a10452220a6ebc071065137560758aca9ba7183c306875316a2209a49cc2a71271307e2308005120d25a646b8969183e1bf2441c72d110537461ac87fe9b9f19c433b8dc69b9b20445294dcb89e213ec2294dc982ca214c4524dc78a16121400289109b8b11742b04dc3909a245a515ca2b0c3e28a26e0c5530af936fe5308a4d0c3e294a6dec2cb061936ee11a87189b73146429184b49b6f003422785969b6b0f341cc84009b67090c5d14db18a5e14b443b4daf89521ef26d6c06d077a0bea2c0c0790b0136ae6d589d3068a26e26d5c33d067626da6d4ca6d0dd6279a6d3c2431a8a1c5a6d2cd450e29147e019851f1b471c7449e82449b43202c4038a0e9b3f1bac4954d9d8a46147c2294d9b8296027a6ccc5230935364e6c98d9794fe1ca45364d9594fe2a1453b87730df5364e53f8d8d14d9364663387290d39363e53f8a6d144e0e646194d8d8ce61a726b5cd6b14f21ca45334c3994da279c53b8c3913fd362e29387991b1300bc3234d878d26190e16d87d88c83190c01886409b0b202c50a4d838d221f626c0c14b0135264e3e387c90afa31ac188498f9326263a6bfc68d0d9d35f637486ed14d135ee16d87d9032e0be26bcc2fb06020b6c0e04d779aee274c19a89b69aef0cfc19989b89ad71c8c3998a6499b329542d889c49327264c51f85a9138530363488c078d260032503c9a5102926d6092856e930f17e44c349ab812a0ca24d2c8091016281a4d1c2c304d6) (q (ReplayFast.packedGroup 6 0x1f6c74749ab8fca26aa812c69320493ec63f28fb09ebf0d3c7af4f0b886e3c2a71dc2911c753fae0c98fea9e03013478050c78966145c25b4be997d200d27e3c04d1f8d325e2d587f3132e2d245b28c970ac143163f287d8a1871f7c860c3591d1d42fe22a86b0a17b0b2c18850bb85963e7a85cc007036e338a85bc0550ad142d617287d89857056c61550b385ae1f94047834b065542c616b8ce320aa001c81448598b562162732c9ad1cca26c24bbc39912ed42be035836105f942b61ad82f8a157095c1298204a15315dc49648ed832607021d2c8ed0749429e1218716a14b1f1434e50a380d60bfa69ccb4912ae34e2850c1db064d427e1e68c42a13b0d842e7806b1aa9426e2d88c3e8557100c204827b05554266201840910d609ec46982aaa12f0d0c02d90730f8e2d5284ac0070322338a69ccd390ac1424e0058476a12319dc0c2869ea11f406c3c14fc58b623f1282bc6e70ce6415a846c5d11d85422e22e8ca8a113095412d8408a10f13a432b508584a60aaa1fdc3fb0409420e0e082f8a10319c435e4f0785ae3c1a83fc7290ce630cc34f839303460be283ec191038141ee1a08ef0a0f31cdc4344cc58fca331283bc1350af941d62a58ca8a0e70e8440c507186b2200a837c33706253fe614f8ff8a0db0e7c39d89a8a0d70d3c67c4e478a26391a834c1b705fd419e43f862ca0cb1ccc3738c24a0c720545e7c455179d41864058399102d417e03782fea0bb141c28987a6a0b71bb462d50598f922b8282bc72117c1415617e804919c5414e227849aa0a309542004af38fd62bcc350504f81fe0e3a826c7290d3d412e443805ca0931f5c3e9834f06513b2e765853298471ccc6114b9d8e462e725dccbbd1771411e7d68402a08b19142ca484f92ae24ba16ac84f05a9036e06d80d900920282821c71f0f791b5e3e986d6a0831f8c3ec503f896a3c9c25b503d8936113c2268714a0771d3c23587150a4a114a81cc3df206e045c55f5037868e0bea81ac39913d140ce15f87baa0631f7c1ab87fea05f0ed4816c2d9071140ae39086fa8aef1f3c2bb4e37932a2b143e4831100fa01e418681350f8a26744b2885b0d7a34f455b8875034a218c71b502986563ebc1945027801201ba812c2430e35407617e82f902464072811c2d905f240861d883b3004d407e16d868905fa0be435586ad024613f480ec271004d406e42a897a95a31a4c383826f15a22e8a80cc7d507160e440938263004d405e1b18365002d405600b84b0a0270a9c4c58b3f0f51404634486ae9bfb13fc09380268ab315646fe459985b23ce2158c599092216ec2a38d57202213ec6008607166a32cc013814b0cba18e401a82b117fd166624885bb0a8e404425a87e10d063b145e886d50f1a00d431d8599011a024c00b81dd001940463f08d7f0b221e3476b500f8c1633c45c483b7104d40360f086d082d320dc806842b02d2009a806c837057a10a2805c48b0da925a64068968a01320c415f87c2a00f0b6c802c2dd0019400e16e868b0faa0b6c00682d91b4611343674ffd8fc61b447fe86cea003122c0064fff8fc61e1470286d11ffb122c0f3800c92e33e94166884c8e83007c4b887409ff72a8c5798c2e924b24946284ff9854a21da74ac4351d293b4e769899c9fef3dd43f54ff58b9e034a7f9c4ef09b13fc613482c49f1b0d0c0b18f8c9fdf216447c4fed824a184c2b6856b095d3fae13082449fd304840bd4fe78236040a65fc35b197d3be62838ef89fcb0bec17f836303813f8e3458fe18fc21b627efc68b0f0a1b4a6f7c6711fae3f547ed8dee9fbb15fc287857c9fab2c4c49a8fd49bdf37bc55a820504aa21aa7edc1cb1c421af27ecc0770afa04c40564ed190663b427ebc1a71fab06945654d69869e0f7c6b44fd38ba61ff27e8c5d319593f3e04b83289f9b1a2c3c88f5c9f970a8449d4fc98dd61fca7e3c14301353f1637387f29773154c30f857887bb2ee41ee4fc380ee18ac7084fc18542069c1024fbf8a5612c27dec7c719513eee2a9861f0af93ee641687fe9f6f19f44264fb58a4e1c527d9c28d05890d461a8808f16f13ec604785bf17153ebe14b81ec9f5b2d9447b4fab900e20627d4c8b703a93e9e1408279080139be3428e6e9f4b0b3c2a888ea9f47195c28385329f430ed417f4f9f900e26227cec5a312593e6e40488189f3320a46564f97985a075a7cac25108013e4e12083909f230a6c1f94f8f848e0e3a7c6c7ef1706100a7c5c45b1099252656289489f1320dc4024f8783d61b427c2c03b01d93e0e3f78c5d98ba15fa476c85311d92f8e4188be29f0316843f74f7f93421fba7bec43709813dee03f857c9ef32b1418843a390a623b41d14f778fda3dd6453899496ef073419d8b7713153dce1d4838896bb1dcc33c8b5c9ee30a3c1614f6f8a9a158a7b6cd2d0f553dae2d08c509ed3101c08784009ecf139c62c4f659ec6100c0868c509ec704446284f61853e34f43d44f5f83be0f941924f5d84821c5a7adcb651eae20527acc78517253d5e5a488eb0d3215827aac69b0ad1313662687ec9ea705340a3838c9ea337fc45681a89e9f0a9c1024977854e25da7a6c0db01ae04f40be4f4b8e8e1c52744c4b31d1212da7a4c9250ca13d1e22e845b15953d1645389a69aeb09bc6ba4f438e7e0e7c40e4f419216121279fc7510e9e) (ReplayFast.packedGroup 6 0x483e1eb83d9156948360de835b0601482e0ac8651026e02c2904c1cb240f1dfc35e52058e662f82901c3e5085d480615f82229f430f143af88269c6f0b647d04b29839a26744b290810a22265456287c91c6e0c441868d3d090604d459450a9925e237485451ffa00e0bfa8fec463096213b422951fb804e2c3c8ca48c3835e230a8fcc4fb161d2fb62a38beca3ef154c30f85a50af147d62e391e0a3e70b4c45351f1a00e1f628f7c7d705f947b68f4806b09f633cc79a91eb83720c028f4c06b22c937560738dd4a3cf0d046f551e5852e07aa8f1cc1d096147863419118a21f0b8c01a81e9221d233e467837aa3bf226407651dd83be0c928edc48b15794766159821aa3af125c00651d587d20fac01a4aa58d062a928e9c90d10d947463998814a39f0f7c1c551cd966a025477f51cba19a41aa883c28d0f7d3916293910682bb057472251c9812a166a8e3c0571fad47163c8878f0069470e3e087b904d60b028e0c8b110d946fe26b912ca37b0b5c1a48cf8a3770a9c68151b987260bea8dbc2d7069237a28dac68722ad46ce37689dea36321d48d7c86300252e0e2d886ed170646128bbc3991cce45dc47b51ad824a01ba8d5c2d706924352671cce300de00840e051a98da207a45f451a784ce0b0a8d2c1b705f9468e0df901d0d5d4686246859297072e0c3f9519f94ee279c6528a6ca33b1e248cdc2b50f79466614582c2a32f1c6438a819f048931762d0854b18ba458a8cac06905f537a60f187e306552f4e2ea82d70fca42cc0478de919c22f4c5c85193906e33528c8c3b71a85463e2e6918d86ae200a4dcd18d137a0cdc4dc518d86860cf44f5518b904e46263068f348493098c1245187877e1f5417c882704de13fc3b44b4b969636c20d8c1b10d5945de5b29176a30b0a9c75c5183835e0be211fc23f0069458633c9160a3030e3c0a28102a2ff0eb41d58026a2fb12ec43b4c8385f2320c17f500f905e403a828c25b20a13e5612b8f94a2f7040c0138145076e08dc1c451798f0e1e2401a51778bba269440c49dda2ee27743728a62a2ef1b7437589dea2eb096c1d14fe7871e0e240a28fe69eeb152c7ba8f80a2e70e241c5823b01ee009a8b8c78b22df123c369516d8ce21b7434e4c7186aa31c28b5c7470e3145a632e8610a2cf17f42fc8026a2cb16e42b751638b421faa8b0cf75154d2c360358b0ca09b19cc826515f8d1a00328aecf35104e456e13782fea2b333cc3b55157837a2ed4356915589fa40728a9c58d1b3545463e99118a29f43ec3f6514d906a3352586cf3905fa2c348a5c26d2293049c1e4514784e209bc18051459f5a41828a1c06906ba35e28a0c64f1d3e3b2a89fc4b1095a176400b513d8ea61c5a89dc5910b36170c04c50cd8fc60cac36a90cd0da144e608d90dea26f27d44f889fb18f627e289ac5952267012404c4d49829a3522898c7d50fae1b546bf912f853207aa895c6030c0e009a4b8c7c912e14486545880914a52096897871f0e9a1d1c41287530eaa046c092912b05b244841c782ff0662090c0d18fe514da2a2454287c5189b1b9c626512ba2562852897d12b104e0ed450a512d8e361c5414a8244a257448c6e651278e2a449c38c5129866e327a893c693224b0a4c12251238bfe180479a8e06a2430ed4703911f824a0bea71ac82d1c6944763ab911b99fe2f2288cc4730d521ab44da8d74a22f0da47c44e798fae052c73c51158a3a113426c51138016134c1235111899e21ce2fb802681c721ac424805901c621ca887c095065d4436004809aa1bf050c86f510b81ee0e3a884c23b0e2d441e14d814d006944162468590a20720442a688eaa20307340e881a8a1ff0a94200485190a222ca87ec1770cd943ee4cb8b65117d3e162f385e102663e12557c673155d024e049800ca1f305240294219a07e086400b50f786da355287ac085001943ce12f82c099fb198c0ba8d450f7d303e0ef8c0e999f011407648fd999e1942461c1dd04411ca62de85908c9b07a43684113999a26bc4b68cfd15f6269c46b8983135a25644d887290ce6201c611872b0d3e1e9c3d4845b030e093c29682771b622ad446188fd1c7e212458484c101d601646e7839d0c9a044a568c4d7099e03dc07f802715a20032878c635006943be2a385d31f120dac1b48017096e12d42238c00a1db0b2c87250eb89e2136a874c59f0c3e193a873c54b21cb3d1440a50e38042186a870ca110e66282a86fc04d0201437619a83cd1ccd33263388cc8a1b713dc30d50d98a2a13b42a450d7983a17bc08d84fb0c3543560ef832682ff05f40bf811d002a035a869c54b0b3e25cc3e8848108fe239464f50d18936433e25984b509ea11da866c14915f1432e0d18b7ea0770054112502b802a088a760c299006936de04b859496bb1b8c5ae4d9f90163b026c8c3411b3d131634884c493571bbc6c8492b8b6224aa3cac7d31b6d1e4e17189aa8daf045c01346d38dae1b4a30ac79300661e52308c611004618524b8c7cd12e12e764038b9c96ef1b945bb4ccf8b46333a6cfc5b11b3d1316262903a92570d0c4954fc38ce640aa775c5a31f853af64058ebc9d771d647754e7b90163aea6e7c8111cf524d636f89349b8f10f46e344438886373a6f9c80d1be5147e293851e921f1f844874e6b8dbe39aa7ffc68b1ffd38963f08e24a193)))) (q (q (ReplayFast.packedGroup 6 0x17cc43953598b7e43f29abc4d50f0e1c52994c3e126514d563f291c91d394d4e78e9166855b21d446882aca6a309b48b3534f89a200d2871c02521c54d362f784f120424d2e647838f0526091a9a4c1b700194d1e74e87d8a68b1fb44cb8b4914763dac526534386be26129a0c03501fa17ba99fcf3501994cf681082d926111ca63ee8728a67703f401a53398cd210b2990d28f05b2098499053378cf21afa131c2630e352bb653b89e714fe289c4ff8a1524d62bb466f5335a2fe0e325fac82d17e93f8614a82911fc14cce3f28cbaa6632da43f5521b8c7a486a783c7df1e0d4cbe2938796a65b0b643ec532b85b20ea41af8389051210a2994c2b708594c9e15f834f084d39d63f18e74a64b0adc01a486193fe21844e85323932e255c6175321a0420e22979c3ab04664bca54cca99066e0cec4ea4d1b85ca346a98cc2e526314c7e07e8390a63b0b9c3ec531b8a46149c36c4b4f846e068252fca5f169d3a967528878a633090c1c8530185b20ea491e4ec788ea4a3a066c2ff019a0be252fd259151a3b1c52f87eb0ce6265c5a49300a62f3f3401a49ab93562ac46194b4f951a2d3c5205315a4b22a2c53b8a8513ce289c53f927f0ee646ea82fc2d907523c0c82f53138e2a4ba43cc4d89806636220f4c1e9064d24e650a8a77150a279c513893913fd4c465458f1b942a29dc54289e7144e3c6c4ff530f8fbe32ea986ccdf1d2e22fa985c2d7069a49f43ec819713094c2617f82f906ca01ba983cb4918b14c166c2881899bf073466f5303811600d2980ca4518b228ca97fc7230f5142b658790aca5fb015417f52fb809a003297cce2d14294bde50a8a8b144e49fc8304e2f9c5e28ea97ac23525e70abc1394fb589aa3ed2978c2d706920be212ac7ab04aa1e9a955d2ab149228dc2d189cc81df214c07740f581ea00328e0d1c103514bb697689eca5df01f455b52ed879a285a975c36f13094ba638a82950e353fd67fa80d706ce05f2870c81d1032202c87050a5a14a419207dc0fb00194b9e0dc82f8a1e318dc878423f8d2608fc38b52e5846a00d2603c7e525c21f6404a8c0683cb0c9c00681e500694b8e288920ea5c31f942cb4a5d94ba27342d68a36a4cf29b453f8a8b24ce2ac466652df8be2300296ec0070381288694b8819199a288296dc61d0bdd4b661af82faa5af18d42944ba99752003294fc2df0fbe1f62911c293051a09ca7c7c3e905be3e3a764c44b08921c6c92b8aad070a29ee2f7814d253d257651d895d24462d3c9498a7b1d922a0296ac7e10b214b4e11d871aa5330fcc0a69298a5a31f8456b87d8a59f00d48bc84d50e314a3e16c928ea59b495c11d87170e3613543cc52cb85264b261f18034a58f090c00652c593ee1c8c4fc52c395b20edc5fd52c18bd21c542938798a57f236c8c252bd917e285a95dc2f906024ae616e806e9cd30cec73452918012135c9484bfd905a2ff295bc14d0fc218f45c8803505361b6295ac81915154ace092812705fd29ae0188a6aa5630d2493e52af961e4832921c2d724854ab603081a100194aae51d92a98b5e16844e052a7a4fe2052952c34b05f14a8e5e68c5897070d0c5c14b5d85962d72950c34b24f94a7e29380349ac708e401a86931ac549e616b9278a53b329c6c3800ca537014c0065297941622fc50e5107961e0bea547c29b220d29ae01983f494bf497c94b8a6b132e1fac547869d15c626bc40a8a5f0b4a292a535d25f14d54a66018814519a617ba94bca69150e308c5404dd9905a376283ac82d10012d3e517907514d125764ae8ae3169e26743f58a3718b22922948d2910bdd4a561658f74a527152c2d08ca894d7255c5b2881514d54a4608d814502014a3e81082fea51b0cdc3f6528b89aa00d2944c9f3067a2712893c29b1b76449a943c997169248ba642c2dd19094a1676e8c58a50749c42cb528185ae4154195527f94fe1c8c542527d85ae0bf293dc00d009240a293cc347130949de024800ca4eb1f942ca8591006a0254249800ca4e7019c0065271812a0032937c36105f549b607f800ca4d70734567526985ae2faa926ca15101e29fa617ca6d14fe2a146178a88a45b012c9264ec7951a28dc5438a490a9648b2535ca6b14fa3b1c5414d6b9ad6205a933cd931515499601180250791497e6b5925f14d5498e4ac904ca4c30b9414b823d0341497e53e8721150549764dc87eca4b729b453f8a27150a27fc19b8ffaa4b348c4545507b93ce41ec513525785360a4c38b52559b0a2a2a929c83b0f7d48469088a3aa4a31a84536524fa0c2289a926c1170201492e33c86bca49328d42a58a46a48f28cc33c8a30a48b19e45bb5243961e49061a382f8a47f104c20887bea47b0d7479c523b86c6460a91cc36305f148de3478afca46b319c532867914c548ce5308a3b0b3e2932917d22f149948c64038a7ea45b48b4540522f94c2339c51d522d94f62e7451b4e6394c2398c544522b94fa415c53552298fce1f62913c2f905fe0d8403752258ce62bca911ca491482291c6178a44a443488491189bf0b4e28b2911c59f0b46270a910ca3f145216b44e0521f8fc2165a90ecaeb0619486e31f8034a43313fc38a5217804e133c6d2521585b21c5c3a48d452217408488541438286013405050fd907643f2909c6dd21022d043f652118b56168453086331499) (q (ReplayFast.packedGroup 6 0x51c65458d85144e29b44ff8e2f117e19c41658f4482030d7c08082bf28df48b4a3a861aa45b13fca3841018ffe1f54a37946d0c3613fc27884f70bde1ee43e1828f0f3600c49168101000e4d0aa37d46f057e0da4a399475824e048421854739a8a186ca38c4f70f8551be8718b2d06be1f4c3ee880521ae176400b946d1a8a186ca0d91bf0a86126c258546d877a0494a08546b869a42c2a34c5ff15b23cd41378826a70302548144bfba7022fea76ecedd0ac14ae6a318bf5105a0d7c30083bf230e2b645e1826f228e4ae417c5467a162068c51389e714da3c4653f872116163c445895465854e27fc49c8cdf06660e541cb88e111be260c13c88f91696332aa31c8291f422b628e4d1c9001951863388a6ca8bf13fc3b7545d86be4c42321c6890c85516e3b98a7ea8b3047c21550b985b642e2a2bc09f00a55156342930ea8a749dc4c2545184ce09a417f544da89a29b2a27c9e313f2492451188dd19bd5136338880b150a28ec7178a4d24661ccc8738815059626b44ff8959124e0d345bf85632897068c02a927ca893236c66f5447919622aaa22c19100193b563ef889f869a361c16b930b0fb240a4348927681c70b2c338854b113e1f4476a896508ba116c35d86bd1a3e12040e98af101c62ad2a21c5a114692f362d08bcd1ed544e689c85eea88301e4a1fc3390621233e165880b073241841e688ce99230a7c3bd8c90836b1d8c0da86aea87b06fc357543b8a42136a463c1bd256109de1368119004d04ae200840304ee04ac463543995b2208ca1bc1b925e150d68719378a8670984566537989ae4de48df54318cf619f44248ab71cb215e2784c35b1e1150be26a893ca85b04fc0a480d8a8570d6c0d78300a20f0d6c883542994e2298c50687332833202c40a5249a49250644fc542782220e8a90cc4cf2431509615c8426a847284c51c8a4b13fa152c16588a6a8431a149ab541f89e217baa0ec80f2831506e6a293569cdb0e644058b6511b241841bc871f1cd9506616588ea931b2654562899d12ca265c19d81cd0596263249ac72d12694d4e2f59352a82f261417e81b322cd505635f8309114d330e07f8cc3209d504e0109166a8231f5417d540f8faa01a4937540d9496286445f8a04a8170224006427992ca260c3bd908104f21ea2a04c23b27f6501e566800ca80b04b40b354038a8212baa00c6010ea54ffe19b83d5193d4ff62d885af14594fee11d904ea7f317fc1dc8826a7ef0a440cc81f2a7eb052c32353f386b60efc2fd8ad90c0206e495d53f18baa0d8403481731aa94fbe0dc8026a7db4e8400680ff27522dc49b6c3e326d94fae2d08a4ca7d301547b553e790da062445881a8a3f3295c2d28a42a3b347a48ec8465200d47668f491f924791e4e3f2879283b307648ec53e584860682688c6930341047e08e811f05f5273e3ea8d11200d26ee4dd89bd117e273a9f1c55100b94f864ce896518714f7e8f98868a50b28ec5268e2f250947ce6ff91f310894f7623c8b98a7671d249d953db8382065c0c993b0a7b30f4455a4b4f85ca2d3a9ebd02517514f56172838e9c1f053470753d385260e2a9e8c23307114f3e3349252a79b45fc1f0842ca7971f4c2c853c9800e01ba5e0cbc1132d4f1e634931c84ff09fc27253c588b632a29e1cad90bd217ac1db823b25a61f5c1c753c182c601729dfc7e5069e1e4e85087930019428617090a0a77b0b7c1ef9173a2fe45ca9ddc2bb06b60eec41d8428a7571d2c9d553b9876206e416c82f8847f1a4c9ab823f006946fe0058691237d08fe3c4823ea4a720ec5ac41ad835a08e4139466982de19a48bc9252a76f1a4426b893ca76b283445f8a1ea57b4af450153b3899e40929aec125004d43e6173935d21f200d29d8d10b099e1c6a9d7c02720424eb60928300a2170b648858026a7570ec415d823b037209ca9d4c0ff05ce4d745b88391274f18fc12080349b671a4c1728db2a74b409468d84cf22fd4e8e173935c989f007c4358921156a14cc62753a18d22135c9af43518fca0d429cfc2d9204245ca9cec24b004d4e6e203902105b20f2c8b9406380c600329ccc5050d754e5e282864e99fb1e2415b83e119fa10b29cac99f129e265c4ab81630b62421c32b84e722d94e4e03880ac83cb0d1c16b87e5091a122471c879303c925463488950a0732c3c16b83df20720e249c8c23b004d4e3e4cb8b6520e523b613088eca71b3d8c40c538b88ba1cf434e53898a1a3df283fc95716ca41fa059c5b101654e1e41d817717d94e16244800ca70738e419451a3804a468a4dbc341068626da9c0c5ff1e694dfe9b482f893a727e44e991e713d54df63f690fb144d4dee31985bb0b254de62f7811b1e7d46ee1cc91ba953f173c54f53778d0e1a249384f09837a1a1478486aea6eb021c00653738b3a2a3454f898ea58b19ec35d49e1a58a0cec4f1872313c14dbe09b936ea6e321e479ec67d1e793a660e58e98a6df04c40584f13a09e3c4a9b6c3e100694dae1d582650711473e16f91ce87070e0c26885eea09f0b9c8275369837e2b629b3c4d708a61c542929312a6cb409412181a109aa1c5c14c8798a6c34d844cb5363932e29fc542936196ca32729a6c2d901fe4d329afc48908a54d7607f8f1d071617bc8b38873024e13c430d535b86ba47ea7aec7891eb934ae92b8d2a90e7) (ReplayFast.packedGroup 6 0x425a6d0c80b237528866d08a20a2f745ec08350138dd2404a9c0c66528fd0b8e171938099231b6c64842798db609e2a4ec2d926954a8e2d092a29f1b16947c64ad18e1a2b428aec02522b9450e01091429e2f0b6478b54078cfa501a995c3e126554c860129320a56f1a3495b510f8fc6443a904c67924112f4e1a58bd2a40b1b9c902549b9012179a898c00b226107a63f181e8a4770b6c91d4abb8fc22aea625c68f1895526636e87f0a2b313fc8ac4b2b8fc22caa6d3c6931b4d06d634481b4a713138c9c45269868e49a2552c7e31549469616d91a4a31f1f7c8c751138066444a7bec4e31ef93aee3418eba9fe711247f94dfd84e237f2a49c86b10d22ad4a038844a0770d9c81d548f9d621182a3ec6272843056c32854078ef6073c35e51a38ef22ad25b1c77f03a6492a080c7452841038e08080e316c617d48d194670fba17042ca88032272405c86c8c1d096d468e08080e328ce448c8d183650bb2200c56c8823103e1f5417d82f900c209840d99406a8cf1a143a693690d55468e4e8810101c6448c5b18a851c5e48cc5308a3b149a38d45368eb528723b5275aca2702c6285497c89ff18760cd403c88dd11c6237c5a4889511f237140588f650806461475a4aed94ee2bb437189e69f7f11e47df48219042353479a4c57949a28544e88a271c5e27fc1658f3118752cf62e0859481c704048d1882d16c62b64411881f01c60d9462b81bf167a1aaaa27c36510462b643ef943905ae200c17c82fb036602ec8144c5786ca29dc54285d910061f543ef82f9037250fa071d1a30202207c4118ad910562d8c07181bf0d561ac43eb923905f20bfc00b87fb28f217bc86c8cd30a3a12d2071d1a3020220b45b180e30fba315c3ee8a77150a50fca24c5c1168d30c63ef834d05ae1f6417d8c6900dd038e4159221246a2b64125882d249a29b45268a3b14ee28544e88a7f14c238bc542945b0db61c8407189ff0fbe50e41a6946681c7038c3138c30a34751ec0808bfb020217fc5b194691e6a468c95c8cd514ee285491a924d289e50fe53686db15d9468e1b192390faa1ffa5b1d463020304043ee91a30b7a2d8c3fe8803106a0d34a3e53df8ea221ca8d1d1a306be4f7a9a4d34914294f7e54591a3069a28541b18365066229dc9a4ca2714c2274497c89ff13ce512473351a39a32040213bd01f037a089411082b303e5040613b835f020220e498641019516293408094931476361450a91a321831f7c8608a85246629dc2a589d12692523c53f927f28b61f341688c9d173a26b44d789a7124e25b462886fb0dfa016c271843704524f7aa1ac1bd25e107e62ab81f8a6931a1465d501f836e407a8d1c10104ee0d7c6c2949314ee28547178a3b24662a144ff82cb291e1a14a1f89d11d1e1f54a1a9349135a249c62c845523461aa43a791faa6931f54982839328220be40309348a87f0b2c03c949911ba525c4f381cd287d52665a48b6511d631446cf867b0cfa015c4225497837a455ca4ac6ad08ce401aa49c10104ee0d7c59687d328da1d9c67f861aa9230da498650f78bb243daa47d27f14fe19e4873548b89521f0aa37c837057e0da4a37427784ee2a2a10cc5d7043109de13b948b291b1f7c1a6947b0cca200aa45ca15020209dc0b9948b26221a141b191570ba61f545a3548b9c5e29dc6c2948993fe29fc97b82cb291108661b6880482e720d42e985470ffa201433687d3043205cc4398b050ece099c3e14277951609dc53b54898cf23d12a40d2e91fd61c6a13bca15020209dc2ec8365100620143e987df1082289c6c288bf135a520449387450d52447e22a922e84ef52241a682d704ee447aa44c9d114c2289c45f89b310be43744ff5481a902521e16589fea90326b47178a7f0cf222a2976c3651d1d43be34386a8a0e30db47474a2da5da27b450b89bf066a28b45148a1713da26fc7338f1b91b630ea080c10115152e9e41a85d329022012080c10120e22d8c83881010fba16f48778ba7168e3c6a838c10120e2521641c85d306be2012a3dc7df069a1ffa838d47b0202174ca4287df20e15216a3d81010ba643bca429311002a51fe333947ea90b51ec08094838ba60d944024c3b85960cd461d547b8202174ca3b947b21de51f61b19310a8f704042e9880510061f5413b85ef0cce3074256844d0a3a126a877c10121de040441a947b0fba16f43fe547b820251eca3e9481843220d42a38bed019e51fe25b84b5088e4b7a10cc8350a8e19b4090887302f200c401782190f861f043a5879aa8fb174c080547b820220d4986c5d310093ad600983951d6945264d9885f21b9447e2f790e309e2452488f861a8203040453b8a8b06be28541a68363261904060808a768b8b1f742e28802820334645458101289a2852986ca2713fe4c344f34277a8f20bec17e926504ed51e6025811700dd315e1a68c7c8203040453b420f90061674a3a4101841e1f74a3c88030b22438c08088372292405c4e78489180212dc27b861b024a4acc62b8fe4a8f31704107547585921f3c574cae905f5083e0808837041e51d4a3bc7df174d083e3fd85d9142a51dc871914905ae0bec17c812500de186c0038009009213ec27b81c1163a2dcc107829709620fc4018849a82030404a3d8cd5069a51e2a3dc7ff0fbe1f74a3cca1528ef51c453b5475942a))) (q (ReplayFast.packedGroup 6 0xbe4a65c7f70fb1531e16c94c5038209bc9669190a98b06e456c54bd8fbe3804a5dcd83001952ce01180210ed5518634282d9036e4f92a2ac7e902d24a64a2a94b328c252eca5e94c50d123a7487194c6a993152c64a54c785b24d3407f8d9b293a0bcc02954c585b253140db92b316095316a6194bf2981530e01081bf16095306810802701ee5272a5ed4bb28aa52cc3f48169203e52f401294bf0d0e52dc2388543037a40546cc934d001952fe3ac8cfea97b0b64810902305f606fca3c949ca97752cc3f48169295e1d6427d86a90fa64bb2a30c7e902d20b641a687df203e4a7c3439461296e06f40df86a5002e40a47e38e9d293a4d348108d992973150c25854b7a04652d63ac8d4ca8c30d3480f929f0d0e1f7c16c94b5037a518481454b5869a407ca3292a0a96751543f4816925320b64420947b2966257e53b8a2715162a1453f89ff13ce49fca2d86e324d6257c62d54b386c652a43e987fea8ab1fa40b4929905b21a14a2a94b302020b143a28f5d0d5606dc0df84fb273e40840138ec907e63524006806521f152ce3f4816905b21a14a54945513fe4f5c9cf83cb295e52cc1988a6114ee289c54289d113ce01e40e6918511b60c4aa59d02105b2408c17d81bf26b952be1b29466a7af1a143a784cf25d24c4c96084c527ad52a61b19156a8cf0b64810902305f606fc0348026a6ff1d3c885529985b22fec1da946726fe207c3008ad926d24c2407f904f16f608cc94c86b0a6ff0ed416c834d26fd529678e8246a9130a9c4f3547187a60a7c20352c588fe4b128d7d1af016151860438e9ca8b3057c328544d89ae4d02a1fc8290bfe18041dc8b89104d4b1e23c84aca087135c9634c57942a315ca1f904314ed50fe4158bfaa78320d42e98547100a4ae680b903ea087038c31a8637208619bc33c8a7f257251548609310a5731a5ca54504381c628ec7178a4d1e5a1874821948d25714c562e98802a5733cb4a449311248f1a14860c363292d410e41a948328f627442d1943e98af29dc2fa8a4d1e5a518462b4f2d90162a2a62bca3b0a96315c79687df144e2a2c5368a8507321b6c2e98b471daa4c52796ca85144e2a2c53689ff07321ccc1658f2c98af20d4a3d88352906315a0b4c16915113a0e5a48b6520c6339a6afc46720092f3e0de901f05170894110828b03e5268e74f93c10ca10b163428e8282d329dc1628bcf294a2a2c1628bcf02d219e4338866f1abe268c5054d5f8cf219bca2689a381c6362c6c4835f203e29fca4b89a30a3e352c3238b0f029a05042134169858a20dc59b82c5179e05a43e58a4d01c6187441b835f100a167459694a320860e4ca0880551a63158c430892282d319c41af866f01c6491c517874502021aa43238471029a2c3c0b44bcf94ee285471a8d31179e2a2c5268a3b289a202c8604bcf9c6a2a2c52680e31a621874a268a3b0a96202c91989ff287e0b2c97690e51dba1f4c5e74d31906e2cdc5268e35151628ec95c80e31b120fd432385270a32148c41b835f0c3a2cb469888051abe1ee43ea82bd2946167480a904309fa0e4ca2c8026a57328ec41b8e3506be038c0a6814b02822dcc2158393149a2a2c071861d106e20142ce92b8a87f27fca2389d0a573528c821c54b260a26b449894a09c6b2ff471a92b8858b29dc50a82c50cf219c48218a6d28ce29fa821c0e30c3a28ec5268a2714c22a2c75ac59f0cfa19ec33887c5073220644d689b1124e24c44a78ce718a2384432780391ece307a162ca77058a285260dc72129590b1651d82c5149a1f7c0718d8919d23ad41a68f0716e607b40038c1b1b0202ec4014eb581c6298430e8a2728e22a2c3ef943918a50b165268a61058a28ec82194af1d6a519c7f8caed15093ad616280e31476410c6c48a6d150a289c4f3943f1d6a0d947f8871f25821f5c3498691130a5196030800c9fe31b6ca324eb58b3e152c75a89d0858b28ec82182c529662982162c36301c636240de901f03e608747f882c505f209ac3eb8bb4a967038c51d9043150a167c2a58d2313a23ad453654afa086038c30e94af1a464c42a58c92d18d630ea630cb4916ca23ac6309474a8e3167c2a5880b117e26b44d88927126222a44a78ce718a23a5416982d11d3e19444228163110a0172821c0e328c63624674861d28e22dcc0a580350a32149c5458b731e0e0b5c3ef834d149a152c03888030b3a17642be9055125e06445b281ed2832083482154718c3a52bc1b285d910061f4c5459471290e29342a5880b1152229c4d68923283248bc38f8ead14d951c634b9470a95f2a2c910880b13a229342a589ff288f0b2ca23892ca95b1b6c585895f18e946ae8d58ed4a9573f0c39584c0a3bb0d548ee4bdf97be00d2a54c03514da29fc3a28bdea94f005c81f4bdf906a151c5ef4d31906e0da415f8d5f0c8e053469854a597fa38d491a54a386d617647c454a193a224b44ff4d238bb200546dc864702960504691549f89f21522a4dc2b9037640ea6acc5d50a8e3562a18c7cb28612ca636f8b289fab1b7c7ea4ff5802a3fd28bbc37122ed4c2e3ef930aa2f7001c8bd50138682404a171c00705c5450e1de9142a56f125c95b526b8dc649aa8f6c36123d951fe2a6949a98971f8c62551bb905e3e846784def8dbe37ba4c6c6e5131943e607f90f89feb173c7fa50978b5e) (q (ReplayFast.packedGroup 6 0x34c67ae80349a032fdca37446b94ee083c0618a3b14c2167c1af87e902d20b641d482fb00aa35c40d1846b18a224a45718b2394da2dfc542446b818638d4545420f81861fa40b48bfd1ae20ea41af81b7037e2c8c5968ef5106e1f4c995820f293a530407f87590d5211ac006420f837e06dc08082c50e8a083c00694cd00692c8e51d80c317fa1fa40b48d71037e0d7c16c83a905f62c8c545925900aa29842cf8c51124e26b49534b23a7ae4d72061c0c3149921860de92388983249c45484518ac20b3c1668f8a85ab116c4b8420f88d63b249cf40c39476083ca2a886128c6030c2ee82d514ee2a2c92c854b246a29842cf845106ca29b46cb90e7102a26b44ac892719ce3714628845b007a279c4e8805b1fa90b5643094630186083ca2a87e902d20b641b8834d060629845369259246a167c6188a8b21ce20544d6892719ce314422d8055007a26140c182d4841f28ec53b886128c6030c107836328aa17745308451a4b2152c91a859f14da30c454590e718c22054497894b135a26bc493896d1b8a339c628845b007a289c53f89ff28fa0b34426891708a22bec3be877f10f1114626093891645083e53087e902d25154061886128c60d8c3ef8b470b3a30c492c854b246a2a2c8738c61102a252c4d68927041e314402a927d035e289c74789d1253e058c34a865108a218742f783811f8e2dca618cd9715152f0e167884c90c3030ca2a886124be30c453b8a2714da2a145458a7f13ce516c6668d011615218643087e902d20b641da80070c022b640d9930890c3030ca2a87e902d221844208c3112be0b641a687df205226145e190551f8e23b4634c2f7071d30c651d854b14c2167c4208c530fbe29dc5138a6d150a2a2c53f89ff1ae61b6ca2d89d10226189c64a4861818651543f4816905b20ed49678c690d2a113c4308d3101fa03dc98488ed038240bc012826f104e28ec9198c3107e600cc2a491ab202e1fec25a4c31a8aa030c43087e902d20b649678c69076a34c407b9309038209bc413944f18614b3e3f48169076a030c16c92cf01fe413c3ec949d1e2e098441387f705f14b3e3f48169076a030ca2a82d910c24a7c51d8d3101ee4c240e0826f104e29842cf82d90fb21fdc8d5c98500aa3144542892314ee29fc4ff89e7162e49aa698c2d9293a0e3c012802111da4cf2430c7e902d20ed416c94c52471030e3f4816910c2030c691c2d90d26090ca6892150f0e00d407e838f27664082061c7e902d20b6469187d32976085c6c488610fd205a416c94551a461f4c061889f297634c48bc821701fe0fcc01a8f1d071614646fe8e7985821ef2698c2170c3a03fc16c94d31cf2488402a94d8842f03fc66194cf0bdd030e69187d310c21fa40b482d9275652ec07f80c31b1209042f784cf2215030e3f4816905b2515443094631a461f4c8d594bb01fe0d8c401859d0d224b3c8bc83f3006a4e7c9d1838b180237f429c861d1b321ef451d8217051647bc06180551a61085e10b84b0a59f1fa40b482d928aa2184a318d230fa646aca5d80ff06c6200c2ce93ab0062534ca6694daa3571a443e987e902d2003496783e923554b3e960917906c61a4416c803509aa4b3c91c91ef1bfa49dc38c837f16e54b3e960803501fe13542f7851922f20d8c34882d9259e413c17d870b24ee1ef41068b1ca59f4b0401a80ff09aa17bc28c91791bfa4b3c3de837f041a3c1a960c3eb01222dca691c86128c651543f4816905b252f4a688d23258203fc9ab93db0fb200c4a6994d700ca4d043fb94c727f60b04a39534185b253449ab803101fe534ca6e52c19a461fa40b4886129a20b64a5e946328aa52ec00684d7258200c4871934103820b0430e8d492566408427d895108f251cc3fb898500aa28ec9198adb8a962b6a691c7e902d22184a6882d9297a518c1b193ab1a4603fc9ab803129a65334a6ed22129b7535c8118055099e17bc30e94d9947634c62a58d30a6af03fc1f98035071637f49ab54cd81fe0b6401894d329ae0bdc8278d492999535e07f80531b3643e2a69c061010a014a691c7e902d22184a6882d9297a00347178d22a9a31e2412092149a47135c43087e902d20b649608031268218746a4902109f6254423c8d23244215e4498894d14c2506e3288a2726cb058c4e852c1806a0fcca0d8023273d2186a2a87e902d20b6496087d30d221a4c9b28a611082003451d80ff0b3e314c76a8bc327b62184a638cc3191e36246a483f2a98f03fc16c902105e6133c0298d9b0bdd21862a591ef204601542678c510bde248c30e8860a7b723b40e0826d209d4d961da8ad927f60032960d4550fd205a416c92c104864f6c9b281a1298e3b540f8829705322e8aa63c7e902d20b646fe9238a7b71fa40b494552582531c0d781b328be4f6aa63c243000e0b641da902f24760e3c07b875326124b349ed52c18fd205a416c94bd298e5344a6982f905fe0d94a3c838f191e08ec12083f3258200c4006879900ca535690c8026a9a740841d884cf2582003407f945f0bde3ed498954d18fd205a416c94d1038223b4137826d259a0e22a68c7e902d20b641b181b925820034a2f93b1299a3ed432393131a92533e2679020a99b03fc16c93a30bde0dfc267935d05f5030e03080c300a54b06a2f84d726ce4ba496090d6a98f0b641da9123298e) (ReplayFast.packedGroup 6 0x34cc33193cc9dc352941c8465f8cbe19843fe4d2985220a5436846598cb219743fe4c478a46149c3674383848e413a18bc38301c6315c34586830d1a0c5c41c8b6d188e038c6008d28862f038c62b868b062e311e6238efe862f0e0c2fa80e318ae1a3c34680310066003407f93a30bde0fcc290851d0fb61b4c18b9314819f033c00b4d298a762ae2661ca8513ce2c2c53644c784761d2c38b438381c60e0ca1f8c570d1e1a2c77f80ff188e17bc8718033098e34a21c1c0e31dc200cc1c1868d0d1e1a2c00680ff0bde13c466190e31a53186c1238127209d330e770838301c61a3c346800d01fe17bc28e852121b21a0c60084f10d1600cc0188cc30772413c69f8d29283f0fcc36981e3227d50061b590c8a7f713543c78b0287070e0c17293d795fa038a625c5210a3a312a9e9c237071d0e0e6618ee101c61f6c98e87d907060032770c0e318ae1a2c7708c4781fe507c623536f90be37ae5138deb13cd4cf614d8796a59b038c77f8c56a29b00c4019878b17d144c627f90f989ee1ef255cc48f227d125624a8ab89dc33bfc0714e7d85ca48da661c0e318ae1f5c346868f001a03fc9d18f1d15b1315e23580e297bf1b5436782990f2d2e9e245913092ff200c253822291232a14536872114fd200636a8ec10d9d11ae16c8afc85c70034245846712a10866290851d0d9d085e1b6902a82e720d410c40e3818605cc3ee86330b7a038c2fa82171072200477090f91985085e06181730c66038c3ee85bd0e5217d48a682d90fb2113c5a382e312be0b6473e4173818605cca428c5682e7030ca4280c30ba6085c41a85470ffa1f7c0b9866b0c6e04fc33641738186174c10b88350ffa11ac0b986350c6e2f7c3ad88728cd73e44a2683f288d72e9c2f985eb2031085e061866b112225fc10b85f512bd085e061940126de085c2f990210ede00849fd933c842f0b6496686930d22003407f82170c6a18dc01a8f91052611ac967536f8d0a4f7c966497f8cd6030c4bf94550be640824bfc8910cd6030c2fa897f12bd1bf633c86fc99131b8c62d497fa7ae4e7a448d48d018519ae16c80c30ba62d1c8c683630fa62014a54882b13fe28ec64483cb0cd64f4c5458a77149a38bc5428a2714da29fc4e886db28b60cd483f80790b46224446e892f12c225fca508ae106263f7496292ff059e070c14e8aeb0446003c9b753d385b24b349e9829b051a0a5c149821d0e3a06e4267876ea7a70fcc07e93d310e54b36966887299130b6406185d3168e1f4ca548363100a20aca16946b24be496453b8a8514da29fc36d945b20fe25844bf8c890f4e11e42958815095a26b422a89591b1951ae06185f3273d50b62e98363100a20ac5454f139e264b3a335c5d3002a0db4a1683f30066174c00a821906da40fc33580da9f3b152c7ce518d8fbe46325d2c2e71749515616c8c8f071203dc07f88ed26114cf6137933ca89f0b0412f82690711513614687c0a8931d143428f5ca8531a1411d8f3f0e355006415820ea7a74b3411d93c79bfa0e3a9e1c6ad04de1aa29d9d3b301fa4e8c98c800ca76700bc018944ca75306fc17f53a789ee1522061c0c302d24e261af8d18a6bb20549abca85269f1ccc536441b88364b3a9a0d34f0bdd46ae27f876aa1f317043ee85910b2a12342448de3001a49dc9d483e121f13c466f1800c96472c8c53b49ab856a161e0ef822282d326ac0b480c328c6161c8d587dd0b8a29dc2e0880306624d245454587818626ac071863f0c7a1f741a68df50b0e200a4d5c169018617048d587dd287e200c78882d9202e0d943ec934108961234244915319864f1c54586950c7e00d40cb9357072640842a18e1508aa29dc4f38a7f14da1b7c4d5535785b24c2407b92cea2a70b643ec8de3001a03fc10b863f22a600d402982f3259d4d061b282d90b821f7434286430d0e330c006863d0c7e03fc01a92cf20420bc4a5a50b58d1242d2967d3d3071d30362ca85910112122474e8c0ca57f0e4c8ff4c698f861ee414782c088d7533c38c42e38fba0b643ec846b069a0b8c8588197001a1a1c98588ed28f231a273ecd870fb2085c0064de385ca39f2661c5910b2a330c2468de282d305a478891ab259e298450a92f914ee289c54289ff13ce274495f8cdea65712d425984f50a914b3e2e280c2a5330d9440145c586ca17128d5c0c321d71f74a2450d5a85229d27c5c363179d3c460618ec98b823b226facdf516393b261a68d169beb2e445b94169818617040b44de39e02306e87585ee82d305a44208de3018505a606185c102d24a6491a80c30fba37d45a38c1a9beb37d494c816901861f747648a77144e29b454289e728b61b6c78881a328d5112e259844b219d3b2606187dd23193a3e16f83e921a937d60b49299246a030c6fa846b183729b453b8a27150a27fc4f38a7f28b6306a71ac721161537d60618d6f86da1712691c60115b22dbc680c1bb0d55330e2c88595089a3c042f74c0da16a00320b4c1691026210466a80c282d3030c0b48a8a88d70b7c6fa83591cba18f48ea41698fba083c0b4820f0fae303407f882316e20e3c9d38cc2841f50049fc41698fb20b94173800d103e4f0c1c340c3949a030c1af87e902d20b641d482fb08d620dc9958d71041e3404691838f294651e2691cd6f11d934061d48d711a4634040e0874b2811))))) (q (q (q (ReplayFast.packedGroup 6 0x44de3a5899b0f7544a60df86aaa0b3168482c886929ca43861678844a0b33d9c78c84eb25450c262d0833720da0c226c6c7230e56508c6c64a8383762c12184c6e10b422a744ca8bbd158a26744b2899716ca0cdc75f8308948b1cbc398886c937b27541a289bc9467417467687a686132d9483985a10a9621b454189710f9a11fc18442d592ae1b9c6c682d529cd231651985a1148909fe33c86bd08fe12042a58b630aae09fc3e4912907aa419a13fc96b11d625c4462891704fd3b760db86aa978f23ac5e3830c9c531aec5a0928c9507152c2d08f750cf619f4a72802927fd26ee51692210ac2248c4938ac5135a50348308815137641644f44a7d88aa2e7253cc2cb0ce6439253ad2b3261129be8a488be94c71d6c3de4a5b8d061b3a52cd3fd137e16ac4e14a13811a38a218ac2cb1a3e4b140fc913b108a074c1eb807d062928463bd942c9417284c7b58a0b187e265c5b289570dba4384508811129b928360cc81ea93ef40ec4f0c19103e523fe92a8a8d23c628342a58a7511fe29c44fc8bd914b629e433c82cb29d2439476e871f289a278247fca8d14ea152c506925511fe298c52c89f714de0b2c63d8997150619bc4754a59951a32744d68b850fde31ec89b833106760cf44ef8aeb138d23fe52b8a5911fe265c54d4a7594fa29d2532d25f14e63092531c79d0a96497c53987eb12ba265c4ce899512ae2d245b28bbd1ed63274531881d115e27dc53281111ef609e45bf845d04ae21daa74c2cb0fde3dd44cb89950cfe1a045b28ac5177a3eac40a8ebd1ef60e6c39794e4a9cf19cc3738ff6a9cb21b4434884d227601f477b548f8d1e2612a26c455249306f435851e3a91e28e25ecd23514f229cc9248bd8a17f06f441092f0a1772fec56c881f217e4a4a771c261048d2bc60de836105f122be24090ba8ee71fac4ce89830ee6152c33c8995177a259459792c5159e3dec0e98af1156a3b9445791e30e42513482b48ff94ae19e477148b391fe22caa71c2a50e4e1ea2a5ec7a90f4e3d9c7fc542d83a64202a0ec2d72839256e6e2895b0e555076045942ca6c30a8c3d4513b90ea211403e8fdca17718947484ee3947e28244f8854b283935f602a8e3694cf35f454094bd14cd35f66be8ee313c9283e00490ba941b280c5048a13141e28449b08a0ca177122489d4aeb802a2f3a541c54b1d06282452c90bb13e129f692a8a7d150619e45758a9aa9c3202c1658f5aa9bf0cdc50e54dd8ce24e2c5bf906504ae202c1d14d539aa62c12184cf8306121afa7bdc6271ef5523e5198a31146a4d8454d4a97866e2a5a8f1c62710aa241ca479292a1b343648f1455788fe12042ab8af10af9536e1ca886aa9b31a2c5b64a0d942231ec50654d7961e10a2924ca11101e4922a11c45b0dd23f5c8264c9f86b60acc0f0821c945b280c5168a3895d7508c4ca45578aae1f3c19b8aeb193d534e4ab833705960f347d288eb061a3e547eb90911ea153463d982890e2d031e21680c70851533e4ee87eca99b09943de54c7802a087aa62c355002a26aaa5ec6eb13c5456e6fe915aa94b07cc10e547383760872808c683278535961b38d648e0306dc80846ff8dfe1c02a37c1591b612c1e7858b071ef9067e0cf87d8a8d7139c32754558916114aa26c773159e1ea41289100a87f1f3c1bd542d86960ca2575c3d515d5507e15d81b9044942fe0df90be94c729bc6668a62a65f0d848ab46ff8f8a1bfa966c9b90fdd48ae9158a829da71c8476987eaa533019c82744958d1a125401a4cb982d632e2887c48b095943c60f086d2a09f0b6494783b104c20e3a6bfc44d1afd05f634687d881b705f406d4f279e4e4caa806c2df26a52bd61708af49f7325645bf417d824205f27c7c68522313c6e3748c229d1b174494c4e67935a2d9449890a90b01388e2e68b4699c73c6c86e4baf9bfa09bc5d74c5786c64ee25ffcae111b6399a5d2c2dd15f92db63c8900c92ff1f6c746478d83c60d5c8668cf88cd720ac3fe466384321134400465999c626122c2c7910e39106e1b290c887070d8c4bf431781c60c5c62b868d0d1e1a2c1c180fd029a413a1c1c38308363bd432c841b070650fc0718c570d161a3c34687d7062e161431e8eff006a0fa488745858c8e362400685230a32149c07f86d31dc2438c0f182c11f1e37f43de441b81c60e0c3ed8b2d08360e0c0718c570d161a3c3eb83170fb63bfc07f944d00661e346c492cf0b0a1b4c5c8942c8b0b16342c2805305e6200a32fc6830fb612442e0844b0b2e200c06080168837038c1c18317106a106c33190f08837038c3ed83170706197c41a86350cd64b3401a8ba505122ffa1c1c0e318ae1a2c347868d0fae507c1c183df06a607a400680ff1dc10e0ea0f80e318ae1a2c347868d0fae0c5c3ed83830c7a4cbc00685851c4603fc3fe841b10050e0ea2a941f01c6315c345868f0d1a1f5c18b87db0c8e362400685230a4e03fc3698ee103d60da45b68fb9081e438c1c15455a83e20e407187db16bd51361f98ee0a83f038c18b8659283e148c2488646a83f038c62b86830d161a3c34687d7062e4cbc01985190a4e003407f8ee11802507a997d32f17224cf4369532fa65e00d4369800d285b0a445d2532fa65e0a545d2800c8cb3038c3ed8659062d4f363ed8b2ca09f00bc00682e71dc1198e3c682b717fe) (q (ReplayFast.packedGroup 6 0xb64006844d090e1e646d18a7f14da257e544905717b11b36038832306ce005462986c905ba0b5c16d828b01420bac0a4816b08551b2615f932f14e62a245268c5d147648f420e909c8b1f00340508589835e076c110432386ce00543e987d528220bf488381af0646088c159841f083a35cc0688d550b8605f42c480350fce021c006848723f916262e1808b0fcd0c8e1b387d505fa06bca0883a9220e2fac3e98015041a163c87b80d11aaa0c8c2ea858903c21b2436691fd001a24a41fa8035085e14d441e84b109fa36ba2c7c3670faa0bf410681af034650441de83bb0752441c5f587d322ae00540bb816b084235cc2c780d71fea16742e1817d12be077c3f3495f9c761f4c01a853512be12c42928ad31a6649545448a652455257e22a8c1d09fa44b43e18a7314bd163e00a80bf0b1e078436680350a6a12d22c7c32303e600cc14c8d332656163c42ec49b001202822c4c367002a43dc0688d550b120c8c3f3417d86ce0054461885d02fa00343e987d5091647f4883417d86ce0054461885d001a1a3424586cf0daa0a640f1817d06ce005416c91fd161e0c040dc820d004e05c4068842702920fd20bec367002a230c42e817d0019217620d8367261229b400a82dd12522fac17d910715160e4c1d48d8512be078401a8535091e12d425885d50b9e170c22a885d245d257e5458a892402088c542829d05661ccc3738d03006a1dc48b7495b95162a143998e5316fd24a6042816b1a49211e542806b00aa211c9fe841b21862bb2423ca4d144e2a140358a3b00aa279c9fc806b246629847178a4d144e2a1451d805513ce29fc18b8a531b7e20344af8a6d0ce61c843748563108e256c49189291692116c5de88d715c6252c774869f1d3e392c7eb495fa95e106c97690c308e2257c3e987610d514ff65268a27150a28ec4f393f995121bb41a08bcca61306f48f794969f7f16844cb8995133e2d245de894f19ce47dc32784551f7d4bce28d85270cd9331e6638be0a58701b472d52b786be36b28a8c5cd22a1496e03683650ba2397a8f1d1d30d520a3c25487b8a3a7522c35451b18a9a294a8afc3bf105a209a85dc82b104e182479a505f86c63b0c0715059a31a463c2e985c101c628ec5308a4d21d2294a781c7cf059e0b342bf8f7b156d30d63ed8c3491c727fc51389d1066a058c03c9463150a3c0c73e8a15187652c447188df0c4a189c44a88f9016251c48c291b097bb0b6417d902300da2f72781d2f91cfb17ec18b4d6d8c9615c46b64e29944e192c2b883171c5e35b66df8c94912f01546b680ad112e3eea6b6ca53062e019c2358e7d22bd3546a1991be8ee71a0c6a842d593ce29dc33c945b16ed09d65448a8505aa09d43b9891515151dce54591e305aa09d43b986ed0dc229dc4f38b458d060d6ca4b477393fe29fc5308a3b242232044ce89651c5235b453b867916ee1af43b989e7038629345a2863f0c7a0acc01a4d6d94761a0c9618d6c9c531dc4a2d8a771d8a35b685d8a4c99f738bc7bd8a4c993f04bc096830e85ab2a2454582750bea0b545428a6d0bf60fdc539923514ee27fc53f8a6114764844a2d8b770e4232045a1877320ae3b4c4cb899d0a5a255c4c18279185e1ea422d8251055233ec24142d584ea17ec542827f05a928ce0e18b2a85ab28cc31e863f0c3a27fc53f8a6d14c228ec908803520ae19cc64081a3132e267c4ab894f185e1cac22a845b077e327c4f382d515b217fc9798549249a35b47d289d128b23f5a16aca6d14fe415c0d381a503461c8451d8a6107de527c6b689d128b221a44368fd71bfe0b5401b905f249935b624885c31c4a0d7425780b7060128ce30e8a8d0fd626545de8a8d13fe29fc5368e2f149a415ca5081a31e06493450a82cb29cd09fe3738a6c84eb2a245428d6d04ea2a2c13f86e114ed09fe5fd86370c6a18cc32585dd14ee27fc53f8a27149a19e4a2d8e29251a17c44cb899d132a28cc51d9211130625945628bbd06e2538c13f4d6d951209d45428a8b14e648d46b686330bf629b430e8a7713fe289c9088a4d187e516c7148337132a484c5628bbd0aad35b62fd89ff14e635b42b892350c3a29dc51d8a7f144e29b4530925b242231eca2d8b431da6117422d899d133e14b44c1894f0906538c74f91d29adb2a3453b8a3b14fe29843b98a4c84eb2a145458d6d20b209d45444c2d8a061bea13ad2b70bf61bb45fd86330c6a18dc359924d147627fc97c8a7f144e28549088a4d006a0cdc16587ef1eea09d44ca86810cfe2b14186830f03ae01f46164bfb90862fea961c63d0fc212445ef52b7951217ec5fd88430c9618cc31a8637146544ee50c85a1142d28ce926861d147627fc97c8a7f144e28549088e2f149a00d419b928d059652c47ba8275132e26544d08b49158a217c7b2830f00fa01fc51950599ada4b0c32e88429ea73fe43d64a338fda268442f8995177a2b144ce8983132e2d24340867f22762134450887902ce1dd4519908920b135b65428f53151521464288d6c9ea7478c2fa8f53256e29b453f8a890e4219cc926861d147627fc5138a6124b628549088c8108ba116c82b8997132a267c4d08ac5129e217c74f94d29ea7210c7a993f8a56f29b43738a889ea717ac56c8dfd04ca0e3c7a9838d15ae0fcc95b8d88a3c717ec5455149a0ae2a224e6c3351399) (ReplayFast.packedGroup 6 0x17642e185d50b3a086c23c86cd14560d9c15f902b089640ec00594448437031c2e185cf0bb216741b384f50386086c15f902a843729cc51d8a89149a152c20b41d9818e170c2e785d50bb216741b3801503b211e410d89290d9a0afc81581c309eb13d45248a4311fe290227aca8909ea28bc51888ff8dba30fc5a08b9889eb152c6138a6d187e29da20bcc270fd5086e06381d90946127c23c85c30b9e17542ec859d06ce005403080c909ea105c4af81af05ee003424380351332088c15f821b107a2a24526842b029a0f8c1f3929111fd2666106899903e5257e2ec85cf0baa0d9c00a82212076070c15f8a7314762a245308c8114ee26744b28b9914d9105e0de901f0d5a319400641d986ce00545918061082e031c59180c900c228ac4fb81d90066170c2e785d50bb216741b3801512be088c323903b03220bdc225883d18792c8e51589f703b200cc06385c30b9e17542ec859d010a0d9c00a89291a4a257c191864716b60b5c20682fa945702141b3806902e234924fbc08506ce00544fb827705ae0f9c824915693ef021400a836702d6034401780c70b86173c2ea85d90b3a257c81d864705ee26661f38cb892bf0afc366ca7314762a245268a611902152c613464786ce00544fb822283b3031c2e185cf0baa17642ce808506ce00540ec8061006a24a442e82b31ebe00d4323822317223b0414886cd0a861ef427e84b08d9b086c86c93a31512293447f84ff0e3107660ec803509eb021400a836701a20acc56982f72075112e1b38015283e112c01341d9802a0d9c0ec80c7019213d442e421b94c229cc10d87eb132e26645a480bf145513d600a800d08c613dc258444b802a150c258821788c60032063c08506ce005406b8bef0d9a3594030816b042e112c0ec8535018e13d422580851aca05ac00a836717b200d227ad03f09664cac27a941f004d031e0428d65002a0d9c06b806117de1b3403580c7042e112c0b581d90a6a003424590db207d14d69c2859288970054366844b0572009c29a879589f612da225c085002a0d9c06b806b00c21b34111903b032200340de81b9090e112c8fe8026882f09dc74e82d7265d086e5468a37149e292405f861f1e91085e00a8db9010a35940b5801506ce035c0308bef0c8e07649c2801506ce02146b2816b03b22fbc06b80610d9a085c10d41d9835e076401a421b802a0d9c042946501ad085e323800b006a1e547af921f051647f49f740c7802a0d9c04280d700c201ac36680a1001a0efc6b2816b1646121c01a82b3018e40ac14b8be2818f021400a836701ae018403586cd014200346b2816b090e00d47af82b30912122c1df8bef018e2e4420b83e1197e085c10d8e07034629b4546895f14fd031e0428d65002a0d9c06b806100d61b34050800d02d6121c01a8f5f0566113c244848b077e031c41687e717aa0bbc3ec4bd5802a0d9c04280d700c201ac36680a1001a35940b58487006a0acc81d4b23802a0d9c04280d700c201ac36680a1001a161c0138a5f83720ae481d4a3d89fe184a366c36700d205c46aa458f901247422c3c4630a2f13dc25740bf8ac602ee2a6854b147902860d782db077e489a042c08501760d9c00a80a100620234045816b04ee427405f800b21a102fe05d8367014205ac6aa8069011a02140458015006240fc14581b909ee009a050c08501760d9c00a80a11aaa0c8c52f892902e22d1c05f8035091a121c28b858f096e001c16e808717d60a2c0f981a30372088c01382bf08de2c8a05fc0bb14be02141b38015056640ec11181af03be1b3404493848143021405d8367002a01ac0308069016a2bb493b80bf0966121c244803501420acc2c34aed801606bc80f8bd5006a163c24690ce817f49dc2318b0f004e0ae4576408581760d9c00a88c317b2021401a848f14be12d4259806b00c249dc28d846708962e5c5c980a0810b0d9c00a88c3017602140a4816b001a35542458069096a12cc27a8b0f284a009a05dc0bb02fa02fa5ecc1e10566088a5ebc48f12bb14d42584695a55e11c465244258c3e3efa05fc01506ce02ec49485c30b9e176405f842506020e4c1df83a90d2924a646382768d2b29cc5268a3b1512458c4cb8b65260a2a2a212c3670bb202ec2e785c3017e1a540d181bd17ae2c8c934842512b91a563eb91ef17d6068c0de8b22817f02fc05d8367002a0afc815903b032206f45768b0f077a2f5c2a18c65001a1a544948d4522f21ef25ebc1af17ae003405d8015084a47f25ebc1bd0346170c2e780bb0bb20d9c00a82dd17d62c8c2a1842517ad2c8e5398a4d14762a248b1899712ae2c8c5454bd789f612c24aec5c3028606bc0dc81bd0bb202ec05f85cf0baa16741b38015161e2b4c57682bf14e643645eb84b108aa11dc00480a1006205243cc842b107a25745bd881f232d2f5e2e185d50a9200c45eb80a105ba441a5ebc2d7220d2bb65698223084e0c840f94ad3806600bc15982231722109a52fc367002a355425a84b302e213d442ecb0f23d6009a212c367002a1094044848d0912023400686c997ae00d2212c32306ce005421282232076064436486cd19c2021c0ef8035090e163a366c1f3006600bc42e46c985ba0b5c0f9802f0141109623c807106ce0afc15986cd083e1094180920d285643dc84e8d5503461b242ce82dd05ae))) (q (ReplayFast.packedGroup 6 0x130a235ca5b14c2204c3c6836506c60d341988a5b05d21f6c59686530c3a289c4e889ff1402058c2d380790ae236fc52f82d9112e11ac91b868b0d1a00349ed934d004a4a3a52fc9ff142a0b2c57c4a018ca61874409878d06c60d345008cb31499194e3c6901705d21f6c5968bd917c6289c5368a4d02c6194c4a58b65117e333450a8ad314fd194e52f865297c71e341b289d097b31e341b289d10fb62cb451385a70f1a0d3417487db02c619444ff894b16ca253449885a7102624b42c087c708f220547028c308f1b3b0c2e0878c91bb0e5ca6d478d9d1628ec20d8c3515161f6c596878d149a289c50a88bf16ca26b446e89270fb62cb47618c350f1a16746288a2713a2285402a8c3b13fe0b5c93e914b05f51e363c68e8b1d86296c18b85c11b7d1e36761878d0b8229325eac31714a528267028785222a1c523c6c41b14b629843ed8b2d144e1f6c5968a5b1d8616747458a0913fe30d4761859d15161e349b28650943745c401a478d85ae3b0c74582e90b3a25344a5892716ca22fc5368a3b142a33346288a7f00aa1a2c3c28fff098e49f43c692dc9413298451389d1299228ea4f8c5531ad9270e50d89f1138630ec5044af9a5f2298451389ff151629344e88a151aee2ffa32cc98500921962537c2d7069a36246748f0716e6079ca2980091b0128b63468447180927a64f48a010b823e62500c9e90b8a005c17487db165a28b450091211516289c51d89d10b5a058c53788bf102a28546188ad38d1611aa537c9b1129e195c52fc52b18fd280651687db165a27a42e283171516285451389ff14de27424f4c9e9083627424f4c9e9062e296c3ed8b2d017636fc5168a27149a028c91089fd992a27fa4f4ca5b0fb62cb4717841b244227f4a318dbf13a227a451f8a1b13e252c450449e993a236fc9108a5f140a27a464a8a0094bf48845138dbf11fe29324fec7db165a0ba452d8e2f083628b44fe89d0945b296c53049fd945a48845368a8b144e27fc50a8d8521ba0b2c7ad88f693d727ac81a89fc94b71f6c41a8fd294530e3c1c481451f2126ee1e5838925f102ee5ea80bb14510ba63ed82e9036e383452f8a5b0f5e1ff42e987db14be296c174901f069a1a0c0db8e0d0f5e33543ab8b050e3e0d9419886ad165a4b0c4dd4a5f95a620d452f4ad38d060ba40db86ad0fb6127c3fe4a5f85d206dc70687570e3e407c1b2834d06621a0c58287db165a1ebc76292c30d061ab44ddd22108aa2a2c5138a6113fe293471789d11c524be44dd42e98d062b4c0048af91ffa0ba456987af14bd2be656987db15f12f5ea0c8a1497ab02ec6844af988ce122c6528af89683270451f8c7714310ba63418ad30fb6314ca3d8af90ffe111c5fc82e915f90976114825c964738b46de4af98d06300c52d4ad38d062e940064a5f8d063452527d02108de47a2515c5b70fba2d1a505c2e527a527de9738026933301e42d38fba92bf254462a93b692bb294c8908f2492b71cd483c4929837e009a47fd4b113fd20de0f18b2a8d9b20dc3fe4647886a120a29acb130f52424412881f7238113d631c91a0876f209c1db8cf08897023c16f834b076a209c85982fb05f2197403081910a69107634088ea881b37f48c542b38fb61ffa13bc8231e75086e345878c842f512c2b241d98432136a0beca3b1c5e1592068c683172e2a941f38af8818f122c23384b0810b009c5b78cfe80a70d9c00a80851456014c5ec88c314be009c06382bf240240ec0be803502d60344030844b091651120bec54317ae1e2c27e87bc818f014c063806102f9031e5158a5f004e014c1b380151186085c800805306ce0054461800d018e005402985cf0baa329486c80cd8d1a5152064c463096102863eb845280a7014c1df8a2b018e170c2e785d9010a0d9c00a80c905720acc01381d900c2028400684f718ca103410d80cd041a48a41f3832484370b5c177828a83b30efc0428367002a2fac692942b05ba05ac20e40c980a6076451580c70bb216741b38015044640ec0d181bd019249a45f586470fae0a64148913d150a29fc8a48a6c819328ac81d81b9004e06bc1b380150446014c1df80c700c20324a228ad3133210320ecca2b018e173c2ea8bf71712402427b861280a70d9c0ec805504360b7402982bf205609dc17d432394da03fe36e8a7680a72a2c00a836703b2015449480c70bb229cc2ea821b05ba02142e7832314762a245308053190203fc4cb8d8516ca4d72191c01506ce076402a8929018e176453985d5010a16742e18d2502a2298419187eb133e253c6df8650864729845408a4f150e29a452487330c3e3954690421b810a0d9c0ec80551a4a05ac515885d002a086c0d7832304460acc20ec40d0019105e3388be0881b118c2068034864702141b381d900aa34940b58a2b10ba0054006846306462e44206c48712b90c8e06385d90baa02141b381d900aa0c8c10d820d04ee28ac42e8b5b0852191c41e8299226109de0ec8055043608340d18323010a0d9c6928a2b10ba005449480c70b9e17642e1859d07ee0e4c1d4840d08422d6c32382991a6629cc51d8a89149a1fac4cb8b4916ca43545058f2d12b629b210dc08506ce3494180841d207507660428367002a07640a880d100c2086c13b901f05ae46d4006421b810a00541b381d902a2034403080c70b9e) (q (ReplayFast.packedGroup 6 0x3bbe4399121102937d67c0912b1475357e3a485450f7108465be8c99057e0aec108820d19e22a2414e89ff144e0cdc0e18a8b11b628546af8749275d357e3c2868b0e2a1ee427690229a0b151c3dc48db9b6a236c5914c998f0a3412122c02f048a32168bf83e3085931c6888911496fb1f8c0f18aec969b4e9c25b4aed8d163bba56dc68b1b4929d651786e7146927f612f82c293ab16a464c4933949a29847318fba924b0d2c72e4861943e1b944ea41eb832207aa3fdc48915d91fd64248e3f086a15920bfc361002a06f4997901f179e357c5fc4141802a38740478c71028205fa379c6f30bc10d9e1b38b7c8f47169432847958c162dba387c35f107220122c3cec108e6454459890170cce12da2a4c5a90fdd0b1e342874d223509ce2de866a833f182c70340f986be2d32030c0610d6633cc0128f3b0a9203e497394a681f31acc67980250a924ae2030c6b300c233cc033804d006603e4006923b03660be41af82c70b0e209c13987f7033d161e35987551fe103e679d8465090e33cc07c92e7002e12ca07cc465202e12ca030cf3b009a0bec17f85fb0ade405c679860f08ca06cc0068f2700620414a2b404d876a0b642c3882b105a20a453a800713fa1acc3ca8ffd00c2019c02682fb1fca0d3480b87fb004a15bc94c80f91e4e0fb601983f280c31e547fe85871ffe27f473e8a75000e20a4416882b00c20b641da8c8500aa51e40328049071e4b3c1f69035004e13c427b87f50fb219bc38787a310c20fcc6a48b3c90c30ed40308587105620a453a8e7d13fa1e547ff8c8500aa0124003947907da019416c838f206a009c27884f70fea1f64337870f1d921e8e3598dbf0c82488405d8a4d15b64b0458e8ed51bea070c2948479124a15e449989650d861afc3d18a848feb1f7c3ee8fe68f2b27f43598e7d14ea001c2c38829105a20ac03082d9076a2184804801720761e549678c8f07da1d343428bb3253e1fd41f986a900623c9a3cace7d2012161c4158061076a0b64430801714ea03cc02582fb0ff6184c27b8794a07701841da82d910c2005c8048e7d14ea001c2c3882b0fba1f645d983ed01e6012c17d8e370ff61a9430984f7096d0fb61da83ed293927f616c89fd0fba1f6481d868314ed40ee4fe87dd05b229d43ec8e7d000e161c4158061076a0134642947900ca40d4a4e868b14ed40d60128612990b39f453a80070b0e20ac16c83b51fca0fb601280210c2501367fe8a750fba39f42c3882d10560b641da8067190a16dc51583ed261623b41f9838f0066013482249fd93fa2932815c34d05f5402653a83b5190a06fc6794ae9869a27fa4fec587105639f46df8a7500c20b641da8fff14c2294c4e8855302c6169c4fe8a3b192a19444ff894d069a249c57449fd8b4e019c17d834d13f93ff653a800705b20ed45bd804b26423f92492ca4d1476249482c4fe7949a2b6e6df80bb244229844ff8c9513a129d62c38829105a20ac03082d9076a207c73e8fe714ea33cc3078c570c1a098411b801705f230d4006834d0ff61fdc56d87d90062113c2a484ae94eb29d40c98261001a3ff4092859905f61a1ca654ffd801a01bc0138fe509f643ba2c3cffd1cfa161a7fec3b5104e13fc7df82d9000e166470380271e2e012c8ae4599804204947f24587876a209c27f8fbf05b23f9c1328cf3004e29d409281931fc9018616c83b506ca166417c82fb062e01a4030884704c2009c2c384ff104d2b6e16c8103259e0fcc647458786ca34642c3484785b20ed47fe458790560d941da8599062e28ec16c82fb00c201a402a82f91b7e29349198847247606e4838800d004e1fd456d801508f2161a423c82d105620a416c83b506ca0bec03080690b320c5c17c88470ea63f9c30984fb032623b4877800ca003005425b4fff905a289a7fed181205d3fd62db849119663f4e6dc932a9f7f0b641da882716662dbc3b1811b256606dca4e4f99878a209a794d46b0ac13b3e2e38f28931320344c44e998676265456281cd1b7a0f5c1ec82cb177a2c949b8898c8d83265456281cd067626744b286e50d7a1f34188830d026a19ec3608eb710b601e403e8ab7108a3b3c74c4f498c3a318a683c2bf1a0d3c964268a448d9b17343664ec1a2a2251274ec547095d3956010823b227935864188d6093c31d4488445558aaa19fc475422586c61e3206dc5d1002a35cc1b680db006200bc81f87b7205627841124e538b7612442c94aed8b8600541b0808d01122bb40064e29a656146c25a4e15866e386a6d7c2d722ad16363f0858d029620026c0cc471002052c90f4d6d80b6158a699c78d069a27a25e2c7dd178934262488c7f1726146c5ef4d03a28a36d2674c7db0d06377465fd12f0da932e67128b93011a2bfa632c3bf0eae20c44134c3589f60bfc959856d0c2530764ff8a4d147627445138a150b4652c20bcd03f006236e4336812102f130163ee87db0ba6151c41a93c1261a00cc1af90172386149425a4c039a32405c70a4bff86760d144ff89d117df0b5c9ad4be3993632025ecc05500d62da62b18a3a95f320e4a484ad396d21fb2131cdfd024e1a4427d844904c6009a500c46d1bfa1aba44bc35b277100065b28b49101215347cd88150ac2096c08884eb10a6007c444890700ba000401e8f5b08c1194e4048001007651fc774850d8a1a) (ReplayFast.packedGroup 6 0x289c4148a85009a28547bf80e314ee294c4b989d1183a058c85f865114da253436d892719a215824b9c55d01c637341b18d1914ee29342a59071002a17643ef8f8b13fe29b41658671250a25cc22a8f229eff432468c804d183a0e0e3c6841b0fb60b5c8db91bd03c641540a481b907e23ecc14d83830da52af655e8de899a320a4542867110560d8c493854d0aba3dfc2b1845b0bba33447f38dcd1fbd3f9e454803d109a0b447efc04d14293346493854d0aba3dfc2b1805508ba115449889591a3229342bc84791fbe1764a5089d124fa016c0d18cd110d93f7e8c684b3002a52827bfd0eb246514d636d87370a693de61c78389028a0fca793c3ef104d3bbe2fe80e29dbf0e2c9b5811b004d39b653b8a2713fe279c66f8a1482f71a0c5fc91550d55047e08f817a9cab090c9ea4e3b9dbe34826f8c67b1be137d62458db588ca12b26bac68d092e357e96a86391ab7487c2c692d49a4b32642ce91e096eb1aac35481bf16e9336e4e585af146932665448a5d93a216bc51d4a5994b22972638d1c50e2a3f34264803498db1a0c5d24c4584de07025d2cc4710010a7602987db29b21a2c2a48213174a13fc8d6829c967731147b74a098faa0be24a4c3e3071124ce96591248edf008c01083bd00d248343b7454980a6152247bc7d70d1a1a3ca328bea8a930efc1ad88f709de084c499835b1292451c93493f319e215224a4c213235924ce49987e1103e0efc109835b09fe46b418082fb285621743eb91d702421b54106843092670efc1ad88f785ba2fac17c80651ae9236e4e8833d13fd1ece66c87b28f6f12442cd47b3a5121fba3b4c68322ad15266df8a8913a227fc5268a3b067a01e449b44ef8fb60b9a109c21309fe0862173c82d16bd0ae671c91bc84330d6c6d68b0f13ed084e16d82dd001a119416e82db0fae00341738219042632943b282bf0faa0b7416d87d7001a0d6c587848b28aa1b3c33187af09dd086610987d505ba0b6c3eb800d06b630642328ca505721da4137821885731f5c17342198ed20ae410e81e10916515436782190f2d13be218813f29ad13b640a8a8a8427084c16d87d500ce1a2c00684650916515438386ce85cf13cca2a42138d160b9c3ea8b6d042613fc14e42e786b637f417d429d86b6451c95791070ede1e14801421386b6451c67942118d162a243c28b7d042213bc109871f0e8e1d246a28a8b05ce36142768ab3053913b64ff833d066e27445138171161e2d62173c21309de08445be89ff0f0a1a2c54482e709da236c14e44ed8f0a0afc3e0852b0e8e2a2c3a58d450e3e29843458997133e2d944a78d2114a603dc2768a8b1a42294c2f791670c3a484432742e784261d1c5458d450e921c7c1088b7d13fe1e143458a89144e0cdc14e899716ca348452980f70a921c74120939f05ce0fca2a4c74715161c7c345878515120cdc14e899716ca348452984ed8e1a4852173c14d0bdd0a7654487ef1726398a109c4ef16fa27fc3c2868b151240cc3dc87bb144e0a7419b84ed1516152410982e68a93289c4ff8a1525f20b2c6da8e6d11ed0b9e3c284ef0f760aec0138b7d13fe2a248198a27066e0ad414e87b90422298434587150a2a00d45c980f11cc62a744d0885f0a920b9c093838a85cf1a2c3c287150e2e1f5417390430f6515261e58149027e101c0b189d106c201a469244ed8f0a13bc3dd82bb0f7240cc1088b7d0d162a2438a84ed004e2e4c3db89330d9d13be3c2868b0a921d1c38b871509de2bb436781dd089a00344a48025263a38ea4a4c5490e8e1a2c3c2871509de2bb4367894903862df44ff8a891062289c19b8211004e395450a82cb19b62e4c4728e631efd252601189338c024452277c2110fc2398c5268b7d13fe2a242a48831144e0cdc3a3868b0f0a1c5c53087b71266274400a84ef057639541308a1525f2531c16581c3167513be7318a4d0e8e1c545448027242e13bc2768a531b7e12c42a98c6c9267058c3a3871509e2009c15d8e550f7a28542958c3b105f252432b47b7949a27fc513833700421edc4e8807919e62b6451d8dbf126d1ede0118f35281d15261088b7d13fe2a2441f87b70e3e1d2c2a487d50fc2398c41789970fde236e19e805313a120be52682bf0cce2a2c5a48b651a42294c8b38a3b1ed601548834549842220fc3c2868b0d9e11e457681c304222df44ff854915111ede1088b7d13fe1e143458a890f6e070c41786cf08f215260298b9313a2263c526833d00f215247c189950f9e3de2417c2110f6e070c15f866716fa27fc54487d50fc2293402989d1067a01e42a48995158a2ef4189831112660f2c1658a5322e628523dbc2bf0f0a1ef47ef84a506b64802333c7850d161d243de821389da1c52108ca89042220bc1098b7d13fe20ec513833715161e1434586670e3e1d2c8958eef147626b45c28f8117262932333c7850cce1ef23d9c68b1411084e41d882f0f6e1ecc15d87850d16084c01384f10e29084e15d87850d16008c46d80310e2a32641098c7122223fcc2584c9998e23f7a46dc2b5053a2df44ff8a27066e2a2c01a8c99142a236c0e1917099330ad401a8d5b16fa0fcc01187850d1636cc504871509a6003407990188423326415d87851abe2df44ff8a89057e289c19b868b04223f7c36887e1149a31c438a871f0e8e2a2c6fa8b85135a)))) (q (q (ReplayFast.packedGroup 6 0x29e42f7406f81c608943ed81d905ba008c037879694f3012407182250fb651e43cb82dd01c60124a3c879714f23bfc5fa90d728a91e5e8038797001929e607184cb8ba635fa16ec4cb03b101260718d7f0fb6314c33282dd000e400c0718bf5044a497c1b183171cfa29e47f28049236e28ec53f8a1514da27fc5458673059634648738a4c94f32fd407182250fb6314c4208363062e39f420791bd1a32497c53f8a1514da38bc4ff8a791515400e1b180e31afe1f6c629822517ea00940dc900305ba48e45878e28a0070084012806f10ba19944204bf58bf62b6480183c517ea06e41b192390602402e16e91ac97eb17ec09380e30bea2fd48018a85147640261598a6097931f5c16d8bc897eb400c2ff85f515b22fd44168b5104d60d7c7f4c431085204fc7f44d238d06348a801c5fb1dfb106c0714d7f8fb62d1a550c82b1fa11e5e1b18aa083b31e5c6bf8efd03b11e5e2908797287600bc77f86629cfb400c92c8e7d2499400e53f880d14a5334614b81f097fb01544634b2b83ba2caa5e4c2d705ba475c65f48ff897a45f2414c3cd19a11fe60a591330add12a6526855314a509a650a89d111fe289a10ac031005e1e6a048c0910019049e13488290ffe08543af8cf315b2049c3a38b2d069a01346298d330fa212a4a438a148fa346c451d44a9a46a49343e888e51cd909a610a8b89024a1d7c67981271bfa1d743ea82690b322ff417d84a90016005c3fc8477096d09a610a875f19e6049c5c48269042a1f7409387db0faa2e240928dfd0a7a05a42cc8bfd05f6002c00b87f9093612ca254c36305f509a63ea8dfd1802002c2cc42159052085401284f722be05a4634421590523cd4413412790521d5c2548bc90fa61ffc413812704d2106401384fb09ee1ac410a8c6897931d5c414911a89531d5c41487c317921d5c41487c30fa61ff4413922d024e009c254826d0d612f266088bc89e63474c79886aa92ff1704248897f0a4e356a08bc2d9076a38dc1c7804b022e211a76fc177107610c220fc7bd083e1ee2161c4ff1bfa3b7a12fc2df084e0b0c12f838885870b7c161828907113ffe15b92029ffb19f4475818d0d7d3f9e3459040997f32fc3674c958c3e3252793c65128de193a51eca3d104d2b561e38f268eab20b41df915f1c0e1d5456a4e5f80d2397a7c9cfd30b213e2e2e08c7f09223b1428d932a810f021c9a34085a5da1f4c3ea8763010a0f1c5fe4f7f905642ec3ca83c716dd3cc68f1826705813c8e034834b05f51e563ca88269e27019400647638ec644a22ebc3650bae3b0a6bcc7d30faa52a2693c92905f12d7e41c8b5e9a171f749964bfd86ca46525e7cbcf100612ac3564b37885610c414682c295ab04941af946d18a635e20cecf13259e067456a4b3386da42324f8c5231a1502564f88e2b03c62df41a491b7237a1e341e58149219a2a2457f8eff0da602540438049149a274417d83931666123c15c4b338b52289c7c6834314c246ec5459259186226a24f8c7e303c61a3480549678b9a3e3a465ca530b4e27c21e1c00b000e511435543c18782245453043c1905a232c1e183c116be1f4c04248cb905a2ccc53f8bfd14a6187c2cf854d105a05a45af8b3713ce1f4c3ed89ff223a29dc542926b12ce232ca50836b1a4d3c463ed83570ffe200c714c5d3108136ee36d877927321e9a60ec6970f3a330c4f385090dd2332a1f6c03107d92bbe424845910d505163c287470e8a1e243c380351bfa307409f81450f621ebc3848771079629b453b89ff0ce236ec1988e29065a28541658b5913ce1b7c5774e298f121c243c38035028a37f46b94dbb88620cb46b9c2d9071d33461658f311b7930766688a77183a29b2668c3eb14293076338871f0ee21ebc3d883e71516289ca3d8a8920c21b744d6895912c62e1458986bd0fda41ec0d181c30662087259ec7170a421c6a593c78f164d227e16c8b3d113e306e3458afc967b1f7416c803304824b3c1c483e905363c0459e82ff05f6378c3ec8c1b0382311434885b7004a36ec18b84d889e71c5c38e84f309b1306e01982d91bc61f642cb81c1188a1a448a9802509b236ea59ec2d9259e1f740258d831e21227e16c8b3d05f20bec4768389071e051444f8034967b306c3ee82d9069a3de4476824305fe1f64348800d24ee012c1c58c1d006a053459e4c1d80620fca44fc7dd0096045ca3c81030b6e18f444f913498371f7416c8d7107520d7c47682fb071225241c783df07c200d4a3c8f010b6e12342cb4b9596fe2e5449d4a6f869e2de24b9d02105e6254e27d856e929b0fa47c9493b854e1ba410242b393ce013450a89d10b5a1f6c2ae864b07060acc1a682d711c61f6465e923726161a343458a6f0cb251e460d8b73006200cc1f848e3944e0a9c0b185ad0c96294c6df8dcd0ca2252c4a988e910be3ba449d837323090ace7178a4d009a192c15943838fb615743ce864b02d2106c2e08491002e197c71486ce856730744718dbe82d30d8c0268d19142a29340b482b31ae640c440287ff14ee27444ff859d0b9a174c3e98e2f01c643046df8dcd14da19c4a23416986c63464415882902d228ec7458e23231e173453b87d5104601820b4c82b14c220b41b18d19149a01342ae854b0b3e25346df816921920e0c471494d86c63464526882b14c2167c2a5855d105a) (q (ReplayFast.packedGroup 6 0xd661ac90c899171f6c6458caca24b34f4847511d8fb6170470c849110723e4c00b83691d8538063458e00a2370f540ab84069377154c4dd5111869a0b5c3ed81e7064e2c74887c149013544266c39272843703cc10d4d17892218cc96a4b31a2a22cc22dbc5b71a2d43de6d788c7203e39263439272881b103472450ef9e060c42070c0e110a943ae1af91869ccb187c732858e898316b419f8927117a13046e285631f82016c43650db8f8e422a502c5a1140931fe0f187e301e60cba5a5d0b31d2e077c76b472999963c3c5a546618b821f745a380171c3231fc2488f930cc21ca2481c461120614ca014c54d101217942f0865301da00a426150d78c760234729505990d621b455a89711ded406602d8b549e9f079c04840d181a241aa000cb4900023dba0a0c3550b86050279ec9f30dce27e2791c68d0d1e49da769cf3f16e93a962da91188dff1bfc38187770eea3a9274cc1bf08e24d6a74bc5bf1c3914d600e853481b7528c06d4e178f9a3cf26ddc6711b75301e33894ac964738ac6034a2d86062c8a4f4c00b1459089611289e89bc31b9c7694da3a00e514a457c59f115d0a3e14794d09b1716b4a2c4d3385ae3c8a56dc78515b528461128d32929b1b6c5084387870e2b5a492c2df1299041e16b892481e7476c715400d81e60032028c0510019013e027800c8097012c0064037806e0032004c009020d040e0048102813b002404e4007800e040a04cc0070131026e003809a9aef0cfc7a74ca7891a170c2c94c95954e1fb437289e2979f204474c4b698c5601fc77249df8f9631d24ddc5a719291dbe1e69176840f329ca5d40658d0a4c3c0328685040e0b64a54874f295e005c81082e30ea23cfc3a6871f1a161dbc4ef83cb1376323c12086d701e200d494786a71567174c29d84b693bf44845458a7713fe289c4f389d1149a01e40e68d7706263a5c40a48cb8dc6332a3b7c685040e1d3c0328d0b295e0b8c386ca4d14c227fc51388cb13a1190e16c8685048606dc68d92611ef10196342820705b21d3ca5790210ea23cfc95b835f1ae242e417d86a700ca1b5c006838f07161c34499848708a5081e79f92c30c861d343a286850ede0b5c103931106c606f45e742078e9a2a2c3a7876f05ae0b24321874d05c61d1438f835f2242200c40a89ad124e1674587835f150a1f4453b89ff1476158c02a92af0602279c0d186e3039a378446f88bd0672081c05383108edf190c3a682e322421d3c3a2871f0d0a52a43b788030b3a277c58782fb00aa2a2c40a89ad124e1f445b449dfa9524c3c988476f86be0d3498846438e9a3cfc3a287d50fbe35e46fe812528ba0bea2c2c431203210aa171cf3f0c863bbc32186850fb6329c2c2835f203e0b8a2c2c7511f6a190c3ed85850e9a1d149ef884118a6385ca3d8a5e8c87190c65e874d15164f7c34286432666436c16b874d0e8a3ed492a87511e7e1d3c38f8a8915661dba321c74d0e8a4f7c7da87510e9e1a1486b89df21b6190c3ea916714b24cbc6c4d35b2621277e38f87451e7e3ed43a6905921ae2a243a8874f0d0a36243ea876f132e2d946c5476f8fde1fac198876f0dda455c37089de9b17495440a4d899b12190e3428ca70c86003423393a09b13435c9ef87510d0a1f9c54491671b1206dc80f86ad0662115494387ee9b131a1465393df1f6a1d443a2800d09ae4de46c18d8b1b12368a86bd05927be3ed43a8858521b6435c54450db951a11cc9b950d78e9a1d147da92550e3e1a145428815135a2e143f587ef1fc31bb419890d68b0b1a1480284d726f2125c90d8fe10b09401634287e10fb2190c8024e018fc6380473f800ca1b3385ca00884097df2db442349cb93522a2a3b7c33117de278c6d789f9066e0cf4511876f13952fbe1a0833b068a288c4fc8bef1395435ea4b89e6a1ab407c868cf1305f542763198aba977f152c2d08bbf1f01423637689e6a0f34c647228b02a0b31d345454fb59e7e03dc3a890590e1a17bc3a890590e123cfc07b874f20420b649678d49006a2dc47da85231766344c81c946d256607ac1af86d30fcd4166342937f27613ed634282d91f6a2ecc3a78f3f20424e7c092941106360fb2824c56d2752459a5e5c5a10a962f2c7c0504588ce443a423c0350f1e2fa227ac5bb09e9019e0928cf30bf6019c1308846a0871f3c2d58562a08312442e18e2704ea4b5281dc7c710291bae3758aae8a930efc2a48826a06b16947488ce70f46193c74a81650a0a22844848484a0631f4c3eb832b033640a2043c0872051406614691a6a00734f443c410f821e1e8a7f2c06b25413a361b591671d1a01ac1dd9410949f0b645278f38959717942f0810b086e2b2a799cf331c93183c70349239012248c49388d7135a17842f28f9b09c203b41cf8e489dff38940ec808981123bfa7a6c3bd084d2c264808907118221d4422801f1612188c2ad8dce998301ac7a64a7986c63a3403587d524de4d4417e404980921e5c5fa897f24be48d42ae85dd1cfa20544d689af12b2258c4c1896d150a29dc5368a791b29311e237902094f333246dd8b0692ff2fd45454797809217346bf45bd8fae330477f44a795fe1b4a16ec32d029d012602485d920bd07664bf8b9280df16f482f404981c61f6c1128d7f06c6012477f806f188e2f7c253848b11860032037c04900de) (ReplayFast.packedGroup 6 0x1f742e086f785ce51dc15946c9950a05a43ed82e718f9175e5428c9d1515172653f8a85193a25fa2cfcb5d1fbd160e1a689e70fbe1f445298673150a1c845138b0b130225f44ac89690d3e36fc0d185c52161132e1398a8b06b352141ac4445942a0b2c57443599542174c0b4866b0fbe0ace0268ff084e729fc54287231cfa20520b2ce7d150a29fc15988130e4613b40b291a304e6132c4f34273935a24c40b28445147609cc717877123460d6452687db0b061b3c23c85d713a201e42d1857e8b07111451d82b306b22a144d9885f0b3e289c19982a7135a25648d18a7f0d061a3c3468a6d006e1ba46c6841b1e1e2742222c165150a468c53f82b306b21f6c2e48b471006279c37b82cb142a1114341868f0d1a25cc55c8a6d24e647fc4d686e90346498a222d1a302ca39f43b88a8504e629fc3bb877505660d642cf8a270dee1be416682cf0f9e1f3452687db0b92200c1b289d100f22d1c4f382a706621c8c36786d108f2070c64e89ad135e26cc45e893112da217c2c1911b1e1e468455a884d0d9212fc2228a6d0e062bbc127893a8def05943b891a304e629fc15983591026172418186f7135a33342c38a6c95731a0c37fcccd14d91be62f88a528def1f6c2e4880306ca27445a389e7149a237c1b581c30da219bc2f8895c8b3f05948d187db16bd0d660b2948d13fd0ace0b291a315422a2a0b2c273149a468c3ed82b3102605941ac85799082314a1acc77123460acc409816506b227fc93f8a7f14c209cc3598e7d06d23a2c71784ed147648cc4d68579124e294c628804900aa1a521accf1103c603cc83586d3091e38e20b2c2b324fe298454291a304e60acc1ac8e7d0b3e29fc40987710eee1dd437b8e2f144e13b451d9233135a26c45ce89271262253c22a8c5100aa15ec313886f114a0d4c2958657021a059405182d7222251dc9a184a31bb90d4e1a987db227e2ae42458e391c5607a419383291e9e00d22bdc3530fb6193c295913f157211e42458e390af638ac6eb46f790261734645459f950a0acc1ac881304e6468c73e859f14fe27fc51386f706be3a2a37bce2f062e13b451d9233142a26b44d782cb0836249c498896d115227446288cfb0d021bdc37c80570dfd167e159835904e6468c73e8a5313fe29fc2cf8ddf0aa6204c35988410af250042d389d08b3f187c2a986b3102a26b4498859f280248cca50459f8aa6167c50b435986b22ce22cfc59f0af12ce615983f7102609cc8d186b31cfa29fc53089ff24fe21046ef8cad1c5e48cc2ec857917aa297a1acc2b307ee204c420947a856725fc70c91a30fb62a145308a8b02d22ce41ac8eff056628ea77fd1a3069a3a2a70cc27309522a2c13991a30fb629846df82e71bcb106c026826993a2169c1344dc79d224c1c4974c7d8fb64bb480446c98b9a47822bcc61f1a421b2471d89ad059e0b344988dc70af1197e93982fa86d72934a2089fe84e7468c139865f06d64472139c2730cbf468c3ed8c7c84e709cc8d1865f1c32379432e8cb29c33468c3b883632369197e4208e1884e73bfc8d187710fb609cc0b48b932362197a77fceff234546d632f8b92a363005c7fa51ad8d1a1a3c9394b7996f23f1c8e7421792ae2d2410b86a098d731ac5704cc186ca174492d8cc0a3472a148ced45b14ed434602a839320553d363c2871681f7014c15f835b0fd246fc8688f4d0f7a1dc48bc86bb01f611e42f784ad099e176c0138093231b3c4c94d4f4d8a56150c29e8657004e00d40a880f51e9a4576789918ca1a346742a190d1004d407634b87e91b521b741088a769f330fdc34b87eb187e2a7483d86e714ee27fc04a8a84969b157422a86e70f3a0fdc3f48393142a0b642fa8ad90bfe29844218f9919024574a34901d04ca265c02a838f16923dac2f59479149a4cfc06580b9194e2d32779ca4d0b3a345a650c6e5131232824c8c35d1321280642581bf1de615bc17d846d200d212e17e8a01060109463d387ad04a209f442551a18c5218ac43c51979a5243cc3de502b85ae40aa8c6c149253528063eb8a01200d06d667983c5036939263448e48836b183c6798b6f037e06d417f918b8fae401c8c3c46d0d5d06d667981bf0c1e2dbc2b686af036a39228bec73715853eb635686b10d121a1c3b3875b075a00349a549779516289c53689ff13ce45f47d68976a3031dec8d1517d8e6641828bbc1cd10511fee34692708d93154c71d86f721c915f62a9862b00ee15f22c4c3611981035e244848d002a16743fd80d701b251940b686c8888f00542c485470baa356425b844728ca4dd406b4db5891236d26dbc7e50c7636da8b7c5250f35457e35f82830d75411e1a58f3898e7411c40c43758b860054a628c7302d638746dc8034821f187c4cb8995133e2d945de894f1032096c47485a50aa615f408787a311d61794096804110d20dd48ef51558a8e1f0a773cee7225512663f08498894b1ef429e8034851b078c8b880f319f237a40a4803515fe0a344d590f1094a1ef28a9c219220e049430d5149869a1e3220ec2cd083902263f0921f0b2202340448ba49b3b11546ce514585ae4e0a89ace39020d02fe5a480bea26720ec587842b085205d4898c2bd004d1bae165833b0dd544be29e87b8893316cc24c8590a193433419345bf8b7e2aa21fcc3f905590d9e0bb883b06cd))) (q (ReplayFast.packedGroup 6 0x1734620840f1719026e04d8da281bf1a2c06f4269a5a6459a089c1131b0908c60358a0082e7049c5458a3b16922d9445f8a15062e294c7cd90d11edd054e451816681bf0b5c57e40cf84d2033c41580df02e6448206fc0cf106a2a141398a6d10562a2c3998c2104d229dc13980cf106a20ac41c89e70c9629b45458a27150a032c37780df05b21ccc36f86710ba62dfc735869d034611540a9881707260be43fb8365202e2acc259889f20a61f620a9c2d913ce2a1451382a715161ccc0658a770dbe26bc4d9898310be0b9c3d68c1d0ee21dec27385311236247443a886b025204240a983a108121014198833f06660f2c17e89d113fe3c1c6d9806b28ca07b407181031249037e15387330dbe19c450a9255073241846d08c91135a26bc4d3877912b2260c4738b7f1cd61a743d681a509ce14c448d891d118221d4435823107a2037c1be42b385b21a4c4b9927305fd033e2e980ce84e7174c13980cf8e1e033a139c26914ee174c4f3882b107220d45138a8501960a9c371868500ca1aa45d086ab08aa11c40718a3b03461f44a3b89ff26220ccc0e68205295e22ec68589d1169229342d1856084d3174c1398269195909ce52d8a850ba61f6c33580cb0d162d7ca3b8977265a2852134c9e714b62a1441c8a27054e032c34585d30fb619ac5458ec3066251dc2c389ff04d21c7c3a78d03142a408416c864304021c246948f8684d328ec4ff87db25da27446ed86ab08aa06dc67484790922293471780790b4615fc4978b490ac105e638b871b0a421362067c17921763f4406781738be2038a067c5d30ffa1f743ef87d50fa63f440bc80cf0a761504402817301964c4481090171a561e6481e87151fe612ca127c6d5033232fa100c38914523de414b86d082f3520c0bc419fa3aa0e220bccdfd002e033c29d85410ba605cc7e887fd0fa61f543ef87dd02f212cc24d844d033e4f0c03287952355067e0058dfd0b32311401382ff04ca409c3028765127a28a498841798faa3f446fe8541040205e430a8065033e11dc5d7945e840337f4005846708ca1664622902705fd05e67e881790c0a3dfc60041798a7615040bc8b3100ca038ca59861882f31f4c3b2945f25be136449e40cf8ba62014100866d019e3f443fe87dd290605e2100c5d3100a405c2e98db90ba63f443fe87dd207d076601284ff18d105ce2e981d882cb17640b2817303b3301458d4165a946289c09390c314c20ba497685c51af229dc3e99151149a279ca5f8a3b01c60ccca5791211b7e285497c8eb521a5044e18b9120819709a44d8894f134e235c4d7896d130626b4449895914fe2a140b28e7d049e09cc4f381d914da1c845808fc30dd2032c54582e7209a364c1af81a3034a069c21b84e31ae228541158b5f14c24bfc3d38203040214b4089855d160e2c24785411394c22a2c51d8113100616742ec920b13a1032e1ac804d142a39f40b28a7f04d226bc4b68a8503b229b4580822917ea294c7e184bf097608b46ea827313ce1ba412789a711ae2984065855d1dd236fc2e080f90706160c15942e7950a316c51341d983b215742e68587019609da0ecc24f25da274413989e704d226c44a789ad12c629fc5428a3b03b229dc071926b13fe51dc2ce85c10ba629345308dbf11f9076651d8273049e4bb400b89d104d226c44a789ad1262249c34181d90fa2342452685a305ce2d7c5308dbf245e528422a857a85cf093c13489ad126229fc1a9947728f6174c173884086a727fc5428a4d0b463e7403c8dbf0afe174c3358479151629f425941d98d06093c97689d104d226b446f831703b229341a9833106be0d3422292f915c227fa1a9ca3b049e4bb44e8868303b229342d18e2f17ea09cc00b8269135a24c449393150ffe48bc42084551bb64f0c3b584f906a612c44ff8479185109ce127836304e60f044a290c10d06038a1e0c24f168e174c1738a7f150a2a2c3918a5306c609cc1278c5304d2269c0b288411a26285468c84a91b7e25a433790c084e70d8c68c804914a62a14536824f04e50b9e17380ca84e729345a38e2302d241c42ce85d314762a2c4e88e6514c1093e13489af12da26b44b1895914fe2a140b28e7d0fa61f6c3ef87dd14ee27fc526867924d6279c0b490c11516497c536804915f61bf45bf86db14a6257425f824f030e0b3c428426984d209cc545426984d2132c3028a3a84d3132c51d80cb04d209de5988ec106be2102134c4cb14fe032c37f8a8a819728ec2cf8269019605a44f340cb94fe29dc5fa81650b6e12a40fa85d114fe05941e08a85144e330413b8a6d22a225140658e5a84ef17443908c0713fe0b5c13b8b8e8b6f29dc5429075144e33042db8a6d0e42301c4ff8bc505ae09da2dbc4730b6e032c8b242699476167c53b816904d229343ee8bf30ded09a65fa8a5314c215c430f85530b9a01341348dd901f20efc3ea806084d32984a3b8268878337641e0459f94761f6c5fa859f0b92175c25445c98b921b262e694768b931f6c2e485d796c2405c7fa45c994c229346df8de48b3f20b46ef44cb94fe132c2e482e70bad0f064ff8a7f150a39f42cf89e685cf15743648169078229b445e882d21d60b9a45eca7f150a29dc4f386e302ca0acc026858314290f060b489e70d92298454288bd149a0f0415990c313a2238c7ef48bd82d2) (q (ReplayFast.packedGroup 6 0x9bc8ad82652046045c817838f066217ec1e587ed1ff651e44d0834d06c24dba1a6c371169a382219fc85310da226c42684371f090c1689092b484ef1f8c0f49303065109ce031856e82f3002c349817882cb1e2438b8235242d044e890831724a903e62a080e188e212da067d47b1c5251da042c4a101a501363428e330e9a52043548ff308e2119c0198feb02f101164f380cf14c201140708a8501961a1407c8a3b02ca1aa4355847102260b1c4168085009a4da400b89d1142a520447191150fba17047c94113808a0384065868502ca1aa423384710d56033c07c9007037e4f5c08990c3083652bc6c44113819e011407080cb01f228ec53089d10b5a1a140b286a908ce11c435581bf004e06dc78990071516044c22a87d10ac2249c4d6881907264b64815884119aa1c320b2c0cf008a038406580f91476298438f80650e9a0b8c86c8a8b0fa2448400b89d1102a3e2c2d689ad136229346df89271262253c91794a108aa51ec2bd884081f31a1413b874d1741038602280e10b9a11cc76092c3202e1d9c25b86b10a8624a2070c0cf008a02fc51382e914c2038c07090c3069a51dc4e88d190b3a058c6df817317b5038602282e901c61f4452981271516044c0678a3b017e289c53089ff01c2176497683650b8a05943e98a4d246636fc1658e8305cd03860678045017e289c4f389ff06660ba407187d114a6049c5458113147629dc3ce8a61002e274438693490b5a170407085630ac2015422a82c5180612cc2a1848920424a3c0df81b7004e0034a4e40e1947616b40b18a8b1692249c4a589ad0ca2195c839881909da18841cf90871d9502fe1748a6106be2cb477a94a323263b043e987d513fe274452692331476038ca5f807914a62c3c7dd92d9125e015405f409b8136163a06fce6514a5011653680cf14c2279c02287db0836274403080e1149a037c2d384ef06be2cb45458e8b150a032c089873314761ba43458815135a26bc493898318a248bc02a805b00ae4d0c0c190951e8e1b443b88e9281c3106c330812708d62a2a06fc04501c2452406f80ca81c3011420d80cf0e1a0384065846b12fd038660d806185ae2e9c803404594da033c53089e714ee1b7c3388045144e01843ea82d705b227fc73692f9039a238446f896511f21afc07092ed13a209cc52f40e188f20b5c3ea85c1139e165c0a592ed182901860228a2714ee033c53089e701c227fc19980610b8a274407c8e6d26924be446f8a8b11f209ce0939185150903e607c8a6d14ee03844ff89e7039a01842e280170b821f7436f804d10060c1473e8272860b25cc44f42739516170453686711b2e499c655845512c22aac25940f9819e29b453b8671008a03844ff89e7039a289c19980610b8a274436f8a611476038c3e88a53060a28540268a8b224213044d68ccd1f3629fc1c9889e80c3011451389e701c227fc1998a77039a29b433880cf00c203e42548273009a2854182cdcd105109ce2548dbf14a60d942ec8a27066629b43388a61151644848bb8a1504e628ec9198c6105cf28ec526892f129633ec70890e91d3e1944038807d124605445ec80d484e701ac79c8c470add03e61b280e322ce01ac5dd8f3880c329340228a2713ce03844ff833314ee073453680cf14c2005c4e885a702c601e438680e300c22a2c52f80f9150a09cc29585430a7a408417383cb105e0c4a173c3890716459c119933a84e7038c2e684b7207e12d4237803307da1494810944f1ef253348b340f980f2169c19981cd0dbe0a9c3998359172a301c4be88f5034e1dec39440618b9a03840228a77019e049c0268061072624e2070c045144e29b453b8671019e29843ef834d1d9203845458945100628ec9198e2f01c6044c2ec8c611b7e27444a58c7681c3049c1394045a712011204dcfb9135901165368a770ce2033c53089e7149a026ca518a8501961d54545873301f22ef41c1837d059201140e181cd13fe1f7c6e882e7163a33ac52980711e7648cc7dd4045819e29b453b86710136528c065875515162a1439980f907060df43e788d7162e1bbc52689e70dbe1afc840848108fe1dec18289ff05ce294c6df858f1c76179478d89ad09c601144ac84c31faa038448c430594c219c454594a3150a1ccc1c1837d177a293419f8353060a3c0a1c1cd852602044a1beca4d21ce229c51d8e8d09510d4e5458a4d246615cc9808a1524aa43b219fcac5149a0fdc530833f246615d498083110596285219fcac50aee12045de867106b23dec03e886f156e23c416688a7061a202c1ed40f98e6629dc4aa89a71992348422a8a53153e038a04dca4d06be29b453b867113ce1b7c0678a6113a2169c04d89ff067201e40e680f90b9a0d4c7c487d5150a032c3aa8a8b067e0d644aa8b7f03460be42fc8b0e86b32c5c5628bbd129a43ba1a9c0cf14da279c53b86df0ce2274404d89ff0672073407c85cd06be200a19fca4d14c2169c5298dbf1cce163a07cca4d00f229842d3835f14ee28ec71780e3195e36fc8548993169223aca2394750752285204dca4d019e29844e885a706be29b43ef82d701363c1c5b9807105ce294c7dd892f16ca03e484a865881f3294c2e686cd01f22a142c78a8a85cf1f7c07186cd04e73b54065409b86be0f9c139910d013509ce16b87df06be0cac81490950322) (ReplayFast.packedGroup 6 0x2a2c5448477050f320463d86ed14ee32944f341fb94da0f6c5458a8503f6294c69089ad170a106c2ce89b50c2e13fc143441b950a2a2454581fb14a634844d68b8514da0f6c54d87eb0dda467a143ca8914c2398453b8287153507ee53681fb0bf211aa0fdc3db150a2a2c54484451742398435889ad135e19bc20d8a7712c62e144c186e1154e1af43d4916703f606ec4f3446b87b62a2c5448a8505c649643b5881520224f0c13589ad135e29dc8ce866f12c62e144c186e1154e1af43d48331038607eca3989e688871fac59f87ac88371a0c342919c87b71154545800515122a1453082c7135a348440a8a530f8e48c4171868508e628ec2d5841a858f11542398b85124e298451d85ab0ad2320463d80550dda29dc34a89e6800b2a245428a61144e001416383db088629b425d846b08e628ec26089ad170a31ec54e8a77197a27fa260ca3b151634842768a530f8e48c4654868505c6103a235ca6d151611ac54444bb87b6289c5368a8b15121154235c46b08ef265c5b2844488d71fbc54d8341233d1116690881514a648c434282e30d51110e5428005058e0f6c5458a27151229843738f99132e26744cf89a116922d944c18895129e217c8308d21142a294c2219065198e20743e3923103460e4c1d082d9088a28ec97e8562888b0b6422a8a9f05f2274417f833102c624ac02a865720ba02b42739167026e00947fc939a88872a2c5138a891f32265c4ab86e7214910163e2906487b72a2c5448a610b6216ac73189d114760f6c53691e908aa11bc2329007080a0cc45278b0c880b1b9c5518c930f8a2b921edc47323d10b1e0028a8b15122a14530871f0e6649fc5368685058e16ac5d08a3a858f2a2c3998a6d0d0a1cec39c871f144e2a241638a3b07b6103c3f5899716922d9445f8a15176a0b6435489e708aa11c4654922f273e1f3c6628773079627fc7348a7687b728ec5368a8b144e294c89087d1081e1fac9988ca9132e0e641d08b4911d221a44368f6f113224147c2843708c10b1e545873314da097638f8ba084531a1ca32420fa246294a050c2d11ba900161078a15144e210c5448a8514c208a45298dcd000a29b41638a7f036a28ec3e885ab01423cd43098109024a101453b868304ba11541ed841b9952103e5da908c84bb29dc536825d0e3e376a202c5ab0dc231ec33c945b195226744ca88a71686260c16882d3086a3ac460f425d8b5629b453b919f0d061bb41a082a713161ab44ce899f1342068c4c1894f18b6332c1be87771b620e5412e43db8d4e119c8ff43c180aa2d52050c5ab14fe29b426f876108e2376c53b919d0dc231ec33c8b4319522654453843505a20b4c60f4005841e28541148dcd144e210c5448a8514c21b9c0028a3b081a0284571899d20f61fac2d88e6323da2742050ca3b0d2e2a245308c2f08aa0284143c5b11cc647a44e840a18d2e30bc22a8a7f14762a2454286e714a629843f58365132e26744ca899f11d225ac5de894f01421acc1438a4d1b7e47dca358e95070712146f3845e850f47a465982799e922742050c965130629fc3398a850e4229dc8ce8d95249609e47058b0129c61ea421b8f0b21222c22002ca89150a1b9c1078a15045237345298a2714c216ac640854d132e26744ca899f19522d244748965129e116c2b1828714fe0d7c05082c90f9a0b2c16991f313fe0014424888512220df44d1861f0c420d6455a8fe722be29da1bec62328410d66241850b0a1e1782050ca851512083c50a82291b9a298452985ab0dce15346548c81132e2d242b1828714fe11544ca8bbd158a23a442188eb0cde19c453b80a114a629845268dbf23ee39441ac40a1944e12443f087d905ae401c4ff92f91b96028419b830d1e6a070c41387070db10d7e33b835385a2229a114c20f142a204c513884315122a145308bfb224617ec536924d14fe28ec37387210ce616ac6408be1132e26744ca895712d62594617828706be539c7178365045206140c381a5159e2c0438189e714ee1dc425c84910fc243c490d91390f6d08a62a8845b14fe0d4c6ff8005115a246411443658a5a1dd46f0422988b629fc3398a850e422a2437385dd1efa52ac6ca87030eee41041148ab513a206a41e88b8286bf1b9c64089971692410a143c45b1342217c4ce89830e421b9c3398be10346289c02a855f29ce0b2416582d105a60bfc17e89ff10920e4c19883491bd60a1c60e93d886b3110c2f042879342217c5c2829f1f4e0f3c3bb822b050d0d4e4248e3f1d4d0d360f1821c841f0d3453f8843104a210c1a68a7f041e3ccc3e88a3b14c22a242d58353150a29b43738c81132e2d242b1836500aa0d7c4ca8ac5133a260c4748a53144e0d6401e80570076229c7ab89d10bca19c416c83b505f60d2c1b086230c4227fc6618f61211d0d9608483b51c0d0d7e513833106860b641da82fb13a201a451e4359841e3ccc3e88a6d0dce28ec53085ab0fda265c4d08b4910be37145aa805506b20e4c4138a3d023639541c9837110260e9416c8e3716f6094c62283cb080e49bc9b243598fa228ec53085ab16aa015437387ed1342217c4cb895719520ed471b8827147a068c38f811b15862dec33b83cb21fe3d1a1a9c34d14fe210c163434d90862a241a68fbf14d90d363778a27150a1a5c37382d9076a2b5441384ff004e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c3f5899f112a265456289971692001453083bf104e056451d80a5030e055402a81c90fa215840fb947517d623ac16c8dcd142907de1ae841313a23c0455f805b00ae28547a38dcd06bd072602a87eb132e2d240c389ff00e228ec4ca8bbd158a255c0e48a4d19f6339c7728c5d03ee115423c89d112a20d748038bea83930efc2ff8ad90c02015403881c90d42068c97a8e3723fe486c86f8b568393015422a93a1200e47fc17d910703660cc41ae89e7281200dc4e88a1500b60b2c7a381c5062105565448a850e4229fc1df818713fe01c451d8737102615a42b1904308aa38bc2a887d12742180456c85ff200e055417d910706620d744f3831113a20714056815f1e8d055693b93c9036605520c3ca3b24d201542b4856308aa38bc3e893a10fca39fc93b40a594761c8453f871f077e209c54486e70fd6265c5a480a505ae0d1c93480550ac638bc3e88fe7287240c486240a594760efc39a873715121b9c3f5899f129e26545de8ac5133a259442d8997169229844ff81870c9e19443d2879f06d6028c6c5833d1e4e07244f3835b27e651d43e88ef7014a158a0e4c1c9041208140558f5486d728ec1fb89d106ba014ca3a89e7067631d464f8a771b9204342b18e251c5d061e3908a7f0e3e0efc5a48a890dce1a5c30e818713a20d74029836b1c5e36fc5ec830105f623b4566900686d7170c2c98479092230e20c3c61d13fe1cd439b8b4915122984051833d030e294c9f989e706d633ec09b8139050e0c4c0e68a7686d718744ff8a3b0e6a1cdc54486e70d2e29840fb8a4d050e29dc61c894d0a1e094642a89470c6107de19e8b491ed6339c312807900b6116c82c41878c3a28ec54486e714c217742a686210c4636fc2b0856308b6016c02b9493050e29da0acc0af150a00b40028a890dce1fac4ca8ac5133a259434b8a610bf6183452981870b6a47644e881590c3a188c65989cf14ee08644f3834503ee164c2ca84790fca30e20fbc3f700e207dc4ff87e5012e07942c841f796ee07341888313059634720acd1d913a217ec5298a850e6e2a2437387eb133e253c4ca8ac5133a25944cb88e90c9e1944a2c852b02b2256c793889903ee01c412889ff067a3bdc3e482cf059603b43e785e484a3476430682d724d2025c10c856d03ca40520fbc5b5166a29dc8af894d08f24b844ff418794a618344cf894f132a2ef45308a4d1b7e12a48fb8fbb0f46193c23c807102a214ac0c394a105ae49a410c80171fd9061e2e78990805b2a2454286e70fd6267c4a789971692255c0578813000a2984561869d034611540c3802d0a560efc0aa89d102be194430e82511d4616d40fb425195122a1437387eb000a02bc409899716920efc0aa89d1021226744b286971476016c2b18e2f04a24aec1ad9014855301c4143c7e10f6d094623c84890922401c17c835b068e30e20fbc9cf05f20d6c00b84b682ab0d7418082f9141201ac5ec82d7200e38bc3e893a10912170c13a8590805b2a2454286e70fd626744c187a7088609f400c899712ae2b0c0d1899f129e2d241fb86570c9e057c0aa905d13a200b455a88d5055206941df835d060201ac5ec8e3f1475061e5428a890dce1fac4cb89571586068c34e899f129e2654562899d130600141fb8a61030e007426f845909ce382ca35865708864174098827d1cee21e401688d5055206941a281f7109a490c4ff82cf00e60c420c3ca8515121b9c3f5899712ae2b0c0d1869d132a2ef44ce89650d2e02bc00283bf030e09744ff8251086610e421a900723fe48f417c927313a20d6c61c80991852293204cccb3166a052c04c42518aba0944697425d85ae4902128c24b19e5061e0578005077e2a1454486e70fd6265c4ab8ac30346061c0d389e706b6014c180900b05f1061e37387eb132e255c34e8a3b08b60efc56181a3133a260c46c881307ee2984434886d10e221ac47783a704ba0a1c47585511bfe3f5c0c389e704a20d6c978852d175a27fc50a920f06f10a1e164897105f20d1c4ff425d877e28ec0fd86e70fd6265c5a487c70ac507ee0d1805506020d6c1ae89e7238e2742057c00507ee2a245428a61151607ec3738733050e265c5a48b65015e28ec27685ab17c640ec663880b21b6095ca138562815f2a2c54281fb0e660014143899716ca3484529899f112a265456289571512097423584050e661b9c902869d08aa2a7c4e89065034629343e48d8507520b645d682ff06620d6c1a3805513ce27fc1b58079015d11ae54587330dce16d420292050d3a068c22a85f922ce41949218d8524620b645d6823b27424fb49cf82b325a206848568cd084bb2a2453085b104ba398a207d25910290a1e54486e714c21fac64085b11cc628ec12ed1d913a107ee5458a6d03f649fc143868504b90b1e2da91e90ade26d400b9273004e122428b428794da2a2c0fd927f0d0a2a1439d87390e3e00145448a6114760a1c4d682c7132e26545a4840f158a298451d85ab0d0a1c7c1fb86a90d562ed422a847108ce06dc0df89e719523ef49178569200e2ffc01387cb0f9e1f442a788190fb2015408480f5200a45d43f28869253629dc8f989ff00e2071c188440f8d0a103a163cc811fc2386a143ca61170a0b1c1434445a34a502a20dc3e125d2133c8b943db886e130a0fdca6d150a29841ed81fb1476) (ReplayFast.packedGroup 6 0x2a2c51d87330b424a4c8b18be120ca115422e8997133a36149188b4916ca259411d881d12be0e4c7b181ab9ae647040c1926c809f01240438a6d1cc60292024c045044a29e402782250bf617c48b385f9008a01240d583690b9a200c3ea9152835727445308a8b13fe289c42081ab19aa29320d5c1ab008908960278a85009227fc022808714da28ec07183170d66285482f82cb0b3a3bf44e8822517ea2a2c0898733290a298440a89ad0b82249c4988a4d1c5e48bc62894a100f2439c22d80570c4a15fc7218f40844b0114071905f009e174c3ed804518a607de0b48840809f0124027822501c5013e0228049010e459c2fe85f103ee1e5c3c293cd16661f6c3a58e130d1624f4a178987276e06045b687d9098e17b401a804f05b907de2f89167009201141b18127008a173488b8a2714c22a2c4ff8d19149a036c4e881ab99c6315c50a4049808a021c0248095231e038a080c1b905ae0bf4061cd8324e50126043804500921b24022821b01c5021e0d58087008a030c065868505c62ed2061c04506ae0ba487b80e2810f07dc2f88a3b020221cc0dd81f501862a2454581ab010e1a5c1d382eb08aa1ac41718a7f0982467a1d3c10103ee21cc0dd875b0d6211542f88a3b151206ac04382eb979629347d889d10b5e1fbc4cb8b4917fa15a20fbc10101862a240d5808714c202bc1758517151628ec2d58e1b132e2d940fb930506d706f41c992f083ef2d945a48a3b15160b7c1b58819072607da1b5ca8b0f8e48c42b086851d5904060618a89151606ac04389e7074e298405782eb0ae6265c5a4836b0f8e361491882df0d0a5124080803507d603f49d993190c3a17a4806921b24224fd451d8a4d245e2d545df845500aa11e4229929a86d7021c0618a8b1512279c1d38a6105d615cc4cb8b65015e06ac40c83930a5a28ec20782df03ef0daca248101006a0fac0fb440f94c22a242d58a8b142a22fc16b8a27068e407c17d8055081e1f4c341868724f514b60618a8b074e021c54489e714c20bac2b9899716ca20641c981ab22ce0b5c29645738fda386c3728ea114750bae06180af14c22a2454580870ece0bac2fe89ad10b228ea1fcc81516ce262a1d3c9e7074e0fe222cc6ed15090fe60619255142a17cc4398a89151606ac0438459037e29dc92186e5144e0e6456943a78be217cc43981ab05be0e9c78e81bf07620be4947834b28f10e9e0d582df0be228ec2f988731512021c1f483eb006a11640df83b105f24a3c53b831900aa1b9427a8bcd149906ae0d58a8b01872b6430081bf018506ae1d383f90d0a06ac0228eef01c6032c3b38517a2ce06ec72641ab87f21a2434387d3010e2a240d587ef0b3a145c5308e1b0b6228ec4e8847304e5145e2ce85f114763e042d78a4d13a2502c5c541ab932a2b144ce8965132e2d9404383a714ee0fe43428a7f10262a2492c866f13fe1a5c40a88190e621cbc1c9851710e6459c5308a3b06d62854165839d11d62914434886b0a9e22c48f9822d03a2063c18681ab241e1b942afc77d18e9145e5b2881307f21a1492c881907260bac54486890d0e1f5c01280210a2e186c296c1bf20921ac228bcb490be228ec0df86b105fe115402a94650ad213be2d789d089832a245428b8719390fe61fc83a714ee130427780e30196459c1718d0089df2a144098087151202bc5538873132e06ec5b282eb0d5513065428813010e01144f38a89015e262c439899716ca0bac89443f990260e9c53b89ff010e1e742608a89298621cc8b38a61147616ac70d8997133a26545a48b6510b6259456282eb176a1aac35489e70346115437281cd040a325c2b090ab0f961f3c7ed86bd0d7e39a41888511026a0fe2260c0450982038a271c6e513cd132e22a8bca8983459c2fe8a82874f1a0c1d384c121820112260ca8908b229843418087151602bca6191671476386c4cb8b4916ca0bac35586a9176a06dc22a922f0fc212ee2488cbe88b31a0c04388730bea17c42fb81bf151628ec355871f05c61d9c92c80cb151220544d68b850fde3e04779440f94c22a2c5448e1b16aa265c3e38b4916ca418c2b442eb8e3e0b8c207422995ae0e3a061c45916de1ac2043c3310186469411481bf037a2b6402289e715120cec1a284bb098227fc4e88dfd05d613ec35487d30d06021a114d1ef060237f435540c3866208a454480451af21ffc5a386650ad6030c3c68683176a348c065829d108108a609284cb036e06fc0de802713ce13fc27d834513a208a435444cb824a0cc426582f90fae0b5c35589ff05c62dbc3b391ab06760cdc19e89e7144e526c4e844cb9bfa1aac343868928ca1ac44e884fb06862c3c51344c1866212ec8108dfd161e452c8f786aa89770cc417d830105ae06f423bc9ff08d70cec4f3445989f611542fa85fb14c228ec1d387d70d061a940618a890b56101679a82f905fe0cc402a8bc10fdd0e9e3b18ad886d7496418b864b015e2a2c5448a3b0b5629fc1b88b4916ca205440c871f18621cbc1b5917507ee0e9c3448edc874f0c5c41f83a70d0e49b4871949c874f2ed4a618c69182253021b5ca3b022215a422a86b10d5206dc0df868724da5272104c0fd15cd07de6a493b2839314b4310864e830f0b5c7f341598fca2c820aac69109ae51549b340a5815e2a14016872114fe1cd439b871f1512)) (q (ReplayFast.packedGroup 6 0x32c0228a8910261c7c1718a6d102a02fc4d68b8502262a1405786e720ca17c42ce8a3b2422458c093c5af149a274470e909d13fe013c235411385c629b40228a891a8a40742fb85fd0fd6037e53085ab1475026e16c809a817f01145448c93191a4074542409b813602fc34886930e1649b49e340bf813602fc1f082c2817f026c16180bf01360b8c536871f0196204c0228a8907c600d426a80df127a1c741bf83850bde05cc8b39211203a215c27640df89aa0f8c04d82e314da011440981451c8a1e3c05785ef14ee21cc936867103ed02fe04d82e314da01145448243017e2c0c3b880df006a45e49fd8a8514ee19c408983df13fe2ddc02789e682270b0c04d40df87c64c7a05fc70709aa4b246d9409b81360b9434993a5204a106c1f1928a8137026c51d80cb10260114544812714c202bc2d5808714da40746408997017e1f5c16483871eba3d6c90d8e2e817f026c4098127008a2a240658a3b14c202bc0438a6d203a32044cb8b6510320e4c2d5820922f202fc38a87190cde1a44120926d006a17bc1c58b710a3248fc7178c60817f135405f8d308197204c6c292312242032c0aa80df01b62b5c0899025024f049c43940df9026361491880cb02aa448406f87c502d201145448d45150a37f468d83df07c227fc01a84d527f62c0c53b804f0ee206220b4cdfd1026448491882e31b0a032c0aa8d4501be1f140b482d910e607de5428045151200949db936b277a1dc41f089ff006a1e3c0278a7703132ddc4f3417385c6517c11d838e82d32b5c936838f04ca517a0aac5f72241049e1d5940881bf18dc1f193b281b71a4426b92d310e5032e0658a3b10263cb489092311b0a1f1c3e283f7008a2a2453080af0b56036c06f808714da40746408ca9132e267422a8b4912ca158c02a82d9008a02bc5449121010e29b480e87c50226409456d8a770c36150c093877122f21aec1f180fd2766052c23c89512535049e90c87bd0f72107c348841524da0e2a089c4cf017e45fc013841b0412358ca0440dfa462204c8908045015e2a2406f901d010e29b2071c6850d51037e0658813147601145448a610b561f1c64089971692158c02a92311b0a448401183ad01ee395401083f70f8a3cb405780db05b2442c9cf8209126645e429e923f05f5036e0228a890b561c7c1718d4514da042480e8be119522f8c22e82570745033e1ad8bac8197361491888132242026c02285f128263514057409b81361a4c2fc916722fe502205fc6910d2649b43eb8713099e45fc1c7409b8136106c13484cf09aa45fc104803481372b5c26b826880df1a141718ba080cb206440a83a10e7a21c2024c1b92255011602281691516012457c8a270ba60d8c5a394771afe346440287d51af227fc53b8a4d106a29b43388a850e661b6c037912b277206e450a9255215e01944e88ac5187501be02480450ba60d8c402883501961bbc6bf8a77168e35e45368a850db605a454587330ce23464526947713fe1f5451d905f00de044c5298065162e229c6118815129a0b3c166845d08b626bc4268983122e46846dd84c31c7501be02480450fa201bc717406592aa269c34f881703460e4c91c4049808a02fc06780490fb63b0c3fe836903ed012603280cf019601244b38a6c809301140b480cf150a29dc36d867101c601942ae804515161ccc0248a53095244846df809b1c76439461184371e1606248c7890121c227fa032c04500ca0db405f80cf100a05a4029884080cb01943ed80da80cb28ec4e880e3008a29842d680cf01962a140b48a8b01be29b434280651769038e3ee80db817e2d1c02240cf817e011488b80cf20be036c5a394770fba1c3206dc0cf017e011482f87d114a6049c1b18a3b222e289c5458a61014651dc2e289ff246636fc06d8001117e0b9a06dc9b1129e26b449380bf008a033c82f8a5314762984526922f21d211542959000819f011405f80db008a02fc88b8a27024e2a2c53089d106c628aca3b80cf149a27fc67191672772285206dcb331ade0db440187df01b5033e02280bf222e28aca3b870c817f17342ce8a61008a28ec2e085d902d2274405f8a2702aa038c3868dbf019e31e40b9894a82ab1f6c5088578817f17642e0859d017e29b4022836902d2044c4e88e2f149a28ec5308155279a3bd453b80e313fe19c45298dbf1332511c4978a15169223ac1d4947482ab01141b4816902262a2c4e88e2f149a28ec5308a8501961ccc40a89ad12b2249c49885610ac6115402a840f01be1f6c10d829d294236fc0aa929c81bf293451d80e301bd103e34591ef219629da05fc045017e491c065434d869e0d321d3c5d501a90d5e3458f4c862f10e421d42eb856e20ec0bb8edf085e37f454742e99476000454542dd804a008430c428b88c2379c2424225958a39b20d5c2d721663ebc72e40a5808a2a244f38331068210c4513404f810e29b453b867100922a240278a61015e17ec51d85ab0149013e53b81f5009e2934542808700922a2443985f50be22a2c51d81ab0b5e27447d880150b3a06e41b080d70516002c86741ab810e29b43998a3b049619c40248a890dba1fac8329205132e26743e38d852462255c5a48b651a72259411d938b0ac6207422a895f072604440d5404f950a021c536867100922a2436e8571009e21cc2fa85f10496) (q (ReplayFast.packedGroup 6 0x207c16e42e980a602ec8ec83bf13fe15cc1ae82d517d60be40348613004a13dc27d84f105d20c141b48197832e519434381c086d302ec2b980530fd20da43f6899d12ca103c23c848928ca06dc61c440f8b8612b2182c3bf0b86014c1ae88f7081e12443f0907d11da1b6438d8f71267a109a174c5c3091a12b216ac5c30fae0b243ea82d905b6401c4e7858f09121fb42cb899500e2023456283110c8a070c28f931b14fe0b5454242dd877e161a124d46505f5049e14489fc8197510c52340bb8176032c2e79167077616da065c0bb024e27fc2b987e9151a014c0518e2f01962fdc2e98997133a2d244b282dd049229fa16ec3bf06ba2f645f5830105b20b6c8039369188a3542124cbf7150a014c4f3926b14ee014c1ae8bd900c22faa065ca4d147629843f48a8d07ee02bc54587ef17961e7404d80cb132e26544cf8a7f16922d945de894f1f5613b49c68cfb04b613ac4358dc9123a05ca05dc1270ae6028c3f480bb04922a3416e8a53060a0ba45a9430580a60bb64188c65228628f216ec7e9151a0e4c1df87ef132e2d9418242498b9e01ac2db8953161d050e2e785b68177049c4ff857300a6050c1ae80a307ee1fa405d85d3151a265c5a4821504920b645ec8bea8493174c4cf894f132a2ef44cb88e916921fa454680bb1b7e279c5308a531476293450a8dcf1ef62f3c81a42158fd202ba0a1c35d0fd2173c035857b17d602ba093c9ff0ae6014c2ea812707f20b7426f82151076050c2bd859e82870fdc2e9814306e22a2c2e9899716ca2d248908819102a0bb417b82490ba10bde4ec86ed148d0bb68908a8b147629342768ad3049316842e0421587f20b74012812702ee27fc2b9805306ba180c10a8b370ba60ea40a1421586ba049c1fc82dd0a8214ec2c185c509e213fc2ea817709f619b4012841f095a4bcc4f8864901aa08543c290531b32002c896421585da0bdc124821509161b1436592ac8a770d742e283f905ba15040bb85d50cda13fc1d4842b07c600d429387b887f320cc2cc42dd8baa2c3c2db812713fe15cc029835d07f2151c2c182dd05b24d6a1fcc35d0ba6050ca338209a2422a2c5428c9314d9050e4cb8a4d16ca44845298a8b14762a1450a8f9b1d7e2f2c73d8c9305960e7418b8eb2824f0fe42fa9387024e05dc1fc85d50bae014c2b985f10be64e1c58785f5041200d429d88730ba6265c5b28b4906ba519c0a180550bfa17b430a848f25ae1e3c92c85d914963dac51c461593ba4d122feca0b268251920a1c2d9060203544768143071d17664398035102a1c7c6cb84d51ac6036c5d44209961e176416c82088bb3174c4cb925516ca2a2c04d92a68baf0fe42fa835d02ee17cc58785c9270e049e92a812715150fe61ae87e90c6a18dc01a85c507f209d47688a8a87f315cc1fc45d38ba627644c58a468ba73e043f685d193ae1bb451a45c987c240b4144842687f30d7431a8637006a171402989e70196026c542927f07f117162a382ea8b833d8c8ba45b78af648f22ccc3bf00a60d740bb85988b5b15342d58b548b4f0d7417c82fb037e06dca32935b0d0e118c24485a389e2114a2cfd23d077644aa2ccd1bb0b0d044e80385cf022515ce2b9833b13fd163e80387d700c234544ee4587904e10c41358b368b0717540bb883b21fa10ac2ba8a6b029a19222bdd007022701ac089457985ba2cda2bac54721fa0bac76b457380a6279a296ce0f0cd9146e80390d48a2f12441a78837157a31243fd44c18fc6338457f91a8811312442e180888953151c79544858d5a1ac43eb86890d0e1d9c78982fe88d70d6c13281bd296a2c3a21dc687197510e60de8b150d61106e72681bb19e5105622a82c484e71a243438272881f1a0c2488b93095a146c6ad4387859a2f0a1c2c9ed0b4227ba1bfc2d703c646f41a491b7219a3c8c17d436d942a26944088a5086d31aa45394363848608ec69b80f1099a009a173c02f0062067c7bc42c3877e209a14ec07906220c4c3e78139125909a637387211e3109960de82f90fae5252125c00d004d086e1a490f683f7012485741ad85ae0efc92041838e8a0d5a026ce3326d201320b2c0972389044e232856e817f40743738a84814b1a14894409b8226026c0658127014a17f48b385f902ca02fa0b4c2d7206d059634587850e2e059470993b7161e3fac93991fe817f02948b3824b0bf2021c53680451512032c093901d0226026c50a8a7702d2279c05f89ff05ae0d1c92194170366354493940bf808a2a24165833b039a39a405f8ad3242633941eb83d90e7a0e74288887682d30af4587835b037209740d692f5294903ee8038218814b021c53680451512032c093901d0f3a044c04d8a15102628ec0a287eb132e26744ca899f12ae2d245b28965158a253c40a88190e7a1cfc1c9839d10d621a4485891d014a298487191bf200e30040b4869908b647cc0c1835f1c5e152c0b98151031229dc0fb89e701f62eac72282bf237e401c87c915283ef3adc0e38b990a22120a0c4c68b1eb105ce7d1865082d301145448ca90ad2153c0fd8e02814b021c536887310760af43349253187a10b44f380a513fe0f2c1658dbd1eae07146ff415586ba3b7a0a2ca3b008a2a2490885ab0b5e29849c389d0824f021c5368813008a2a2454280af192641942f8859d147648442d081268227) (ReplayFast.packedGroup 6 0x1b6e2dd86da8dc70d0437281cd0fda2b1c837442b8e7642ac40b425f82ee0d2c1d483df085620ec12f46db8fca12446248d7525051b6620791ee8d9f295c2d891f90282271a366c61f0f451b2e15e8c84837711cc2e38547225612dc0dd80168d9301a42078b048d7b0d1c2a2853f1c7244ca35ac6dd20a23e5420b42998cb245120f8c68f0d1a5194a47403980720c3a06cc16d011603620f7c1ef03e2334414c8db28d5b221c43c469588aa42da335d1f31235047608e818085db076c1764665a04e23ea330c8c7205107b61488a0c832306440f6465b9532174a224c68708921aa216dc2db20d1177e83088cf135a177c454464996c62ada321c6e50d821fc2209ca23066e27e208bcdd305b217ec679823b2322045c209806717d518562498d0c8c2332cc3f084910c7e2e922fec27f150917661a780f303c6472a2ebca6d14fe3fec54245d18c1a33cc2fd83b922f6282a139c47304e62e820bcc60d19e617ec11c817883e707cc9fb87890e2d169652685a514c1162600a83611cbe1622111c48f0a7a12d2110c22104ce088a2e4c39f211226a22e2c44d09264c4a2e0c2d91ee516de09283c705f5169e43c88b903a909d63e787c9162e2ef413a40d382da43d4069458d9e1211d410c42e1972632cc59a878b0b19051617081448b3f38ac93890288837183c5b7841a8b331a14769458f85b61a3c3ec458b85ae411a2c3c68b0f1e1c722c2d0f52535160e91193d08af73c348d7457999e60af47f4457580d60d840de884a86e711d41b945739252490a29dc06d1c9250f4013451f837a3932259cbd115fe193401a414b82963052231d3930b291116203825307491086349871a881f1a1c344946486730b7c19c803487f306f41a494b686e71d64358436d835e033a1b4c9dd0fd50ce61f58ee086271f543eb848b0d9d0c164ee8c8c85fb2a24536921314ed0bb61218d1085d338ac13681b303720d2ca329375282240a216ec7310e5e21a2077c16102b603ba16acd1f156e2e6a157c7cd132a2b1419d86c11c2e400a13ad4150afd09964e18a3e84931ad488086a0847f01e419c8312847b0ea44a442099b2e20520b8c5d520290516195910f064d00b653b8a6d0ce200b2064c68b17dd02ee346868f012502de1ad8264816b02ec05a85c3016e345c1fc87e10922435c1ae82150ae63abc6368208816f0d7405d80b5042a05dc2e18053019218cc2f989cf161e05140b8937b05f60be405b93810b0903261ae80bb016a08541fc857301920ea411e865d047d08562e18574819302ec05a83f90ae6085458780c90cb608fe0a28208847b0fe40bb91d900a60d742bc41458b86273c2d340c9816a05dc05d85c300a60d7411e89dd028a032211ec57313fe02ec8ec80b507f20db410a8b0f0b86014c3f6823f047a18744e785a7041108fe5698a8a847b265c47489e714a6285453b87d10bca0b2c1b98e68842b15cc05d91d9016a0fe41b681770a822a2c01285c300a60d7427d80c915a60e4c59b9169139e169c96383688193170c4ee901f095a122406441978dca29c205ed007049102d605d80bd016a47643084145a03e119c06440c5a126070205ec0bb0b8602d405e80c5161e05c40cb91d913fe15cc1ae823d006a08fc16487d50b2e085403882b7084e0f2c18788e5134205143f7423f86ba031458780bb016a47648719195004d08f62e191d90c7a273c871935a832f023431f859282e302ec2e1857300a60d740b840c5817a031410a417188f212442448369203e0326a32940b01a9031602980bb018a170c65c8491121e487c347940a818b150c05d85c30ae6014c1ae80c501aa03242568479091211141b440c9817602342b9805306ba115423184fd08e2401ca05823f13ba48d43f682fd132e068c4ab9250818b150c2e180c506d211e427d84ac818b00940118767297e11c40cb86b0817b02d405d857300a60d7410a80bd08f2124424480c528ca407c1b440c58176124423c81710ae6014c1ae80c5161e009c18081bf06d103160b580bb091a00d415b8489200e03248ec857306ba150c92a82fb072610843e1871f028a272a05ec16b0b860d7411e82b704ea150c25a84ad017a031427e85970f861084a08427582e2476430d40c982d60abc064823da43600d429e827481930b641d4835d07c24b3c8168233048208f4a6082fb24da150c06280c8855f0b641d48489091a00d41f092cf205a08f493642758b86164c05e84b4842b085405ac0bb0b8615cc029835d0fd20efc16a8bf7055e09d406280b51c4a0b744e7859305f211e49b4836885bb170c7e984890b1635eca32427597ee0efc409830128222fac9b48d7b200e273c4768c45159a09d2157c0bb0b860d743f482dd17d6273c30082ae85bb02ec2b987e900d20abc1df835d0b86273c17c805326d223b45fb82dd0fd22b6440f81b328ca122456692d50b26277405b84b30fda115499142af97ee0efc409835d04ea486c3a985c915b217a41579127084d0b561df80bb23b2014c176805301760efc2e189ff0ae60d741748171060a1f5416d900705aa12245b78597188a02d4180430585d202ec2e1835d17d6031405a83051b72329a182c2e906ba2fac05a83bf05f205ac02980bb0b8615cc322859308f21244244840f28c90ba618282e8881f06dc1b4c9dd27c21fb2182c35d00a6)))) (q (q (ReplayFast.packedGroup 6 0x5392072c045137227ec4e68a2480b3336436e86ce809f013c92c404792ae074c0e887c90f8e1f140ce92ef090211fc42a8875120e248445685310f4e09544ad824901ca117c02c8046833b253416a40db8e2e092c38a405f80be4a6a04dd01b0f01021e3e4833715924a32027d12124aa021c07e804f15ae49b4121869301361c745d1880515a213549b691d507e5026e92a8087009e49b412185ed084201141719255010e03f48bc8771009e49b456b8a8b1bfa517c68d826f105e026c7c8812705da289c0e181e713ce0d0417e404f808a495404380fd01ee1f142628a6d105e2a2c05f819d009e1fac4cb89570b8a1dc48bc8a85015e036c39982630d3a29dc22a87910929171634893b729a9098e38f84d70d221f144ce85fb12ca009c35d84fd1d0d013e0229255010e03f413193b722f21a4426b92d30e3e1314545882f14da02bc04d80bf0be228ec2d08a4d1576013c53b85fb20f5098e02284d70d22495404380fd01ee009c439916709f613fc90c8a8d08a645e424b85c4833b17ac043d25505b201143e8819d105e135c0438a6d017e2d5c30e869124aa1f1c3e2839107163c749a9824104c637f443992112436114c38a80af149a11e43b88785196229da3e8c19d105e135c0438a6d017e2d5c34892550f8e39140a6871d130e09049088a3b006a3674654419d9516026c022925515ae1f441c7823b1caa21cc5309167071606743e3882f010e02bc51d8a2714da1e742d580bf0fd632a44cb899f08ba2d245b2894f0ac63d0c02a929b029200d428084d525b645023e8c0450fa24954545809b076240846fe887309ee20fc3dc80ae8fa3495456b87d1099e1c44810838e8fa317bc022925515ae1f443e3852720f221cc8b38e450722090490d8a890b4a4fd494d80551516026c51d8a2716aa519442cc34313a11f4678e829b14f517ee3e28997133a255c4b2869d08aa257a262c0fd01ee135c3488fb528524ba401384c50069148e2d785610ac6016c7a3432f93ba27445138a8b0c0a24ac5304233876208cc6b9429183c61f8c07986832191066e66287e505be066c94d926d1a6e00d41f48329065e0a440cf85230b6a1652291c6450b6625ca031ca8b13a22164542900f0fa227fc16f8df717ce023c3f28cc50a46113c0cd8063253617ec69b864483370b7c0cd91d5065d1f465458859150a1f444e8486f94c220bc3f686dd105a29da3e8c86f14da0c0c8078c19105e0b648f483b50fe201ac2e885fb0c1a33cc3078455186a36a483d88ed209e4c840d1899714520b9c1f6895702063fcc35087d10cde2e4c633486f8eae09ca42cc9d115161e7402293010c0a0012177c393034609720a5d007139e12240a58b2081870bbc06141f18fae07c20c9c1931dc5215e27f84f10e31049e349812690a30b7c6c18de324e121065b28d20907340845ee438187024a6a41bc2df1fcd20d66a08026905f0114544482d8fde16942d8882b81122742290cd2b0e361c5c7bc8521033d20a61228ab4903b0b5c19590952051202e3a286851741201634990a6807300f401c480385ae3cd469989f68fff0d2c16b8f351a66349a352c5b11fde4372330ce490d4a3b1a1e6c5b51cad03be34486830fa6103c9ba834b0cc100fe16583cd132e26544d088d9158a217c84f837906f6100c200824d007e03ba128c50704a11ff67a38ca88ff7056c09a84028fef123401a43ff82e600441ff820a8fe301ac93747e98d0e461a3efca0f28151f7616c8bb28fb70ea416c82ff05f60d6c0e047d19ae61c640068d448f4b1cbc64647318e620e6c4d44427827221d208fc2d7068e1f940838b5b084e025c08f47a3877e35823cfc34705ae0c9a2e8c60f0ba11e663f287068f2f08ec6784795837233c23c6c15700ea02b209ac13502723b922e5cf67088513262e5834b04610d8e15f8b9e8497090411d8363006a1324889824a8f130f9c899476b8e7a21aa3aad479239d1ca64198ed1058609bc6054713868e0b5c71c8427023e04f40179145064a1f8c0c8470f85ae1c3630182188e13180c58781428db3045499346d180a616262e785888d8f3b5c74b4667857e3b7a0bfc1bd0db236bc0bf466387aa2ad22e6c36115d515965e980b489e7015c2b2431d932a2ef44ce89831c8e41746768f18848b01fc1878139126d049e17293e480df11cc652806e82431a0c3f180f30fb101be2398bf9036e32f43418ba100de1d143b38ebb0eae44642e785cd0b3a1c7c03094131bfa046c78b8a890e1226b45038a8a80df01bc239901119e501be34191190b9e005c33385cd23ea3a94239901117f22e8403081b709e63b4c3a78663107a01b46fe812102360bec94d831d0da201bc3f1812706de091404f431d863a47948cc842d06dd199e8fa84730d062e8406394550a2a527a279c47320221a0c8ac8ba080df1a0c8fa8473174201bc33186d3091e13ca331c78f0fb2527c36384b086430c8486644298fc61a0c248809724e2119c331845286271e143de40fb857e1e143338219062603ea09fc2bf08522d64819813f15fd1c2e723877715691bce4cb88e916ca203469086f3021d169e3388b9922be169a384cb850fde4b3410c8daa8e0f1a2c99642738b9e09ca37fc331137236bc37ec9b713791bde0e983d306191ba64d0885f132a2b141ea8c9f080504be200812f0811) (q (ReplayFast.packedGroup 6 0x135430b89528b031a2c3c78580930325f438a497f8e2a131c4bec4cf004d25de2a68c810b56309a4b9c1c30da5023604685c31ac91fe62e18d548b03135438a451f8d062f421c1c6ef133e253c4ca8bbd132e255c2ae8a6d015e0014530889f20ae0efc1b284550346050c12e89d113fe147ca3583830b0229342da8b350ff232ca28fca610c3a32cc526861f1d35106e20d84730a3e2a4c3eb8e4922b646aa4b8cea51c920f324b6d36d071525a63f2859a92cf3dbc2fa4961837a0d24940495f8696519a1a9c35323e5257601280210c3112ce34184b292a717cc4a8c5f7004d0d8e41d83628f8717cc2fb9131107635743e1936d2671252e587854526b108b622a8dda838f52fca6191fa831f08b40e3818e92930bec17f81bd06dd251e1a5901f0355251634189e90d5124f63f08cbf1002025c477493b85b20ed40c994bf0236184a26dc92b089203dc47d86870d5213ec6a94449852618042ff844909b650ec013851512730aec531433985be1f9466290b5121e4b3c19c8901091a4d52499c47108ce2c3c28d857292571a2466b4661837a2ed433086b0920f1804483492391f64a6a3efc2fb05f251e40c947279c3a165450987de8e4b226409945258e4e1c94434449b8436005c3438e4902d2107c2588525093510ee65e87e5087613da070c54301c124462198844921f23ec34387d8920f17fc01341939ae64b3c0c94903805e064c173468d876a40bc5bd947905f60bfc1a488ec84671f8416c858f0fb218042ff868d004e23ec47b82331e460a1c480c63f0c7a00d241fc8270bfe2d42161c831058520263469271050d1f460a3810481cf23a446c8dcf01ce50fa3aec47f08b6371a050c8e911d60284774475b80ae3d1a332c34905ae4bc417d85b7035e06e467986648e5f208ca3a468f891a166a0f8c68f0d1a0b5c1a593751bd207c2379c90b12222124a03885484e719e47d39206837706ec303876704e506ee0dd912b0eb63932199c5a118490abe03f82ae8657154c4cb86f30e5e2102193c54d1e8a3e6a148ca970fa20ccc41f41f18d0607c2146c2d70dbe1f8c195832722e20c640a486830d1a3c8c01a8da305f60fa414682910eba499236fc7e30d1e079c86443c78f5213a43d5429186922df4148828d228e009c3b683c706fd07860f084a68a6b16ec76b910500690a5e8598297020d06763e5819c8033006429a4101869204020fbc6df03ed0196404806482671f3c09942758f9a09d2159c69105650c7e4218b40829716d40a540db900a036a18cc319063d23f63ea8bc881df1a1c07744998c72126242ec7e110b9185e01094288bbb177430b46458bba191230cc5dd0c31184e2ee86128013177400440078bba001a081c5dd020513762ee84dc89b3177426c41058bba0412320c5dd0c8123ee9368a5281eb03d452945e98bd2294a268c4d114a517e62fc8a528c03180452945ed8bda294a2f5c5eb14a503de07b8a5281fb03f452945ff8bfe294a31fc63f14a518de31b8a528c6b18d452946338c66294a2fbc5f714a517d62fa8a528be717cc52944d589aa294a31ec63d14a5135e26b8a52899f133c52948199026013c40c48f99026013c649419d8f9a0672087c809021d07de00181f681af0d8406b48ab902622aa403c5c3181904ce3e48132827f0d6c09f46438676190a3b7c2c51f59112e2e1844a8297044c0a54335866a1dba3d2c8070f491cc640387308c2318446f646eb901e1baa3d9c5af203113b602784ec898b1ecc26245fba45617ea3c6c9d30fa1139e2df8c3884ab0954919432189ce240a18fc31f0641167e19a878c882f1b7420b44f78fca167a259c7e309650e0e21a838283570d2c0d542e792920b9a0b8c1710959076627b81d8888f0d2c22348478d16211a1e1c68f078523de012904e91eb41ec417480387ca303a176c34b100503be80380ee85cb0b9417646158d22185211ec2d90479067e16f819e91e316d46da48ef868e4512472c78b225d19363f1864c90bb1a2c59347a7869236ba2f8c35b10b906c634481b082ff0d840bf441388261e9a2e8c2e50ba10bde17b85f0870b0e143e840a58ea2029205fc0bf105d238e3478b2a91c33cf43e8482599b61e9a2e2ca750b891c763418bb48bdf44ec41e45bf9b5220ba226ca950b890a6e412804e81b300542ea80d903c6005414d4221802a088214dc2211356286a149c5ef14a508860f180f3182608847d98cf883bf023c74b85bf1dae077c8ee88e105260a6c3eb8e2b089a1c72470c7e5011e0d54195412b831604aa02fd40b00bd23361a38326808b011453342fd808a0bf245ec04525d500160228004815f0114057402d808a00b2108c045042122ee0228c989173011469248b1808a2962455c04514c9227e0228c2e912701149554873808a320a421c045131d0dbe022836e907f01144f2483d808a28923f3c0451085176e02285da8fa301144fd47a7808a2a02367c045107919d6022883e8bf7011454345f1808a29222e2c045146d138602287e6898b01145344495808a29ca240cecb196904ce2f085e70266333a22fc73d108238ec4a584e10c9d10867a18ab11cd50b8e6e085530082392c45588cd0bc9092623f824925890b560e88d1f19ca14443c0426382c605ca12ac04502822962125ca9d13e630fc4fa4249a2be1e020cec6750cee) (ReplayFast.packedGroup 6 0x3d948f38fc10749103609a840d080d0fbe5de8ac51692255c41786e70b42192c1f78a770ce21dec20087c921b6091443a855b1eca0f2c16c919119e110065de882f0b423dd47d282cd04ea2adc5b485f487df0dc42d086ef10261acc2fa8b690a3a423c14f83d31a7a10047b487cd074a095c8be40f38d161f8c0f180f321910ede14f94711ed2501214ac73704d30f1c2b541a9956a21d4435895b08ba33220c2c4eb18b102e600480b9035220bc9268a3b142a0edc513829514da2a1453f85710bae061413484550a56355a1dbca8514fe289c3258771233a1dd41c889e7137229b454286e714fe19cc39085d71546313422d845d133a26544c181a5076e332a1c8c49107210ede3358530872343c4152ced7157506a605c924d0c9600244178a2714fe28ec5428a6d1c5e293450a87210dce19cc2d0916320ae539c4cb899d132a0b444ab896b1306227c395845b23e622b448d81a90a621dd461641a98886332c15281a88173289c417868d0ae2002405c8185052b26e41a1833713a22d2c4ff418594ee2a148ce8a7f14da19cc390882f0dce1fb462685d705fa265c4ce818512ae260c4b280191c6a1aec6dd81a91166191a137c4910b762aec471863b1dae35d490f90f115ae4bec93882951f220e4205cc3b505b20edc1f7826f1c6e0be412680b91c4909be1db83ef04de009c2a084fd1aad0cbe16c832e876f0edc32e8aba8d9b04d47b2468d905e002453f8a3b150a29b452685a10dce415c3f581a3132e38dc5a493e8801740bc8de868d11da4a92003c3b505b233c42fa915b000e002ca32824c8ab7246c2ad462f85b20ed43cb85208c571f84383460fa00e1dca0a9c84d02a5174619b82cb1a7a0914847458f947638bc65445878c6e00d22c1d4bd1ff21cdc2b5cecd0f55156e4ad84dc8a3b15346e244dd8a623d4a26cc7531301118e1218d3a881b18ac1abc12d126d0cbe083868c85cf33c44b38265837e35f2126d3c928f23c5a112c3cf1db5088628e84d883b721fc317419d82c21b320c0c28105f905e634884cd0e2904ee4c880fd22f1044e1aa8220820b0fac0a740e790d6198a004d189001103364cb8995134223645628bbd10be100453689ff142a293453080bf05961ba440883790aa627340738ff7049a0672059c7ef132a2b14031c063144d02163f0858e80c727fc4e88a1518762932004c00902261fc4031806b036a0bfc47685cf0b16103441781db0c0a3a6c679860f0c1a207c3f381b30ade0604232835713ba02cca05929b0fa204142c9813b010902ce2d282250fe500264178605036a018c0048cf3286e103440f81790c1e3a6c0cd844e8013018c0da8cf30166273c3ea900702960022059c063081a207c0bc92730ad615b402a81b50c0a20bc0ed8009091229b405f8f1f0fda267c44a8a61144e27440b180b280cf312c2c34063905e076c4098067014601ac2c585cf022618143f890a3036a068c67981b30ade115423280cd28162cd453680631cda2b1c43740cd8b4a03320a3c3cb205e4be2033c0670c0a06d474d8cf304ca16d42b78465200e0bfc4e781b30fca49c40ac8595253612340a3864484cb33cc74d80670c0a06d441789bd10863a6c41781db13a61fbc4ca899f158a253c132831f144e27444dd89fe819b29fc53685bf2449019e0ed882f0c0a06d403680cd0c1a009c03394370ada005c1738237299e267c44a87e50b6a01544098a61144e274419781630b62187423142e78b6a3a22112c2251329019e30281b5019a3a6c0028237246a20bc0ed8067249a4be45308a2714fe29b44e889ff142a29dc4378c630596265c4ca86230c4223ac6f98ac50ab6487211bd1ad05c1019e60b856d1d3601b430680270b6a0b642e880670b0649cc24488f10a7a137401a84531a924f2a003c23714160b9c00340cd905e181406681b51d3633cc4ded437089f29845138a6d13a2279c4e68d90863f28fc4e6831e819b1814421882f259a18144218995133e2b144a78e9b019a09944e6941a819b181474d80050ad615b430682d90ba249cc06684e10fb2113c256852b1086267c4a78a610c83273432740cd9bea033429e84dc83030b648c8823b11ee0b9c1f6810309b226f2004c6051d361904679860f081a1f9c2698181036a270c04e832d0012053a269c69122f2369489e84d325c9273e17f81b3139d274e0da860d19e617444e949cf939e0bfa4e9c2d9251e273e0dc88bc939b187c526400b80163c5c081802f1a7e0b9a0cdc2d70fca16d46c19109164649c4246819b25361f442ca49cb9b06442417f49c38e8e05e4206882319e60b649d5887300ce22f24ded17922d5216642c8a2683b718340ed49b9944e0d044f341db905e26e416b83311e6a162c17d82f900da009c0dc86fc828b076c0a243c5878a50da4dcc82f136f289c41ec33713fd0a461488a99107904e609c90769367079c0a2466387a6198a066c465019926c60058ad71b4e090c1d68f2089771a0c25d49af8fc236042c849ab8d0a1a4c84144318be6254c58782bd0e9619a421849a5a00e460c939465f8fae1a4c348865e9347133c38d458d837a462c2c640db81b62afa4c9c3a90b023f349b6803501fa323a4c8c0f702d6369c47d416b89ae1a4438a408d82d602324c7cf8f0835262e3eb869111f60e3a4c3c23b25a64db42f693348f1f))) (q (ReplayFast.packedGroup 6 0xf1c3d582690a623d9448d8135050221d2083c74d1bb6119c70040b9876a50d203dc01900f603940bf829080f720bc00c807b009a006403d80878d0a1d34317407b944e192c0048047249a4be453f8a3b150a38bc52689ff142a16847c082cb132e26744ca89a122c2229c2aa8b49083a260c5628bbd10be3d9484f8cdd1876091403e807b109a212442288a3116e14941db905b03ad01ee3bb8e470e1621e4424890d00fa11042bf4047801228ec5268f81132e2d242d082e7003320bc5138019008e02e41a1807b1372077c4e8407b907a006651380b9008e04bc00487ed133a259454285bb00f628ec53681310fca021c53b810705fa2e6c23c8019021718cc2c84019838626744c1899712ae00643388a1516922654408854d06be23ac16990b30a462742083c0b9008e04c40438a7700f62854536800914762a1409785f5102215343bd8671142a1fb44ca89970ae2192c1af88eb05a6042c094812d13a2041c14b83f0825b0f443f689a110be265c5a489570b5e055c28e86b5080e100c3d082a7072e47045894087810e06a4096413180f628545368009147602e4023812f0fda2654562899d12ca265c2dd89ff0596427c66e8071038605940988a770ce22e6c23c8593220618ca098ce53026206a63c88ed682cb02e4023812f00121fb44ca8ac500f628544ff8cdd038629b451d8771026229dc3388401142a0b2c4cb88eb0a9a17d2098c4911fc504b604381651ca5021e345813080f7011c004822514da0a5453b86710172011c09787ed133a25944cb89ff00f631d44f3800914762d2416c83b50f2a38dc17c805506c227442d7896680f729b405c8047025e00243f6899d12ca2a1414a8a7713fe253451d85f51342217c4ca8ac51306265c4ab85710c961dc43bc812d0f92076c0d483d5193e1ba4043830f080e094c0e8807b0f423d1c8b641db8b7604243a988050c5e0ed414d87d319e219742ca823b0e4e3c046b9412d8fda26744b2894d0ce215344d0885f132e192c4758fa505920b3408583d503b6279c15386e3025a101a0edc3b5133e22543ca8e3705f201541b089d10b5e167a085c7790a9a26744c1899711d22d244ab918103b606a4424845b0bca042c2b34295817218ac02342258fca0cbc1f583e90a6904c62488e75054904be2dd849509221a2c6af40ed880e42142014047905e289c02389b906860cdc4e8822513fd011e023882f001229b454286e7149a28ec2d087eb1342217c4ca8bbd158a26744b28983132e2d247178a27017203b4097831d1fba1cdc39a807102620a5478a89e7236e29dc3388b2e852b14142838bbe8263285441785a1144e4be44ff8f65187601f4436888700ba3daa097c0b914da011c0768a15105e002454286e7149a28ec2d087eb1342217c4cf8895132a2b144ce89651306265c5a48e2f144e192c098812f02520f447b2829513ce0d5c53b8671258a1ad41a48443042d0d5e3f180c8852b1b9c80982a7052904be41786e70b42192c0978ca91eca043422a83cb079e0a9c43c89e710ce46f40098a7702ba2e6c4e884790baa0bb400a94028263285441786e70b42289c97c89ff1eca0b2c122812f8b061cd4a5e40ed942a20bc0048a850dce293451d85a10fd6268442f8995177a2b144ce8983132e2d244ab8e2f144e1bbc3258e4701da04bc53b877b07de279c153810d03520f44203813106ad04361cb8409021a2f320d4c875035200742ad43ef942a04bc53b882f0dce293451d85a10fd6268442f89971692265471783ef07a23d9435a86710dce16841a4821708b6110e22e886906a6100640885f487df07d4325812f14ee1dec41786e7149a28ec2d087eb132a2ef47178e47133e22544ce898310f221d443380130b1e11742ad815d13a2089630482ec825f20bc3738a4d147616843f58995177a38bc72387711342217c4cb8b490dde1acc3458b9713ce0a9c112908f0f060f440978975111e3d9446e895b0b95089641786e7149a28ec2d087eb05ae268442f899d10b60894710839303460bfc02a8bcc81db285441785a1144e4be44ff8f65059617441228d3d0d6a06a2023ca27105e011c4dc83370885011e1b8882f001229b454286e7149a28ec2d087eb1342217c4ca8bbd133a25944c189971692255c7178a270172192c1f7804713fe03b453b82fd0ce22cbc00c844313ce0a9c0e582690d9a1002221c54113fd10061ee8f65035103b64178009150a1b9c51d85a10fd6268442f8995177a26744c189971692289c32585f50fc6110c28e80ed0b061404314831d1fba2efc38f80710a0a3f3478a803513ce0fac63f40ed905e04a420680c92911011e00480b9144e2a1453683ef105e1b9c5268a3b0b421fac4ca8bbd158a26744b28983132e38bc32580ed14ee0bf43388b9b129a2cbc2ab84010f92436c122804720cd03b61b8882f00122a143738a3b0b421fac4ca8bbd133a260c4cb88e91692289c32585f516d2147422185830c520c747ee8bbf12b601f4285889901da178a221c68b02121d4c31743ef86e220bc3738a4d147616843f589a110be26545de899d10b6260c4cb8b491c5e192c72383ef13fe110c53b877b0bea150428e89e7054e103443a83dd1eca156a2a0c3b50f2a4bc2221c77106e220bc37385a10dde204c359868b0bea2e5c28e89e7054e103484782850506) (q (ReplayFast.packedGroup 6 0x195c13982ab0806141c21388d084eb1f940fa887111aa0aac1c9866484df28544d0885f133a259451389ff25f22d8c01f80ed11ba234a113c7cf14da29dc36e861d133a25944cb8673003229840048a3b144e04c43ce80ad13a206044ff824f09ce279c2878e69039a198c0a38e3f044e0694440424f85b20ed41b0926f05f201a42ff93ee815b0dc42b8899712ae28ec5368a770dba1cac30e89a110be267c44a85ab1026058c12787e5065e075c1f583e900b600d405680710d1d093e5368a770dba058c128899712ae1cac4d0885f133a25944cf85ab13fe2d8c12781a910d607d47348efb09cd09464d0885f132e255c137424f82c6253c44a805b0cae167c12841a9874a4262060c139132e255c51d8a7f14da29dc36e872b0c3a268442f899d12ca2d242d5867311d603040c089d102c635b40eb8a1505a60b4412783490352279a127cb490e5d075e4098371065e0f2c0eb40c194da19cc4cb88eb12ae29dc36e872b0c3a267c4a7899d12ca2d242d589ff1f4a10745b1824f13a2082c2e184e713ce11e428789350b2630ac654872f0cae11540608d0e849f1b744d0885f132e255c0b1824f04df1cb43828b12849f2d24291422b932e002451d8a6d14ee1b7400c8a610b5619cc7178a4d11d6189c009822501cf002451d801914c226545de8a77115e265c5a485ab144e04c4409813901ce26e41a1820b13a1089633985ab0dba004c4ca8bbd115e265c475899d12ca25ac5a4895705a60b440c28c5d22be169c04081a9926a148a0c2c47f156e2134115877f122e1392073c99712ae29b453b86dd0e56268442f8995177a26744b28b49021a1ad47b283a510d209cc43a4013932e23ac4ce8965132a09d47d2841d0c91003e00c8a610012289c098800f0f8e49340738095137208cc526800b8fc628ec2d58a6d132e2d246e2800b00260fac1f489d115fe07c45f440e7801e493411989ff001228ec00c8a610b56003c3e3924d0f9226545de8a4d19f61894042ca2713fe0cdc0048a3b003229842d58a6d132e2d246e289a110be267c4a78a7f02621e7404285bf13ce039c0b08f6502e60f4c56040e7932e255c0b280e701610596339872d035102c619b89a110be2654562899712ae19cc187830d02ca01f40e287fc810b07d404289d1002a0d84a0f88c3030902164cf8895132a2b140b180790af5003e30e8a7f144e04c400c8009001e02544dc8085132e298453686731c5e293447582c9132e255c51d8a6d012a16fc39589e70fc602c44e881f10fb102c64cb8b49133a28ec5368013142a0b4c16888830a45004e4d0885f132e2d242d5881306e2002c1e58f650401003e0078a2713fe0cdc30e8995158a08cc50a82a9213d003e0048a3b14da29fc339899713fe3e945138337132a2ef45a4801914c216ac0988e2f149a23ac20e8625008e0ed409c800f0b7e077c1838663028e15fc42487f511da10cc02a91fe801f2934717899f112a26545de89971692298451d81f5041627442ed816300f202c42bf800f002611e4867891110c5082e1b0872e8403058c2228f8c83bf265c5a485ab1342217c7b289570ce605943fe41db897a14cc02e888b1241075e35a83a5080506c61d287fa8353069c34f4185876a0b64a4e85ff0dae0bea005c2df076a002a0c0c7e52166023c0e193dd0b3505963968f950d3d021604287e105ae20243ec41399f42241a098c019000904b61da8826821b04e41ee82850301041e1a08eec8207168452086dd148500668dd8018810f0cc48ab8290808f493494a8a14803b15343754019905e007400c8047010e02f63429332815316ec6ba8e2b0ee5021e043801d008e1f942dd801900120b5c3b98a8501521bf400b8a27147629fc53b89e72346274433c86e1192a16bc4ce8b43130611e478a810b0a56153471884ae81531ffc0d5876108e21c02043c0470152006203dc6331d2d011e00c8047009a011c00e801900f63fc400c801d00f6011c926800902fe03942fa8a3b150a27fc53f8a77142a1534165916080f716ec24886831abd011e00c8087003201ec02380bd0032007403d82df0ee600245138a3b150a29dc4f391a3154e265c4ce8b491306322438f844b09de0b9a05ec019017201ee00e85bb00320ed416c807b017a2a144ff8a7f14ee279c8d19244817b0b641da800902fe06f44a4947916f635cc96783ed170223cc9fb8035043e05242c984a103623c5c358407b89221a0c3f0826f049e080200ec01900f6007441789b90153231c0de9435024620845b78438808f0b7c19883b501720bec17c86fd00d2064c0db8903017a040c2fa401d905e01ec00c864b0012289c51d8a85149a16847c0899d132a26844c18bbd10be011c50a812d020e29dc37085f5164a02a44f382a7003a04342068c891e2a0f1c13490510a620f3c56040a98d0a1e9a00ec77b0b423e044ca8bbd164a1b844d0885f133a216c4c1899716920a9c086840d10ea228448d8131003a0e5426e840904b2059c1058d7701521ae462e413190d204bc0c288ca825b011c50a8009147629347c08995177a26744b289830b4238bc5428a2700f60c0c3258a7f249a04c48d18a770cf21b845679161165e4b14a7182d105a604b4424829f054e3ea2098c0190d061d8c678412f9ece3b32096cf811342217c4ca8bbd133a260c4cb8b490b42) (ReplayFast.packedGroup 6 0x289c4dc89e70fde3dd43728997133a26544cf89a105a60b445a4896b12ca2ef44a7885f24120204a3e8ab7177d02063138625030a15fc0408d6d1c7a0e547e540b1a17e04e2056c00f007e021453b8a4d001602e44dc89e70c0217fc3728bcd012b09940134085997a002a028c7e519764ddc3ab859b0b2a127c35881bf120d011e3f28773096638ac31f809716d500fe007803f0032298451389ff1c2a2654562899716920cdc098800b0eae0024023809500a24934042409593fe289c09887571202025450a8e6d19ba427c0de8bb724920ad40e18071043e12ac2508596812b0b641da85eb259d021600c8a61144e27fc70a8995158a265c46c813100161d5c0288a151cda4be41658bb5037a24ac224868701ba012c95f837a80a304c4005875705b20ed426d86010bfe009c0df8e3705f210141b78455081e1aba023c9ff149a1384028804708aa0b6438086010bfe243c7b5802700aa23da01fc01914c2289c4ff8e15132e2d24098800b0eae00246ed84550e3a00fc028ce2f0ac1010674081950d061d5c14986010bfe01446a98944807f23f43b9400f801228ea005c82f026200640048a271476298453685ab001623d470a8c3f007d002e0048a3b003229842d58a6d14fe19cc0988997133a267c4d08957169223a442d8965129e217c005880d0a9a147447585610ac6116c007403f93fe025453b400f807a298451385ab06fa1534406879d001e3a7c63c85e103b6193a007c03d14da2984513879d139a18840208a770dba00fc4dc8343066e003c4e8403f80aa020c6f7803f13ce05440b189d106c21fe2020ca6d144e1e7404285bf1372020c02040858f3a025404489ff13a20e1c0b1891f02e5020e0b0811102e61024201891b04f621d2020c79d007e058c415403f8ce6195c765872d0e0a1a7a007c14113fd002e007899d12ca265c5a48957001228ec00c8a610b5629b453f8673144e04c43ce8041007e1f1c926880f1b8a002c53b86dd01062934056816313a2093c07389e713fe24d49048c750efa30aa041ca6d14ee1b742d58997169237144cf894f1d3e268442f8995177a26744b28957102622bc04189d1049e279c49a920910d20e943fd8874810726545de8a77115e16ac5368997169237144cf894f1d3e268442f8f9d021a0802005c0091476006453085ab14da265c5a48a7f0ce6003c020803f0f8e371492687c9144e267c4a78e9f132a2ef44ce885b026208cc5268937177e002c4ff94a100fa33ec12780850b7e279c23d8cef1fae02c418583fa808326545de899d12ca265c0048a3b003229842d58a6d144e04c419889b906860cdc4e889ff012a0bb453b86dd01ce38bc52682171d22115423c8015297100fe0048a3b144e006453085ab133e253c0078e9f1342217c4ca8ac5133a25944cb895714da29fc098803f14ee1b743958041018228540ae808313a2039c4ff92f9145a1ad40e88c3682bb1b744ce8965132e19cc47582cb13fe020c4e880e783020a5c48040c186e215c44cb8957147629b436e872b0b56267c4a78e9f133a25944b586730f3a02b40ad816313a2093c4f38935241221a443a88c112121df40fb8b43045e142c57b40ad86e2265c4ab8a3b14da1b7439585ab133e253c74f89a110be26744b286731026195412881d703523b2c2af89fe8083265c0048a3b14da29dc36e8a27003229842d5899f129e3a7c4ca86731c5e29344758937008202b450a822506be056c12887fc815b29dc00c800914762efc23f8937008229844ca8bbd115e265c4ab8a6d0dba1cac51385ab133e253c74f89a110be26744b2885b10260dc405689d1049e279c49a81b11bdd02b64ca8bbd001228ec7ce807701cd00fe0988139001e265456280091476006453085ab14da29fc3398a27007e16fc04a89ff015a08cc2488a15213e28b403881c3050e18fc25340ad932a2ef44cb8b49147638bc52688eb0416528201fca61007e20ac5308a3b0107267c4a78c78807f265c4ab8a3b14fe29b42d5899f129e3a7c3398e2f149a23ac49b8041007e285402382d113fe02544f381650ff900fe5368673132e23ac0208a3b001627fc20e830703bd003e53f800f007e493400c8a61144e04c4004808313720d0c12789d0810728ec53685ab0f8e203c3e4899712ae29dc36e872b0c3a26744b2879d0106274412789e7126a48240568a4d030227fc27393c5165102b64cf894f132a2ef431388af10aa30ac49081728107265c4ab8a3b14da29dc36e872b1342217c4ce8965169216ac40981631ada02b412883a510d629341398e591f1900fe53f800f045629b453b86dd0c3a26744b28a27007e0d0c19b89d1030227fa01fca7f001e08ac2b8899712ae002451d8a6d14ee1b74395861d132a2b144ce8965003229845138131018215441138a1502ba27440c089ff213e00fc09b808311ba22320aeca7f001e08ac00480190262289c53080c1044e28543e78571132e255c51d8a6d14ee1b7439589a110be267c4a78895133a25945c285ab0ce6058c128826f13ce482413a839702ba016c32b8409080621ec0fe82031df20ddc43e8e3e84eb26744b28869121207dc6ff426f801200645138a7f14da003c53b86dd14c2058c12880a3045604c40608227142a265c4ab8a3b0e56268442f899f129e26744b285ab0f3a07d41378275072e))))) (q (q (q (ReplayFast.packedGroup 6 0x181451d8009106617d4003854d142a1bac2a489e6810715346a3404d80120134040c729035901360048ed10c0a02d40038a85249a285453f89ff1c5e29b446d82cb0dce2aba003c60b00123b4441980070259011e635892c807f188c64f8650807737c47db88ea807307242b0861f23ee3a54794828a80370b641b787de802719e400940198dba287a007c3b505b204b45c492b30236064a005cd6d0eb50026417801b001e002c09880190012289c51d8a6101be00e44dc834317622df44e88a6d14ee30fc00a8141084a293201cc00f001228ec00c8a610a9a037c098800b0e8e386c4cb8b490ac21154071800f001228ec00c8a6101be15345138e1b132e2d242b0899f129e23a44ca85ad00161bbc0988a6d1b8a116c01c8a1510220d7c01f85e11dd2193c28184c30076370a01fc8110a9a386c4cb8b490ac2116c6e280bf133e253c1be89a110be26542d6879d139a18840c4808314ee19c47fb8353007a221448d826300b900e6004801901be003c51d854d14c2289c70d8997169229b46e289a110be16b402a801b05ae002c1da82fb06960d2422789d10f32058c6b681d714ed006e41781310016006c5d88291001e00640048a3b14c2037c2a68e1b132e2d2420a85608037003c098800b0032002400d882f102238b41b88a271476298453689ff01be153470a80bf066e0b2c5aa8995134232a47fb8ac506be217c22e86710072021453b8f4703120e54066401b905e2854007800b003200241da82d90036289c51d8a6113fe037c2a68c63066e2d544e880551c6e49bc476838f1452046c42b8612803704c400582d9076a003c377879d003200244098a271476298453689ff01be15344e686210c4602fc19b8e1519522d54315899f1342117402a8a77129e217c71b82fb0106068c20b8dfb0d6a42240a3816311da0d844e8400f801604c4007801b0102013200dc00b001e006c026400f801e20ba00dc5ff001604c43a3813b0772395400d803f170209044c59256807f0ee401f838c80371d1c09d83b9120e0a4c11d84d70451003e513801914c2002451d800b14da02fc640899f129e26744b28131001e020450a818714ee037c04a804707a20f3c00d8e9f016202b432785091735006e0408a15079e0f4453680bf1902267c4a7899d12ca29dc377879d01362e6c2878875015a246c00d816102e5026e289809a812b003c4dc834313a217fc176404785ae083c51d8a6d017e32044cf894f133a25944cb8b4914ee011c4118c7913a20d2c07382fb27d22932023ca6d017e32044d0885f14ee1ad40408a15010a26744b2899716921d1c377879d1026025417e8b9b08f2143c30085ff004e02e405681cb039e011a05cc61d0252189c2698a4d0fca361c8e4409585ae083c05f8c811342217c53b86ef0ee205ac30085ff1046009c04a827d080e058c4e8834b05d20be204ac513190226744b280950f02189c4ba8a4d10d6039c9ca89d0816330fc4cf894f1d3e4e5c056c6010bfe4e7404ac875110a16ac3f7899716921b7470f886921164e549f140818e8e04ec2ff82df07720e3c01fc23b0c02009a007c0190012037c00586ef02621e7400c80091026289c51d8a6114da27fc05f83371c2a265c4ca89a116922b1442f800f14ee00fc97c8a150d6a28b466f81d1010a011e0238dc5010102160b08397080502068e08dfb082d011e3388dff1ea225bc20b8af308ba1d0a020c7cf08a100fe3a3813b076a35cc30085ff2721003e098800b0e8e00643c2868b0b023d2c0b58717099e401c79a86010bd217b426c897f0472098411a832d05fe00d4a329277023a053a005c82f0032002406f803f001e04c4005875700320024020924d144e28ec53f8a6101021fbc63789b9008e2742040c54d142a1e744cb899d133e2d244748965129e158c2b0837d00aa11546ed8a7713120b4c1688701118e279c37292090102318c2f08dcf00ba12f4356408186fa273431081ab10f221544e8884d1242058c22b8172808f03bc3d34041807e002c02087ef017226e2020c04114ee003c0048a3b00322984513803f001615344cb8b490ac601544cf894f06fa268442f899d12ca29fc4c488e9101a0b7c1b8830301720ed4a3a8e3713ce064c1a586e501ba27449048ee90bce35b447f862105420f7475c4041801e002400c813100163a04341893a807f006400480df001e04c400587570032002401f8a27147629fc53089ff142a153470a82cb132e26245a4805114ed00fe53f800b007e265c4748b49001e1a5c00c8009101a289c51d89ff0a9a010419b841d14ee15845aa8679131201547d282c9076a38dc0c9811b01ba184c2f384df097e307a020c54d02620204005403f82621d5c3f792cd06620a44a3384fb2491003e004801901be29fc007803f0cf229dc33787e31975003e01f86790f9a1f2c3e2800f001604c400c8085008e4be45138a6113fe29dc19b8e150fc201044cb89950c7e2b1457f8bc680831d5c6ed87730fc2147c6698040808f00fc3e5800f008e002a042c03f0cf2003c098800b0eae289c4ff8a77149a0cdc2658dda81031d5c028cca31bb5011e16c83b5152218042ff809516a900fe005803f010204c402387e515ea00645308a2700a202c40d58278810300fc181800f001604c40048e2f149a021453b80ad249a2854058801914c2) (q (ReplayFast.packedGroup 6 0x1a7a0dac5b30fca0b7c40181b483bf151c6838c550959075e41d81d683b720ec8bc87b90f7614fc99241d7a256180c3a582bd039e19a46429178839f151c77341518b8e151c0a8912b04e209ac3e08aff02de14b20e5c5531481072647c8a6c8373002439c8c8c836b3b5c2c841b18b024c5a0d6c71f1b2e1a2c0d5c78503531c5c89b87bb05120b020d3c71f1b2e065634587850e2e151c68287bd051e43ca05dc2e11966124459a80bb03c224020b0c5b502c106160038a8b14c220b40c0cb671a41058600381890c2232cc59a80bb1e4615bc57f864509f614f42ee8f370f7904c600481308127171c2a38df511c6024c1c8415d907633f476b41519076151c727912a805b151c0164093966a024c57f403f82ea00fa0a3c547232d00ee004854d007502be00380ae82771b648e7413991620dd4919413183120822096c83b02ee3ffc363411780122cea073c0f71a8a04ea064c0b90fd50306579916d04b24f9a05cc001132d02c60038a8a810b00243f7899716ca0822027c355001e036201fc3ad007d00e607e8f1d12a5003e41d82bf03c617641a78d0701561b142534009809e001e41780092376001a004c82f001e002460c8006803b0694102400f905e00240038c65001200e405b8007001e1e8c04280b113ce29b44ff8a3b14fe007450a40b7816a22c2007c0090f4620c4007403980720b5c0048347016e00244188139058616dc27f8612816f00241df8831247a15e2058c039001220c41df8be516b102ae0b783e7085d029e5f88e0f050d02160048831107e1d7c483403fa6da10b201cc007105d00b62e384b6800f00240038a8514c200b401f8a3b010a279c376803924d206b402a81bf12ee241a01cc03f000e037c542808513ce1bb43f5899d12ca00b44ff8039014e29dc9358a7f120e06fc71940a7805a1a0c01c8763120d00e604289e713fe0cec01f800701be2a1437687eb133e253c4ca8ac5133a259442d899711d22d2451d802d14c200242a689771952115401c8a77039a49ac53f8e6f03462c7c10280b5054627446b680a700ae02ac18890bd0cae1f24166852f067d00e600483bf14c228ec4f386ed12ee015416d80df0fd6267c4a7854d132a2ef44cb8b490d2e1acc01c8a4d015b1f8425d4085805a00241df80b6807f06d4016c009077e001c5308a8514da1b9c01f9269035a0d1c02a81a3010a28ec06f8c8112ee415c4cb8a7f169202b4058802d0e3e241c3008c5103662934073902709ed02c61a382d701820322056c009077e50dc4834085801206b40d1834724d20efc530858b00da27442d8905714fe197c3a98cf3078a0984039c267167a1c4a01fca8514da1b9c00389ff010a279c19d8ef1133a216c4b280731476037c01f80ad14ee00b4338926b039a1c7c5bb8a7f0ee21e842ff816b040a401c0d1869b080902b601f800700e6037c51d8a6d13fe02144f3833b1de2267c4a78995177a2b144cb8b4912ae2a143738a61001202d44e880ad14fe175c339905706ca1cac0b2845b034a02c42b88233142a493416586eb1f4a38fc7eb8941241e362c7208630816329b40d28a3b149a38bc67d8d6d29ca0b3c7eb40ad801202d44e886b3007e001c03980df147629b44ff808513ce0cec7788995177a2b144cb8b4912ae2a143738a61017202c450a8a4d1c5e33ec1658f9d00f22b846e28d6d0c4a317477b88791e0a24340d3844122f900fe003807301be28ec53689ff010a279c19d8ef1133e253c4ce896510b6260c4cb8b4912ae265454286e714c200242a689770a3a32a40e480b508b627446b680571fae415c01f8a77005a25346f787370c463c9a01fca7f13fe2ef44e88999149a2d2451d854d1ada01540e48ac513ce29b435980ad142a20441658f5706be00fc3ad912526c102b600480ad1c6e4db41f081eb10b901ce74d8a6d13fe02144f3833b1de22654562899d12ca265c54286e7001204b453b84e70ce249ac0e68b7714fe1de408b80b5142a274440882cb131a36f485e8df109060f6403986f2825b00241df812d02862742096c6b314da27fc04289e70676001c7788995177a298454285b1133229343f0838302962b7453f4085810a3a6c004835b077e241c30085ff037217c417c9007016a409a042c00906b627fc5428a6d0dce0efc0038a61010a28ec06f854d190225dc6548997132a267c02a845b16922b145de894f17d602d4a3a81c90fae0b644e888db142a015c4cc881106be21245268f57241e00b45198dbc810b27fc536800714c22a140428009077e050a042c9d111b63f144ca8bbd1332021452640958d16025424887e10c7e2e9208ec685130e135430b40b98c0202e2073c8ed28ca070434880250e36184c26b40e3852e064485940c18182033671c827681930d1c16b80c11c721c4c0f491a681831a2c4768b3d00ce3112046c08f018202347af87f68183170c55440b98ea6002434585810bfe261c01340b18d161f8447e87d8815b00241d78d1b00120b6455f919128f21f6a04ac8e30fc21edc0648f010126135c149408580121834026c2190faa052a003c0070012181451d85af0b4227442b28a4c800f002448a80091da2013400340818c662aea026c0810011001e026860514da29fc0428a7713fe28ec00485f5000e153450a82cb1312265c2b288db293102165368a7f13fe) (ReplayFast.packedGroup 6 0xa04562885f03c230cc114824f025636f20acca6d02b2002c00e8a77147628544ff86710dba089c16587ed0e66265c542826b0a9a073a0e9cf9b284e3dba0e7c6331b2e20ec2dd8547029e19b410e842308610566005801d016e29b43f78995158a26744b2899716ca255c005801d14ee28ec0578a1513fe19c436e8ccd0f3a3af410182cb03c2007c43481d304d625ec16a8dfe801702c4536800b039e29da096ca270dba453a005ca6d14ee0d1c005801d0ce21b743f68997132a255c5a48b6503c228ec50a82270e662a140ac812d0a9a27441a0826b05a6148a13ac6bd10760d1c055821c844f1b7419f421d8e3e365c0f9d1790f7d042e3f285bb1b6e079408541599b2e0d1c41d8430801702c4536815913ba533c4cb895716ca2d244ca801d0ae229dc51d8a1501be279c735867127163af4429827511120d041358b5519520b4c005805c83330d1c3f282d702d613dc34987150e2e13540cc8e391199056600e815904aa1fbc4cb8b65276a4a5c0e7c6dd26fa28520acc3230fca0b5c401801d0fda265c4ca895716922d9453b8a3b015e298450a8a6d01be0afc338833f0412078438f83af02b215342d680c90682002c65441598fca24042cd809722f2129202cc4d50a51007600e80b0809b16cc6db804d1c720f9431c92752256180c0d99242809b0d1c8998043804a44aa00ec05913ba1fb44cb899d132a255c42d8965158a013453b8e6d13fe285453689e709ce23e41fb82cb0ce207347358adf03a60c4463a826b07b2144421f8043055a21e400e884c809b01644ee87ed132e013450a8a6d11f22a149be8a6d0b6636dc16b8607068e20ec83f8a7f1a8a45e40e7405981620c8c0268a150fda265c5b28a6d11f22a1407f87ed132e2d9415f805881ff22fc5134059a2560cfc10483bb0e3e4f3a026c059016201344ee94cf132e255c4ca8ac5133a25945b28a1514ee27fc53689e709ce19c416582031d7a39ac63a8adf10d64b8a026c059009a28548a786d101fe29544f986a51389013602c8a15144e01341918a6d0fda265c4ca8ac5133a25945b282e707360e7453b89ff015e19c4165879d040633340e9826b10da21c42ac897905a9013602c85f9009904661ad865f02321f545048219099e520208cc35b0cbe0afc3ec8d87200e07cc26b948104390166058811900b227748a78a1482330164a6789970fca040451340e381c63f92080c9dd05ae0d1c08082d71cfe360c9399278820329b483f8a7e80b305645138a1507321b448a781011b2e016413d410186921f9416b8d830fb239fc884865f24e2040494d8119044d05662da87e505ae08641d783c908de05642c880970c8a146425643c98b6a1f9416b8803075e24042c843c788b2279a1d5c3ab1a850f163428953004a185c3a884d5130d0efe2868028877334f47b643b7892231242148968855f07344cb89950d8209ac5628779055e0c42130cd9f04c203ac42242538e761ea4129820a876b16744c7882480eb074468f831100ea46021d7c489091a38e49df43ad8b6a0f342398125096e150c1b243a58ece353401343638912353a195c61f06550b7e078838a842b1a0c0bacaff013905be1f58fce81f31c7c19f403f829e20ec0b7803f002e08540ba917f083248b201fc5bb0376151c41d84b501f212341af8035056e00fa0bac83b270e05dc9948ed682df16ec0dd883b06c60afc683835f02ea4bcc01f414f82de20ec2a3863b0b7619b204ec7e3235100e604083ad074a05bc31b83e301fa00e40a78ad705be02721d6c83b02ee0e942f986cb12a50e9641d8aff0bee1d9c3dc87bb0a8a44c2082c925006a18dc0b6808b020904763a285f3023a254a1cbc5f70ece1f0a1c8c391072b17dc3b343919076455415e895283b71d140ed413b87be0d4409d438d81ce0a4c26b84d515ae25b21c1c2df0fca331485a868726ee49cc491437d932e2d940878d2086f73cbc01343798e621e944354377898e20d20dac1b507be004c24993be86eb0f7c643416182c202ea009c2df0fca29bc4018c0880130024009435380120d4a003c00712b9028600480a0864f0024193433380120cca1b2c0070bb90d7e003861886b3002422f42e380120b8a1abc00908550d56004841c869f00242e4430580120c121a1c0090bbd08260048208868300241af433f8012323218bc009062d0cee0048358865f002419f432d80124e32187c00918e50c360049330861700245654309801237c2183c0091ff90bb600384ec85d300247fb42e780122b4a167c00713d50b260038c308587002475f42b580120c22155c00911550aa600385fa854b002474142a3801247ca150c00913190a7e004938e8537001c97b4297801235aa14ac00724c90a460048f84851f0024872428b80123dd2144c00920e50a1e004906c850b0024832428180123e9213ec0091eed09ee00489a884f300247ad4271801222a2137c009114d09ae00488ea84cb002467b42618012179212cc0090e05095e00485e084a300242f3424f80120dea11ac0070d9d08ce00386748457001c30d422980120de2113c00707910896003876c843f001c3b2421780122052107c0090df5082e004881a840b1cfc3b541d39a7a074c17e420380121cf4646420181ce0e2c967936d03fb24040fbc4d5052507a62bb8ce483c3002439f881704ae))) (q (ReplayFast.packedGroup 6 0x147c49e40bf801601bc13080b504ce16943f7899716ca28544e88a4d04fa01e453682090fde265c5b28ebd132a2b1485e81c312ae1e1410880bf0da6279c1018479038a3e0c0fc87cb03c221a213ec00b04c227fa133c0b500de1f8417081890b6a08dc098814b0cde365c2b784fb135a11545888959170a068c35184c484c301bc12285a504c20e4c587827b0a861c7c6cb8785083d098612782d7068e1b7c3f1806f06fe16f412e914d0382099c389424f85ae07c42604245a39a0b820f9ca35019600020a2c3490289076e3f789710b49075603585cf1cad04de0648a34824707cc070403b838e02d2015c0c9137d008e4e4832b1381002e0588023026e00ac011800b14ee28545138399007627fc97c82cb1cd2279c5d88a7f0cf20c9c51d857513a20cd40c7403b944e0e6401d8f9b229e26b43728b8513ce048c3f7418f83762982091c59d05ae06f41a49435118e1e9c12a81230d92409c3e9889312c241543c98db7031713d45c8402b804600ac09bca77142a289c54286e1229d042e51885af138d01d637286e10f4e278a015c023001601d40858a77142a289c51d802b13fe4be41658e6913ce2ec453f813718de17344e841378cf20b2c1cc8997132a0a7c5b288d91f3e2b1483082290a9e36f416e818b054500ae5138399147629dc3258303025a29fc33c818f1c5e29347c085a10516265c4ce899504f60b445b28965177a3af416e88b5127e0d4c23f8bbf1f0604dc316802b1c8e2cbc36186e503a9063e513807b13a243ec637416b8e8a1a140b591f0825b02944a9410b80ea008c50a8a2714c228ec87d8e1a813750d44638295024608aa03ac6f90046002c53b8a15144e298403a89ff25f20b2c3528e6913a215d44f34075942a289c01dc21b13ce1b948a740238162002c53b8a1500ea008c0578a85154e1b844cb81b916922d944748e7b01361bbc0858a3b0a9a367c7cd8ebd12260e4c436811913fe0b2c184827d007619f407582610a1a51fa08cc16900aa3dbc7b585af149a2f4c4e8410b813629dc54286e1154e02bc09689e7044e27fc165801d149a154c157401d8086007204dca77150a4d8c553407da4fe085a011c075142a29dc00586970f3a11ac4f3807d1476153401189ff0596026c41d810b149a16843218ca10ee212a453f410b93ce27fc1658a3b0a9a15940ed8a7f14ba3282011c07d14ee002c23589e70f3a285434b8023031d01f6005846b13ce01d450a8a7700fa27fc165810b037629342a986e514c216943f6864305d2265435b8bb8821711ac08c81cf002e0eb203ec00b02b207ca03aca1514ee01f45428aa70dc2265c4ce899516ca25945628bbd1cf6042c4ff82cb03a228ec75e82c31b3e21ac03a8a4d0b4209148c0831480eb01f450a8a77150a2a9c4cb8b650016042c0e88a3b1d7a39ec161886d10d6367c4ff82cb132a2b144ce8965169202bc34b89050dc215944e885af00ea37fc13e867b08c213cc426410b801601f40e88a3b015e29dc5428a15154e265c5b28ebd1cf60b0c436810b149a16844828b490be61a5c5878573248605a40db80551e2605f4219846083a31be4057407d942a29dc00586970f3a11ac4f381d113fe01f41c8809b9476073416586e514c2037c3f68e6905ce0cfc4ce899f07ae0f641ce839b12ca253c127874109d213ac3278ca90136277a127c7ed133a25941bc933725c6492a03ec46b0df229dc4f389ff039a0b2c3728a610fda39a44ca83d707b22b145de90bd049e29342d2807d28620a82127ca7713ce1b9403941d1801611ac4f3879d142a29dc34b812b03a2063e51d834705ae1b9406f87ed05ce0cfc4cb899d132a0e4c1ce839b169205a417c947500aa068c2b48b5509d60c5c3e588690e82063c1514231872609ea011c6bd068e11ac0e380170462008c1de851b2266119c71c8487096108c623581c7002e1af441d87670ae634148aa8471056e12c4162916e844f0b5c1a38dad0c0615ca0f9c2d7068e36b42b984750ece071c5d08543093507462fb85f30ae503860e385db002e03840e38017068e2c3c2b992430a361a1c23384b7218e074435441c7868e0b5c07781c6832f065c4f141db829e076a0f4c3470fca11ac4a3901f002e42c440e84f726ee119c2448363297e1aa425884d1161e07463da8712803b11cc00e83cc839f181c8958025037e1d9c3f49007162215b429d415988d60b5c1a38dad0ae61d9c23a8701087504b61ad81bd109601b479f858c82570b5c1a38dad0bf215ca08cc35d0b7208c2039c473079a17e400ec0f90a75002e058800b14ee28540968a6c801702c4536801d001629dc5268a1513fe19c436e82cb0fda0a2c4cb8995054228ec4ab8b6504d62b144f381e10aa607a40e881f9115a44045898b7f0e3e365c54281190726206200eca6d14ee285400586710dba1fb44cb899512ae2d940f08a4d003a38bc51d834104de3af42d082d30ff900760058a4d0dba1fb44cb895716ca19c41a382d720fe29fc00e8073150a1ccc5bf82ef041501ce1a382d71b5a20ec35e8d4500e602ac0f94073857a44aa00ec2d70fda265c1a3907f14fe36b40578a611a8a080c1be85f9161e086492180270b16197c4768072801729b400580b102b24be400e8a771476285451389ff0ce21b741cc82cb064e1fb44cb899513420a7c4ab8b6511b2) (q (ReplayFast.packedGroup 6 0xce017871f001e002c037821300c500be0058033005e020445d87ef132e2d245b2808b1476153402882088117020401780330016022c06a8683168a376c355806108e2119c0df81b7004e3c4c07a929b015a366c04f803119a60a4a045c00b068e022c01780810066035645d8084814f0d041698f4680c7011419f402f8066003c005868b00c600bc04088bb014e03540418a8501d2376c22a89e714761bb465440e9801e031a06ac00f00161f8406386ab036e12ea053c00f0fde265c5b2800b168a024e542934f042d0206007800b00de031a017c06300161a2c019800f01022d146ed86ab014a01842388467036e009c587877301ea3c4c94d809f029204f401785f7234e08d421640818066002c04988bb001e1fbc4ca8ac5133a260c4cb8b651692018c053804501aa192c0408a15149a29b45428e2f147627444ff87331b8a39ec18e87b3025e0b2c43583b91051035600780ae814f002c019809300c6025405340c783922a12053c8bb03f22852049c00f03a1018e005868b068e1764031808b9266376a031c00f008a00b60168a84809f1f8c4d94033801602d41ae87e305ae07c467080cd0066013c6ed8e990d55013e0078053008a011e6cb833e806f18f473840338066002c3f18846805b4d3c19f400f801e029c2a3800b005a011c04580370e3e013c45d801706de1fbc13d89970726018c0b68767018e146a031c00f0016011c02788bb0fde2654562802d0312018a027c0370e3e002c0458047001e00b497c8089009e024c0a5808300161acc2f78385118a070c83082cb1a06233c4d689a704de03ac46f8b850cfe1a046de8d2d0fda07fc7cb4093814e003c023808b001600dc044804f0e3e0e5404981a0809f1c7c3a2804e812717bc0e1809320c100de005808b00c2011c00780a7032a00dc45d87ef132e03540b68ddb08aa1dcc041823881ab003c005804701aa00de00580a7001e022c0ca8047011200dc07481538d06530a074c1a10bde070c2df914e806f029c2ea800b0112028c007808b032a011c01692f90a8e192c10a8683297e376c7069045004e11540db8109006e254c04182390bde0e1446281c304520e6416588cf061e0a3c074867f0d02054a11cc7ef132e2d245b28561257908a62f78385118a070c1cc82cb117e26b44d3827111ce1bd411441c3940a280a045c047014e070c38f808b044a08de45d814a844b151c2ea817f06c20054a0f84b709fa08920e1c047001e029c005871d0116034c45d81a18fde265c0b6cb651441035645d87ef132a2b1401680a70102018a069c5470baa0d8400a8d591186088c24580d528ca034a045c2110015011e00580a7001e011c045806f028f365c037804e812726b45368b8511e9022e3038d450329011e00580a70a8e171c6fa900700de003c01681fb0126022c37c89d11b2e4be44ff8a6d142a29345138a7f059619cc2d485530686011a06acaff233600d2045c5470b8e37d4803808b24e644aca28915b0625022e345900703ba06bc0d08239225500b600780a700161b6c016808b11761fbc4cb8b4916ca035434194c312a6020c10b871f1bb611540e140d5801e002c053802d011622ec3f7899716ca288405b87e30d161e1410b871f028e1c5a045c00b001e02dc16b87e3014e151c0f885d5069605d436f816d01160354a32848b208a381410acd97009f16fc19f402d816e0b5c3f18547009e005c0168ecf225615b4a28915b0fb21b143de40b783c60d24146404f80de0b5c02780b6830b1a0ca6194bf12a1003e00580a7001e02d4158883b02a222ec3f7899716922d940c280910d06530c41d81511bb611544a980830387158451d41858016029c00780b51076054445d87ef132e2d94104883b0f0a3414048c71f042d003e053800b001e0d1c3418215297e1e22007c83b001e054412786db112602446cb827b07260b5c1a386df049e1f8c32c82f911de3114472414b8fde02ee5b38216814f002c05380bb030a16943f7899716922d945eb871f053216943f7899716ca002c0a58a20830b02ec053826100161f842488189030a1a0c36a81c3011222ec4ff87ef132a2b145168a14830b28844d68b8501be1fba05dc0a7001601bc05d85a50fde265c5b28a151b1e029c05d800b00de052e10885a50fde28544cb8b650466002c51381ad20c102ee005806f04c2029c3f08189046e02240a580991b2e22f40c280ba84c3029c119800b04c209f42d287ef132e2d245b28bd70e3e0a545108299a23e376a14ac68b0f0a2df432687bb13360b0213ec261014e08cc00584911c4e062445d87ef132e2d945108bd70d062a9438f8f31135d09860538233001601bc12285a50fde265c5b280bf144103469278a14817f1f8c345878516fa2bb4702864d03ce122c8e19273094612742b740b780d60d2c36f8984814f002c05f80d1016e1fbc4cb80a7142a07e43418a4d14c20a9451d41f98fde265c53689ff147638bca7040a7817e002c06880b70fc212440c480850d063b145a2851f297e1b544008cbf161e0f0c3d787b1014d07164cb8b650411034616b824f11761fbc4cb8b65038a07e406880e083f3024412781c50bb60b5c1a386df0fc6365c105839306fe005c111829881230b5c1a386df0fc61a2c702914d02ea122c04888ee838b0b5c1a386df0922062428b82090d06) (ReplayFast.packedGroup 6 0x4c041d480a3016a0d44127825f13ba16943f5899716ca027c8e780e70411027e0648a3a81370ea416c8200806328c436e8a2e801703840378122800f002c01889b90062002c42c80310016001c4db40378826238437394de800f00c4003811302fe00dc0fa8007142a28ec04d8b4b149a1684069403785ae00c400381fb000900c60058031006e0232021c6e1236500de018800b08ee02c402180d705ae00c40058331006e033404d80758a6e123c2388170806f010c06b80ef006e001c04d8bd314ee293451d807522c6265c5a48b65013e17ca06bc2d70ae600849ad40438062002c0468031001611dc04d8007006e2f4c0588a4d14da28ec54285a1050900de018800b011a001c0a183bb225602ba018c00b006e010c003803100a622ec8de812100660dfc205834d03460aa45368285150900c600580e9006250d458784711bfa492206acc9b0fd500c604d81f5000e285402989d1008628ec2d78031149a034e058854b092a1fac4cb8b651692255c4ca832d14ee29b45428b7f0ce237140f08341238100c616b87e5100604640188534801f13542fb85f3001e0a4a021c2d70432010c04dc0af000f002c003809b136d029e9f880d31a8a089204dc0070016026c23b40a18f1614e43de409b8016001c01bc05311b5001e003800b006e02dc4dc4037800e002c01b824f011900de0f191710571001e0058007006e26da02cc0d71ab100de003800b1372001c0058859088e002c00389b90162001c01b825500b2026c1914059800e1fac4cb8b6501fe285201bc0070016162442c40078162002c0538477014e002c04680d500b200dc384808302ee029c41d800b06622fb401d861d13ba29dc50a89e7149a29b451d86710b421d7400380eb09be03d41ce839b014221a4497835305c625547ea40f58b4219c41058117135a269c4ac893111ae0d04735916d05c60c2a075c177161e0d7c03483a7060201c40d18dc1109e1a7a003c00b066216840bb883b17da187401d86bd0e3e0b2439f873d000e028427d892f1d2211e40b840078e12001c16b8b0f22660d7c4d58e3900d22cf4476830081ab029c01b800b011a17cc4a98b0f057a0552055c6350b0d029e053800b0156236a062c9c7067a27d2055c0b5014f11ac15f8059006e09d453b8a4d14da1b743878097866628ea02cc00b00b211dc02c803700162f4c046404d97a6005c02685bb029e079474e800709f62c3c1af80c52759016601b800b0662016446d83670cce025c0a683f5161e151417540979296199a02cc2bf006e20ec005833105ae1f9405588030a6900de075803700b2025c09185a513ba1fac4cb899f129e29844e688410c9e29dc5268a6d09d219c41be409780b200dc2d2846b14ee29845268a6d0ce227342a98c3f06b20df202cc037001601644f3834513a2071c50a85a514ee279c37287eb132e2d9475e89951692255c005834513a229b404b86711cd638bc51d922f014e0ba204bcb650202162c7f287d307262c3c476820b0e3e268c164405988d600dc2d28a7714da28545268671187e1b744cb899512ae2d245b28ebd03c2014c02c89d11c5e28ec91783410eb63daa02cc2d70bf2086201bc0eb01aa002c1988059006e025c0ac81c701c742e421d409793ba1fac4cb808d0146038c0008a3a811b27441a289e6806f016406a800b066200dc046812b03d102363f282d706d2265c5b28101011a18f4104878709aa0664149811b1a8902364778e39023239cc32c4037806e44d202cc2d70fca200c08c846b057e023402c89d114c203d404b80f282331f9460488ee81e714f43c387bc812f1c7c0798d2080b302341d7846b05ae1f9440189010b36025c01a853d13a2016453080f5841203ce4d68b8514ee426c53640598f0e016206ac0d501d7002c074c0b511b5035606a800b01d603a44e840eb868a16c44ed40e981c6037a06ac2d70b3a0ebc09c82190a8611bc25640d186b61da2005c00b016102ce41d8150815b32942ba81bd0b3211b445c806d200e08c417f40a9927e18b204fcf9b07260462040c61d149a38bca5040618fda265c5a482e7284e15a2017c7e115b9003ea3c85f08017002c074806f001e00bc04080a90ba6018404f40a980c203a4007802f001605fc45c809f0fdd0206030800b01d21a0c00787e109223b145ef80310a4e0edc507860e80c3002c074806f001e00bc0408061010602a42e9899716ca085c38f8ddb08aa08e42f788bf038502a6040800b01d201bc0308083005e32940bf8455117208e2030c00b01d21a0c007802f0fc2124476286d50f22471405480ad00c207ac0bd836f21ae02ba056c7e10d063294233929c8153002c074800f015202ba040c00b01d20294037800f005e02040c392f9015a174c0308997132a26845b28ac510be02cc06a871f01a1035600580e90d06376c355847108ce06dc0138f1301ea4a6c50a8071188502ce167878c815b00bc00580e9030e02040bf88b90165020605e8773010223f204fc99716ca0a6a045c7ef0fda032c2e28aa30b422902040c0890129014616b8349022633e48db88bb06323c8c8dc827a80670d24079402f805e1c7c007800b006601440408cbd043d0146019802f0e3e002c0288b450ea21d3c030935b046d0146019802f0e3e0144040c0b5046d0146007802f00161a2c38f85d900c5)))) (q (q (ReplayFast.packedGroup 6 0x1da4038827f01bd01c6038803b011201fa038c06306c2014c01d80d880c7018c038808f0022025e04b8a4c80c7032c038808f00a600ec03184c901d1018e0658071011e016403140cb82fe014c00382d903f6004401d80cb01be293451d8a27056a29da065c0df00a6001c16c81fb03ea01c404780110c9600ec5268a3b0b42458c06a8997133a2d244c189651ec6032c5368a2714ee36ec1cf83fd025e1eb2065c03b00e200445269163132e2d94161808f0b4203545a48f631342217c4ca8bbd12ae152c0038371063a29b45138a77021a19c45bf86b527ce0a2a038c01500e21252047c011011e00ec06580df144e29dc4ff8a3b056a2932065c08f011202e4003895f09be03ac06587230e760044041803b147626e4526916305ce168406940cb8022005405180cb026d03ae00380b912be17cc029408f83aa02e2044c17f0171016602c80528023001c16c80890ee6022400a801100e305fc0214011800e014c03880110076023c074ca99067d0046008808901c3001c16c87728023005404780110087010c0cb4011800e00ec02980710146023c54c82e70fda267442d825b01be1ce44ff80e1074221b4433801114ee317c4f340e18076289a06fc0151509023e0bf80898112023c05c8015092a00ec03f40d3932e23a402e40b9802a4d5a047c05300e2001a03fc9b7067d018e01d80151532018a034c5f91e5e24a4947405f8e3e06c4448405d81462d54088801f10da2464443865300b9014e00a80ae80431a4c4c54015802a02c200cc23305b21a140738f5d0352148448087110525005600a803b0146001c1b8817f03aa006454c80210baa151c029806913ce289c51d89ff14ee07342a686e5020e0b9c19f80c9132e26741d0871f0b4223a44b28a4d00be29fc7cf924b05ba1bc4392406982fe1a0c0a99045297e4084013806905b6003403f8785293901fe34194bf2042054c03f949c80bf00640bf82d90d0a02940f7807f297e3454a309179004e03c402f407f8e8a1a147ae80a51cf101ee4eb86e51461014e0108007002a00640ea817f0076014c0c284e1149a38bc53b89e7144e28ec4ff86e5020e1684360877102d629fc00483d500fe1b8a029c6330bee201c3e994bf2986009a010c01502fe00ec003801915320754051802114c228ec06f80b91c3500f64ed86e514ad0086119817f05b200843a2868500a6039c68a81a928ca16148bc4021846605fc01086870d12103c47d88f7293a07648104021a97e530c810802701ee01a416d949c803303bca5f895e802b02c401080150076028c0038371003200f454c807b14da16fc47a8a27147603244cb899d0a9a16845b288e912ca3d0c19f8289034e1cf41028a7709ce214c485867111360cec135843d026501ee00a803b007a2a6400c80210f3a001c035807b13ba533c4cb899d14da279c51389ff14ee255c5b2885b12ca19c47358c7509ce019428889790c063334947878103463f6a03dc06b002a00ec01e8a990042001c16c912b22b606540a3403d8032008400a80a3000e00f44ee805900e2293451d85a1019101c61a582d921661f9472e808f02de062a02ccfe50b1609b489540198042005401d8007003201c402c8a990fde265c5b285bf13ce289c51d89ff051201ec053c0e7013f17cc4a99021047635ca03dca6d16ca255c6cb8a7f1b2640ec339816506aa0a047a3405980e2001c00c8021002a00ec03d803d13ba1fac4cb899d132a255c5a48b6512ca2ef453689e7144e28ec7178a4d14ee0a246e286711cd6007c4388b2f1232232402c80e7020a18d40fb40598fd6265c4ab8a6d1cd619c44ce896512d6001c1b88d9714fe364c5f092091efa069402c4071800e006401085d5002a00ec04f8a9914da16fc4f388f5144e28ec4ff8997133a16844ab8b6512ca293414480890c6629dc27381cd0ce239ac23c82fd2716164c288886b00e2198c371409f800e0064010807b27d628ea010c01500761e74051800714da16fc4f388f5144e26e45308997133a267c1018b6511d2216c4a7809f003200842d28a4d139a3d0c3208553033a095c2818eca813f29841018a3b01be0bb47a182e7051208144348865123a0ffc34d81a51bfe32a2010c06b23d211bc104902106ca4a3c010811b1caa070201ec7e303e200f202cc22f04b100f60ba803187d6507200cc06b0b9e15bc79785f908ca009c94781b311f623da00ac0b1000e0b6401e81fb013e028c00a85d50a8e12dc22a8019147603249498059149900662a385d5002a12dc22a80a7088e001c16c81fb007600c40698ea91692265c00c403d813e00ec0518589007a29b451d80df136e02e4437409f813e02c206bd3ab12a5027e04f8361002a507c4a940d3814e001c16c81fb00620164081405381ce014a05ac1af05c9027e003803b0f3a028c2c4803d14da27fc51d8a2701be29844db886f132e26544cf8b4916ca2b144a782ed05123d0c40c82090e7a0814436839301ce223448e8041191e05cc13c83cb02b6152c2a88ed88033092c00c8a1c80a7090c72a869320421d244d1403d807616240a08255016e28ec19180a30fd6265c5a48b65149a29b471782ed065a1cfc13c8c511b8a21b401e904a8077001c16c83a900a62bc405a80af0076014e0298007013e02d612f80b4819b2d245b281d2813f02bc058800700a6) (q (ReplayFast.packedGroup 6 0x4416c899716ca085c0a785470b7645e401a821d0cda26c427a84230cb100b600888b10057003c51d401f803e00ac016404b8e9220e2015c007003e00ac000805d00221bf4a678a7700c6265c4ab88e905b20c14173871f0726171c895823b0a42067c1c7866f0d221a4c32f82b30f0e037402581a30e3215bc25c845504a21a840e540638002004437e94cf133e253c182831f14da2984338873d021d017616c85f901ce40846b9838b11da21cc17c831b13950106303802d0fca39fc0cd402b803e00ac016c00100220dbc37e800705b20c14173871f0726197c6958f7911da21ca015c00700560b643f28e7f10a2360c939929b001a066a015c5f901ce40846b9823b06f5007e0088001000e00546d5805307520b6400f84e11b0600a48bc8035060a1c7c4029273139626143ed88ed07561c6428a923e80530ea411e83e308c5007e0008011000e00546d583f706e2026c18282e70e3e075c536873d22ea04241b2802509e213ec81282c6802b0ea41ba88ed04b9003e2a6800706e21fac01d830d1952265c1d0839f16922d944748f6f042e13ac00f88531232226c1488437077d000600080150022003c0148893008d003e0008d97001e01fa014c001002a01040234001802a004400088930052004e00987ea8053003c00a80010dde1e7451d802d0022224c3f58997133a25944748b651692001c1b88a2701063dbc7cd8a7700560a241cf8561042e015c275832f0e82007c4298003060e09e448c889b0052143c02e402d802a003c008800111261fac4cb879d1476267c4a78995177a26744b28b651692001c06b8e2f14da29dc4e88a4d10b2289c530922f16aa1ecc7a18dc50eb619dc59784808003003c008800110b200b2009c99716ca024a000c5710dde003c00a80110f3a004c031925d132e26745a48b6511d2259451d854d1f36085c12d8065000200ec7b78ea90512015c27587410a4621b413c869908b6063448682cd06761afc4fa40659476004427740638026005400382d9069201043f5899716922d9451d8f6f1f3601548dc405d898604ca020c00706921f9474782d902de004429a88b080271e74003800f002a07d400882d901ce035c45887eb132e26544d0895716922d94562885f0026039451d8a6d14ee27445138a6113fe3d0c338938b05120c340b1886d10e20e4c02088d507161bdc1e580ec80270b641a487e502de24940fe8034801f005400880131126003c023c1c50fd5003e003805300220054009889314760fdc16c87eb132a2ef401d8031015e02ac4a9800f26da0eaa01dc7eb132e2d9401d82168063001c00888930752039c1c691cf0101004e00a8a3b0026011c008803113a216bc1554031800e48d46cb8015002200c494480c5042e26b44ac8963170a1a743f584550b3a077c458403186b60ea43f283df06ea04ec74790a12776091a009c007002600c402cc01100b1014e1f082410b8100c600a8a3b07ee004401884ef0077153400383710fd60c34654899704b613ac0664031800e026c9ab4013a072004c1ef93bf09f6185200ac031002a014a018c00705b2225c10c8031002a17e489585a503021faa018c015002200ec00a8011000e016406787e507be00c4106879e80b3236c19f4053802200ee42c833e806f039419f403187520f7c0da811e802b4d3c9ab8d9700220054018805310b100c60088007006200dc072401594ee00543f6899d12ca26545de803b00a6289c4cb895716ca365c377855d03ea00445268a6d13a216a42a9873f0e7a19c40328b2504de25e4124829f10da37e406040539b2e001c9d5871f00220b641d4835b057e0db410c80cf0fb6197c4d280c308d213340bc845309c233d48e78275008b04545d5403b9b2e00c40038d970fda267c4a793ab0022289c53689d10e7a0b9c1d082052256247453085b104c500de16c8349016a33143f288510d22197c1949109070100c600393ab05b20ea41ad836d04321f6c32f89a508d213349af40159b2e4d5c00393ab0bf20dea008c0b10076005400382d90022018c02e8071006200dc341932f0176196a01bc03100e2017402c80110076005401b80bb011500c602c806300a6005401d800705b20d2c0f887e3008a01ac0bd94670062048427c86a702e2027403a8cf504ed01c602e805900e2018c008803b002a028c00382d90e3e01ac05c8683265e021c354865b05ee11544cb81f30dda2f2c4eb406b80b2018c02980150076001c0f8804519fe257a022c34b01b2011202ec05900a6005400382d903f6075402240598076017404b80890666285c02c806b13d9025e02c805d00a600ec00382d903f603a2044c05900ba004401d8a1913de01ae19b833e80b301740088059012d017603180530076001c38f80df011202e438e8a990fda265c5b288e900d600ec54c8071002229342a9873b0e721c8c51d85a100ba3e6a035c06b225600940df928e81131c7c0318015000e07c43f1803124fe4d5c638895e80e301c4044908d01bd0226038803b01122a6419f80df0022014c37c8015007601c4044865b132e268442f8b651532001c031864b01461c7c39c873b144e279c93f8289054e17cc0d88853204204a407e88a5191e059c65b408f853e21da044c063197a001c03187e3006201c401d801500be29b405d88f480e3018c00382d906c2) (ReplayFast.packedGroup 6 0x3c94107404d90ea0b7419f40338022001c16c815707aa167c02684028007007c3f6899716ca003c0008019144e00444e8909714fe29dc2ae80650ae226744b288e91692001c1b88303006615347b7833f1f3e015c16e8a45113a2424001833b060d01361c98055129100ce3f282d9198a42d4343937711f64a6c1fc843b05e60ce200cc55d132e2d945a48011000e0b6405e801900573e6c1c9894900aa01947b740198e8a1a147ae8bb101ce029c00c8901052613c4810401f9476001c00080470056007c007879d002229dc4e889e714fe2934513818f0fda26744b28b190b5248244d0885f02c61e941a780330c4e023a019c99f129e2e141328c4e8057003c0008011000e00cc51d80470056005c1b7802522560eb2012c025037e408a023c1bd0cc20dcc3b3806d251d00ce51d8001000e086c1c181bb0022005c1d68000801f1fb44ca8bbd158a00040038d130066157400780130b5e011c0258a7713ce29fc52689ff1c5e073414e80088097001c1d480110eaa05a2023c3f70066000400985af008e0e4453080110002001c68980330aba1e741fb87ed001e004c2d7804b133e253c4ce89650d2e0dc419f82e704b629dc4f38a7f13fe07343d2924b266e45d4030877d086a057c190865680970d1c071400f8066001c1d483f70002003c02380e701361f748e784e0808f1fb44cb8b651692001c1b8854d1f36032419f8ea90f6600ee27591748067000400387ed1476004c01980370076063c020c995177a273452689d513fd00ee00380011a2628ec0198227024500de09584e1265a392403440338002001c6898a3b0022005c0e783ad005701cc000401f803e28ea010c00700a60ea4008825d068e0f7c8e781911f8e0c9200fc80b0001004e00889d0801f0044003880b1162224c01f811c800302c4008801311761fac4cb8b650412004400988bb0dde00ac008801311761fac4cb8b65042e007c0108011001e00cc1b786fd0002001c16c871f00be3f3407e82e707263de46a4823b05f60a4c092897c8067001c41b800080430044000801311761fac4cb8b65004100c600383a900221f8c1a38b78803f004400988bb0fd6265c5b282090022004c45d86ef0056004c00888bb0fd6265c5b28217000e000401b80310022003c00988bb0fd6265c5b2801f0066039416c871f00be3f3407e82e707263de46a4838b04760a4c0a48953099e135c8c6822a806f1a2c16c81af03ba4f92019c011000e0b641a487e3236e46f40a28fc707d6443493b8033052e0e4c0c9830080630044000801311761fac4cb8b6507ee28ec01d82090043001c0488992803f004400988bb0fd6265c5b28209003e004400988bb0dde00ac00080110129007e00087e10022004c007800705b235a41a481e31d1e05bc01a885d1b2e216402840138026007c6cb8011000e0084009801f1b2e00440204013803e365c00080110062011c01b8007112e44ac00940478022001c16c83490fc646dc8de814507d6443493992b105f60e4c06a80490b4900c600f8d97000200440038031006e0b641d4835b06da08642de82fb24e611a424b85a2806300043f0800f000e0b641a48e8f02de00d424c80ae803f000400880470062007c017c00705b200bc34580110fc6081c12181e7009e019c09382f1033d011e00380010022004c0188047106e00da023c2d90e1900c60079356802702bc007c0131b2e003c00880410026365c0078001002202dc01b401380221bbc01888bb0056004a022c3a105cd004e0098011000200c445d87eb132e2d94003868b0f0a131c0078953046606b410b4031800e0004007801300621a2c3c284c7225500c6119868b000e004405f81ab06de012a009c2110001003e008801311761fac4cb8b65001e082200acabf04464db2007c6ef0022004c45d87eb132a2ef40038a3b001e026c0184013800202cc00a80130b4a011a009c00100261fac4cb8b650261004e1228012805b001c1d4801105b2086415f8213014204fc9b6883b008a0e2a00ac00700020044345878501f600546d580f9098e036c402936d0fb601b41bb401384ce1692000c0131b2e0004008802d00831bf419f402d800e004c6cb80010022008600a801f9b560cfa009c0110dde2744009801f147616bc007401f8026004400f89d10002008437e8a27299e265c4ce89951342255c4c18bbd10be00b452685a90afa279c5368a7726ae2a141538e6b20b606e48c08f0f10d500b600f8021002601040024021803e00040088007002a36ac0634013803e00444e88021147616bc0094021803e008437c80048043001c00082d90752005402c85f90e3e3cbc01383ab04764db40108b3c803f007c016804d0022224c0008a3b13ce29b453b89d1011a29349518bcd1f9219c422e845b00b6015c4cb899d132a3f5c4ab885b12ca2ef434f8fdb1dd62c941028ab4809b001c073809f009a001c0738011005a00041d491cf157e36ac1e594cf132a27fc4f38a7713a2293456281cd047d00b600f86ef005a0194015405d8022042a016c00701ce027c016804d8002004437e94cf132e267c4a78b65003e1e7445889e714da29dc4e88a61144e10846c88163272a0a2432b85071d9500b6003809b003e1bbc000802d00ba0044a678331009a36aa02ec00707520004377801f013600b40ae883b00a6))) (q (ReplayFast.packedGroup 6 0x2dc0728084801f001c0058d69000a004445d801311b60212002c00f0016004400382d9016e039400980850b3a00142a38df5003244ac02482ff235a49cc0ee8b4e8033001c3019020800b002c00780b7002216940b0809905760012009c2110015003e016800b81620064000800b001e004c021844d037a007c00e854d0042008c4d6807c804700444938b851ede2ff496640218022001c3428d670dfe0f04947401d8016004c00f80190002010c0de844d001e0044003801d004217cc2fb9021251e0934a1a805524924b3422a8bc0804304b400c401f8002010c00c801100ba1b841da401d815e004e00e80130001003600880070d0a02943a294bf1a2a3d7435582c12042009c0db80f3001a146c01a8c8f07d60dba00ec01d003206f4007800b0022001c16c83f90042039417f8055003e15340328b54803f002c51d401d8032002c00f801d000e2ec40de800f00220b642a3802105fe51e49678c8f07da254c3cd89388043001c1d883b30749007e1fc8006803b004400588b1003206f4007800705b24b344cb8b4916ca28ec40c839305fe1a54242401389c629da007c0110016000400c80071a26010c00e801f007e224c03d854d001e0fdc1b887ef16aa265c009805b16922d9475488190076085a00fc00707520e5a00ec0190016012c00e8001000e344c03d8043001e0fdc008837111621fbc4cb8b4916ca206410b825b0e3e008400f8ea909d6074a00fc00707520b6400f82db05fe23ec0df949c803f001c1d4801105b251e400f8193175900863438d14803f001c16c805505ea15a422a876e803b000400c80071a26010c1d4868500a602940f78745297e518468a80270a3600a40068035157e1044079400b80320004005801d003e106c021401f8016007400c80010022001c02386fd10c225c40dd803d03b6007c03489cd18c6008a00fc06d1c921d9c5ba401d80320004008800705b21a142cc83b300da252410d8e850085002e00c80010022001c6898043037625c401e800b006e36ac0ed8041002500661918000800b16d400382d9000a4084013811b136a4b3c647846522ba0fca002c5b508de150c2b788f124e5000600080b0800700e40034001800a000c000801110b2003e00880071a26012c6d540058006000400880050dfa086c07240058006000400880071a260232001c019000a00443f68001000622e44cb8b491476003c19f4005803a289c3f6899716ca006451d82890006000400382d90ee638bc526800514fe00444e8899f112a22e434189a110be26545de8ac512d632f415289ff0066528403c8c5d1fba419c3168ef707a6250c49f87cd070e41bc16e843d0506083a00ec0030002001c16c8773000a00443f688b9133a216c4c1899716ca2d241b883f701a200c44e88a7f149a279c4ff8079003228ec1968c5d08f200745428d3505860e8c74983570ee225ca00eca3b000e0b643b98a4d0d060a940c28a608033000c0378000800b00443f68001000622e44cb8b4901c22934002806f14760ccc007cea90e3e08b2002c00100060384526801113a21fb44cf88951172268442f8995177a265c5b28007001e006400e8cbd144e00145428e2f13fe528414380330c960a24161807910d23f74054401d800e004416c802f003a0dbc012801f076601b44a4401f8bf2009a00ec0ad0e3e1c7200cc68317621d1405382330355003e00380f91325002616c80d10d06060c3a2878503da0b144c987150da6352c55682208007003c0048001000e0b6400184e11765000e00180af00121fb44cb8b6516920004008800705b2006400f801d005628ea00ec003015e0074000401f80062a140038001001202bc00c81b913fe29dc3f6899d10b6265c5b28b4906e20fdc68989e7003a073451d806506ae074a00cc68505b20f144a983b1047628a44f0400980061fb44ce8983132e2d945a4801100320024954801f149a0cb42a5927f015e2a148d18f19063a192c129812e803f0064008800925521fb44cb8b490aba000c4ca8bbd11d22d94000800706e21bbc00f8a7713a202bc5268e2f150a289c84b82c3050e21a444c891300423dbc5928ea907b60a42010c001000e17cc01083e907d61e3c01a4021a0420b6401040098006002400c80030fda26545de899d13060004008801f000a289c53b89d114762934542864b0df216a4592857d050e01140dc8ff910d646041344021991e0e2407b9390803f001c68980208033000405e800f8006002693f833e80071fb44d0885f133e22540008011001e007c2ae8003255200640268a7713a229fc5268e2f144e27fc0198008809b006400f801100064aa43f689970aba003c4d0885f133e22544ca8bbd133a25945b2800114ee274453f8a4d1c5e289c84b8b1900a20134775804e80a34824139836b13cd013e003801113a2000416c815700ee04d47ec8403126e317402a83930c4e11e446382db05fe29842a3819302e2119c47d401980021bbc00f801100064aa43f6899716921574007879d16ca001c4e88a27212e006405384151d51006600889d10fda268442f89971692000434b8a61245e058c19f84eb069e1d02001c01f0aba003c3f689a110be267c44a899d12ca265c4b58b650002004400c8a7713a2019453f8a270cf2425c00189ff16c60a04019804d0efa2d0c68f850b08fa) (q (ReplayFast.packedGroup 3 0x4c00280110035000e0018011000a00646d580130016003c45c814b0fde1c7c4cb8a3b1bb62d247554003801e002c0a98683297e009c0098011000a005c00382d90ee6000c07b85db0029002600c800f000a002c003800900190066007800b000e054c34182d9297e05d4810802707d60b7a009c00b00de003e00285bf000100160058011000e001445c8d13024206f438e8ca5259a115427e8997251e2d2402a800f01c205f2007c06f0015001600285fd0001001600380051a26002c38e8011024222e49668997169206f43ac928f00aa1a0c5828ca508aa011c2338f1311c605f2002c013001e004400580051176) (ReplayFast.packedGroup 0 0x20bc0588003000a0f1c000400380060024007800b0d0652fc00390210032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446676 : (runProg 6 (evenMask 217) (s2446676,get4 s2446676 0) p2446676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h58 h59 h63 h64 h90 h100 h105 h110 h116 h122 h125 h127
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u36 := (R u100 Z1799 100)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have good : Claims4 f s2446676 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3101 u122 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z962,Z4077,Z962,Z962⟩,(R Z1609 u64 64),(R u110 Z2365 110)⟩,⟨⟨(R Z495 u3 3),Z3403,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1127 7),Z4162,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1763,(R u57 Z2506 57)⟩,⟨⟨(R Z627 u69 69),Z3632,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u90 Z1321 90) u122 122),Z1958,Z2724⟩,⟨⟨(R Z791 u72 72),Z3828,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1457,(R Z2195 u59 59),(R Z2830 u63 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3199,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1001 u116 116),Z4097,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1629,Z2384⟩,⟨⟨(R Z526 u67 67),Z3469,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1174,(R u100 Z1829 100),(R Z2565 u58 58)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3696,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1365,(R u71 Z2000 71),Z2754⟩,⟨⟨Z840,Z3864,Z840,Z840⟩,Z1497,Z2226,Z2863⟩⟩,⟨⟨⟨(R u1 Z382 1),(R Z3314 u127 127),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1045,Z4125,Z1045,Z1045⟩,(R u1 Z1656 1),(R Z2429 u127 127)⟩,⟨⟨Z561,Z3517,Z561,Z561⟩,(R Z1210 u72 72),(R Z1874 u5 5),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z721 71),Z3752,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1393,(R u100 Z2048 100),Z2776⟩,⟨⟨(R Z894 u66 66),Z4022,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1522,(R u100 Z2257 100),(R Z2910 u116 116)⟩⟩,⟨⟨⟨(R u90 Z450 90),Z3341,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u70 Z1089 70),(R (R Z4146 u63 63) u127 127),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1716 u2 2) u36 36),Z2469⟩,⟨⟨Z584,Z3577,Z584,Z584⟩,(R u121 Z1257 121),(R u6 Z1909 6),Z2652⟩,⟨⟨Z755,Z3786,Z755,Z755⟩,(R u90 Z1415 90),(R (R Z2138 u46 46) u58 58),Z2796⟩,⟨⟨Z931,Z4043,Z931,Z931⟩,Z1562,(R Z2297 u46 46),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3111 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z4082,Z976,Z976⟩,(R Z1613 u64 64),(R u110 Z2369 110)⟩,⟨⟨Z504,Z3417,Z504,Z504⟩,⟨(R u71 Z1139 71),(R (R Z4166 u63 63) u127 127),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1774 100),(R u121 Z2523 121)⟩,⟨⟨Z633,Z3642,Z633,Z633⟩,Z1336,(R u7 Z1968 7),Z2730⟩,⟨⟨(R u1 Z800 1),Z3835,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1476 u125 125),Z2206,Z2836⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3301,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1013,Z4113,Z1013,Z1013⟩,Z1635,Z2393⟩,⟨⟨Z532,Z3483,Z532,Z532⟩,(R Z1184 u8 8),(R u100 Z1836 100),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z686,Z3712,Z686,Z686⟩,Z1371,Z2005,Z2758⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z3874,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,(R u90 Z1508 90),Z2233,(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3319,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1054 u69 69),Z4129,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1673 65),(R Z2434 u127 127)⟩,⟨⟨Z566,Z3524,Z566,Z566⟩,Z1216,Z1881,Z2638⟩,⟨⟨(R u71 Z729 71),Z3758,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u90 Z1403 90),(R Z2061 u72 72),Z2782⟩,⟨⟨Z903,Z4027,Z903,Z903⟩,Z1531,Z2261,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u90 Z459 90),Z3372,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u70 Z1097 70),Z4150,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,(R u110 Z2476 110)⟩,⟨⟨Z596,Z3591,Z596,Z596⟩,(R u90 Z1297 90),(R u6 Z1921 6),Z2660⟩,⟨⟨Z768,Z3801,Z768,Z768⟩,Z1419,(R (R Z2143 u46 46) u58 58),Z2802⟩,⟨⟨Z942,Z4063,Z942,Z942⟩,Z1571,(R u110 Z2304 110),Z3052⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R u57 Z3124 57),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z982,Z4086,Z982,Z982⟩,Z1618,(R u110 Z2376 110)⟩,⟨⟨Z512,Z3433,Z512,Z512⟩,(R u71 Z1148 71),(R u100 Z1780 100),(R u121 Z2531 121)⟩,⟨⟨(R u6 Z650 6),Z3651,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1346 u59 59),(R u7 Z1977 7),Z2742⟩,⟨⟨(R u65 Z821 65),Z3841,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1480 u125 125),(R Z2217 u105 105),Z2845⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3305,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z4117,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1639,(R Z2408 u63 63)⟩,⟨⟨Z552,Z3491,Z552,Z552⟩,Z1193,(R (R u100 Z1848 100) u116 116),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u7 Z695 7),Z3719,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1375,(R (R Z2033 u8 8) u36 36),Z2762⟩,⟨⟨Z875,Z3878,Z875,Z875⟩,(R u90 Z1512 90),Z2242,Z2889⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3325,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),Z4138,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1685 65),(R (R Z2458 u46 46) u64 64)⟩,⟨⟨Z574,Z3545,Z574,Z574⟩,(R u57 Z1234 57),Z1889,(R Z2642 u116 116)⟩,⟨⟨Z739,Z3763,Z739,Z739⟩,Z1407,(R u57 Z2074 57),Z2786⟩,⟨⟨Z913,(R (R Z4031 u63 63) u127 127),Z913,Z913⟩,Z1537,Z2265,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨Z474,Z3378,Z474,Z474⟩,⟨(R u70 Z1103 70),Z4154,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1731 100),(R u57 Z2490 57)⟩,⟨⟨Z609,Z3610,Z609,Z609⟩,(R u90 Z1306 90),(R u110 (R u70 Z1940 70) 110),Z2703⟩,⟨⟨Z777,Z3817,Z777,Z777⟩,Z1428,Z2170,Z2806⟩,⟨⟨(R Z949 u67 67),Z4069,(R Z949 u67 67),(R Z949 u67 67)⟩,(R Z1584 u127 127),(R u110 Z2356 110),(R (R Z3076 u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R (R Z3181 u46 46) u58 58) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z994,Z4092,Z994,Z994⟩,Z1624,(R u110 Z2380 110)⟩,⟨⟨(R Z521 u67 67),Z3441,(R Z521 u67 67),(R Z521 u67 67)⟩,(R u71 Z1155 71),Z1789,Z2547⟩,⟨⟨(R u70 Z667 70),Z3670,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1354,(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3860,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1485,Z2221,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3309,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z4121,Z1037,Z1037⟩,(R u1 Z1649 1),Z2413⟩,⟨⟨Z556,Z3501,Z556,Z556⟩,Z1200,Z1852,Z2613⟩,⟨⟨(R u7 Z706 7),Z3733,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1383,Z2040,Z2767⟩,⟨⟨(R u90 Z882 90),Z4017,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1517,Z2253,(R Z2906 u116 116)⟩⟩,⟨⟨⟨Z428,Z3333,Z428,Z428⟩,⟨(R u6 Z1076 6),Z4142,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,(R u110 Z2462 110)⟩,⟨⟨Z578,Z3559,Z578,Z578⟩,(R u121 (R u90 Z1249 90) 121),(R Z1900 u69 69),Z2646⟩,⟨⟨Z746,Z3778,Z746,Z746⟩,Z1411,(R u57 Z2081 57),Z2791⟩,⟨⟨Z925,Z4038,Z925,Z925⟩,Z1546,(R u100 Z2269 100),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z484,Z3385,Z484,Z484⟩,⟨(R u7 Z1116 7),Z4158,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,(R u57 Z2499 57)⟩,⟨⟨Z618,Z3616,Z618,Z618⟩,(R (R u90 Z1317 90) u122 122),(R u70 Z1947 70),Z2713⟩,⟨⟨(R Z786 u72 72),Z3824,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1450,(R Z2191 u59 59),Z2812⟩,⟨⟨Z954,Z4073,Z954,Z954⟩,Z1589,(R u110 Z2360 110),Z3088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3102 u116 116) u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z963,Z4079,Z963,Z963⟩,(R Z1610 u64 64),(R u110 Z2366 110)⟩,⟨⟨(R Z496 u3 3),Z3410,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u7 Z1129 7),Z4163,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1768 u3 3) u36 36),(R u121 Z2516 121)⟩,⟨⟨(R Z628 u69 69),Z3633,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1322,(R u7 Z1962 7),Z2725⟩,⟨⟨Z792,Z3829,Z792,Z792⟩,Z1466,(R Z2196 u59 59),(R Z2832 u63 63)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u110 Z3200 110),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1002 u116 116),Z4098,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1630,Z2386⟩,⟨⟨Z527,Z3471,Z527,Z527⟩,Z1176,(R u100 Z1830 100),(R Z2566 u58 58)⟩,⟨⟨(R u70 Z676 70),Z3707,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1368,(R u71 Z2002 71),Z2755⟩,⟨⟨Z845,Z3866,Z845,Z845⟩,(R Z1502 u26 26),Z2227,Z2865⟩⟩,⟨⟨⟨(R u1 Z383 1),(R Z3315 u127 127),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1048,Z4126,Z1048,Z1048⟩,(R u1 Z1659 1),(R Z2431 u127 127)⟩,⟨⟨Z562,Z3519,Z562,Z562⟩,(R Z1212 u72 72),(R Z1875 u5 5),(R Z2620 u59 59)⟩,⟨⟨(R u71 Z723 71),Z3753,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1394,(R u100 Z2049 100),Z2777⟩,⟨⟨Z898,Z4024,Z898,Z898⟩,Z1523,(R u100 Z2258 100),(R Z2911 u116 116)⟩⟩,⟨⟨⟨Z451,Z3351,Z451,Z451⟩,⟨(R u70 Z1091 70),Z4147,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1720 100),Z2470⟩,⟨⟨Z586,Z3578,Z586,Z586⟩,(R u121 Z1258 121),(R u6 Z1912 6),Z2654⟩,⟨⟨Z758,Z3787,Z758,Z758⟩,(R u90 Z1416 90),(R (R Z2140 u46 46) u58 58),Z2797⟩,⟨⟨Z933,Z4044,Z933,Z933⟩,Z1563,(R Z2298 u46 46),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z3112 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z4083,Z977,Z977⟩,Z1615,(R u110 Z2371 110)⟩,⟨⟨Z506,Z3420,Z506,Z506⟩,⟨(R u71 Z1142 71),(R (R Z4167 u63 63) u127 127),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1775 100),(R u121 Z2525 121)⟩,⟨⟨(R u6 Z638 6),Z3644,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1339,(R u7 Z1971 7),Z2733⟩,⟨⟨(R u1 Z804 1),Z3837,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1477 u125 125),Z2213,Z2838⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3302,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1019,Z4114,Z1019,Z1019⟩,Z1636,Z2395⟩,⟨⟨Z538,Z3486,Z538,Z538⟩,(R Z1186 u8 8),(R u100 Z1840 100),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u7 Z688 7),Z3713,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1372,Z2011,Z2759⟩,⟨⟨(R (R Z871 u2 2) u26 26),Z3875,(R (R Z871 u2 2) u26 26),(R (R Z871 u2 2) u26 26)⟩,Z1509,Z2235,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3320,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4130,Z1057,Z1057⟩,(R u65 Z1676 65),Z2435⟩,⟨⟨Z567,Z3531,Z567,Z567⟩,(R u57 Z1229 57),Z1883,Z2639⟩,⟨⟨(R u71 Z730 71),Z3759,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u90 Z1404 90),(R u57 Z2067 57),Z2783⟩,⟨⟨Z905,Z4028,Z905,Z905⟩,Z1534,Z2262,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u90 Z463 90),Z3373,(R u90 Z463 90),(R u90 Z463 90)⟩,⟨(R u70 Z1099 70),Z4151,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,Z2481⟩,⟨⟨Z599,Z3596,Z599,Z599⟩,(R u90 Z1300 90),(R u6 Z1924 6),Z2662⟩,⟨⟨Z771,Z3803,Z771,Z771⟩,Z1420,(R u110 Z2156 110),Z2803⟩,⟨⟨(R Z945 u67 67),Z4064,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1572,(R u110 Z2306 110),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3158,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z983,Z4088,Z983,Z983⟩,Z1620,(R u110 Z2377 110)⟩,⟨⟨Z513,Z3434,Z513,Z513⟩,(R u71 Z1150 71),Z1783,(R u121 Z2532 121)⟩,⟨⟨(R Z656 u46 46),Z3661,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1347 u59 59),(R u7 Z1978 7),Z2745⟩,⟨⟨(R u65 Z824 65),Z3854,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1481,(R Z2218 u105 105),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3306,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z4118,Z1032,Z1032⟩,Z1640,Z2409⟩,⟨⟨Z553,Z3495,Z553,Z553⟩,Z1194,(R (R u100 Z1849 100) u116 116),Z2594⟩,⟨⟨(R u7 Z701 7),Z3721,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1380,(R (R Z2034 u8 8) u36 36),Z2764⟩,⟨⟨(R u90 Z876 90),Z3879,(R u90 Z876 90),(R u90 Z876 90)⟩,(R u90 Z1513 90),Z2250,Z2900⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3327,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1071 6),(R (R Z4139 u63 63) u127 127),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1687 u105 105),(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z575,Z3546,Z575,Z575⟩,(R u57 Z1235 57),Z1890,(R Z2643 u116 116)⟩,⟨⟨Z742,Z3764,Z742,Z742⟩,Z1408,(R u57 Z2076 57),Z2787⟩,⟨⟨Z916,Z4033,Z916,Z916⟩,Z1539,(R u100 Z2266 100),(R u121 Z2936 121)⟩⟩,⟨⟨⟨Z477,Z3380,Z477,Z477⟩,⟨Z1105,Z4155,Z1105,Z1105⟩,(R u100 Z1733 100),(R u57 Z2493 57)⟩,⟨⟨Z612,Z3613,Z612,Z612⟩,(R u90 Z1307 90),(R u70 Z1941 70),Z2706⟩,⟨⟨Z778,Z3818,Z778,Z778⟩,Z1431,Z2172,Z2807⟩,⟨⟨(R Z950 u67 67),Z4070,(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1585 u127 127),(R u110 Z2357 110),(R (R Z3078 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R (R Z3183 u46 46) u58 58),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z998,Z4094,Z998,Z998⟩,Z1626,(R u110 Z2381 110)⟩,⟨⟨(R Z522 u67 67),Z3446,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u71 Z1156 71),(R Z1798 u67 67),Z2560⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3689,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1355,(R u71 Z1994 71),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3861,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1490,(R Z2222 u105 105),(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3310,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,(R (R Z4122 u63 63) u127 127),Z1039,Z1039⟩,(R u1 Z1650 1),Z2415⟩,⟨⟨Z557,Z3509,Z557,Z557⟩,Z1202,Z1860,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z714 71),Z3735,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1384,(R u100 Z2042 100),Z2768⟩,⟨⟨Z884,Z4018,Z884,Z884⟩,(R u90 Z1518 90),(R u100 Z2254 100),(R Z2907 u116 116)⟩⟩,⟨⟨⟨Z434,Z3335,Z434,Z434⟩,⟨(R u6 Z1077 6),Z4143,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1701,(R u110 Z2463 110)⟩,⟨⟨Z579,Z3572,Z579,Z579⟩,(R u121 (R u90 Z1251 90) 121),(R Z1901 u69 69),Z2648⟩,⟨⟨Z749,Z3780,Z749,Z749⟩,(R u90 Z1412 90),(R u57 Z2083 57),Z2792⟩,⟨⟨Z926,Z4040,Z926,Z926⟩,(R Z1558 u63 63),Z2272,(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z486,Z3386,Z486,Z486⟩,⟨(R u7 Z1118 7),Z4159,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1757,(R u57 Z2502 57)⟩,⟨⟨Z619,Z3619,Z619,Z619⟩,(R (R u90 Z1318 90) u122 122),(R u110 (R u70 Z1949 70) 110),Z2721⟩,⟨⟨(R Z787 u72 72),Z3825,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1451,Z2192,Z2813⟩,⟨⟨Z956,Z4074,Z956,Z956⟩,Z1595,(R u110 Z2361 110),Z3097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3104 u116 116) u122 122),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z973,Z4080,Z973,Z973⟩,(R Z1611 u64 64),(R u110 Z2367 110)⟩,⟨⟨Z501,Z3412,Z501,Z501⟩,⟨(R u7 Z1130 7),(R (R Z4164 u63 63) u127 127),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1769 u3 3) u36 36),(R u121 Z2519 121)⟩,⟨⟨(R Z630 u69 69),Z3635,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1325,(R u7 Z1965 7),Z2726⟩,⟨⟨(R u1 Z795 1),Z3830,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,Z2201,Z2833⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u110 Z3204 110),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1003 u116 116),Z4099,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1633,Z2387⟩,⟨⟨Z528,Z3472,Z528,Z528⟩,Z1178,(R u100 Z1832 100),Z2577⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3708,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1369,(R u71 Z2003 71),Z2756⟩,⟨⟨Z849,Z3868,Z849,Z849⟩,(R Z1506 u26 26),Z2229,Z2875⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3317,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1051 u69 69),Z4127,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1661,(R Z2432 u127 127)⟩,⟨⟨Z564,Z3521,Z564,Z564⟩,(R Z1213 u72 72),Z1879,Z2632⟩,⟨⟨(R u71 Z726 71),Z3756,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1395,Z2051,Z2780⟩,⟨⟨Z900,Z4025,Z900,Z900⟩,(R u90 Z1525 90),Z2259,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u90 Z453 90),Z3352,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u70 Z1093 70),Z4148,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1721 100),(R u110 Z2473 110)⟩,⟨⟨Z587,Z3579,Z587,Z587⟩,(R u121 Z1260 121),(R u6 Z1915 6),Z2656⟩,⟨⟨(R Z760 u8 8),Z3789,(R Z760 u8 8),(R Z760 u8 8)⟩,(R u90 Z1417 90),(R Z2141 u58 58),Z2800⟩,⟨⟨Z935,Z4045,Z935,Z935⟩,Z1565,(R Z2299 u46 46),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z3122 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z978,Z4084,Z978,Z978⟩,Z1616,(R u110 Z2372 110)⟩,⟨⟨Z507,Z3424,Z507,Z507⟩,(R u71 Z1144 71),(R u100 Z1777 100),(R u121 Z2528 121)⟩,⟨⟨(R u6 Z644 6),Z3645,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1344 u59 59),(R u7 Z1973 7),Z2736⟩,⟨⟨(R u1 Z806 1),Z3839,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1478 u125 125),Z2214,Z2839⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3303,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1022,Z4115,Z1022,Z1022⟩,Z1637,(R Z2406 u63 63)⟩,⟨⟨Z550,Z3488,Z550,Z550⟩,(R Z1187 u8 8),(R (R u100 Z1846 100) u116 116),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u7 Z691 7),Z3716,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1373,Z2019,Z2760⟩,⟨⟨Z872,Z3876,Z872,Z872⟩,Z1510,Z2236,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3321,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1060 6),(R (R Z4131 u63 63) u127 127),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1679 65),Z2444⟩,⟨⟨Z569,Z3534,Z569,Z569⟩,(R u57 Z1231 57),Z1884,Z2640⟩,⟨⟨(R u71 Z732 71),Z3760,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u90 Z1405 90),(R u57 Z2070 57),Z2784⟩,⟨⟨Z907,Z4029,Z907,Z907⟩,Z1535,(R u100 Z2263 100),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u90 Z466 90),Z3375,(R u90 Z466 90),(R u90 Z466 90)⟩,⟨(R u70 Z1100 70),(R (R Z4152 u63 63) u127 127),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,Z2486⟩,⟨⟨(R Z601 u5 5),Z3602,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u90 Z1301 90),(R u70 Z1935 70),Z2665⟩,⟨⟨Z772,Z3806,Z772,Z772⟩,Z1421,(R u110 Z2161 110),Z2804⟩,⟨⟨(R Z947 u67 67),Z4066,(R Z947 u67 67),(R Z947 u67 67)⟩,(R Z1582 u127 127),(R u110 Z2311 110),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R (R (R Z3179 u46 46) u58 58) u64 64),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z988,(R (R Z4089 u63 63) u127 127),Z988,Z988⟩,Z1622,(R u110 Z2378 110)⟩,⟨⟨Z516,Z3437,Z516,Z516⟩,(R u71 Z1152 71),Z1784,Z2537⟩,⟨⟨(R u70 Z661 70),Z3663,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1348 u59 59),(R u71 Z1988 71),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3858,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1483,(R Z2219 u105 105),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3307,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1034,Z4119,Z1034,Z1034⟩,(R u1 Z1644 1),Z2410⟩,⟨⟨Z554,Z3498,Z554,Z554⟩,Z1196,(R (R u100 Z1850 100) u116 116),Z2604⟩,⟨⟨(R u7 Z703 7),Z3722,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1381,(R u100 Z2038 100),Z2765⟩,⟨⟨Z878,Z3881,Z878,Z878⟩,(R u90 Z1514 90),(R u100 Z2251 100),Z2901⟩⟩,⟨⟨⟨Z421,Z3328,Z421,Z421⟩,⟨(R u6 Z1073 6),Z4140,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,(R Z2460 u64 64)⟩,⟨⟨Z576,Z3550,Z576,Z576⟩,(R Z1237 u26 26),Z1892,(R Z2644 u116 116)⟩,⟨⟨Z743,Z3775,Z743,Z743⟩,Z1409,(R u57 Z2078 57),Z2788⟩,⟨⟨(R Z919 u3 3),Z4035,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1540,(R u100 Z2267 100),(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z480,Z3382,Z480,Z480⟩,⟨Z1110,Z4156,Z1110,Z1110⟩,Z1736,(R u57 Z2496 57)⟩,⟨⟨Z613,Z3614,Z613,Z613⟩,(R u90 Z1309 90),(R u70 Z1944 70),Z2707⟩,⟨⟨Z781,Z3820,Z781,Z781⟩,Z1434,Z2179,Z2809⟩,⟨⟨Z951,Z4071,Z951,Z951⟩,(R Z1586 u127 127),(R u110 Z2358 110),Z3084⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R (R (R Z3184 u46 46) u58 58) u64 64),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z999 u116 116),Z4095,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1627,Z2382⟩,⟨⟨(R Z524 u67 67),Z3454,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1163,(R u100 Z1826 100),(R Z2562 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3690,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1356,(R u71 Z1997 71),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z835 65),Z3862,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1491,Z2223,Z2859⟩⟩,⟨⟨⟨(R u1 Z376 1),(R Z3311 u127 127),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1041,Z4123,Z1041,Z1041⟩,(R u1 Z1653 1),Z2419⟩,⟨⟨Z558,Z3510,Z558,Z558⟩,Z1204,Z1866,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z717 71),Z3739,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1385,(R u100 Z2043 100),Z2770⟩,⟨⟨(R u90 Z886 90),Z4019,(R u90 Z886 90),(R u90 Z886 90)⟩,(R u90 Z1519 90),Z2255,(R Z2908 u116 116)⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3337,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,⟨Z1079,Z4144,Z1079,Z1079⟩,Z1710,(R u110 Z2464 110)⟩,⟨⟨Z580,Z3574,Z580,Z580⟩,(R u121 (R u90 Z1252 90) 121),(R Z1902 u69 69),Z2649⟩,⟨⟨Z751,Z3782,Z751,Z751⟩,(R u90 Z1413 90),Z2117,Z2793⟩,⟨⟨Z928,Z4041,Z928,Z928⟩,(R Z1560 u63 63),Z2276,(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z490,Z3388,Z490,Z490⟩,⟨(R u7 Z1120 7),Z4160,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1758,(R u57 Z2503 57)⟩,⟨⟨Z622,Z3620,Z622,Z622⟩,(R (R u90 Z1319 90) u122 122),(R u70 Z1950 70),Z2722⟩,⟨⟨(R Z789 u72 72),Z3826,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1452,(R Z2193 u59 59),Z2818⟩,⟨⟨Z957,Z4075,Z957,Z957⟩,Z1598,(R u110 Z2362 110),(R (R Z3099 u116 116) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3110 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z4081,Z975,Z975⟩,(R Z1612 u64 64),(R u110 Z2368 110)⟩,⟨⟨Z503,Z3415,Z503,Z503⟩,⟨Z1132,Z4165,Z1132,Z1132⟩,(R u100 Z1773 100),(R u121 Z2522 121)⟩,⟨⟨(R Z631 u69 69),Z3641,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1334,(R u7 Z1967 7),Z2729⟩,⟨⟨(R u1 Z798 1),Z3833,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1471,Z2203,Z2835⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z3206 u122 122) u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1004,(R (R Z4101 u63 63) u127 127),Z1004,Z1004⟩,Z1634,Z2389⟩,⟨⟨Z529,Z3479,Z529,Z529⟩,Z1181,(R u100 Z1834 100),Z2586⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3710,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1370,(R u71 Z2004 71),Z2757⟩,⟨⟨Z858,Z3873,Z858,Z858⟩,(R Z1507 u26 26),Z2230,(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z391,Z3318,Z391,Z391⟩,⟨(R Z1053 u69 69),Z4128,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),(R Z2433 u127 127)⟩,⟨⟨Z565,Z3522,Z565,Z565⟩,(R Z1214 u72 72),Z1880,Z2637⟩,⟨⟨(R u71 Z727 71),Z3757,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u90 Z1402 90),(R u100 Z2054 100),Z2781⟩,⟨⟨Z902,Z4026,Z902,Z902⟩,(R u90 Z1526 90),(R u100 Z2260 100),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u90 Z457 90),Z3353,(R u90 Z457 90),(R u90 Z457 90)⟩,⟨(R u70 Z1095 70),Z4149,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1722 100),(R u110 Z2475 110)⟩,⟨⟨Z590,Z3589,Z590,Z590⟩,(R u121 Z1261 121),(R u6 Z1918 6),Z2658⟩,⟨⟨(R Z761 u8 8),Z3791,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1418,(R (R Z2142 u46 46) u58 58),Z2801⟩,⟨⟨Z939,(R (R Z4047 u63 63) u127 127),Z939,Z939⟩,Z1566,(R Z2301 u46 46),(R Z3050 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z3123 57),Z141,Z141⟩,⟨Z980,Z4085,Z980,Z980⟩,Z1617,(R u110 Z2374 110)⟩,⟨⟨Z510,Z3427,Z510,Z510⟩,(R u71 Z1146 71),(R u100 Z1778 100),(R u121 Z2529 121)⟩,⟨⟨(R u6 Z647 6),Z3649,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1345 u59 59),(R u7 Z1976 7),Z2739⟩,⟨⟨Z814,Z3840,Z814,Z814⟩,(R Z1479 u125 125),Z2216,Z2844⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3304,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z4116,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1638,(R Z2407 u63 63)⟩,⟨⟨Z551,Z3489,Z551,Z551⟩,Z1191,(R u100 Z1847 100),(R Z2592 u122 122)⟩,⟨⟨(R u7 Z694 7),Z3718,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1374,Z2025,Z2761⟩,⟨⟨(R u90 Z873 90),Z3877,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1511,Z2239,Z2887⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3323,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1063 6),Z4137,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1682 65),(R (R Z2456 u46 46) u64 64)⟩,⟨⟨Z570,Z3539,Z570,Z570⟩,(R u57 Z1232 57),Z1886,(R Z2641 u116 116)⟩,⟨⟨Z735,Z3762,Z735,Z735⟩,Z1406,(R u57 Z2072 57),Z2785⟩,⟨⟨Z911,Z4030,Z911,Z911⟩,Z1536,(R u100 Z2264 100),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3376,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u70 Z1102 70),Z4153,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1730 100),Z2488⟩,⟨⟨(R Z602 u5 5),Z3603,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u90 Z1303 90),(R u70 Z1938 70),Z2700⟩,⟨⟨Z775,Z3810,Z775,Z775⟩,Z1426,(R (R Z2167 u105 105) u122 122),Z2805⟩,⟨⟨(R Z948 u67 67),Z4067,(R Z948 u67 67),(R Z948 u67 67)⟩,(R Z1583 u127 127),(R (R Z2328 u105 105) u125 125),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3180 u58 58) u64 64),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z989,Z4091,Z989,Z989⟩,Z1623,(R u110 Z2379 110)⟩,⟨⟨Z519,Z3439,Z519,Z519⟩,(R u71 Z1153 71),Z1786,Z2541⟩,⟨⟨(R u70 Z664 70),Z3665,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1353,(R u71 Z1991 71),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3859,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1484,(R Z2220 u105 105),(R Z2856 u127 127)⟩⟩,⟨⟨⟨Z368,Z3308,Z368,Z368⟩,⟨Z1035,Z4120,Z1035,Z1035⟩,(R u1 Z1647 1),Z2412⟩,⟨⟨Z555,Z3500,Z555,Z555⟩,Z1198,(R (R u100 Z1851 100) u116 116),Z2606⟩,⟨⟨(R u7 Z704 7),Z3724,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1382,Z2039,Z2766⟩,⟨⟨(R u90 Z880 90),Z4015,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1516,Z2252,Z2905⟩⟩,⟨⟨⟨Z425,Z3331,Z425,Z425⟩,⟨(R u6 Z1074 6),Z4141,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1698,(R (R Z2461 u46 46) u64 64)⟩,⟨⟨Z577,Z3557,Z577,Z577⟩,(R u121 (R u90 Z1246 90) 121),Z1895,(R Z2645 u116 116)⟩,⟨⟨Z745,Z3776,Z745,Z745⟩,Z1410,(R u57 Z2080 57),Z2790⟩,⟨⟨(R Z921 u3 3),Z4037,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1545,Z2268,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z481,Z3384,Z481,Z481⟩,⟨(R u7 Z1113 7),(R (R Z4157 u63 63) u127 127),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1744 u66 66),(R u57 Z2497 57)⟩,⟨⟨Z616,Z3615,Z616,Z616⟩,(R u90 Z1312 90),(R u110 (R u70 Z1946 70) 110),Z2712⟩,⟨⟨Z784,Z3823,Z784,Z784⟩,Z1442,Z2185,Z2810⟩,⟨⟨Z952,Z4072,Z952,Z952⟩,Z1587,(R u110 Z2359 110),Z3085⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u110 Z3198 110),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1000 u116 116),Z4096,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1628,Z2383⟩,⟨⟨(R Z525 u67 67),Z3456,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1172,(R u100 Z1827 100),(R Z2563 u58 58)⟩,⟨⟨(R u70 Z673 70),Z3691,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1360,(R u71 Z1999 71),Z2753⟩,⟨⟨(R u65 Z837 65),Z3863,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1496,Z2224,Z2862⟩⟩,⟨⟨⟨(R u1 Z379 1),(R Z3313 u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z4124,Z1043,Z1043⟩,(R u1 Z1655 1),Z2421⟩,⟨⟨Z560,Z3512,Z560,Z560⟩,Z1207,Z1869,(R Z2618 u59 59)⟩,⟨⟨(R u71 Z720 71),Z3750,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1392,Z2045,Z2771⟩,⟨⟨(R u90 Z889 90),Z4021,(R u90 Z889 90),(R u90 Z889 90)⟩,(R u90 Z1520 90),Z2256,Z2909⟩⟩,⟨⟨⟨Z448,Z3339,Z448,Z448⟩,⟨(R u70 Z1086 70),Z4145,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1715 u2 2) u36 36),Z2466⟩,⟨⟨Z583,Z3575,Z583,Z583⟩,(R u121 Z1255 121),Z1905,Z2651⟩,⟨⟨Z752,Z3784,Z752,Z752⟩,(R u90 Z1414 90),Z2126,Z2794⟩,⟨⟨Z929,Z4042,Z929,Z929⟩,Z1561,Z2289,(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z493,Z3390,Z493,Z493⟩,⟨(R u7 Z1122 7),(R (R Z4161 u63 63) u127 127),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1760,(R u57 Z2505 57)⟩,⟨⟨Z625,Z3625,Z625,Z625⟩,(R (R u90 Z1320 90) u122 122),(R u110 (R u70 Z1951 70) 110),Z2723⟩,⟨⟨(R Z790 u72 72),Z3827,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1456,(R Z2194 u59 59),Z2819⟩,⟨⟨Z958,(R (R Z4076 u63 63) u127 127),Z958,Z958⟩,Z1601,(R u110 Z2363 110),(R (R Z3100 u116 116) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446676 ok2446676)
