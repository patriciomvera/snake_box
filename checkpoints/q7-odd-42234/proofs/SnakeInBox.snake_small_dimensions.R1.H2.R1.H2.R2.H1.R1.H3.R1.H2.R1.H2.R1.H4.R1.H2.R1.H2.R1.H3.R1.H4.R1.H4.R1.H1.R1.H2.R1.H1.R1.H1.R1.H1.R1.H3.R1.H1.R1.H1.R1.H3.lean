import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2441008 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3293455) (lf 286739) (lf 286739)) (node (lf 129204361715875) (lf 123159664394326) (lf 129204361715875) (lf 129204361715875)) (lf 128107668906181) (lf 6913040483)) (node (node (lf 954862087250813074) (lf 3227973) (lf 954862087250813074) (lf 954862087250813074)) (lf 3959840787) (lf 16040730831) (lf 16712016103)) (node (node (lf 12684894365) (lf 3178857) (lf 12684894365) (lf 12684894365)) (lf 33539064504365) (lf 123709622493337) (lf 61030076833871)) (node (node (lf 55528357437477) (lf 119858042454056) (lf 55528357437477) (lf 55528357437477)) (lf 46734412128323) (lf 9298167940976811344076) (lf 208915598639164))) (node (node (node (lf 630813) (lf 3195163) (lf 630813) (lf 630813)) (node (lf 90673421238059478307651620) (lf 128657893703776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12175328519692063703115) (lf 59930162274341)) (node (node (lf 10330428900450345598996) (lf 3293515) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 103366442524836) (lf 15101206735) (lf 9150634525732254580904)) (node (node (lf 6375858207) (lf 3473779) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 1558296054712582170) (lf 17114718383)) (node (node (lf 1026919682631049378) (lf 126455917625396) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 125907840344261) (lf 52232909938719) (lf 1720444884026638398))) (node (node (node (lf 1543675923) (lf 3309867) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 138555109113976) (lf 7449485359) (lf 7449485359)) (lf 7315497035) (lf 61029942616135)) (node (node (lf 50031738740763) (lf 3424599) (lf 50031738740763) (lf 50031738740763)) (lf 101716973658265) (lf 51132995510293) (lf 1071986469458493610)) (node (node (lf 6509830175) (lf 3441021) (lf 6509830175) (lf 6509830175)) (lf 140200551866543) (lf 53332555816989) (lf 15906709713)) (node (node (lf 22542605918217) (lf 2080894) (lf 22542605918217) (lf 22542605918217)) (lf 12027664488512367419458) (lf 140202699612367) (lf 141304224751841))) (node (node (node (lf 46732801122323) (lf 3506485) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 15906480325) (lf 1908841)) (node (node (lf 1286173) (lf 3440993) (lf 1286173) (lf 1286173)) (lf 11584825526706189451290) (lf 188022797295638) (lf 15906726061)) (node (node (lf 3422855203) (lf 116558433779736) (lf 3422855203) (lf 3422855203)) (lf 4765294659) (lf 123709890978005) (lf 206716307046456)) (node (node (lf 8560081976655523119240) (lf 125357748158536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 57729796874311) (lf 1585320401323032608) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3227925) (lf 1335443) (lf 1335443)) (node (lf 1053937981860438178) (lf 136353804124246) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8560262142083443769540) (lf 7181492323)) (node (node (lf 47830836387863) (lf 3227975) (lf 47830836387863) (lf 47830836387863)) (lf 33538661834773) (lf 14966972615) (lf 136904835915945)) (node (node (lf 14832607389) (lf 3539307) (lf 14832607389) (lf 14832607389)) (lf 68723570860061) (lf 136904298930377) (lf 69826438291535)) (node (node (lf 95119098552483) (lf 128654135607336) (lf 95119098552483) (lf 95119098552483)) (lf 55530505183301) (lf 1826911) (lf 139104127525053))) (node (node (node (lf 1679517) (lf 3211553) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 126459138850916) (lf 15906218155) (lf 15906218155)) (lf 129206375243971) (lf 13134568224772871192612)) (node (node (lf 119309428007063) (lf 3211601) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163456660) (lf 1008921229322191048) (lf 59930565173323)) (node (node (lf 14966595743) (lf 3375481) (lf 14966595743) (lf 14966595743)) (lf 1135011022429913260) (lf 14832853195) (lf 140203773485263)) (node (node (lf 56628003282983) (lf 139650057355316) (lf 56628003282983) (lf 56628003282983)) (lf 1026932878649893058) (lf 69825364418591) (lf 140754603065566))) (node (node (node (lf 3422740499) (lf 3506479) (lf 3422740499) (lf 3422740499)) (lf 4228243495) (lf 6241755205) (lf 13208337187768711561254)) (node (node (lf 87421711769747) (lf 3359067) (lf 87421711769747) (lf 87421711769747)) (lf 101716906541208) (lf 1531274456545656852) (lf 68726792478821)) (node (node (lf 10625756950164884652056) (lf 3359103) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 139650796044446) (lf 68725718605901) (lf 17248886961)) (node (node (lf 89464347826477860678582280) (lf 119859250413626) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 127007486189767) (lf 9371954918371161194702) (lf 3162371))) (node (node (node (lf 46732801187861) (lf 3440955) (lf 46732801187861) (lf 46732801187861)) (lf 26941189365801) (lf 5436465223) (lf 66527500755017)) (node (node (lf 6241361947) (lf 3309923) (lf 6241361947) (lf 6241361947)) (lf 103916399583387) (lf 122610110881991) (lf 139104127639757)) (node (node (lf 3422904355) (lf 125354526933016) (lf 3422904355) (lf 3422904355)) (lf 6644359235) (lf 121510733455565) (lf 141303956185305)) (node (node (lf 1400875) (lf 138551887888456) (lf 1400875) (lf 1400875)) (lf 12101532526851584983048) (lf 141302345490641) (lf 3211529)))) (node (node (node (node (lf 40134926082057) (lf 3162391) (lf 40134926082057) (lf 40134926082057)) (node (lf 3020251173) (lf 125358956118106) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443769480) (lf 7181459491)) (node (node (lf 118208171532435) (lf 3424585) (lf 118208171532435) (lf 118208171532435)) (lf 11363464596172608782356) (lf 1712209) (lf 15638241449)) (node (node (lf 2214846487) (lf 3342701) (lf 2214846487) (lf 2214846487)) (lf 8389107757) (lf 9150593986187843240136) (lf 16040943847)) (node (node (lf 125905692565667) (lf 1474612) (lf 125905692565667) (lf 125905692565667)) (lf 11953940561512800755778) (lf 53332690034719) (lf 139104060407996))) (node (node (node (lf 647199) (lf 3309861) (lf 647199) (lf 647199)) (node (lf 12684992677) (lf 139653278580836) (lf 12684992677) (lf 12684992677)) (lf 129207314800843) (lf 128108474179749)) (node (node (lf 6789122479188201341064) (lf 3375445) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8120639541) (lf 1745043) (lf 13355938164705535475786)) (node (node (lf 12819095703) (lf 3473785) (lf 12819095703) (lf 12819095703)) (lf 1564735) (lf 14967070875) (lf 9372022478413690945710)) (node (node (lf 127005338443943) (lf 1753174) (lf 127005338443943) (lf 127005338443943)) (lf 1630279) (lf 140202833862875) (lf 140203706269886))) (node (node (node (lf 1220755) (lf 3309873) (lf 1220755) (lf 1220755)) (lf 11879702699) (lf 14027432139) (lf 128108608413863)) (node (node (lf 120409073885339) (lf 3178845) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399019) (lf 14832803989) (lf 68726792478765)) (node (node (lf 123705863938201) (lf 3473791) (lf 123705863938201) (lf 123705863938201)) (lf 4228325409) (lf 53332555767837) (lf 1071986469257216176)) (node (node (lf 101716705222823) (lf 128655343566906) (lf 101716705222823) (lf 101716705222823)) (lf 127008023044291) (lf 9371950412022486253726) (lf 3227907))) (node (node (node (lf 99516071190675) (lf 3440961) (lf 99516071190675) (lf 99516071190675)) (lf 11879702701) (lf 6375989323) (lf 66527500738601)) (node (node (lf 4093878293) (lf 3457381) (lf 4093878293) (lf 4093878293)) (lf 104466222637210) (lf 136903762043093) (lf 15906676909)) (node (node (lf 11476967587) (lf 138548666662936) (lf 11476967587) (lf 11476967587)) (lf 13624713411) (lf 139103053766813) (lf 140754200363192)) (node (node (lf 10994520702001000833058) (lf 123159530176596) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119310502125765) (lf 123709622460577) (lf 3244301)))) (node (node (node (node (lf 11275534473) (lf 3424537) (lf 11275534473) (lf 11275534473)) (node (lf 7315267629) (lf 138553095848026) (lf 7315267629) (lf 7315267629)) (lf 58829979639883) (lf 59930162520133)) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (lf 103916265447589) (lf 1513262256791076940) (lf 16712016073)) (node (node (lf 4228112411) (lf 3482023) (lf 4228112411) (lf 4228112411)) (lf 103916399665325) (lf 1794139) (lf 17114718439)) (node (node (lf 125906229469349) (lf 117659824472116) (lf 125906229469349) (lf 125906229469349)) (lf 125907571876035) (lf 69825498701903) (lf 210015244632158))) (node (node (node (lf 1695903) (lf 3162411) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 139653412798566) (lf 1433647) (lf 1433647)) (lf 1053962173398212802) (lf 129757741613220)) (node (node (lf 7969822190145161576584) (lf 3490133) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825541145) (lf 1794243) (lf 131407546245323)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 1810525) (lf 16040960177)) (node (node (lf 126455515512999) (lf 1884262) (lf 126455515512999) (lf 126455515512999)) (lf 56630151028807) (lf 123710025162911) (lf 17249067257))) (node (node (node (lf 1220629) (lf 3375413) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 14027432133) (lf 1071984270166769830)) (node (node (lf 120409073868947) (lf 3318163) (lf 120409073868947) (lf 120409073868947)) (lf 32439015923739) (lf 121510330671253) (lf 13429788191944845393964)) (node (node (lf 123156108116120) (lf 98966247473176) (lf 123156108116120) (lf 123156108116120)) (lf 1441185969646010416) (lf 68725718556701) (lf 811059)) (node (node (lf 128105521160357) (lf 116561655005256) (lf 128105521160357) (lf 128105521160357)) (lf 1035945575462789314) (lf 1585320401457348688) (lf 3350935))) (node (node (node (lf 117108525703317) (lf 3457347) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 7449862223) (lf 15638257893)) (node (node (lf 10537361557) (lf 3408231) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 136903762043081) (lf 139104127590573)) (node (node (lf 29139809902627) (lf 102265856147496) (lf 29139809902627) (lf 29139809902627)) (lf 1663171) (lf 139103322218701) (lf 2072701)) (node (node (lf 102815948431523) (lf 136353669906516) (lf 102815948431523) (lf 102815948431523)) (lf 128107132035271) (lf 9445746397716005191840) (lf 3162383))))) (node (node (node (node (node (lf 548883) (lf 3326223) (lf 548883) (lf 548883)) (node (lf 129205167055019) (lf 125358687682646) (lf 129205167055019) (lf 129205167055019)) (lf 128106595131529) (lf 7181475939)) (node (node (lf 954862087519248530) (lf 3342661) (lf 954862087519248530) (lf 954862087519248530)) (lf 11289668610479358230546) (lf 13893198023) (lf 15638257865)) (node (node (lf 14832378013) (lf 3359083) (lf 14832378013) (lf 14832378013)) (lf 33539064504349) (lf 136903762026697) (lf 61030076833839)) (node (node (lf 55528894308389) (lf 123156577386536) (lf 55528894308389) (lf 55528894308389)) (lf 55530505150531) (lf 8265136760400524181660) (lf 1711436585126035516))) (node (node (node (lf 630829) (lf 3244315) (lf 630829) (lf 630829)) (node (lf 11879686315) (lf 136354475212896) (lf 11879686315) (lf 11879686315)) (lf 120410416455883) (lf 13134568226422340206660)) (node (node (lf 10330428896601853558792) (lf 3342667) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103366442524820) (lf 14027432137) (lf 1925227)) (node (node (lf 10805829787) (lf 3506547) (lf 10805829787) (lf 10805829787)) (lf 139100905971885) (lf 1558297154224209946) (lf 140203773485287)) (node (node (lf 1026919682631073957) (lf 128654940913716) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 125908377215173) (lf 69825364451407) (lf 1720444884026638398))) (node (node (node (lf 1812111379) (lf 3326251) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 139654620758136) (lf 3154468903) (lf 3154468903)) (lf 5436448837) (lf 61029808365639)) (node (node (lf 50031738707987) (lf 3473751) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 186923151433796) (lf 129758144315562)) (node (node (lf 2214830105) (lf 3473789) (lf 2214830105) (lf 2214830105)) (lf 140200551866527) (lf 51133398294605) (lf 17248919761)) (node (node (lf 57727649128487) (lf 109963645616186) (lf 57727649128487) (lf 57727649128487)) (lf 12027736546106405347394) (lf 140202699612319) (lf 17249050849))) (node (node (node (lf 29139004497941) (lf 3522869) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 15906611405) (lf 66527500755045)) (node (node (lf 2214830107) (lf 3490145) (lf 2214830107) (lf 2214830107)) (lf 11584834533905444192282) (lf 188022327394326) (lf 139104127639781)) (node (node (lf 6644080675) (lf 117657945423896) (lf 6644080675) (lf 6644080675)) (lf 5033730115) (lf 123709890977997) (lf 25233924152)) (node (node (lf 8560118005452542083208) (lf 126457259802696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535120453641) (lf 141302345490653) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 1053944579064430763) (lf 138552827412566) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7969930299079227113608) (lf 6913024067)) (node (node (lf 1252017190694215698) (lf 3342663) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 29140480991253) (lf 16040714439) (lf 128108608430249)) (node (node (lf 8117414157133615939732) (lf 3178861) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4094074925) (lf 123709622395033) (lf 69826438291503)) (node (node (lf 99517145063587) (lf 136350717116456) (lf 99517145063587) (lf 99517145063587)) (lf 55531042054213) (lf 53332690034775) (lf 140754468831452))) (node (node (node (lf 1679533) (lf 3277089) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 128658162139236) (lf 11879686309) (lf 11879686309)) (lf 129207314784459) (lf 13134568226422339960868)) (node (node (lf 119307817394325) (lf 3244369) (lf 119307817394325) (lf 119307817394325)) (lf 1515577) (lf 1761493) (lf 59930565173291)) (node (node (lf 10671579287) (lf 3408249) (lf 10671579287) (lf 10671579287)) (lf 1135011022429913244) (lf 14832853147) (lf 140203773485231)) (node (node (lf 1324083581899038754) (lf 1523770) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1026937276696404162) (lf 105784551419033653416149022) (lf 140754603065534))) (node (node (node (lf 3422773267) (lf 3178801) (lf 3422773267) (lf 3422773267)) (lf 7449468967) (lf 7315497029) (lf 13208364209916567142438)) (node (node (lf 102815008792731) (lf 3391835) (lf 102815008792731) (lf 102815008792731)) (lf 136351858458792) (lf 1531274456545656852) (lf 59930565189709)) (node (node (lf 88521357631641) (lf 3383707) (lf 88521357631641) (lf 88521357631641)) (lf 139650795946142) (lf 68725718605853) (lf 15638077617)) (node (node (lf 89464347826477860678565896) (lf 123157785346106) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127008023060679) (lf 8265145767599913156766) (lf 3187075))) (node (node (node (lf 10182836931263069331474) (lf 3522875) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3288719401) (lf 6376005711) (lf 66527500754985)) (node (node (lf 2214830101) (lf 3375461) (lf 2214830101) (lf 2214830101)) (lf 105015911211163) (lf 122609976533143) (lf 139104127639725)) (node (node (lf 6644129827) (lf 126454038577176) (lf 6644129827) (lf 6644129827)) (lf 6644392003) (lf 139103053766869) (lf 141303956054201)) (node (node (lf 58827831877675) (lf 139651399532616) (lf 58827831877675) (lf 58827831877675)) (lf 12101532530700077023240) (lf 123709890961617) (lf 3227913)))) (node (node (node (node (lf 145138219417609) (lf 3277079) (lf 145138219417609) (lf 145138219417609)) (node (lf 7315234859) (lf 126458467762266) (lf 7315234859) (lf 7315234859)) (lf 8560262142083443753096) (lf 106993846205060452603936802)) (node (node (lf 86871620378770) (lf 3457353) (lf 86871620378770) (lf 86871620378770)) (lf 11363446580124630417428) (lf 53331750412361) (lf 136904835899593)) (node (node (lf 4228128799) (lf 3162479) (lf 4228128799) (lf 4228128799)) (lf 8389107741) (lf 8265118743802991411352) (lf 17114718443)) (node (node (lf 125906229436579) (lf 102266661453876) (lf 125906229436579) (lf 125906229436579)) (lf 11953940565911115702338) (lf 53332690001999) (lf 1153060608667254972))) (node (node (node (lf 647215) (lf 3227943) (lf 647215) (lf 647215)) (node (lf 15906218149) (lf 128658296356966) (lf 15906218149) (lf 15906218149)) (lf 129207314768067) (lf 129757943210180)) (node (node (lf 7969714099905612644488) (lf 3391829) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638497305) (lf 1794263) (lf 13355938164705535475754)) (node (node (lf 14966579351) (lf 3506553) (lf 14966579351) (lf 14966579351)) (lf 4228341807) (lf 122610245001371) (lf 16040960233)) (node (node (lf 127005338427555) (lf 1785946) (lf 127005338427555) (lf 127005338427555)) (lf 47833655337027) (lf 123710025195679) (lf 141304359002361))) (node (node (node (lf 10403111059) (lf 3162419) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 13758980293) (lf 131407143297191)) (node (node (lf 102815008776339) (lf 3195229) (lf 102815008776339) (lf 102815008776339)) (lf 34638710399003) (lf 14295802005) (lf 68726792429645)) (node (node (lf 88521290514584) (lf 3506559) (lf 88521290514584) (lf 88521290514584)) (lf 4228259873) (lf 68725987057741) (lf 1153052362329948336)) (node (node (lf 97318121824393) (lf 136351925076026) (lf 97318121824393) (lf 97318121824393)) (lf 127008023109831) (lf 1843297) (lf 3260675))) (node (node (node (lf 99516339626131) (lf 3522881) (lf 99516339626131) (lf 99516339626131)) (lf 11879702697) (lf 7449731147) (lf 57731139051561)) (node (node (lf 6241361941) (lf 3506533) (lf 6241361941) (lf 6241361941)) (lf 855787295844155546) (lf 123709622509769) (lf 16980484301)) (node (node (lf 11476983971) (lf 139648178307096) (lf 11476983971) (lf 11476983971)) (lf 1614019) (lf 123709890928845) (lf 140754200232120)) (node (node (lf 10994736874783114616866) (lf 125358553464916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128106595147973) (lf 141302345441441) (lf 3260685)))) (node (node (node (node (lf 13423018121) (lf 3490073) (lf 13423018121) (lf 13423018121)) (node (lf 4094009381) (lf 139652607492186) (lf 4094009381) (lf 4094009381)) (lf 58829979607107) (lf 59930162520101)) (node (node (lf 18143619768341) (lf 3195211) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447573) (lf 114912858317001) (lf 16712016041)) (node (node (lf 6375596059) (lf 3359091) (lf 6375596059) (lf 6375596059)) (lf 103916399665309) (lf 52233044189211) (lf 16040911055)) (node (node (lf 125906229502117) (lf 119858847760436) (lf 125906229502117) (lf 125906229502117)) (lf 125907840311491) (lf 69825498701855) (lf 210015244632126))) (node (node (node (lf 1695919) (lf 3195179) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 136355146301546) (lf 3288719403) (lf 3288719403)) (lf 1679437) (lf 1062977070777794724)) (node (node (lf 7969822190145161560200) (lf 3539285) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639529) (lf 1794195) (lf 130307900137643)) (node (node (lf 2214846493) (lf 3375485) (lf 2214846493) (lf 2214846493)) (lf 8523341855) (lf 53332555817045) (lf 17248936169)) (node (node (lf 126455515504802) (lf 1917034) (lf 126455515504802) (lf 126455515504802)) (lf 56630687899719) (lf 140202833862863) (lf 141304358969569))) (node (node (node (lf 29138736029715) (lf 3391797) (lf 29138736029715) (lf 29138736029715)) (lf 12819226795) (lf 14832771277) (lf 127558852591782)) (node (node (lf 837756402579759250) (lf 3342687) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051498) (lf 990910679573102740) (lf 15906726117)) (node (node (lf 1335331) (lf 1245208) (lf 1335331) (lf 1335331)) (lf 1441185969646010400) (lf 105180088500219139439820828) (lf 24831082546)) (node (node (lf 128104447385737) (lf 117661166649416) (lf 128104447385737) (lf 128104447385737)) (lf 1035945575865442498) (lf 1585320401457348640) (lf 3416479))) (node (node (node (lf 117110136316053) (lf 3490115) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 14027448523) (lf 136904835916005)) (node (node (lf 12684861595) (lf 3424615) (lf 12684861595) (lf 12684861595)) (lf 4094124085) (lf 136903762043033) (lf 9298226494919463764140)) (node (node (lf 55528088969251) (lf 109962437656616) (lf 55528088969251) (lf 55528088969251)) (lf 1613893) (lf 139103322218653) (lf 68726792364093)) (node (node (lf 129204227498147) (lf 138552693194836) (lf 129204227498147) (lf 129204227498147)) (lf 119310502125705) (lf 9445746397716005126304) (lf 3211535))))) (node (node (node (node (node (lf 548899) (lf 3178773) (lf 548899) (lf 548899)) (node (lf 129205167022243) (lf 126458199326806) (lf 129205167022243) (lf 129205167022243)) (lf 128107668971721) (lf 6778806339)) (node (node (lf 1237015) (lf 3162439) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 14966972619) (lf 15638257833)) (node (node (lf 12684861589) (lf 3391851) (lf 12684861589) (lf 12684861589)) (lf 68723570860085) (lf 119311307448473) (lf 69826438324303)) (node (node (lf 55528894341157) (lf 125355600674856) (lf 55528894341157) (lf 55528894341157)) (lf 55531042021443) (lf 9298167940976811344028) (lf 1711436585126035516))) (node (node (node (lf 147339658756124) (lf 3277083) (lf 147339658756124) (lf 147339658756124)) (node (lf 11611234469) (lf 138553498501216) (lf 11611234469) (lf 11611234469)) (lf 129206509478091) (lf 13134568226422340206628)) (node (node (lf 10330428900450345598984) (lf 3490125) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101167217803412) (lf 15101206733) (lf 61030211084363)) (node (node (lf 10805829783) (lf 3539315) (lf 10805829783) (lf 10805829783)) (lf 139100905971869) (lf 122610379350219) (lf 131407411994831)) (node (node (lf 1368103) (lf 136351522422836) (lf 1368103) (lf 1368103)) (lf 125908377247941) (lf 69825364451359) (lf 141304358756543))) (node (node (node (lf 3422724115) (lf 3457325) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 139654889193596) (lf 4228243499) (lf 4228243499)) (lf 6241787981) (lf 13208364209916567371846)) (node (node (lf 10404224882845128286226) (lf 3490135) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614280857) (lf 186923151433748) (lf 130857655943338)) (node (node (lf 6509830173) (lf 3506557) (lf 6509830173) (lf 6509830173)) (lf 105015844126878) (lf 68725718605909) (lf 17248919729)) (node (node (lf 57727649128485) (lf 116560715481146) (lf 57727649128485) (lf 57727649128485)) (lf 113812943986883) (lf 140202699579599) (lf 17249018081))) (node (node (node (lf 46731190542357) (lf 3359035) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 8707854109071898132676) (lf 57731273498697)) (node (node (lf 1946378261) (lf 3514795) (lf 1946378261) (lf 1946378261)) (lf 105016045559979) (lf 1540282755446259734) (lf 130307900350669)) (node (node (lf 2886000675) (lf 119856968712216) (lf 2886000675) (lf 2886000675)) (lf 6644342851) (lf 139103322218715) (lf 206716307046456)) (node (node (lf 8560118009301034123400) (lf 128656283091016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 57729796874309) (lf 123710025179345) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 3293461) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (lf 8560226109437932765320) (lf 6913024035)) (node (node (lf 87421443301523) (lf 3375433) (lf 87421443301523) (lf 87421443301523)) (lf 33538661720085) (lf 16040845519) (lf 16712016101)) (node (node (lf 1302559) (lf 3195245) (lf 1302559) (lf 1302559)) (lf 4094074909) (lf 136904298930329) (lf 13503516619794991923246)) (node (node (lf 125905424130211) (lf 138549740404776) (lf 125905424130211) (lf 125905424130211)) (lf 55531042086981) (lf 53332690034767) (lf 140754468831420))) (node (node (node (lf 13691617436) (lf 3424547) (lf 13691617436) (lf 13691617436)) (node (lf 12685025453) (lf 136354743648356) (lf 12685025453) (lf 12685025453)) (lf 120410416439491) (lf 130307766132933)) (node (node (lf 101715631349897) (lf 3260753) (lf 101715631349897) (lf 101715631349897)) (lf 3825639465) (lf 1794261) (lf 61030076801099)) (node (node (lf 12819095707) (lf 3424633) (lf 12819095707) (lf 12819095707)) (lf 1135011022429847708) (lf 121510733373595) (lf 140203773452495)) (node (node (lf 96218610196643) (lf 1638472) (lf 96218610196643) (lf 96218610196643)) (lf 1026937276964839618) (lf 123710025195735) (lf 140754602934462))) (node (node (node (lf 10134659219) (lf 3211569) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 7315628109) (lf 13208364209366475784230)) (node (node (lf 120407194837147) (lf 3440987) (lf 120407194837147) (lf 120407194837147)) (lf 136351858360472) (lf 14564368581) (lf 59930565189677)) (node (node (lf 123705863954589) (lf 3408255) (lf 123705863954589) (lf 123705863954589)) (lf 4228358201) (lf 53332555767885) (lf 1153052362330144976)) (node (node (lf 97318121824421) (lf 125356808634426) (lf 97318121824421) (lf 97318121824421)) (lf 118211393151171) (lf 9371954918371161194654) (lf 3195139))) (node (node (node (lf 10182981046451145187346) (lf 3350935) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3288703017) (lf 7449747535) (lf 57731273269289)) (node (node (lf 4093911069) (lf 3391845) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 999917878962077846) (lf 16980484325)) (node (node (lf 87650737709102135901454371) (lf 128653061865496) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 11880144576919061954627) (lf 121510733455517) (lf 136904835801273)) (node (node (lf 58827831894059) (lf 117661971955796) (lf 58827831894059) (lf 58827831894059)) (lf 12101532530700077006856) (lf 123709890961569) (lf 3178765)))) (node (node (node (node (lf 145140366901257) (lf 3326231) (lf 145140366901257) (lf 145140366901257)) (node (lf 3288703013) (lf 128657491050586) (lf 3288703013) (lf 3288703013)) (lf 1663051) (lf 1876069)) (node (node (lf 117657945956498) (lf 3490121) (lf 117657945956498) (lf 117657945956498)) (lf 11363464594523139899412) (lf 53331750395977) (lf 136904835899561)) (node (node (lf 6375612447) (lf 3285391) (lf 6375612447) (lf 6375612447)) (lf 68723570810925) (lf 9150593986187843240088) (lf 16040943823)) (node (node (lf 99517413531813) (lf 109963242962996) (lf 99517413531813) (lf 99517413531813)) (lf 112713432342723) (lf 69825498701911) (lf 2089087))) (node (node (node (lf 148439304618014) (lf 3309863) (lf 148439304618014) (lf 148439304618014)) (node (lf 15906349229) (lf 136354877866086) (lf 15906349229) (lf 15906349229)) (lf 981897982156300482) (lf 129757943210148)) (node (node (lf 7969822190145161576596) (lf 3424597) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119913) (lf 1761475) (lf 13355929156955920744490)) (node (node (lf 14966841503) (lf 3539321) (lf 14966841503) (lf 14966841503)) (lf 4228341791) (lf 14698504347) (lf 17248936173)) (node (node (lf 95668787273890) (lf 1835104) (lf 95668787273890) (lf 95668787273890)) (lf 56629748359235) (lf 123710025162959) (lf 17249067261))) (node (node (node (lf 1237139) (lf 3195187) (lf 1237139) (lf 1237139)) (lf 12819243183) (lf 14832738507) (lf 130857454854342)) (node (node (lf 120407194820755) (lf 3277149) (lf 120407194820755) (lf 120407194820755)) (lf 33539064487963) (lf 121510599237829) (lf 68726792429613)) (node (node (lf 123156108132508) (lf 3539327) (lf 123156108132508) (lf 123156108132508)) (lf 4094107681) (lf 68725987057693) (lf 1153052362061512880)) (node (node (lf 101716168335497) (lf 138550948364346) (lf 101716168335497) (lf 101716168335497)) (lf 963883583378350274) (lf 53332690051105) (lf 3293443))) (node (node (node (lf 117110136283283) (lf 3547567) (lf 117110136283283) (lf 117110136283283)) (lf 11879686313) (lf 6375989319) (lf 66527500509225)) (node (node (lf 6241624093) (lf 3539301) (lf 6241624093) (lf 6241624093)) (lf 103366643761306) (lf 136904298930391) (lf 16980484269)) (node (node (lf 93469629776035) (lf 98967321215016) (lf 93469629776035) (lf 93469629776035)) (lf 13624729795) (lf 139103322218709) (lf 136904768684216)) (node (node (lf 102816082665643) (lf 126458065109076) (lf 102816082665643) (lf 102816082665643)) (lf 110514274869385) (lf 9445746397716005191888) (lf 3293453)))) (node (node (node (node (lf 13423149193) (lf 3522841) (lf 13423149193) (lf 13423149193)) (node (lf 7315234853) (lf 125359358771296) (lf 7315234853) (lf 7315234853)) (lf 12175256455500821782594) (lf 55531981545509)) (node (node (lf 18143619768329) (lf 3244363) (lf 18143619768329) (lf 18143619768329)) (lf 101716973625493) (lf 14027448525) (lf 15638012073)) (node (node (lf 4228112407) (lf 3391859) (lf 4228112407) (lf 4228112407)) (lf 139100906021045) (lf 1558297154291458122) (lf 16040911023)) (node (node (lf 810742502202319010) (lf 123157382692916) (lf 810742502202319010) (lf 810742502202319010)) (lf 125908377182403) (lf 52232909938767) (lf 210015244501054))) (node (node (node (lf 13825851550) (lf 3244331) (lf 13825851550) (lf 13825851550)) (node (lf 3288719399) (lf 138554169589866) (lf 3288719399) (lf 3288719399)) (lf 5436448843) (lf 1892455)) (node (node (lf 1269787) (lf 3359063) (lf 1269787) (lf 1269787)) (lf 8120639513) (lf 981902380739608722) (lf 130857723322570)) (node (node (lf 2214846489) (lf 3391869) (lf 2214846489) (lf 2214846489)) (lf 69823216705583) (lf 53332555817037) (lf 16040927441)) (node (node (lf 1384489) (lf 2031736) (lf 1384489) (lf 1384489)) (lf 56630687883331) (lf 140202833862815) (lf 17249067233))) (node (node (node (lf 46730922074131) (lf 3424565) (lf 46730922074131) (lf 46730922074131)) (lf 16040452267) (lf 15906513101) (lf 1071984270166769830)) (node (node (lf 981871590655615122) (lf 3375457) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834534455804051482) (lf 1761367) (lf 16980484331)) (node (node (lf 2617548835) (lf 102264782405656) (lf 2617548835) (lf 2617548835)) (lf 1441185969377509408) (lf 105181121531399715726917660) (lf 2039929)) (node (node (lf 101716705222793) (lf 119860189937736) (lf 101716705222793) (lf 101716705222793)) (lf 1646665) (lf 12986944728738600452128) (lf 3449251))) (node (node (node (lf 117110136348821) (lf 3178821) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 14027448519) (lf 128108608659657)) (node (node (lf 14832345243) (lf 3457383) (lf 14832345243) (lf 14832345243)) (lf 4094124077) (lf 123709622493385) (lf 1957999)) (node (node (lf 55528894275619) (lf 116559507521576) (lf 55528894275619) (lf 55528894275619)) (lf 46734143692867) (lf 139103053717709) (lf 208915598770268)) (node (node (lf 129205167038635) (lf 139652204838996) (lf 129205167038635) (lf 129205167038635)) (lf 119311039013061) (lf 9445746397715736690848) (lf 3244303))))) (node (node (node (node (node (lf 141841429446674) (lf 3195157) (lf 141841429446674) (lf 141841429446674)) (node (lf 837765199746654370) (lf 128657222615126) (lf 837765199746654370) (lf 837765199746654370)) (lf 119311039013001) (lf 6778806307)) (node (node (lf 47830433718291) (lf 3211591) (lf 47830433718291) (lf 47830433718291)) (lf 33538661834789) (lf 16040714443) (lf 136904835915977)) (node (node (lf 14832345237) (lf 3457387) (lf 14832345237) (lf 14832345237)) (lf 68723570860077) (lf 136903762026649) (lf 69826438324271)) (node (node (lf 10773132750418941878306) (lf 126455112319016) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 46734412161093) (lf 9298167940976408625308) (lf 141304224653501))) (node (node (node (lf 1417373) (lf 3178785) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 139653010145376) (lf 12684992683) (lf 12684992683)) (lf 120410282221763) (lf 13134550210374361710628)) (node (node (lf 10330428900450345582600) (lf 3178833) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 103366241058964) (lf 15101206729) (lf 61030211084331)) (node (node (lf 12819112095) (lf 3252619) (lf 12819112095) (lf 12819112095)) (lf 851282596235411612) (lf 122610379350171) (lf 131407411994799)) (node (node (lf 56627600613411) (lf 138550545711156) (lf 56627600613411) (lf 56627600613411)) (lf 954875284611965122) (lf 69825364418639) (lf 140203773386943))) (node (node (node (lf 1812127763) (lf 3522861) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 7315529805) (lf 13208364209916567371814)) (node (node (lf 10404368998033204142098) (lf 3539287) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 186922681532436) (lf 1941613)) (node (node (lf 6509830169) (lf 3539325) (lf 6509830169) (lf 6509830169)) (lf 139650796044462) (lf 51133398294557) (lf 17248886993)) (node (node (lf 89464347826477860678582308) (lf 117660227125306) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 127007083520195) (lf 140202699579551) (lf 1157564759124410592))) (node (node (node (lf 46732801155093) (lf 3391803) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 5436465227) (lf 57731273498665)) (node (node (lf 4093878299) (lf 3260771) (lf 4093878299) (lf 4093878299)) (lf 105016045559963) (lf 14564384967) (lf 130307900350637)) (node (node (lf 3422871587) (lf 123155503644696) (lf 3422871587) (lf 3422871587)) (lf 5033746499) (lf 123709890977949) (lf 206716307046456)) (node (node (lf 8560118009301034107016) (lf 136352864600136) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12101532530700077023300) (lf 123710025179297) (lf 3178761)))) (node (node (node (node (lf 13020446866) (lf 3326229) (lf 13020446866) (lf 13020446866)) (node (lf 3288703019) (lf 123159932829786) (lf 3288703019) (lf 3288703019)) (lf 8560262138234951729288) (lf 7181459523)) (node (node (lf 118208171548823) (lf 3408201) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608782372) (lf 8781650092566125297862) (lf 15638241481)) (node (node (lf 2214846491) (lf 3309933) (lf 2214846491) (lf 2214846491)) (lf 8389107765) (lf 136903761928345) (lf 13503584176538449985582)) (node (node (lf 99517413499043) (lf 139649252048936) (lf 99517413499043) (lf 99517413499043)) (lf 11953868503918762827842) (lf 69825498701915) (lf 140754468700348))) (node (node (node (lf 385055) (lf 3227941) (lf 385055) (lf 385055)) (node (lf 15906250925) (lf 138553766936676) (lf 15906250925) (lf 15906250925)) (lf 129206509461699) (lf 130307766132901)) (node (node (lf 119309428072601) (lf 3342673) (lf 119309428072601) (lf 119309428072601)) (lf 3825639449) (lf 1745091) (lf 61030076801067)) (node (node (lf 14966579355) (lf 3449251) (lf 14966579355) (lf 14966579355)) (lf 1135011022027194524) (lf 14967070923) (lf 140203773452463)) (node (node (lf 127004935774371) (lf 1736788) (lf 127004935774371) (lf 127004935774371)) (lf 1026937276964864197) (lf 123710025195727) (lf 1153061708313116862))) (node (node (node (lf 10403094675) (lf 3260721) (lf 10403094675) (lf 10403094675)) (lf 91277957943850287122169894) (lf 100344827939109294114947140) (lf 131407277777063)) (node (node (lf 102814874558611) (lf 3490139) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 14564368533) (lf 68726792478797)) (node (node (lf 123705863954585) (lf 3441023) (lf 123705863954585) (lf 123705863954585)) (lf 4228358177) (lf 68725987057749) (lf 1153052362330144944)) (node (node (lf 101716168335525) (lf 126456320278586) (lf 101716168335525) (lf 101716168335525)) (lf 127007486173379) (lf 9371954918370892693662) (lf 3219847))) (node (node (node (lf 10182981059645553156114) (lf 3408193) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1369121227842879528) (lf 5302214727) (lf 66527500738633)) (node (node (lf 6241394717) (lf 3424613) (lf 6241394717) (lf 6241394717)) (lf 104466222637226) (lf 123709622509781) (lf 15906676941)) (node (node (lf 11208532131) (lf 136349643374616) (lf 11208532131) (lf 11208532131)) (lf 13356277955) (lf 139103053766861) (lf 140754200363224)) (node (node (lf 58827831861283) (lf 119860995244116) (lf 58827831861283) (lf 58827831861283)) (lf 114912455614661) (lf 141302345474209) (lf 3195149)))) (node (node (node (node (lf 110512261243017) (lf 3408153) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094042157) (lf 136354072559706) (lf 4094042157) (lf 4094042157)) (lf 58829979623499) (lf 57731139264549)) (node (node (lf 117658348609682) (lf 3539273) (lf 117658348609682) (lf 117658348609682)) (lf 11363464596172608667668) (lf 1513254010252525640) (lf 128108474212521)) (node (node (lf 2080595991) (lf 3309935) (lf 2080595991) (lf 2080595991)) (lf 68723570810909) (lf 9150562459341049888920) (lf 16040943791)) (node (node (lf 125905692598437) (lf 116560312827956) (lf 125905692598437) (lf 125905692598437)) (lf 117111478853827) (lf 53332690001951) (lf 69826438225983))) (node (node (node (lf 1433759) (lf 3457321) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 138553901154406) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053955576194228418) (lf 127558718357668)) (node (node (lf 7969822186296669536392) (lf 3473749) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279119897) (lf 1761427) (lf 13355938164155175485482)) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341883) (lf 999920078253801626) (lf 16040960209)) (node (node (lf 126455112851618) (lf 1867876) (lf 126455112851618) (lf 126455112851618)) (lf 47834058006599) (lf 140202833862871) (lf 141304359002337))) (node (node (node (lf 1269907) (lf 3227955) (lf 1269907) (lf 1269907)) (lf 16040468655) (lf 15906480331) (lf 130857454854310)) (node (node (lf 120409073901723) (lf 3342685) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115739) (lf 119311307415701) (lf 13429720636300764741676)) (node (node (lf 123156108132504) (lf 92369177608216) (lf 123156108132504) (lf 123156108132504)) (lf 4094042145) (lf 68725718556749) (lf 1153051262549885104)) (node (node (lf 101716705222821) (lf 139650460008506) (lf 101716705222821) (lf 101716705222821)) (lf 1035941177416278210) (lf 53332689952801) (lf 3326211))) (node (node (node (lf 99516339658901) (lf 3391811) (lf 99516339658901) (lf 99516339658901)) (lf 97318457409704) (lf 7449731143) (lf 13282196222757367775272)) (node (node (lf 10805813403) (lf 3359079) (lf 10805813403) (lf 10805813403)) (lf 104466155389082) (lf 123709622509721) (lf 139104127590605)) (node (node (lf 1351717) (lf 1376296) (lf 1351717) (lf 1351717)) (lf 1630403) (lf 123709890928797) (lf 1153058409375531192)) (node (node (lf 129204361732267) (lf 128657088397396) (lf 129204361732267) (lf 129204361732267)) (lf 119311039013063) (lf 8302034753247350751392) (lf 3326221)))) (node (node (node (node (lf 368669) (lf 3162395) (lf 368669) (lf 368669)) (node (lf 7315365933) (lf 126458870415456) (lf 7315365933) (lf 7315365933)) (lf 12175328513094859710530) (lf 59930430971973)) (node (node (lf 18143619751945) (lf 3260747) (lf 18143619751945) (lf 18143619751945)) (lf 103915996881045) (lf 14027448521) (lf 136904835670185)) (node (node (lf 6375596055) (lf 3424627) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 1558297154291458074) (lf 17114718415)) (node (node (lf 1026915284316102818) (lf 125356405981236) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 117111747322053) (lf 69825364451415) (lf 1720444884026638398))) (node (node (node (lf 1204243) (lf 3260715) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 139653681234026) (lf 4228259887) (lf 4228259887)) (lf 5167996997) (lf 57731273482311)) (node (node (lf 50031738724379) (lf 3408215) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 1744981) (lf 130857723322538)) (node (node (lf 53328528793625) (lf 3416479) (lf 53328528793625) (lf 53328528793625)) (lf 69823216705567) (lf 68725987057755) (lf 17248919785)) (node (node (lf 26940786663461) (lf 2064508) (lf 26940786663461) (lf 26940786663461)) (lf 56630687948871) (lf 140202699612375) (lf 17249050873))) (node (node (node (lf 46731190509587) (lf 3473717) (lf 46731190509587) (lf 46731190509587)) (lf 12819226791) (lf 14832738501) (lf 130857387475110)) (node (node (lf 981886983818403986) (lf 3408225) (lf 981886983818403986) (lf 981886983818403986)) (lf 11584834534455803985946) (lf 188022797295686) (lf 15906726093)) (node (node (lf 2885984291) (lf 109961363914776) (lf 2885984291) (lf 2885984291)) (lf 1441184869865881632) (lf 105181121531399715324264476) (lf 25233924200)) (node (node (lf 8560118009301034123428) (lf 123158724870216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 44535120453701) (lf 1585320401457250336) (lf 3482023))) (node (node (node (lf 954848893111279762) (lf 3195205) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959840803) (lf 14966989007) (lf 128108608659625)) (node (node (lf 10805813397) (lf 3506535) (lf 10805813397) (lf 10805813397)) (lf 8389107771) (lf 136904298930389) (lf 69826438324327)) (node (node (lf 29140078370853) (lf 117659019165736) (lf 29140078370853) (lf 29140078370853)) (lf 55530236715075) (lf 139103053717661) (lf 208915598770236)) (node (node (lf 102816082649251) (lf 119861129461846) (lf 102816082649251) (lf 102816082649251)) (lf 128107132035269) (lf 9445746396616225063072) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p2441008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc5934c5196320a5a439c35b0fc71f8c4394c4f8dfe1912626c5950f31296652c88ee9897198c3af4c498dfe191a623c3890c4531161bf83b307d1310e3e1878a9883153c3be4c3f8f861e4a61ec6c90efd30ee30186cb071a188a545c6810f7e1dc23eec7dd129e1e6a3e6c9390f991f3e3e78385151529e60a2884394f200d23ecc843083a1f644514c398d6e1acc220841c986f1b2453147e58fca24a43af4c3580c60a42619c067098d30c61588c2f84f20bec14747ed8fda0092616c2b70ec530ae18782b1185330643c04a5b94b624b2613c067098930963378c238716188a610c24703e1307e13e87c88f972c4c31147c98f961f2260ec3bb09bd306e4998b15098930664a08c178fba24b43b14c15861e1e02609c067052130461c58623181f296c4774c0d8716302e3118c099622130a603c0350e1a200446c8916980b07ac0f7851f0a3a02fc0618c038836105c5374c01960a189244cc93711310cae1b8845307590ca6195802706512ffe3c7878d0afe29aa5bec4a516f92ff622e84590c652fee38e81b30cad2f061e98bc097f3118c016857b0df52fde22f83a697eb19545f9c65b0e3a06d25f8ca1d09ea280a5f7cbed13be13d44ed4bed89f214245004beb88be0eb25f4c71d0ea92f9e4f5867314612f961598011014d2f8e50684f113f92f865ef89e30ce6261a5efc6650cce25ea542c57115092f76243847b0ea92f6e28585fc97b30f2432a4bd7894e17fa5eac6830cad2f4e4958bd185621d8a5e7caa10ebd2f36253841097971d5c5e4c2570e992f1e495875e978b253c5e1cb590ebd224e48c889297831c6c32a4bbf8d8e18ca5dec6850cad2eee584892a977322e43f0c7610fc224ca5dbc23100592ed6162877297670b143b84bb18fca22f426f4baf85561dc25d6c77d17572bec49d4ba98e262aca5d3c9410ef925263f2894916e52e961878af4974716545b98ba195c2137a5cfc92f11812e7654384de9737252c45e4b9995a223aa5cbc1990d2218d25cac6f506461e32534c325064629a25c9c3bb0c892e460cc86910db618d25b1c46b16c5236e46d8803806a1f644014b8f860a0b725c6c8f712962232459c8b3127e237a5c5c7090f312e2606c82f6970f1bbc0164b8595f623aa5c1cb7b0f012e065898acc96ff0e8c3194b7d8dde1d5a535c6f314d52dee52c885c96f3296445a4b778c0219125bac6010c912dce2ca879c96e3122c3aa4b6f8b8a1cb43d44b6d879619525b5cafb11b92c763d58b1d0f592da612f803c96cf1f744704b6590b621ba5b1c46d0f31216e49f885a96c319a43b24b5f8d361dc2476c93f11d92d76499881b91ca206a5adc6990edd193637f864c96b31f74496481f926e207a5abc92d125e21c25aac69f160d2d4e3ce84790f352d4601a80c70ff6208649c8820969f137c23b8798969b1f944a4879c96971c7c2508752969316ec5524b478d1a1dba5a2c3a5005920de17f87808fbf1f7c41b4b438eb62d0642c894b12352cfe37c802c967b1c643d54b3b8f022ce64958b37927e24f259ac7db127a1e02599cafb10b12cc6278877487f313d43dd85b70bfa13b425a847d0ede0fe41eb4b2f8d021dba596c4f90edd2cae34d8b0696531f6c47c4b278b1e1e72592c31d0f192c6658c885a96471f8c4314b2186421e4258fc7190f512c762e38b1b8e4200f258cc7db162f24ac3b14b158fc222e2589c4c7162323c448c88b6961f0a4c586c8b9161723944304b09927e22ca583c2c30ee92c1654a885e960713d456a4b018332077a57fc79b15fb24a457dc94b12912be63228af795a224a257ac53f0f012bce1dc864495e325243f28aef92521d8a419c92710652bb617d82da95d70b6c432c7e510c92ba6376878c95cf24cc1f488958fc22252572c6e30f192b8e1df84df08f21912570c8c1125e253a444c92711112b7e304875a95bb16741df84de95b71f9456cc9290ec92b5e3b28a9f953e216a56ac7c50edd20fe48a883e95a709e4182828e95a3252c47b4acf88be00b2566c38b0c4d2b2e300862495931eec2868772955711545554ac7913224dc43e4ac58c6e18d423086f100592b0e31b863508c20e9a560c48b15692afe10286c4957b06bc344865a95771c443624ab98c061b243584ab78c061b2453186b11276240e4a58902956b098c01e4ab38f721ea2558c6030d6d2abe22b822900592ab60ff82f69557115c3c54aa983ea0bca553c343068200f2552c7b515471c7c3d44aa191da2a7e49f892a953b246447e4a5f94be001a54dc05909892a661a185c70f612a5e3da87aa952b1f7c4784a938716130a548c9670a1e277a543ca8711792a3e36e86bc951b170c2e0803c95171f340034a898fb622cc2624a878fca22c2536c007030a29b2542c56f00592a0e35f86c5046a115c0164a818f6a1e3253fc7130d7d29f60bb817494f71ed43c54a798ff629de0128a758f9e1fba3e4c7c9000d29ce21986c294e301a4537c00714db00943e489370fd9299653287f894d71bd40164a698de600b2533c89914cb24dc45346e98dd61ba40164a63861e1dfa530c38b13bd297e01a87cd12721fea52ec7fb0069296e3be8a598fba250252bc91b129624a252ac4b514a712dc0074a51835e196a527c1990c6d292e5248a4b0332293615d897694970aac1508a4985622642523c0f90059) (ReplayFast.packedGroup 6 0x49c1fc8aa7135e1ee44318d0d09662d0401e85c70f522ea44788cf317c206e447e8cf51a2e1ccc54081090b0600ac52a820b1a2605d268bcbe10f721dc416487891a2b2a043ab832304ed1e2647e87890de6160c08382a71a2705dc688ccef1a0f0e2c4d648f18f7223c2679c7b90a7223c653d878f0e661dc453482c8899b2d043dc8b1d1a1a341c4788b410f72218c5538cf3099a13c427d878f150214e43768a29145627344f989690c1209e4687c06711721312686cb410f721c6466d8b2f0d021eac2e384e91a172da432e4d0796821ee436e871315021eac5538d0691e32d043dc88f109e233fc67948f196821ee443188f10d8e2a0467f84cc917322e43ad88e5124523c65a087b911e233fe5f78b0b8e420d043d548f18f72218c67984cd11e213ec3c7869b0a721dc41558b0a968317145524b0b9a0a23f44d78cff16820e2c33284c3139e25ac45c806705f62c2a67fc8fd1a0a302c1c58b419386257c17d8067168233fa680c2730e421d52478ccf309e21ee443184cd15021bb436e86c70f1e14e4478871919b61a04274865491e32f844784cfd8b8e171401e4cf38f72218c2668a810dda1b74363878f0a722cbc3b786610d362ffc478cd0519e623f467e8d01030618944788919116e0bec681c9c51526270a679c9cd05f609e4681486389f22d6a266c4b3099a04243dc8d070e3e1c8438c8863005600f42e387ad024e04c41fc84ab0b05218e2668109050a0c9a42fc38b19dd13363dc8d070e3e1c8442f84dd14f61bb439987710ede0aac27d84f50966133242fc27919e513363ae8779099a1c4c38c82f910c6217c51489691456019c304875b16832d04148485f8e320be41c5885f1426287c4b5853b00ce32f42614cf58e6e33d2683c7b90f521eac2db85c50b8e341c3b784f9068a0954684c74f0eaa1bcc2544d078f721eac3d485c50b8e16dc33086810d1a1a6434d8cf705f20d1412a87530d8e1b742558d031a0b09e44d54d03936e340647e8cfd055a2c144fa8c7d13c533f647e897b12fa33e61c5875b0c462a544904cf78e8233d6254845b0f1533ce4d58bef807a2a9c2e387ac90bf1ed453d87330ee20aac3b786c70e321c4c47e82f910c619941c5862311e2246442f829100ce256a431ca7b0de60be4390871f0e262fbc4af8a6b00ce03ec1488cf710c6277443a853b11761312266ccf3099a26bc53d8cf50e661dbc27889b0960b060c5828c8a99eb12ac50444cd8e321c4c67a88fd0e421c7c37e84cd13ee27d401e8a7b021a1b1c3798a6b01c20c8407d89c504f233dc68089ee99ef2a34594c53706f210da266c7190e2623f425684cc91fb18043018a32899b1bf438c87130e3e29ec67b8721099a136c25784b11372340c27f8503046a1b1c5358321041623f44e48cf904f20eec332875b1652191247ec8fd19fe0eec3328cd70b1633f44e548fd9242246447888fd1a0a191c0d2800f14fa2b2a682c6651359340e3638a3b142e00f4535810d01c20c844e982791a031d6c490891d123224fc48388bf0d621acc56e841703d63402266c6fd0e261c7c53d87330d8e33cc390837b14d6038419084cd0ede28ec50b89d3007a09e4086875b1242246447889070c521ac435981850832105c680c1ed10851fe649b87f899ff270c67ec2790eb52c16582828e99f70dc421b4cf9942e140c4ee4b998c8a2e643114cf7820a29aa67accf30e261c645168a29145627cc3048a7b0e6629ac3b7832109e2140c27f89cd1406278450e8279077633d4639c75b18e6137a67ac58b095a2842679c7b50f722902489c937122522f601a808b0ffe245440947e58fca22f2678c279051d33be2618b110c4d33b63d987a899d71ee43b74ce98d921df2673c7110ca933965bc84c2916b24bc45a4ce38e461ea2477c92f11dd2066497881899bf337c4a84891925e2242670c0ed0bb5337e54e864499bb051c2f04cdb8f6a2c7a66cc3bb19af137c3228cd5953a230a56dc64511ef2b6c47b4cd395fa1e62668cbc50f31333e640879891831df44a0892f1182137a666c1af0cad332e59c8760995332a43b04cc985f22cea663c3b109bd33163af8cc39776130a660c68f16fd32fe0cc867f0c6d32f645c8b0b96160a4265dc37b098532e619b879a95d30c745744cb78012003425e4cb58c0618923fec7fd006932ce1dd84e295f32be43af4cb196721d7a657c6790c6532b63768a8096d72dac2ed492d828e176c496876691c723944714ca39946176a655c6c70c6932a649587db8fb624f460a4ca78cd21d7a652cc190ef9328e5cd88dc994319843af4c9f80f602ea64ecbab0f01326e3be8c9997561e6264bc5db192b1e04649cb3711bd32463048644991f0d3c2ed4c8d859601ec1664c8b83062b2a644c4fb1769321e1e5868709f21042642c4f90ee9320e0a385da96532ca448e4c81929e31fe49788fa98fb060c1478b05159931ee4a98b15098531e660d876498ef1bb431a4c7587622ec2639c8bf127e2472638c3bb18df0e2c543c4df150e130a5b3c2bd028e1d8c2ed892d96ce24b2636c2f90f012e765ce84c498d7060c14b4c6992522f42633cb9b12511f863f088c498cb14e42ec4c638dfa1ea2630c66f179e2b3262fc2c30ee1317609f85de98b72f3c3124c599542189252bc75b14ae1d9262bc5650f1d315615e876298a7)) (q (ReplayFast.packedGroup 6 0x18044524db18f5a36c26e0c58b138d36fe4ce899b0b1626626decdad0ec536ee4f889ef0b1627b26dbca1f0e4628826d8cda91b2e36c44c58a2d13a62ccc4d24db19b2e36a46d889cb138a25e44e689931392271c338853b0ebe34c4495892912662c2443d8b9b15f6238c262851f0a3a13843ce85d900d201846db4db19b2e36a46d84d979b52290c5188a27131e275c6cb89fd143626a40c1875f0a760ad413c892b198a2c2442d887b114a0e341c284c5051e147c303804301ca36e61808a6e96670cdc4868b330f3936de08b80c508ce09346dac82114b936ce15a8997133a267c4cd86710a761d7c698892b125224cc584887b17362bec471851f0f3a030419e8997133a266c4cc853b09be13142ed851f09c211dc075804301362974403806a9b6336b43b18daf92522bec6c04dad92ee0ad44c8490d85f624326d4cda91b56283c2cf8a009b57163c2ca89fe9b53289c506858b1435369e511853f142d369623f84890821368e17f83589b4308146914d9f87fa10043a84d9d92ee0afc4ad4d9b93761b244db4d99944e14fc50d4d97946219c44c74d95970e00b46c9c3a50c7136460d9865e9b1f08146b286be9b1b359435e4d8b8d1e18ca6c4c03b090a1b1447282069b0f1a0c32a492d8ce224b26c2c48907b531263048c489b0726ac6c0c3370f392c165828cf5947e1b245184b05947e24e4518494b91fa1b24311493f85fe30f249cc6030c45173601b85ce8b93173401c85c8926f1cec39f86bc925f25dc15c895a924f287429f8a10924b26dc48f8990919f233c3be877f060a267429f899a9247088c35f49218c72234e0b888d2923f060c569491b854a0a8c118819e919f233c3be49198a0624563438774921b09e415688e983060a3a473c6930ee9239635e82290d8923660a382b906bd234e112819c919f272c29f89c891970604565486d8cce2c12012c86d0049001e4368006902b21b440a480f90da203a01ac8d900691f5646c87d491432364450480d91b22032309c9150c251fce48a87f28faf24543eb47d3922a1f4a456c9151159227e48a889e909f245442747ff924e1ffa3e8c9270fa120be493882e9013249c40447eb924e1faa141c9390505232649c890c918b24e4469489b9272226a41dc9391075201e49c8806900324dc4004839926e20e2408c93710212156497885482db24bc0b648a5927e33d2422c93f108921ee49f88ca90cf24fc43348539296214a43ac94b1191088643a822090d721d4435481d90ea2072227c8e5089d20b6472882c90f32394467487791ca23121b6c91906d91fde48c87f68eb724943ad485792461d6a42ac91f0eb5214e48d875a909324843ad461391ce184a423c8e90c25113e452844e86db21e41b6484590ee0db2416c87b06d90a0e42a82829003214c14147ff90ae0a0a127c849049d088642382208fef2114110416d905a05b201ac80100691fce3ff8034804b1fdc01247f18fe200923ebc7f30049001e3eb80068fab1f5400347d38fa6001a3e8c7d1000d31f63398c7c973318045cc47898cca1e226bfc763144533de3008cf68c9b18243264d45858e35121a4c67d069134f61638d3c9917199c6454c858d26321267dc45319f535f634a87749af7051c157835a9af304242c38adf80560cba48ec93f123a2b7a6bbc48d08fe1d52240c74f09021d5a6bac431091d241e48c89069ae70f2c27984089ae335a43b14d6f802e02ea6abcaf118992416147885d925e21723fdc93f12091fbe6ad8705006a1fec49c87ef1aae1b4436780249adb0e8431d4d6b8dca1af422986329ad324f44954d67825e0bc26b2c6df0dc200b26b1c1fd05dd358607987808ff31fe401a4d5f84520822648c3bb192135761f583ed06c20e4a6adc5551ab30c5c3c04d578efe1df418b83150aa600926aac59b0f3934ae695863a9aa703cc14847f5804a23643fa4d518b3e137a6a7c53f13dd11763a7845d0ea935363c08b37117d352e30089f28f9b1f340034a75804a29d44264881924e22026a4c20305dd351e454887f927221fa6a2c69f0a1e1dda6a1c017016135060b982ee9a7f1bf41d886549a7b005c28780b89a7714fc3be493d927e24f43bf4d398a1e1dd269bc22505dd34d637f87989a67125c532ca65006934c62c78cd09a5f08141774d2d8d3e1dd2695c177051d34a606b81369a4f253c3cc4d25874218ca691c2f705de03ec5414b878de22e1a690c7910e7e1e3a442c9371109347e29c856b0bb6162c4cd43498792196a1a3c349006e0d1a670c94111c2155467087809a3b16a43ce48fb8eb2337c3cd47dd8fba23ea68dc3d508fa122c3a84d1984ba082268ac57f0afa00b2686c5790af600b2684c02900560c9a67bc6630ec22bdc3244c0d854a0a84082807e96830bfc4e84b1d88ba12a23c4c6011819133634d8c5e87f32d043dc8b1d0f72218c5a08d0d099a12cc1fc872104aa1ea42db8d091a2e33dc3a986dd0cc2264453583250f1e2ffc29c8789135d33d648e875a91e30f7c2ec43f9968234343dc8863007a171c09381310f520fe467a84b507ae13b427d88f11a2a345e34689b69a2b1ee42668d170ee20b2468a86ed136d345e34d87710586267c52a86ed1a27063431a48f18f721334478869b19e71dc4161899091e32d0401e85c71a1a04c43dc8863096a0f5c27684fb0956) (q (ReplayFast.packedGroup 6 0x1b41558290871309e40c18baf1b6e27245228b73129e0e2442a49c984f2376c0c18603139215fc1c4879d147e345448686e910b21e3443a82270a3a105436143898c06181c3028601129e25344778b9f10f6137c28f851d018637141c44db784f2376c29c89c91b612ebe13c8ddb175e36c65998a449b2f1a043b84baf9bb2181c30288bf11be137c270811d175e1764234890d0666216452e88750f9a011c28f4d038d0e1dba5d7c5391393180c5998a3f115b1b743c5489d944e260c599899c90232ebc1988d971022272c4e28979139a264c4e489c713aa14ec2c5889d13a60ad43388763198a24ac494838b070a2c245cd84c500d2018443d851f1bda147244ecced113a22b468288a4915b33b444e89c91396271c2c589c50a7622fc46f84df09c217642ed8d0508d227144e489cb0a76214c42b88b110f2340c261851f07ba0e346f38825115a125a44ec6010c06273c39189d0902320446dd8db3113a36fc6d88db9141d36c66d8858b141236dc4bf4db3943a280c2c58a10913b36fc4d88279113a162c4c08dd11431227613c8a25130636cc6764811902222744f98a2d130a28744cf8a031422373e15a82790a761d8c495892912662c244528b9b1b8f238c26f8c699bc6176244ec89d12fa265c4fc8279056a1d8c49588a51bd21ea244ec89d141225fc4cc8db7140122766d88c6912ea26944cd86710ebe24ac494893316122e6c47184df113a1382634cc691b73260450b8db783060ad43b18dcd125531a613c8db9131636dc4298c689b6f36e46e787a89b63260c511899d056a09e43b1892b114a36c43d448119b6e27cc5178a1d133e280c508853b04f22044584887b114a1314261851d06d6018421f8df309be2e6c46e85d908ce371a003c391000e220a6f9c53b098610fc262806106d611bc6e3481184f214ec45f88df09be13842ec85db022237cc42988b1098a130c033806106c20f7c221839110fa20440454df38a76176423483691bc622c443a851f0a3a030c21e8dc79be618343048dc69be7336c5144de386d211a426284c300c20f7c2218de29b6f36dc4be899713f609e46768ddb1bd3180430189f50e4627da6dbc9b11b6e26044cd8a1904f237466768dd11bb5379642c890c9ba318043018a130e4628526dbcdb7132236e44bb4dcf8c02180c4c38723131136de5128983133a33b413c8db39bb636c630086031b6d365e6d48dd11b62365c3ce894f129a254c45a8b9f16b2238c6f28de91b9e37cc26f84e1113a25f46d989f8913b21ec29d84c50a3a130c2ed80eb00820d9c21f838b113937ce5048db312fd373e5168db31309227644e8dcf12ea37c613c88a49bd3260450b8db39b661d8a6f2c983144636cc6bf4dd19b52272c4e289d7139a264c4e489c70a761e746f4894f161221ec5cf8d030986131428f851d07ba0e1403480611bd936c66d48db113fa27cc4be8b33132d36c66d48db1140628344bf89ff133228043ce81830a7637444a64db19b62286c5088ddd93022ccc4cd4db19b6228744cf8a310a7609e43ce894f129a254c45a8b9f10aa21ec47184c3098a137c1b4851d0bb210fc1ef80611bc936c66d889a912ea26743ce853b129e25344a988b5173e21ec47184c3098a137c270851d0bb60e2c1c6838501d6010444e4db19b621e745138db9131d36c613c894f129a22d45cf885510f6137c6d8853b0a3a11bc6ea4db1944a260c0c18ddc975f36c43d68da9175e272c4e289d7139a264c4e489c70a7637a4584887b1a06130c262851f0a3a0f741c2806900c237b443b8b9b12a623743ce87990bb6044c239824d1bdf36d40624ded89be13846e78117114a031413d8deb8fa2208a6f4c9c51396272429d88bf11be253426f84e10bb2176c3ce879908d2044412688030fe622bc4128de70a3e233445a8d0309860f741c684969bcf044402380e301892ebe6d48baf1352265c4ba899d133e266c4cc853b1bc22c2443d84c30a3e14741c5838d070a030405f80c3113a137c43b89530f3a1e6419e82d708e6297445286070f992276476846f1b9e229413f87d11bae22743f88667083e1b344654dcf8c02181c6eb4baf9b522ebc4fe89f3166625f21c4c46f1bae107c3398389088218aa5d7c2791b522ebc50e8a311406284429d8de1161221ec45284c3098a147c28e836500ce0184060843f1ba6137c6e78de588de378e1c8887d110a1f2430683c29ba721dc4a98d809b9f137c270846f07be176446e8afb0f3a0cf445e4baf84f236a46e78dd31306263c29d8de1161222942618601071618744c3897b1b9a1a1c5d74de1929a36026efc8a51299374e6d48dd31b722ccc5134ddd84f223b4584885b114a18043028607143e377415587710cc21a1c4ef838b098618ac29c86c70f15377613c829319e201a403082f906021f443c787f10a7237226dcc53b1bb222fc46f84df0bb20ab423481831bba18143038dd5116222ec43a8b230a3e147467880bf018610f46dc4dd58c0e181430084c3098a0e2c0308dd49bbb09e46edc75b164624326ecc85b1219375e2378dd58786001c4454dd3966628326e8c279161222946e684c30c020aac1c58a0513b61a1c3b84dcf9b52286c59989809b9b09e4584885b114a0a4c67886050c0e01a403083010f921fb46e5c54d1b930e342614dc7883e37163e8889c9b87) (ReplayFast.packedGroup 6 0x16644f78a1917ca28443b1892b12522c2442d8afb089e29743fe88a5180a36e426184c506ca01843e88163186136e62a8854d14ed301615a87f784f21fda5f2c75d1b710e261c4897684d309a44fd8a191482163c6c0858f0a76253c45a8c2712e213ec5998b47145d09a61348e0f1b012c3e27d8b46889f0cf43cd86fd0e0e113c50a45d585660dae0338b0f184d09a64a6887b129e09e416785d513f2285c29d858f10aa147c28e80bf0186030420a8b33145a088451d844f0dc61e343c586c30212089c12e8583040e117c0b8863884430dac4a6887b12aa3014308841708321aa43e687c90fda2974180817f04d2088241ec467083d17564a7883d0b1e27bc6e98a110d1a206445a876f09f613e44b289dd00ce2f942ea8c269ba7253c42e890c907b20f44f78b33142238746e98a149c3b253c42e88b504f22d1c27d89650566019c14981771bb6131c509837b0cf618da70dc54d1bfd20f65998e1b12aa1f8c4a6887b10ce253c42e8279066e0bec15682dd19e20b6c1ac80bf018605e40bf826b03e6210441e87f50a7a147442a836b0fa1374e3468dd29c3725543f1894d10f6219c13c833705f635ec16d8e1b09f6258429d8c049c37345c3b74e198a762a4a6fdcdfb0ec1385e36c8025122138560f9883f1015384e278876e9c231a0451c4e0f8b1e26ca706c60f1149382e0d481a714bd3826335860914ad381e452892a9c0b05142ed4e038dda18d40bb8c3099a7334c3b04e018956026a6dec94f16b236f26ffc4950bb137f60bb86349bf707141ac4dcf8c6e18cc6e3c2330339347e376874c97fb2ff425447f786020b5e0bf828e83db22643f6409b9b520b5c30a81ed013627ec50c8a25134e282c522853b04f236044a78953116a2e7c6e38854813718546d4809b0fee290c513898f141a27f450d8dcf13511fde04d8da90fee28244bf838913311fde04d8da90fee25d44d28d81129e2d6415d87628fef36a404d8d1f0fee26d268fcd1f13011fde13c86151b02253c4a988b5173e2d6442a88e309be37ec3b182b50fee25f26fdc7f713f137e645984c29beb2ec44944c6991c617623fbc53b18d1113e37186bd0f161e345558812813727046d4809b13da25fc4ff8999140209e429d868d1ba6281c6c0894f129a254445a885510f61314261860f0c22301428e806900c20dec3e484170d5218dc3f68177060209b43fb409b8c2a36a43468dd3089e268c4cb899d133614ec6c0894f129a254c45a8b9f10f6238c26284c309be138428e851f0bb2176c0208361082e02fc1ef809b072201ac4078882889f26cc4da82791ba636a42278ddb1375374e371878b0f1a18cc22f88138212160a227cda91ba6185422784df0762252432d8261036a05bc63b444f9b02113c5d047d5836a00340b78ac2889f09e44fa853b1b02253c4a988b510aa238c63441ed85ae1f540f689be849f1f8c4aa41ed9b52204c513898f141a286c4d482790d1a07b451c824f147e182463983bb13d6140c3b7424f8dc618d43c5878d046234520f6c2790d1a0ab417d876f0a0e140c4b989eb028e00446fa8a3f1bf2206442e8b9f10aa02945f28cf109be183c3088089010e018c0bb817f07620edc3e687c90c6e18d43f689490cb629741bd86c70a7a105c24a86fd034a0ccc13581ed089e093a6fcc14705f621c44708d7b11b2176c2ef8333066a09b42a0853d1bef124c4214df58dc618cc26a878a902726446d4881313060cdc17d82ad0f3a253c42e8cf11be705dc3768ded8d1a18d2409cda9136209e425f881313020cdc15682fb16e637a64a7894d12aa217443387e31bcf0a4416e8d7b06b6038c021810f1bbb031c03688091045204e13c833705f62dcc4a7894d12aa2e7c42a88670fc6137c27082db05ba35ec1b4816b0182030c3e988130115376e30486ff114a25343cc4db789160f524a4c67b0ca91f5616b8da90faa269c520898d071229123eac7d5135226744d2894913311f5630a8da904f236dc521898f141a0ad43b1892b1252216c4528b9b09be13841b482fb18620a440bb817900821f5463b8ddb147e211c37183bb0c720e8c4f54ddb8c1219e451c4db79b5236dc4c58d811bb3253c5ac8bd09b6f36a46d78d81129e2d646ec8db71b7e285a6eccdbf1445374637686329b6f25543f18de110ce216c13c84bf066e0ab417d8d7b05220b7416d8cf106b202fc061815f02fe09ac036880510721f2430781f29b6319e432a4daf84f22eba68fc389142d204623e84a885af0b5c4db43899b5e36fa16bc5c9059e20446d483891a3e36a416b8db09393189452e86cb14ed0b5e6d48db7135225d44ce89a5133619c44e4875f1a6224ac494887b114a2e6c57d827f0502137c270879d08ee047419e82d70ffa148c1b387d09b8b0cfc19e88429b7f0ad43b14db79b6e36a46df8a43131e243454f8bd09b7f2ccc4c589499b5a1d8c19b8949125136de6d48a271666260a1c4cda9071236c6506897f1666266244ec09b0bb50e261c48ddd14350e261c4889c9a3f269c6d8898c87130e244c849c98c0a181c30189a3066e2dcc4a6895310f6238c45685391a3e345428e85d90a3e0514106843d018629ba1c4c2790712263c4e48baf914a37824e4c279097e1814303833705f62dcc4a7894d12aa217443387e305ba35ec05f80c312ae1f2428388050ee6)))) (q (q (ReplayFast.packedGroup 6 0x124c2ef4e558d5607ca729c3a30c7539460bc8a6e9c9b011c2704c0584f21fdc14887d70086209406346af963230121b2c09b0d5e289c4c782ad06c935fe08985da86cb153c60a894116b2217445a8279060a1d8c6788e2b0fee0a4448f8a4302ee05e40308a31098621541bd83650c6e1f2434987ed070e27aa357c09b066e39344c18d7f0d5e0ab413c83051ca21e744a7894d10ba2e7c4338291123e0b740338a1d022e259c2708b0f1401394613c8305023616a416e8a0110d22174148891f00ce2874725cb0f12cd1abe6bf89830a321abc1568279060a32ac725879a995709e4182870b048e287c16d868110d221ac42e894719e2247c3bf817719562872357c9830a320ab4728429584f2250449d885d10aa219416e82db02d61abc0f9801f02fe031c03082949ca309e41828e4f16a6392e4a7894d10ba2cdc4338e2b0fee305416e85571c96207c3f64e4f84f20c143f987f9104a393c60a877f0aae15643f68aeb8fee084c57588589c9f09e44a0893b10ba219472582dc9aff260c13c830514460ad46bf892b12522cdc4338afb0efe0b6c3cd86c70d4e07a437e86bf144139362a78c1512762bec3ce85990b361e6c182827910ca0b6c12382dd128222d428c8e490fe6209406380690989392e13c8e2b052201840634e4980c21312723ca9d10912d3e2d38b4e9c8b11dc26f4ba18b4e2e845c54db58b3236d204dc09b1321390e30189a29c8301940534c658f1612446324db98f1e1e3437c8a8480bf1fe452e8db9168e130c1c683850fda017c3e64df38d062db2439c6070c0a1f32180c59509c1026e04d8301144a21cc25689f090e7289c4c182fb055a21cc430890d19e237cc50e4dfb8dfe2882430c2ad05f60cdc13c885910c2216c4328afb162a21bc16e82db0f361e741ad83590236091c23c80e304da1fe441387ed0292019c2628449098d21ce4c18a27055a0bec19b8a231c8630c4439894f12aa2d643f18dfa90e7260c5138a23066e0ab417d8ad7143a1e6c3ce86ed08f20bec3b18e41126a04544394e43964624d46bf4301860226fa71bc37b0c6d37364a483d1158530be0b98206851b0a3461843019b9a026c18089c096cb0bec5b248478a1e38da180cc2f0602211c6d6898a908f0ab418047d38482092c0e343818ec624ac5848380851b1d8c4948afb0f3a16642cd879b1256216c7158867161205e413c87d310ce2c240bf8179030609e42a68db90fea297445287070e16091c423836505b60a342634e418a3239023e9c83f0fa6130c1b288a48fa71f4c3e888250ffa031c171c24705c50e063fc87fd14ba1fb46dc8381107e1f42720c7631256216c715886704f21e343c582f90a720b7416d8ddd107f01845a343818702130a180c519185e0c04720859b0b320cdc41f879b1c862c8c49a87631379390e13c833705f61464715829100c226f43b1892b10ce0b746ee82da9c83146441f8d809b6b2d8c2ec483f929e21743fb8e2b04f225543f1894d10ce0cdc17d8e2f06b20b7416d8cf1052209ac0af883e860309e428c898b066e0bec18087630f361e74495859b0b32216c4338e2b05220b7416d80611bb930be4bb82ad1b6a30bc2ca8e3d896626c2617c9771c7a30bc4a78d809c7f0e2c3154e3d9c62060c6c085951c7a1bb47194e3d859e1e343c58571064e16543c6822d03061bf4719868d0e9d38ce2598a029c6338cc19f8e309c6714647194e3b8c06281a71cc38b099538de349876e985f21746174db5997238dc2cc859b129e217471585191b6938de3cc89550fc638dc19f8e2e9c6f14644bb87991c67253c4a6886712aa1f8c7194e358a1e340a719c85d1c5609e419b82fb06b233c414882dd05b609ac1368179107f01840638823104a20fc0f987d10c1e21525b2c0671af62d941484e2d83f61afa180c9550fc62534433894f10ba0bec19b851919e238bc1808e2c9c6325543f18e2f85f605041ad4301860209e4108833705b538b64a7885d1c5625543f1894d10ce09e419b82fb1b6a0d6416e82910066213e02180c7104a213c1374e058aa23812715c279060638a603482909b6b25543f1894d10ce253c42e8279066e0bec16e82db05220d6402180c7047636d2713c29101ca0b72712c6b308821ada6e3c6370c6605bc6e34e238dce18e2710c01107d9387e33c86349c3b180c36586b29393180c38389c89c231d8c700c92b126a216c43387e31ba709e419b82fb1ba52b5e0c1867115ae33c26f4c1830c5537366e6809a9bcf25543f1894d10ce253c42e8279066e0bec6f34dcd9b9a12b44fe4dcd895a25f46e68595096627b26eec24716a1374e14882dd06b235ec1ad804301c609ac03688090ff9373613c8519066e0bec1568de90f39306e0218ddc97cb1ba43c6409b813626425a3cc1b0ec517562d285a31c1a18443e68a5d067a113e383879a87130ad413c81830ce21d844958b0910b6229460282930c0a181c03480610f921fb41b5c5431b91026e04d89b484d30dec263409b9c02026c134898f148a27f450d853b06d6290c15a876312562c2442d84c3071228c4618837b02ee1bb431c4389830637321b5c9fd0a76263c13c838914622c3c4b982b306d605dc5a384f90d1a12d4561438984f2060c2ea897309f61dbc486885910a61804708426984f2380404d897704d20ad41c4858f0b36) (q (ReplayFast.packedGroup 6 0x14644674de7860a09e41598de710b22c8c432894705ba305408d85451c9d38460b58e549033217414842d38a1e239a14ac97705a60c1413c8819066e399c4d7854f182a24ec4328afb05ba1e745a9879b023609e449d886505b6091c01a87f31082209414a4e018c6a18e434983a696f72dec60a4de78566304a60dcb7b05212066169830504f212fc6f3858f0b360cdc70082ad1c4e20644a0893b10ba21941488c1b05b938062c784bf0566380440c4e03895612b46d44e018566251c3f18e4a99bf1c241dc8cdf1715379e25f83371cce379c3ce4c93982a324c2ec4dd9855e39ca6e9c0b7017203fc0aa4dbd89f61dd25b6c68716d924562878914901b21d446e42d3937e02fc3df8000817f000405f87790f8d0a3636d8632817f0b4c4a7885d16b202fc512898314460ad43b086610ce2380c50e40bf85a636f44c582ad017d088646986c2817f02fc00082d31b7a27e4520898b129a21ec4a7885d04f238ac406828d142e14ec452851d0a3e105406180c104422ccc51d8a2d0dc61b0c35e88d30e7618d2406c2d3017e36f44fc8e31131502fe16984bf017e163c4068e00817f0b4c6ec880d1316290450b8e111cda28d415684bf12aa1f8c4a68867129e31fc42e82790fee0cdc17d8e2f1ba60b7416d835919e20a4401980bf018605e40e281bf00da312470a4e6d9316253c42e82fb055a2ccc6788a2d02ee31de33c8c769cd328ec3018a2c9c2325543f18dbf866e0bec6bd480d85a6253c5ac8dd9185a12fc6df898112aa1f8c4a68867129e217413c8dad066e0bec61882dd05b60d641488215017e030c11d826f00da20344284dbf9b7e0b4a6ecc519097e0b4c6ec8e019316379e1568de69b7f253c5ac8dbe85a726d41698d808d5f00441f4451b8fe620aa1c4c675002239a2171c4150d790b4e4de82e305a50c0e13c830285c725dc15a8dbf0b32166c25f8e0085a738445128a231b0227c44c182791cf6283c2d185a50712287473886af1b7e0b4c49585430a36219c53b8e6d14ba0b8c3cd45d58cfa2db2169c983056a09e46df883f12562c2442d887b114a130c2ea837b14421b8c31c817711a633c436186bf082a1bf429082d30f3539ee4c182b513e214647388dbf1256216c43383370f362d4c17d8ddd84f20a4416e82db00c2046c6ee4e119c223604146c58f130227bc1468a169aa71b8c3c843038606354a73cc44d14ed39de17d82dc9c2336044bb85990b36384428c89bd051b0cdc15a8dbf1256216c1464e7582f20a4a61ac279060630d2739c27916c938464fc82b51c2139c615a8763153e38aa357c2b50d5d39be183877f04260b6a736c33f067a2972735c493076e0faa734cb6308ee0faa731c6d51195398619b8e4a800300044c840c785b60b7c14080c69cbf11442544e4b85fe2c3e0a3835a813724ac59b883680032704000809b1c960ab45874d4f8a9e353a587c00101362c3c725c98313020cdc7334b0f800209e404d8305161e283c19b8e4b10b22c8c4328afb128e0b743ce851b1829392e19b8e5f1c9627c41828cf10fee247c0bb8179143a233c49d8afb0f3a1a347098da8919f283c13c8305059e233c60a86c7089a152c3f884ab1b521e744a7894d10aa219c16e8635018619ec3e8860b143d392e5078279060a151460a89411276217457d8291123e1e740338a1d1c9636a272fca0f144639844a0893b16b22bec3b0879b0f3a198433586750dfa397c6d44e61860a09e460a8763125624a44338afb05ba146c3ce4e5f93be2db450f4b0f8002026c19b8e271cce397c3b18a17161e21645918afb128e39843ce4b0f9cce389c73484bf123e284458789651cc61e744a68b3710312c3e7338e6b12762bec5b98b0f13fd39ae73384bf103139a613c8305066e399c4f7854f182a24ec4328afb05b61e6c3ce8b53048e166c7274e678a7e163c60a8bab0f39399621e85d8982f045c02380c6800300044e043658c02199c313400186ca146404d8e6513060cdc1568279060a00045118aeb128224ec42e886515f60a4416e879b0f3a2d4c07280431956046c5a84aeb84f20c1460a877f089a2bac46880e901e60b7414888d590ba21a2000c279060a000446a893b10ca2bec16e811b0f39235613c8305182a1dfc2268aeb182e234443480e905b923462ad86138fae2352000cc19060a2b5c13c8c150efe305c434800101e62c641484001889a09e4182855b11a2235c46a881f004a1fdc10986d110b22c8c1708935018e1d8400080030cd6184c4294e6586ca026c19b8e65095a25f2732c2ad1c4e399240cc8191c4f09e41828e269ccb146413c83051cca250449d885d10ca2bec14882dd0f3a010c2cd80c710462024731806c9ccb146440cc279060a30543bf855315d639843ce894f129a254c40c885d10ce238c14882dd14ee1f5c0218c051152202c0188117021e01b42ef80a50022125a713cd5b128224ec42e88651c4d398e2cc859b04f20c147308941127621744328afb05220b7416d879b00b63772730c5990b3609e41828c150efe154c5758a770fea29744878e610f36253c4a6885d10ce301416e4e6184f20c14383824705b61b5c434885d123d2bae13c8aea9cbf09e4182892b12522cdc42d886715f630546ad82dd0f3a154c2cd8c049bff154c6ff4e5d8d3226b272dc04109c1396637f8a349caf) (ReplayFast.packedGroup 6 0x137c23b83c29f3312ec6b9c4b9001d19762318109005902462538683079613cc6b980911f3212d425583ad0656118432e8f9b007a16e42fb812509d93e6e38d85b5091d197638e865d04a61d427ccc0910d06129c6b984b509562faa048c683079613cc25384b5082217545e0865b0e3a00f42dc84ed011e024400c81af001d3e5e43d851d0a3e1e7423981190086039412687f30ffa297441287d110e6031413f88a49a63163c3af892b125224cc6988cc510f62bec471838d0716147c3ce8db50bb204641268d329f2b3e442bd8d0d14d63e4e18f878c9bdf148c28e811901d237ba7c8c78f0f160c845354f8f8dd20c943c74f8d91de217474e86269f17129c27e85f49f131a140d88656988f1b4c6234f879b2e26e2484cdff0bb2176c24980ed108521ae30186cd03d61ad416f886b12113e163cd8b530226090452e4f838d0a06d2459c02512221b5a30dc61b1d39227e0348e0511661312207c41f113e20921edc41307b6103a040c05101013e061b084de875311841d44f7f8b3e1e627bec45308693b4615e8ed09ef7182442a4f79864634527bbc225040d3dd607e80dc9ee70a8c15382c3033d3dc62ca85d89edf1edc3c54a6d871a0e145364f6d82a617ea416cae3077a108441641c78c023da47b387d3038d3dae253868308193d9e56588cb1ecd071e7058a5d038e086453b47d383521f4c32340a18112138408a80a09ed306047b3c17b14dd3d9626381831ec60e1414982970eb209f476f86250fa2087c3f84f6382fa09ec1494bbb9776131a589c06716252dee5bd8ad29ec31c9c76c4f5f8e461eaa7aec0111c423c841f44f5b8daa3d66188877e9eaf1cdc2fd4b138ce60e2c5898e6c9eab0c2c0c282969ea70eec7a8c58b09bd3d3e04485a109c13d3633383bb07161aba436c2fb04f221b27a5c54b0f013d262d2879c9e8f0cdc7a04063862e018c14b4f458b4e2e2a7a1c545198939b60c18e6d0eb22b327a0c6ff0f353cfe1bf86050c4d3cf62cf84e09e771bf435f4f398a9e309a79bc4ff0f761dca79ac33b10853cce2cf879c9e63162c2704f2f8a9e130a796c6710ebd3cae39485c10f61044e08981150f393ca63d8873b0f593c9e60c8a629e4b2cdc4374f2384fa229211ec249047a0d62790c46909313c7e2f0846b092d3c761be8a6e9e370c741534f198a7217d278bc5450f013c563df8b2e9e2715142624f118f8a2cba16bc30b05ad3c3e185828f042b08541ac4f0d8a9e3052785c4750c893c26131834a9e0f080c1a082f69e0b0c3c1ac4e5182fe3942714c30d1c512d5e3b18b5706b50ede2d383b709bd3c0e3e18c569e03212c1374eff8f3a2d4c2d54e57861e019c2a78efa8b27164c72b4efd8ee61dbc34d82c8997b019c65e8c269df72dec1484e6d830639b260dcc1b0efd3be638e82590cad3bde38287f89deb1b4c6f48ef388921df2778c04301893bbe63384e29ddb1a4431d4eeb88e63ba61b1841c9dcf31b41784d7f8b2e35fa746c0671d1938be19a8e2e9dcb0cfc6aa4ee38f6e1ea2222c443088a130a770cedf06b603bc07584c49dbf03d407884c49dbb16c43d64edb830a0c2c1474ed984061afa76acb371daa1df276bc7111be53b5658488a50c32130a769c71b0cad3166338818318b21d82768c14706b621c45ac8c549d9f181430387c89cdb0e2c73682929d9b13ec765c2c70ee51da62fd87690bed2d6e2848b5a9d9302ec05b812502a93b1e0a38c271166176a762c94511c6320a761c0691d830e341c28a6e9d7f214c49d4ebd825a0d122f3c15902a6179c09387ac9d7702c409481549d7316546c14cb58daa0c443c246e7830a32d2372c6e70dca00b275bc07b05453ad601480270df5335666a8648971b2e341f54eb38d32104a1edc37708fa0f6a758c3bd077e297a757c323064a00b2567c78d0f160c8c1928ace976f1e343c5863502122eda756c9410efd3aae1b783da9d531bf43a74ea785e2089c17b4243848605940f84ea585e20bd412d8d5e9d47066431a4ea1861e0ab40c18e9f91de21743128e9d8eb20a3a74dc12902a53a6621f838e9d2f181c74ac27b10a929b60be8a6c9d270c5436a877e9d23181c13d88a49d1f29dc7444e8d860a15141488b0d09893a2e09580929d1311d40908a5c9d0f016c13e82909d0b19c43b04e838b462e2a56bc2b515ad3a0638886569cff0e946574e7d8b461e62108c21105b52a7e0338c2d153e0a42108c15f042207ca73dc0e911a1304e49d88750a39236e1578c128b57236c2d54e7386ea120c1ea4e71973e3072736cb0d098d2cfe37b8b3e9ccf0e1c1f34e55804a22ba727c6810ee938c62aa83090f01389e4708ce11bfe1fb20e4c2410496072270ac21d0efd379e368877e99570ae40a3835c980b18340d38646961f0dc422983a88fef1fdc4c84aeb866e2c3a467c33716e5218633e8b7e8fef00044e043b3859602ea14ac3b309bd02fe0a280f30bb5000613c8001017e0a544c187bf144a0c1419b82ad0fee27c4467879d16a61e6c6558de710c2250449d894710ba21943f18e2b05ba0d6c08d851b8a360522430c2ad060a1dfc3638861121a2b4c50e81771bd9233e156830504f2253c4a6895510ba2cdc43387e31c56305416e835b0a8a155c0878c048fef380c25f82ad066e1e74599894f129a287442e8b3715a61fdc575817702f2))) (q (ReplayFast.packedGroup 6 0x24a44998afb11c6323c5b9434d8b2a0d341aa8b6b16e544262a78595128224ec4a28b5915f6238c3b18b7306a2176a883c5450a413c1629d8b469cf30c3c4388941129e3c141ad8a63182a08647c280ef1cf1239636288e5185d441625d800e9ac70c7c6b14fd58aea3f52881c2bd12b53a6e2ff8e9b0be93de65ff8a691ef14406281869919d53de63c68f790f1543fe29d838b1bf241aa87ec18d0c6d43ee59b8af4a1f31e3c534878a968724343008b429b6f195c6db865aa1ef064c31c4201840200f287ac18f06460a9a879c65f0cae19f41ea50f18e5e1eaa6c9d0f106460c946c950f1854e43ac2688b3f0f2143be3a385f8a1db162424487990cbe1bfc50250eb80fa0a9a874c82b0291439e33e8bd8a1cb0c8418f802c9b2700b459f8d92a1c71ed4870d0df17fe0c7c68a50df8f6a3e42646c2a1191a0a9a7cac7c31f29437625589b0a1b70eec63950d98f362d4c6034fd7843e3f5a10ac21b0429435e06e802d025a0c7c0fc82eea1ab0aac1528daca1a71c5438b803ca1a343444c2866b145143463318671130d433e511853b142d3dd617a82ef025a3dd2866ce070ec5432e33181851596087c14750c987921962863c6010cc6188a2b6c6dd0d8115a62b6856900593f2e3018fcaa18b0abc74350c39d5e1e34860c233054d42fe2e1803ca17b16243d650bb8f9a29dc13d82d6a1731b2460850b783323a8c31b84611f3942d65788f32a167042419648299cc23c947ee4807900e20a2858c5d9017e3952857c54f19d142b637486be9eaf1cd47ab44b7895612dc03f4d67826a359a249c3b909260faa855c5730aee00b2854c6c30d7a097410350a784b6081a852c56f0ae23abc5f24f8f9f1e1e2a851c2330059428624183750869427e006842f0411427639787b09a63198c29d8d308e8717e43a185f6a13718046125099843e22ca84bc66f07160f9a84ac67d0cad424e06882f4a1231a74208508f8dfe268a82ac69d20a93bc6290851d02363bc2846c5bb1545422e3018a56a1131b1c248874ca10f153c2ca8c71129e25344a988b5173e2cdc47184c3098a137c3be87811ee20e3407883bf0daa3952755ceab03bb077400c508588f6397a046c08d001d420e3a79081844609da83fc04b018941f665c8bab1fb941ee0d781e2a0db0e2c8364c99993233a283cc23105dd07ce0b481f289cb16a43ce811d09c941de7ee907597563602839cafb10ea1e743cc851d049a11cc603507188660f52837c38b077641b63328b98a0d7162c2ec50699d7e1df2833c9cd030625e2492c92512ed41961568976a0c704c41a25061804e161a82fc9f520bb268450f8f3912d5416e6a789f10a8a283a448c89107cd41662e287290f51415e75884dea0ab005c0f2505384c200f27ddce5712b530463328c109b9b19947dd4a9f856e2a7a000c285000124b615d892c929719ec6e646e78d46252a2c2c6cd0dcd16062c080290b0930463008c109cdb19cc73640018f2a0002746c2791d19316615a8c589b9b17546e6486d855a21b272bc2af1cad0b5e15682d69cff1bbc73f48cb8cce232a6ebc3671bad36262468d88989f18246274e638cce398a7c4c71d1f113a66391865e9c230d8c74c421384263842617c259185d3dde0b88f769d17014c7454bd997b200f2828c3c91b0d413e2a7904d96761d9a825c3d5036a196a53cc14114f141262c7853f0bb1411e147829704fa01b2822c6d10d9e210a821cbb30a2541060b7865aa07f0de421a503d8a9e329281dc68d09f633aa81cc68d19d540de3ed88bea06b16645c5503380f640c616082a4a05f0be46b8502d860a1dfa815c2ff1ae140a659b8a62a04f24ac59b8fdca04b19e432b502382de06d2810c67b0ee93eee3008fba96bf0b1c5af501f82e2067a80ec31d0f21406e10286be9d5b01ec1534d699ad21d7a750c30f1d423ab280ccb090985405e34d8ceaa02b0d6c1af823f04dd2f5638c8bd4a0271c2c3cd8249200d404664e879aa01f141c72748c18b2a153c4604eab9d663aac208500d871a3312805c219043e0d7a804c44d088e178210bc21704dd401e3008646a00b1b243018c3d0c4a400e17c817705414006077835a9fff2bc43cc4ffd8b3e30727fdc79d1ff304742704ff786263fd62ac8780870f155c1c384c29fe714743be84150d8e1af27f8c38b19893fbe33d87709fdb3b541c84feb87762ec44464fe980ce0a5a7f3c0890b521382722c4791c892d3e5cd8afb169d3f960c982a69fc70ce4385879a9fc3253c4a688b5166e02ec2614fdf96f23c4a7eec2ff0efd3f6e0bb8aca9fb31e743cc87ed06720cec77b4fd784320d627eac7b70f1d3f4e3af8aa10c4d3f4636e8c429f9f026c3af4fcd81b20bd27e5c6c90c493f26404806a9f8f0c141484fc58da61df27e1c5490ef9358642d8b37062e358414b4a5b8a9e296a7e0c51d0d4a1e62665cccb0ef9395672a84969f7f15143be4fbd953a25446264fbb8a9e30427dcc8ed117d3ede6ef8f329f6b01645a34e7584f639d27d9ca5d1f630c4453b40bb86f62efc3be40b9817202ec02680969f5f125c2ef4fad88223aac2094fab806a20d40d54fa985fe26aa600c673030630044864fa7863a0bba7d2c2050d853e7615282a1020a3e727d1c2a11f430c6418d802c9f3f0a9415086350c6e04142308f9d846a00b27cdc5950f32) (q (ReplayFast.packedGroup 6 0x46348b68cc5125624a4452855117360a049008f6881b7036c01b800f041606e48f08174a40b281c510919d16e5480e0158029240616244e089bf1b06253c47791fca40714dc06d8039006e048c39885f722cd48061de84dea39347244a751ff937a47fc3af519fa33e26428ffc92b11da47f44df519b946228fc522919b14b233a21ffc40107fe17d28fec9b71376366c49c51fb939a274483386030c4d47e619b89cca3ef0cdc4e751f5a2b626c45b98f41144147ce19b89d4a33b0cdc4e8465185d60dec33084ad09663ca45f583ad0756170c2d88a7b0052100420186830d3a05544df8651055646728f8c183134d47be2b58beaa09f15845f54651a09e19448f6ca2d13e6453c662504f94762d044fb904f1441194636486e7152a24c4328875f13a547ae8e5878119d22d028f4c5af091d479e12d8255046d479660a899ea3c707f436151e182ee26f447e91949c7738ec50151df9e82456a8eed1b505e935d62e087291ae9476e8e78beaa3b32a1418f8db8a3af31344e347a78a4a1e9c35e51d58fee275a8e9c567005947464fb91d113f90bae25c82eaa3a33d044fa51c1820e042415342eb895a470417591cf8d1e2fda8e6ccc513892ee65dc84c2a39720dc4e651c996b21d844de4e4184c639028e3c0b30591471632f88fca38312b48e051c38d92194454a86e69da31d7c4958b370f0228947688970a3830bac25c8beaa37f27cc6628a2ca37b23cc54a8b1512621d7c26189f8a37727ec6628a40a3733e8415351b7a3660e9c01590a8a36b03640074ae799023d0209fca4313d6263c4d48a39141a25cc1dd813f00222b9a8d7c9e5131228cc50391af12d946ce2298371074d46062298371230146c66ec8970a35f0eec35751ad948628ec4f38a09146a3d041dd91ab9902313a73bc2791ced1e963d2894ea3530dc40075067a0ce264a847d08f13412e661dd8b98a34f0dbc1ea51a5947a1bfc51b51a385820a8a8d0caa10dcd467e15889bca33b02e449742eb85d63e628cdcb05148946664ea89a7121a26328cbc3ff08b20eba8cacfd3136d464e014802b06590fce1f9836f07554646187899e85d712b4175518f89d20f5267dc4a90ea51e9647786268ca3250c7ee42eb8ca200343d282eb0c62463c01e80d7026a14dc67d842b2301463e12f914b83fe05d253ec34300790bae3d28651001a0dec19583ab07e60bac3418699026a00f41a081ff16d229f25c2d1030ec129f634e83311f4a29f48c742eb9f4a0cc48a5853701ae0bac01e8b6904c60d040ba8d9102ee1a645c2518d9e5a263a3d2c651231a1a3c3d2518993a6271454f895c9cb3098c12d86be8f4b19448c683ff07e600341bd83ad0656462c0149189001200f406d82630a6e1af43d284b31b22173c34c8c4302ee0cc45c2c66111fa2e147e98e58970b2e14521518f91fa16243308e590c4e23ac54a8afb12621e744c78f2d1485396672c8a308f4b002406d8537007a095413187a50ea5463600683ab074e18c42299189a312462e09a812d0a6d462601e8b6904b605d28c3c027041519463289185807600e41a24b8f84f22e3a5ddcbbb0ebd460e4fb860913e9460634783a6a29f453c4f9517f8b8214da8bec8ef18fe45e48bdc8fd22e945e65158a03145227848bbc3bb189d45d631386e7134645be0c189888ca312b43284b85947628b451a8a411e822e143734e5991fa45bc8b98fd31cb228ea8b9ca2b0dfe28a28abc7bd0be91d9e6d68766a28f290c52289fd22ae289a328d1470ca2458a8b8c75f1469194634785c10e3e12cc328516ba2d626a28a3c00d0656451c8b1516f8f36253c4778b590c4e1d7c5165165a2ca28da8a3c5c10e3e451a8b6cfd3146145a651a898722d228a28b5ca43131e28c48b4c1831fa5459e13b87c70ea5459650f8a3513ea0d3450251638076458601c834aa2bf0b0c150515d948a282c2ca8a24a2a34544501515b943e165450248fd91fa28ac3048a28a2b3289c79789fca2af153c6625155941216545115153978a1e728a8c5951439453e2a78a1ca29b180c7e9514b8a6e0b9c3c846518c6200341d3845308b214dc24782eb07b219440ba51498ebe26f28a3c4ad075a0eac22c83f3091d0ff61fe914588b20e9a8a1c0d1020a0bd28a0c02d0856363289fc6bf0dbe3594849cfa1212504ae12f834a80a704ac029809696c30eec1f3889510ad23de33188f7200d04fe15b8b60823f04fc2ed811f014944f60d4913b8e06191a80cc38b203144e6534878ea26f1d4c3a6825104461a4413b507b831641ea5edc4a717b544d634890b6a2671c8c3d851318caa197c33f81b4a25f19fc896c18d158544ae33f8656a2531ed47bc512787163392892c5b719b5448e06b803ca243207c062511f8e422a5a88ec8512029446e0be87c8a1931a2c8644ee38b763b8a864c72d21912ef638c8bbca2330c3c1ad4e4184aa1d4a55ac48d026a2ad210ac21504da072a0a1c1431c81445e38d871d007944563aa874d045e09da889c82f0fe1444621990a8a21f0f4c01e50fb8202054a790c2ff1c9643ec43743ed87d23c841f6510d8e521ec25aecb371a75028e15f80110ece2d74051510b88fa0f522f9c01d016e02c42f98510a21309cc3a84ef78e0e3bda733c4451ccd3bbe777875e991f0c7480e82a300ee29aa1a6c5950a9e44243c0834d0ec6) (ReplayFast.packedGroup 6 0x14c406b85370b1226dc4d789b913623f4c311920d1776137c270821d00820ef45374531895a12cc69384bb010605542984d2791fa45ac4c58a2d134a28d451d915503060ab437f8f8d1a4d14c647e84b322d61d7c4948afb0a6226744cc908f189914c625684b30ebe24c454e892b161224a447e916922de123c29882f702e643b404280b3136e26bc8ca8c330306255a8b7c8fd229606944db9195189245ba8b2c4ad027e0cac25d80db24920bac06d813f07fa12b41d6802b155a0eac34e81a3080200a41f9832b232e0dec330910522ca23f48f691bd0c6245ec47588f310a62c54919921b050e4942318d1f113190ff6256813f0d060eaa09fc6790976003c06d8aad0c6204fc20084ad07fa46cc25985111f2a0f641d3802b00520bac7d28661096612b4288924d065e35048a591e90dfa26f43af8931153a26e456dc9bb136232444d6413f8cf218c425d868f027e2b6c00780db095a46cc1d38459005600a425983d9155a0bac8b2c32f249a0bc46a08531229617d439d91e8a28f1fec3594adb8976003c25984ad155a04fc34791b301b60dec3308fa50d2248648a3916522e245543af892b12522c2457d92330dfe2b6c62689ed239e331209fc0db1f2a12ec00784b3095a036c3c88aad0d1e0e9c01491b30c620dec3308fa514f61a4409f85892495494e37f8cd8a1db162457d8b9b09c2281c8768a0ca49726f43b3892923b72e6c174d215136104fe00e84b3095a12ec041853701ae0ba40aa8097016612cc25d924b027d46be10282f69a6f3e8469b91b8955b12b45564feb93ca28cc7f591aea353062c8184aada3b62ab257bca41148a28dc5058a3d13d21d7c3048af6955b2ab41d58699235147fe2a789f6a3532ab406d82eb235219848ff52518dce296461e51ff8976003c80e8fa506f647fa8ded1ed0c4e3f4c8de89f91482153c51151eda3da28ba927d0131085493606b85b30a6d2ab634686311c3e2ab28a5d14b00792ab631880db05d646a480e837b0cc21a3c1d3843b24322ab492684b3050a0b3c28c914722e245548ad875f1f3224ac498892902b62c243fd8a9d15f648cc6248c4f1e821bfc30481a508ea048419c885302ea29740f4889b05061adc001841ca49b12ec924cfa5001d2ab606d82eb235212ec318868f074e00a490c845900560dec924924d0b5e16cc556800ea49b12ec3308537249a01644de8bbb135d493615382e91382492e4de89bb249606940ba800ea4971d7c4988a9d189226e2924d141126e47bc38a92210079486690c80db05d63e6479485c1155b14c4556803ca2af16c48ab52478e2645028d4c45306563e8431882ef05e246e406c8a4703f246a22e6c03b0b99036e25680daa48b28a44c3890d1341490652c862281b7036c92092438d320eaa920c68d01b548268db89f4a39f483c50551b7a41228da76ec2a705420b1403f44d98f763b7206dc0db236e13642b591cea0eb41d441b521387ae13b256dc9df1402287c510898315b6267226cc9bd236e036c8e784d90a7218c433089bf0ebe24ac59b8c6d054e480e3c082ff182a264a8efc2ff061e264a8dbc0db0cf226f4909920301b646dc8ef518d8d2246328efc68f0cc22704259875f12522bec5cd92051e8e477c4e189cf138e48fe2ca8c1ca3bf0cdc8ef8d80a36f310c8db520381b6484c8db86910f161e443e1893708a6480a8dbd21301b619848db8679137a26e44e089bb0dfe1d7c91ec92915f648ee65c89aaa4732bec4dc89bb0dfe1e64911d2231369334637f8cd09e8f287c7a389ca95b7182415a83bb15b52bde37f8af7172548de19b89c2a46b03bc1af5171a46a45c43af8a3b13ce282437f860919b148d6495892916122bec3cc92330dfe28dc4fa8f2f143d48ce51e8a211e5e27da918c79d233a1bfc8fb522f925248b657d922b8f3248a64dc92278dfe26ea912c9d51396153c4e252238b2a26c28aad155148546de25691b6a40344dc35f51d79972475c4e551c98e761cf42fd51b781b61a4434792130c620dec33091b3074e46dc35e86c3126e116437e871504024884259914723921fdc90e9200a44316cc29b81230bf5487e1008174a43b272c2ca89c6a42729ec909521b932e3cbc4ce52198b860bac7945213895a484a90bd0bb14b948564d68c1d1371484e17592130b623ca2909c0db05d612cc794837b0cc21a3c33c8589137e26f43af892917364844662854f136948464fa89ed183a2762907ca010a9e27b28c4d1891325444e8898186a41b2eec0798cc4a4170b3448d52098a9e287a8f7c6bd04ba1b0a1ffc18902e9036e06d83ff23de481e25688ad065624da901ceaf231b1fdc4d543ff81b60dec33084ad17d60eb41d5832b00561a0c34e86bd0d8624dc85487130e2a05c4100918d0b660ffa8c6c6fd231a451c8e4d193054e0a8402c82ab2392274c5dd89c4a393472465c404d809a003a8a4c2010d7d03560fd86c2819b033406a9148a4031fdc4e989d723c336b4669518d8fee274c4e6897920ce273c6d6876115420d928a4d149005945b638886bca29338b4007407580ea003a328ca0b146e30744f4420b9a0a264206dc37b0cc2194425684b309762fac1d683ab232e0cac014802b08761004341869d11fa480c3c587c301b614dc2c4820b1b06253c5ac9148841728c44eb8a43144e28e44c789fd141a))))) (q (q (q (ReplayFast.packedGroup 6 0x26dc2018337137626e44df917520263f2c3cb86c91892313c6748c3d06c2112410d815d15721acc23a87d903e13cee4e786ff13a10f361e689c09aa73cec0cd8a851aa53cee11886e303263abc21590a8988700e42d98b288c5f241c4a843cd8c5e18b437683cd18863cec31c819b03262a148548d5308563aba79dc9bd0c5e1bb41e68661135626e419b925c988718bc62186ed079a4632621c6ed0aca310a693c07705512d36305864490d324ac59b8b59060a40b436388688c5f2704316862f169a1b6c822462f8c5e26f2490c803115e349a434c869129e0b6c3cd81e91e7518be3178b4d0db61a44316866112412bfe1dd8931153a2bfc5c9864b067a0cfc3068faa9c4b0c1413c82da92431d9c4948afb135632e437e89210d7d349e1f483eb088612625a6c9c10c5e1a3c348866116990b46183830905a238946e24b4d937a1d7c495893112522a7457d89ab12ee26e44dd8c4f18923d044d683b9076a0cfc7058281123918b631680da9487081400746bb8a6e1aec17a462f879a18bc36d86910d1e1bbc5c3866114862d348dc8fa300ee0b325a6c5890d8e26f46d68761080624ac52290291351290e06887410e7e1b1c33084ad14863e848dc91c105e203fc19885fb096646b457b875f196224a43be8afb169a47442a78a26948712b42598a42995314ac4f445f39b5a32a44c84569925e1d7c4958b0920be24a45cd892b166e17cc2b484df239d17ce68c924b0f020eec295c9d90a9e277a24ec0db0c724a0c06d86390a561a3c34883cd0cc2234c693819d001212748b287bd24da03448a182f7068626fc25682cb0966025c2f989bd0ebe24ac58489af132226d479c895aa2cb234c8b2834105ce2a9c13b917f0e3e11ec3a9516585ee448e068926c893b036c24e82f50e8e0344016853508c9349e0c88f9896972a9c17747498b822a8a295c3cd01b6198431c87490a56066c0c98b4b05f214e44de85690ebd34664f483bb141515a64958b370f0226fa295c7bd0d22234c68c85691af214ac17a4d198f7a12b4830474981b618e434883cd0e92066c0c98b4b1f42116c68c912306820d0c13b8d270ea5448e17b852701ae1ebc3908d278e3e00f25a5c52b24e51d2634883cd11a61d245a585691af2127617a82ef01a20d04553802d04ee1c7c24e875296971a444698231032241847e684af001d1d2634888d323a608ac11882ef06820d0c5a5803c879b036c93883cd0c7210b424786910e76234c35f448fa3b21e2a201cdad08050f364e089bd0d22036c9388639085a234c7ca8661079a06440b78a850f161e443a3873b0e920c8401684650846123c19884b30ece24a45a6cafb23ea2d32247c2f704ca448a1e6c69124e2036c31c842d1b5a234c330819d04623f341e68589080510b680e819b15090f3606d92710c723e543488661033a08c46dc87470e76003c3b38931153a36b41e6842d0ece24a457d833124521e6a216c19d0456234c93480d71a4d0f36216848f07620f349438a3322b64592943cc4f13752eb65d6879a880b17ec20285f8a0bf417c51b5271a4e22702934c8d324d20672938c9bd01b64114938528383263e62938d2711db24a0434880db0cc21d7c9418638a50b1bf4716528391a61afc37e8aff06620fce1f9803c9db31c5c76c4d499cb235228e9c56323a541e683c819ca50310c438a86bca4ff0504484527d8da23d626f3c3151bcd49ee18a878088031bfc2008c4ca4e312b493852798dfe335a93bc3b51c1541860159060a08b12ec8224d199a3244da925d1cf249549be6d6876712522d6457d926ea4eb200c451527385e20bd412d8208a4e312ec34786910966290c06d9044a4bb49744dd50458c722b6e25c8193001d290e33089c115b628d44fc89e7148228ec4d291ad14120cec19c8a43077625045d08ff7208a298a56dc6610ece24a457d8dad16b249bc4988a9d080626e43cb8adaa4df1e6c847926f1e8239e451b526f9cf228f2936c231065d49ae0cd863894872d645218767146a0eec4f34a4398fe2d643b39267148549a611882f2a4cf28d46278a3aa4cb0c7c54052578e421eba06dc0db08be12b492b84b90759498e18789a4a4c3089c3c6525f866e270292ec75f0dfe2bfa7e7d1bb1f9e473292dc52b1d4d49667d08edca4af12b406d845f0d1e12e41d35255982a268a925ca0919522662924ca3b198a27da8f4c4a123d1490e3008b92a4831d7c4958b3723d626fa919c2ff13ad48c611386c295530c7c554522196761d7a90dc7c52441246e03f891aa37b23f48de52198b5e16cc01e5207936a47fe2a789aea3e347fc51051bd91de31fc3119178a343468449c89a2a34324e46f48988a32f253c91540db8972036a8cac603248230f2877d0ef0bed45c6511916f8a9e41d28b5d2310f3145a64cb818312f92ab655689e4a2cb334c37f89b8a1db1d7c8d087e49a4f00f40db82648fcb27943f28aad94663074503453188fe12343a94403a452334a200c94f0c1231fc5c943fd8f722c2a1f9c0d705ed0eae8a689390d9218c2195c489091a197a175c1b3007904fe0fc817481b712b406d92430d1a036e25d84b3095a036c55682eb06f6198409f83ad0756465c19583f3005200ac21d840108060ff48b2878b0f220be453d92070d3a3e5439d88fd0346003c0ad8d270ebe24ac49488ed1736) (q (ReplayFast.packedGroup 6 0x17c8ba87f7041a25e4590802c802b3f4436e80db0cc20052496c60118b20aec796892b11da216c14782d706ca0c342258e16802b26bc15d8f2d19a624ac498892912661c2c58487df15f6238c00a47e78dba10ac251856f08c90d4e2ed85d902261fe44538497071a111c31140158f3a2e2c30086dd0ef21a8c1ee833b187e358c00a83530fb310ac251846486a7264402fceaf0f2100563fc87e7057614e454285db125a08341a9801500be05ec0e5419f879a26dc0cf8976843338c46e2419f843206041e6815d0d420f743308f2d125624c44948933166e2a7457d88e31a5e067c4fd89f11eb63bcc5c5879d067629743fc88a722c9067e3e38f2d0576334c0cf86fd00561b7c21584a322ce1d4c12886c084330aec10c419f8c0224ac476892915f61a8c3ce87d91cc6067a10cc3cd02ba1a840c08218a0bf0bc417780d1110d08664d786610c021d8449588ed094e1fac351905f1cc6067c10c505f8cc21d8425387eb0fb324c454e8d2f0c0224ac4948afb0d462e2c3ce81bf033f067c61f89a6837f2cdc77988d883030f340ae86a10fb206fc4dc89770cc20aec3b08181135d402649988e3125623b40a390090bc2110c86341818cc23f4436e83dd20be24ac47688cb0c0224c454e89350fc61f7c58487790d4630fc7eb81811ac7358c4ce505f9fa2417a6b1c331066e272c80e8d631509417e33083dd20be26d20dfc1bf13711fae36f80db249506fe4bb86610ebe06fc3ec83cd0fd61a828bfc4970bc1417e4988a9d1a5e18044958b090b2a16642cd905f22fe1ff23f5c66112622a74300892b11da24d43f1892915f61f7c58483dd24de27ec3f58a24a4df24ac4768e631de619844988a9d1a5e2cdc4da83618b32166c52e8a770aaa0c4c3c041bf8cc21d7c1e686a10fb205741b08285037e26fa697c1a90e16401a0cfc33123e63e841778d2f05e207f40cf8a47054d086649a87e3125623b410c525d93f60e348dd91f5889a188a0dfc9af12563bcc4948afb0cc224c454e901311da398c59b8b090ba614649148b53200a47d408982bb125624c454e89350fc606fa443c1fd005906fe4768e630cc2180459b8b0907ba3fdc1ae835b14ee1fb417f88871cea2294400804500060f0432481bf0c4a1dec262524b8dbe10ac2b18464a00324d43f1892b166e0c4c80087809de72cdc47686d31de6431a1b0c6610c021a8c1b089a7187e27ea1b0c66106c214642e9892b11da398c9148dad16b239e44c852298c0224ac4768e1d12522bec4988a9d20262cdc58487970242191423a91f5a00a16aa1b0c92915f619844988a9d202624ac4768b3716b218041ee899722d20ad477a862706c21e5c73c51e1825a00f27e8c5651fa1476619c879aa35b10ac232518d88961df27fac3171fe945fe4448e749f8b154c7e25175804a29dc4578a5d092e044c2ef516594ee125c2aa81450bb9432e112901e91b33fdc79a415d82ba26ea3f5c2bb0b3616642ca81810f361c2c3fe88891cea017c10ccfd71195060615d859b0b321e5c19c8c0520be1ff446581810432087c3f581cb11b20052802c5a914ba401453b505f8b36017a802c5591dbe1e0273ac005034e0f043244e1d871a1b4c311415d82ba26e2141c4711dd105760ae83cd0cc21f64141897683db1e644a687fb166e253c4778c991f961b9c61e8ab90892086c07a846f03da3ba260fc92b126224a44768b37153a2bec7e586e719d230f462790131e82086c22480f51d1d0a0e47e82bb050523de4768b3720090a0e37f82850a321d8447b8cd3125624c44948a9d15f6313c7a084750ff6069c0d486ff1d1220ec65c88a50506008c0f88e1c8507226c41d82828fb30f344db415d879a23f4330815d0ef21f645158a33134626242568c3f13ed242e15a86d91216243c3fa80691cea307c1494c3f83060ad43b0892b11da189c1c28c59089624c454e87df0fa624d43f1892915f6216c61f870921960cec82f50cb856a1fe448586d9003e432c13e81c6a0bf3f5c36c890b121e1fe43fa8113061a0d6a61fc183056a1d8449588ed0c4e0e1415a876112622a74322864712522bec4958cd30f3611d40908f231c151f661e6815d11fa1a8433087d9130e26845148c590d8e1b3436584ad13ea26844c382b50ec224ac42d8a29030649144e7876112522bec495885b11da417c3828c3f0f3a0cec4e48069061a0a5a61fc7050ec224d43f1892915f624ac58488ed0f2e30fc77089c8987f044c2cd835b143e0be42b28c3ea0bf1d844948afb1256216c5848cd30f36048419c905f1f2a456a091c123228703dc0a9505f8b12146426e905f0b32287c2b287c3094e13cc2fa505f8b56210c02f827b1c511f661e68661095a1d9c4988a9d189224a457d8f4104921bfc8f08c4f08ea24ac3fd885b11da36b447e8519136e1f644ba89971d12301419b8c3b1076226c45282838506000c20e86b10d6e1b3412147d98492048423a85850fb225f43fc803518761fb441a80691ec606aa3ecc585049211d419b8c5903061f62822c2430d6d40a60128f8111060e3a2b0c5611f150d863b0892915f624c454e8cd30c8a1e6c744836110fe0e3a558cc3d050e22923ecce890c4e1b2c41d889b06c2090c20e8ab082bb0f34330851902b9100e4d08c37145105763b3892915f624c454e892b0ff62cdc476926f11fa) (ReplayFast.packedGroup 6 0x8643af892915f647cc3ce4219953e06041e68aff043226e257fc66115fe273210cca9f030219843008bcf19be2f143af892b126224a459b8ef3153a2bec809879d183e27c44e282d10431307e3ce8a5b91da180452d8c24978b2f3c54f81810cc21fac744802d01c22f143008cdf0f321e743858c1f1b02271260fc6010ebe24ac4768ef3184a1b546e28c1e9d132f14106860119be1e643ce870b1b02307e4e2875f037e24aa5e7ca9f0302005434e866113862bfe5e28d808fd712943f54a9f802a169c0c086610ebe24a457d87990f3a1bf4198819f0052450252dc6d5037d0d4e654835313bd21a62c28a591d2520c68889030830306044de47a5841a0a144e9869d13ce27e41c581bd0cc212e425d8fdd1fee003c36987f502b638b441886fd030e1e9465c47e98972036c92591d3005a12ec068800f235e08141ff812723921afa2d3c6e1251506260fe8fcd03110fb6495893112521fec54e8afb1892313c7a0824908ea3a241da81210ffa226c4198c3902ca06aa0c0c4ad03010b4636a83070efd08de7ee89aa830308dc1e688fd002a1a743308519030228a48b989e1145628bc4f9875f125624c44948b370ff62a7457d8c49189e32447a0824908ea0ed40908e890b5620ec44d854f18821e0436886cf05a2107482243af979e4a6a0c0c237079a23f400a869d0cc232844958931125206044768a9d15f628dc51e89e913f64a6c6248c4f1e820e2c61d86cd075d060649583ed166e169c3f490af030228ca3f4ca1f183e28822d3c92b11da169c3648c25183e278a2d3c92b11da38742e9892915f624c454e8b371612146451989e520263184612821d24522d4c80284b3140d0fb64fa8c1f13ed0ebe124920d1d1d004e36486d313ca27dc1c58559186629dc3f488a900260fb211bc589002a1a741e68661046e1b1c39f87410dc235941d784ad145e27cc2d3875f14b628721d7c2370dbe359437087410e7e1b1c94883cd002a1a7433084ad01c216241d785a70ebe24ac476892915f624c454e8b3722924a4c3bf877d060e32a44348a1f213627c2434c5990b36153c2a9924f13e9169e8e985f50bf605442598516846f12b494883cd200e273451780150d3a2784514823701b616240de866113e61d7c4958b37254a267c13c8305182a2a7c29c914f12d2492c016815121de13dc50185a710d21e5c57f52a5a00e4a4411b8589002a0f34330875f12562cdc51791112062453c8e5503181b6492c8e9802d220a1a740c583ff029a43bc2599030a00f08dc06d80150d3a1984256900722914a1613c8852a29327ec4f48a370c0231843af892b11da4a6c10e8b0907161a8c8a48a251b964a069068e16a29327ec4f48a370c02318410e86a324964a3c016844d01c2385a803c6610ebe4a4411b9111002a1a740de8661125624c44948b37153a2bec8a49281200e489425d892915f624c454e892b166e003c1ff810d250a1664718854f0aa627d44cb90130ff23a4c3f6528592562cdc28c8a1f13e24a9413c8e93245221a2803c7810efa087c8035281a222036c925802d097603842e9892915f624c454e892b0cc24a04259928504f2214c434860123ed4a1659b8b0911da26844ca8997250a2662940c92915f624c454e892b166e14644e28993139e003c7498ef320260ffc3f69229021a2d4c3fc5149846e4a4400a91490976198434e8285252624ac88881bd254a026c2a7818113e90ffe94083ff00794a964768a1f13be27c400786011de60e2c0ad8c25159a1b540c38831241a1fd20ecc107238207641515111801a4442949c9cb0302273a8a4c4bb0b12474c25c80db249600b434e84b3001e452439d873d0bea17ec0a88516a2934a040c5869d2292053487790318a2e01dc81852858716180477990130b4e3f4c863821d20090ffe38b9148846f4a441e682370cc21d7c4948afb07fe2732803c7810efa1b4c94285990b36401c60a8309249e2682942cc151339401e4c99293139d0ffe25c84bb19724a140074237a5220ffc00a4189801e06240fd823687ff19843af892915f624c454e84b90cc212ec00781fb1c5a0ffc37e81a50f36401c8fb52a3906e273a950c83713894a7641b89c2a52316241e680150d3a198494886c71aca12b4068875f125623b459b929d253f4a6c517529d8d8e1df43bf853905f21aea94dca3713d2426c4fd529981a2474c35d9297820217ea94ac42b1f494a4e6ad924ea52319843af892915f612e494686bf0d861bf429a879b06620bda849d0930059478e29491e2a51f27a47f889faa4971294925528b863209d4945528d840a4412945c1fd032a08da944c2b915d549c670292678bb229dc23491dd9152358a539c1fd1c5a29cc8ee4c81946a28ec37f81ed0f323204933526f928239e48bac33911b1459e42e8e7898bb009453b88af18b9459638483bf0c89317652e849718b9005600a89bca0bf125c2ec4d6394ba125c0a085dc987f398c52c8f5a83e723b44338e630fea29dc4208a5d02360b7c0f982dc9643264c62c8978833f3e8482f4181925624c44948b371de62a7457d8f5b20260d8200ac4ad002905760fe86be802b26e40c083cd02ba1a840cf8015136d1f9e3fb89cc802b1b7406d87e707ba19847e8801512fa1d7c4958929126623b457d88e3130618043cc8b8b0e160d4c29c854d0aa2))) (q (ReplayFast.packedGroup 6 0x334400a882f0cc214642d38de102961a743af89350fc618842598f990012062c1ff85c3181a3ca4155833114e627ec4f889c51c962582539c75f125624d43f18b0911da1e1402c82a705f23b448db84c123da431c7eb8e328f0b13142638ca90716453c517462180ee46a47cc41d99cea282a0a5c0150e261afc2d38de1004e444480f814b03b200241668c0c83b3397c007414b8d420f746f08027002a1c4c35f901f0b4e444401481d919a220bc33080771f320ffc2e1814b019a042c17c84b321aa3ca419889af137e481c4df876112562cdc73a89350fc624cc4718929173624c454e87df161223b47e792a323961e1431086010daa29ca73ad1cf106e271a72fc07324151f663ec80149c671d7c4998929173624c454e892b1da2473c41689be9bc3005492387d98e2638b43ec86bc905b453c8db882d244929ce95191cb1c0e2b8c70e88371dc222143e989788b4f005438985a70052009c84986bd040a1f6625d8433001d169e00a92470b4e076406d80150e261a843ec802d1f4229ca0ecc01503b220be3da882e9ac71d2453e41d999a200546f086a11ac604240ec4e1b8e9200f26f0c69d19a2378400a4e07906e272a6f0d0610e26358c08381090d7e407c1534d6f80e2003a6b1d061248d334600a87130b621ef43d44ccf83fa3f32640c2b11341235e28582c100ee05446b7482fa14a3e3a0c3cb370efe3fdc45283110fe2058441781868abb009446b855c98cf08140ba4c1f81fe04041514bcf92ba20dc4b84bc598ce307257bc7531cbe1b02416c601114a09fc14088ed1c3a15643f6889915ee1f24373882c95ff1b7c94a4af7870a2294140827f0f9122163f68a770ff222a40a0917e8f4b09f43e843eda03a1cfc7c843cd8c021fb453b81c7110a1f244548d630b2e39d21d7c7010c8a11d49384015802a27021a9c2510ea50c7e2b2878b0e824a5c53541bf84b60bc20c4c2331f39005600a89bc830320e412140158312005434e83cd030219843af8931153a12cc8bc4181937206040df86ff247a32820dfc189137506064dc81810cc20f3400a869d031206fc18f84ad19a223f43bc89f718c21d7c495893311da238c612821d1f2a288470d86d92032243c2a887f4863f198466889e4837f060433083cd002a1a740c4835311fa12b434e81bd0cc214641d78f950ebe0c7c49588ed0ef228844fb8c61184a08740df85510a9a385a1d7c3af096607b21d7c7c31f210d4e47e8539150a15942b5820d0ebe26dc4948afb037a14644958353037e34d44f2901913ed0d4e4f1901913e906fe49588ed12622a744948afb037e3fc44fb831f8dfe0fb20dfc9e513be27647a08c4f189216542cc859b1876092440187f90fda222c1e083852419062600a869d063e279c51a81bf030206243d2894f173e0eba0c4c6dd0972062454284bb15ee003a18fc1bf0302005434e83cd0cc20c7c1a98a28863f0c7c4dc4af78f16081439d86be863f198434e84ad1fa20c7a46cc28b17750c7e3af892915f61e6437e879d066223644d7875f12522bec3ce87990e162e2c49988e30c0224ac4768d8113863094630821d063d236625c84bb1b42003a18fc9cb138a386c7028f34837f06fc4de418984ea1b7425c831f031106fe1e68181037e26da3f4c2fb05620d620dfc4b3037e3f448ad41bf8c023f44330875f12561b740df878b0f22229439d89370d7e10ac113805f005a0c842d68595138e09e44cc45ad939609e44ce41ed93b616544ef41bf8dba2a14294893724c21b0a0c0c3cd0cc214640c081bf03da28b46408a4083db146433083cd002a1a740c081bf09662bdc0f69173199e45e20f6c8fd03da278c519875f125624a44768b3715f6311c2d68ce9187a03d47ec41ed8fd207b41dd875f12622a74943483181de40520f6c1ed140d1fa64f281ed8dfe1e640f691aa8b5b1b5462d821b0efd132e6c08992837f12b40df42198cc22f0a0dfc6a303020f3400a869d0cc214640df8a35145a279c52089f90c02337c10c89a5099622fc2d647a59b02274a2d6c3af13cd132e1c5860111da2cdc5668e1d1d263fd40be87ed0fe2226421088a504fa1f441da8844843329044fc821913a637844fc860113a6198434e89e7071623b459b86230d8e36044a78b9f183a28248b885ad0f4a20c210cca410d3a279c10c88bf075f30742598a088433169c330869d13ce180466f838b11da2c2459b8acd1c3a188c0bb821d0d8e08644a78953173e238c60e8a09075e288c2a787810bb6132c17c80590552051c160896e875f16b43f442198f321e7438588d8837f1a8c0c083cd002a1a743308219037e0eba52dce070ebd0ebe4f18a2913ea28dc4d0875f125624c44948b09166e224c57d8e931fea1e643ce824d070e1fb4489870d08ee11b484b41bf8d3a19840df835393c21d7c4948b9b183a38ca0dfc6a30d3a198430081bf13d227ec1d789a7071631840c2928f089a4a020dfc6010d3a19840df875f125624c4494893316b223b459b8ef3153a2bec471901317161e741a98a5b13e2265c6708e931e69296e57d879d1716296a1a9c35313b106fe34e81bd0cc214642e9875f125624c44948935166e3bcc54e8afb0fc6404c5c5879d037e296c4cb8e93061e0ac460a833b11a200d4077911c953f0a2c26341bf93b2265459b8e93037d08660c08661153e) (q (ReplayFast.packedGroup 6 0x281c3f281831c0a1de449683650fa62b8c6e5827d070a3d9485d84c123b9076e3308015194212b400985b10b8617042c484b30156033435087471636076c86f4013802a328405580cd0cc2004c34e876712560f3420184050a7220b47e744038156004c34e83cd07ba12b400a84b3019a23f4330840307572c841d58a2e879b33ec00a43ab8ece24cc4718929173624c454e87df1256216c58488ed1b5a2c841d58a3713f628944d38a0b131a49741c28585227a3d945718061098201a41e644038cc21d9c495885b161223b447e8a2b1466268c51089f713121f940c18c590ef2437c1b28dcb150a0e14106890a802712b400a84b30156033447e86610a321a840de84030ba6004c7448c37136d3a262b290de986f1d7c4958b371d1227a461b89949d131d7c4958b371fa223b474489fb0abb4a7c92e838b0d9a48342ae4e89988e1b9c61e8fcb071603d4630c21b11a1004e47e8a2b1466268c4fb89e5140e1d7c630838b077624ac4988185249248344768b091126309473380130ab9100e00a80ab080633ee86f8a850dea4992201c661095a1d7c4948b9b12622a7449588ed0966033447e89bb1d1232a48e78cfb12622a744958b37095a328400a86611f8e100c631924291971b344654eeb99d21b9c61e86c91f96112417c80f504360bbc3f681e911321acc77586b49f3b3e744f04b218ebe24ac59b88ed16423f1e3af892b229e3f1a3f2ca3d13463f643ed47478ebe24a45cd892b166e1f947448ca9239e3e743a390ed0d920e2c5318996994303342568ca1137626dc00a892b0f6a26fc59b80150f7a40169038ce896431b247e58a6322d242bc4ce482d8ece24ac59b8b21105933ee67d8a249fb347c451e4fd199d227ec4f4838b23753a267e38e891f9f28f43ed89a29f8f28bc3ed899e9d132cdc67489fb203227a273ac92b16432cdc67489be905b479451740ab802a2c84055882d0b6229a62b285e6905b005459080ab019a39d41ee869d1d1216242df8661095a23f47e38a691b5a3f3c6d6875f1266238c4948b9b12622a74495885b161223b447e89cd139e27444e589c7138a20b44bc899323f6381461d8ae30d9a44f47b284c111093f1e25688fd0a722a141068b951b5a3f1c7e7c99104f243327e3cdad0ebe24cc4718929173624c454e87df12562c2447688fd139a273c4e889cb138e47344e28979132638141c683851c922b8c89e83cc9d1339d434e8015164202ac06688fd0bce2a145ca8dad1c6539d600a8b210156033447e86a11d1217042e18b1b03b629a473a4f9d945230745014f35a50a2652534ca7b14d23482768c9cf138e30744e141db950a1bd40ed4e89802a2c8405580cd11fa179c5428b951ceb467c719c20b219924fe01c803b0e3e0d143d745e78f521ccc53d40ab9642033400a8661127e02ac20285392481101625385b1080a455c28587490bce00a407b8b28815726fc33084ad002a2c8449f84b30ebe24ac59b86a10b62033447e91eb0a7238cc73a853709721ea43a484370e7a464c8ab85fb0a2e02ac8d14e75802a2c8449f85b10e921ea4794872123c138ce4958e2d841622926bacd9b1fb924fe066893e99f728dc4fd8ae3145e30ec4f4929f0ca20eec5c9838b0d9a165c324824b241a210a590c0cd002a1ed43de893f895a3284299c92b166e26fc0a5d1eb244a453c49f91f0819b0054066873f029635940688f070e262a343d4414b819a1cfc00a871307fe12b406686dd0d8e052c330875f12562cdc29992251fba26fa416c9cd139e180459045338cc220b434e8532905b1d7c4958b3711da480c94f40cd895a03323ecc7850b8212a2297c0290056491a0edca850ade09d467d40cd802a1c4c06687d90d3a14bc3c285c10b8600f4139875315ee12a40fb81da8f0b1c4c3d4452f802a1c4c06683ff8b621ea2066c52f0fb21a740a580150cc214643da87bd0ebe24ac498892912662d6459b885b153a2e6c72f80cd1e5216242e185bf07fe076414a84b9001e00fc3a39203244a453c17f877f0daa20b44cb89f105622b4c88d8e268e8f307451b40cd8cc2052c3ec869d002a1ef43af892b10b62c2429787b506521d1c06d87131aea46b425c8f9907fe38b40668127248e042c8cf820b00b21e144fd89971f8e27126bac75f12562cdc29c89bf1ac720dc4d54cd18682358a3ecc0150fb233445428a7a99a3052c330876712562cdc29780150e2635d43d485b119a135d63308015029614bc3de853299a326fc417d207240514ce4df92070ece24ac59b9203137d14be3ec8015248e03447cc83ff068646ba205caa70f55076e0149246829712b43308015105e3344389814b0e7e18843af8929173624ac59b88ed0dbe1b846b287410d8e102c34e85110a5e38cc94f877f05f2076c006818b07b235d43d587a90b862da490f41db9cea18840ec87ab0f52429c2c485c309c202140ed8157021614cc36241db8582076c05b4e7580e635ca72fc9e919524a72719c6e10e7e1c4c3d587a90e92170c29286c50402429a0edc1db055114be068819f1e0e358a205c661002a20bc668871302961cfc310875f12562cdc36f86e11aca1d0436386a11f3200341d689bf0efe0be429780190a2a102c6c287a88a5f01dc153901f0d8a14bc3d44de18bb6381a539cfdd244918862df87a88b4f2cdc3be89be8297) (ReplayFast.packedGroup 6 0x267c51889f3143a25a4781c3371bb122e645c84c29dbf07cc00987bf1dbe0c7e18f8f029dbf004c0f987bf1d12198476f87e69dd725ec43689949dbf18048ea8edf0fee14e44e389c3139622b41dd85951e76335a76fd1d50fee271c4e289c31642272a744c01303e639d63df8b95150a43e2723c2b312b537367238b9299df27544fd8a45144a25c44d391f31bb1005600a8970997b27f465e89728def1bdc4d84b8d971a191261bc38b13d5225e115822d054d1d9e6e689ac83e707cc4dc44e5a2b641d20f9c0130ece2ea44e089bf095a004c68b80130d321d9c61b84b30d1a1a6c330860109ca07cc4e38979138a270c4c9906707760e2c61f82ad061e33bc5d08f8d0aae49ba0f9c6010d361a640f9897b1e6a37944ca41f38d36225c17f86010f8a1a8c330838b18fa082c0f9885516c214344a084911e32480a63ec97f13320ab413c8c7c912f25f44cb890d055a0cdc8b344e59356004c34d8c370d3212cc33089ad13621f144d7877b12ee0ee61dd83370c02256c7a6888f111a225c4768b0915f62b445cd87e3125e30fc6238ee109ca0ee23bdc50d176907ce300869b0cc20eec4d7838b174239d442981f3116230cc4ba41f3871618043308f4d111e22344768b0915a22e6c62386230986490c6978c1d0ab21dec3cb81f29ceb25644ab82790306214c4758acc97030e2c15182a100b205dc5c04e5b82de003a61ed15120e930de0098699186e12cc61e81ed015626d20f6c52b03da41d2055c2ff066e328405589ec99430eec5d14c3d938e27144e189cb244a2c821dcc6011a5e30f41dc8842987b19143848842986f345c0094b99a40a1bfc8eb4b218b2a31c23b3c4ad00261a3434c86610ece273c5148a3313ea278c51b838b238524b617d8c7c8ecf004c34687670d321984259892d13612c6e1c5917a925b23f449689c1244e26b48f98b9311f223b48fe89af071626da496c8fd1382489c4d687dd1725242e50686ff140d221684789a8905b279437f89ea8fcb45cc51847d993ee1bfc4fe4767895a1d9a37bcc7f0ded1d9e00987b90f5212cc34686fd0d3219844d889b90e0726bc4df89b7135a366c1c58b988def2e4c4d646eb8dee15bc3c54529954a00f206aca850a521bac06a46e78a9e41a2316c9871312182494289748be7121c21b45699442051c4b6449d898a2712247c9af1322309c4ad4403889247d21d9c99f0c022682082c60110a500564fd8c27134d004e4de80130d221a3c00e80150cc2100c24785f30b1217042e185bf0b6212b4288862d093a1bbc5c380d1007a0d0417882f91f42040408283b30ad118b61d5803c891f1bb424745f38026100c00a85f30dce18b424e8733154e1eba373c0150026100c2f987490c5b1cfc24e45f38e26157636d84b9251a1afa247c7b5091d100e009868f002a100c2e085c30b62157437687b514f62a04542856f045a12a42b6cb1b0ea5157600a84030b62004c34785bf0b121984256875f12522e6c2ae86508a5f1c4c36d852f0fb248022aec75f125624a459b8b9b1cbe076460e840593ea46dc9514403802618b400a84030dda29ec5408a85046218e2201c0151e5226fc00a8013080610142b6862d0aba474c378926a8adb1a4433085f30a7215763d4873d0e4217ec0938344880b12b400a8403002618b41f6866109661a3c3af892b166e397c0ec92070ebe24c454e892b166e1e049518b4118c632421f6c7130db60fb2201c9bf002a004c316873f0f7a1cec256868f07da101411c92070cc21d7c4958b371cbe24a45cd8931153a2c2470392a30f021df410f8b410d9e18242014405895a198400a80130c5a1cfc3de873b0d1e0fb43af892b166e397c25981d9240e19843af8931153a24ac59b8b0925461e043be821f16821b3c2028c90880712cc0ec8b93183a1c042cb8403135d10163818701068a26bc08684039dbe210a1f6ce590d7e3ddc31c43cd950a1bd47c943ab9db235940688f0683b723b459b87fb1dd5061e12d856d0a4a22b2066c7b50f0902ae2a791270f01004e4de89b703b6005405583ab1942004c1e680cd0cc2061c35084050a7239d43af418783b60eac2e980ab1942004c1e684ad050a033447e86610a3206f434e875f12562cdc7e888ed030e27ec2ae89e8830f2cdc4768c3d0d923f2c3738449043603d40c388d0879b2e5454283ec8757076c25680151942004c05583ab136e19843af892b137e2cdc80243af93da28048578a0a8757437c5ca8a8483b703344dd4013802a12cc05580cd11fa198425680130b1216c43af892b126224a44998b0910b62a745cd88e303b60f7434e83cd07560ebc5148985143a280c4cf913d09c22b8c26f83bd080627cc70291bf1c92176c2ec81110886485a1d7c8fd0b6216241e683ab0b8617041d784038a72437a1d7c75f1266238c4948b9b12622a7449588ed075e100c4d089f5143e00f42c28c3b04721d1e93884de880736b43af893311c624a45cd8931153a1f7c4958b0911da100c61d84e1098a33145718e5b070a1d1c4ce8e910b0a29c23a3c5db0bb203ac0888497038e22a44ba858514ed100e4f8899722d225f42ed85d90b0a0d940a2844320510ebe50289ed140225fc61d8e05227a232c1d78884879b36b43af893311c624a45cd8931153a1f7c495885b161223b447e8a2b1466268c51089f71312)))) (q (q (ReplayFast.packedGroup 6 0x3afc60a4cbd8dc618d22ebc1410bae415a2cbc59718af05042ed4bdd86721c2c3d0492d8b2a34d22f9d0072405101e1058854875b48dc4ef89951bb2257a0eec8fd114906ee2418410810302040f981dd01ab1efc456856517ba0354287876e81ab1efc45686dd0f1a2a1473a856517ba08b43a787170eae08c43b8876f0592101c0f080d5037507760408e750f7e07742b28c570f16342476f8a6a83bb020473a87bf125a07cc0ee85f317ba0eb44d545f38f7e1e2c3c78a6b0de612e407d87710a6e2ca416385f3007611ec88a4bdd8ade15c45428a6b0f1a08b40ef43ad9a8a1fda0eec4b303b9077e3ab8481095107760408e75041624b43df81f31356497c7308e750f7e07740ef87f683bb1efc3c5878f14d61bcc25c80fb0ee21dbc1d685371652144c5ee848308f6077420641df91fa14e42b88a8514d609d43c6874f09020be411886fd0e6209840ef82ab132232f46ef879a925b020467687b30f5a098c1a2892d024e15947ab8a7a925b020473a80cd03e61ecc3b7877105561eb41988e6116ca0aac163850f125a26aa730c6eb0dda2eda496c20b11fa26bc4db899112ee24b44d64b65841626ac4d78991136a2d944ad4b21906e3c9473040818966020237bc9fd135229144eb8a271e6a25ca24ec4570c650ca60c98f9e810302044df4221a0ce0882056c50d2061020604080ad093a0ca40f987c51642422482789ab1d52270437b89b89d5306641618f9e8def24bc7548f71137626b43ac89770dfe19b437b4ea9866e0bfc4388941129e0d647ee879b04ce1b1c754504f8a1a0b143bb4b998bf6450c29b449d8102127405642218db618cc31a91b3044112760f9849d173140c616387769c6f1bc43194b13866e2c4a5ccc7c50ede143410589ab05fe26bc4e0903113212c863e285090edd13961158756893b1f140f98ceb0ee2142428682c9097612e4896800e810326fc24e920913ea13944e780ad03e61ee4040877113420aac71b449da0d2413c24e80ad03e6422459089cb138e275c2ca8b9915c23b42590c1f3015a413c59090451369422636d86330c6a46cc0cd8193215141a624e904f015a07cc4d587f7105e419e36d86330c6a46cc0cb818d2151413e24e81f3209e418667587b9208502060f987b917660202827c20b209e48944c98ba913a230543048ebea09f1274056808105fe082c0f98ba915661ee4390871f0f5a1dc41a282c7025a12ec25c8bfd001e2b0c0c882770eae1b1c3778b290a721e0c4a08f7190aa18244dd4eb983262b0a759d1ef1eee1b0a24ec3dd1d6626bc75c89cb244a275c4e385951b06253c4a68953116a2e7c59b88e3093a130c26f87811ee2110c1df8311216141162a788371282411445a86db197618ca75cceb3135e26d42a7883712762bec4d88eb91381411649d8afb17322702814c9cb244a271c4eb92030b2a24ec7bdcafb1b0520be105882f19cb250449d8afb17323dec51f4b2193e2481c5904c3d849e411461e85ad205130f62a78c3d0db618cc1bd8ce4a0530bfc4ce9029144d30f62a79203187a24ec3048afb240a28fa822c96712c625cc534c54f14d1093e4f889ed13fa265c4b083371b7e093c5b942d3858a0b4a71bcb7b19ca05dc71b4ce599ca480a7e8d1850f613c6616382d29d6707cc675850f135602063dc87ad015a07cc3b88ab30e420d14093812d135e0204194c7b903e62acc3908ba9099a06e425d84b9001e064c562918702e9020619482ff059212ec25c8081001e063456286350c6e042c363837b0a723aae6728782815b02b44df4bdf87164942589c2ff04f23f42381c3b1092210221dcc9a1130e25ac15989e2815b3c643e281f3015a13d43b740ad935626e44db8f19208a1c0c4d88601135e1f140f983b9058a082c45288f916261f142538bdb0bea02b4759841106de413a1dcc7c503e633ac1dc87c5094e17f42fa810323a6054c01c80371d561d5c3aa86e10e611c0e78c9045135e07cc4d887c50a12143438183b993822d8410582c3135a25dc5ef83b88e071f145d48ab30dfa2d8410582c317be1c0a5b0c601114a23e4589cb6113590ace1598b12a08b3c640f9901ea063256c814c3371fa1407e3e287709cf739bc73d82dca033278c287896a9e3326fc78c87b90f5a07cc3b882ab06622ea480c82c5136a052c4a387e31356392e725895aa0333c645d488fd0296401e1058ebea00b27cc55c89f69e3312cc2728f1913693f4615780671033206473c44e5a412139278cc9bf240e3c625b0c60110922a541c5866524862d8431186fd21113f3e02780f900fd3d96163877495372a6c1514f199e3226aa61ecc3d148a25cc4d48f3584f2395a61ec1ed04f23cd47b241ed933229a44d340ab83da02ac61e4fc796f23ce27c9ca4523e646c27b2d15d1d8e25c279acebf24053c664e08b21137e30f44d890871d713a26300838b11712c864fd89fd14d227b2272c9cf146e139451c4a698b2a41d22f3c9c1135a26c459089b6863f19b44c241f3895a004c0f9831f0f6629a4009869b1d1207cc009831f19da1ecc3d682630d320fe400e85e70ae20d1483181270976020c78c876d238d3c663b980b10a253b7e07d8101165214dc23d85fa863f004c346801303e63b7c3e0831e9dbf12cc009869b00261a647448edf139e28e451489871342456c5994f07939a) (q (ReplayFast.packedGroup 6 0x11a48584187935607040c381ec800f1834305860105fe153c3c08941128a22d45cf88e31e5e131460e84e10bb20104222800683db02042c4840703da39d44d786010a5e26d43469045137d14be5178a3122de28720f6c99703da2d7c1d94407810217042e186091c5e00f443689ba8383061c0e089a1139e28144fa8a1f0102162473a8213146d07064d58187038226ba110cb09166e31b454d42138a9e20dc4a08945116a2e7c42a88e31e5e13147c0828104fe38142ed87c9028e201403541c1810216240e082131cea26a42658407129d084e2c489bf1382481c83a41ed935226744d3854f03d907060e08e751321070604085c30b82070411082131a2e4182109c0810f7220bc34c8771055626fc2e085c30f72084c69e803c84270cc455a834504aa084c363874e84431ee411089bf136a153c29787130f560d1412a825b15ee1b1c3b3452f937642e44d642218f7220bc34c87710556088438987ab06620d1412a874f0d8e26fc109cfdd128e1f8c1094221937e18540a58947007a1f8c69e83310427392c4da41c1933a269c2a785f2830f02ac4de40d5830e447a055d09b0b1202ac2d985af0b62070406a89cf007a180430489cd13a20a14297822081ab03542b287c116be22b447e40d58eb216c42d785b30ba6162428c80d50f4600f451c8a37047247dc83a90770f3a155c2ac894d166e219c7378e250fea210410947a38b1216c414286010c121e8c110c7a7108a1a34110919d140e20b44f24845a3f2280c4f0882d8f3a2b8460e47a7946228fc34682208f4716242d885af0b66182430087a31c5e1e9c36386db20ee28f23d3c36900791e8e01e8a31147e14be36d83688383426c05585b10b1207044e78daf1471070684d80ab0b6216bc2d985890382271c01e89d7138a0a1428c87a30aca1f043c5878f046a0c9c080852f13861b1c4e28b5f0dba273479d906e8a5f1f0429747a3847227543d189c3077630746398ba1117e2e7c13d827d1612253c1c3879d1a6a0cec4018a5d11461f34210837d10891e8e4ea828506d21b1c8038a628383426c05585b10b1207043e085650f1e0a143c58235064e0404363827916be1b744d7852f0f4e28344ed8a0312160cdc1c586650f4646f44a747a790ae229443b894d183a27ac41683370f4514be2848bd68383426c05585b10b5e16cc2c4827903822ebc50641c184f2231c42b8853114a21dc49d894d183a3f7401e86c703820da63e28699094e2f2a0e0cd8113d505ae1398ebe81ab09e44fe89fb05f641d419b90771b0211344a68b3710ce39ea055d09b0b1214640e087590156287c4fa8a05139e035417d87a7147247dc6c0889f129e25345cf88670602137c16e82db06d2393460b816b1bd503560558a0513ea162451b91b7143e30544a08c931bbe22d45cf84df08d23752055cda50c020a1405589cd16be40a44ea40ab9b4a18243008759050a02ac5af88fd0fce1a6c06a40ab850a378c3fb869b0a5e31f4055822119ca28f47868a20815728bc518914f01562872297c2851e0e30f42974de3938a27b44f889fd0fee093c19b8c7d194227626efc2850a9e480c6498941116a2e7c6f184de9b4b36942e185c10f4e1ee430486010eb2377c01e87211a7a0954717868d108e395e3aa8b1d963a1d3a717c601136d1e9e3dc8b5f11fa1c4c45686dd0f4e1eaa6efc03d137e26ec43689691cae28726d2c5c30b8218048c189f3007a21b64368d3c838307044dc4d45984e25ca69ec7b90e421eaa63ec50f002e1a7c6d285cf026604a469e4985855e256a0e0c1c1135521b636d8e588383426c2c481c110d9231e6d78a4490db09e44e08ddf1b0514be7c98a248383426c29781c10c5b2d7c4df41c1a13614bc4d782790b120a146a2882f10da2a440e08a030adb276c17d8c7c838316242978279135e17042e1886d04f20bec2b68a1d1f3a27844c2889f117e230c46383bb0cda0ab4584885b11262a743f1828f05ae399c3248e2f0fda08f40e084930ff115b63dc862d0ade15c454284a914d62a04116856c8c5b2f84142878b115a18b436388eb1dd60e2c8d0486d9416436c4f4462d850a1e2c45686c710da18b284fc2fb04f2236c48689569a8b0bec13c928510b2236c4ad4b5f8f7e1a347304a918f7e2d7a417c6990a1e33aa297c9ab0b1209e4297882f10aa35144a78d81144d20be13c8589175e27f2297c82f0b82170c4d787b90e261eac548852f04f2214c6a2893b10b200f450e8a63121a095436389831d7f1a6c3a74a9185fe09e44298d4510b2427a297c8470a5d20be142882f0b123afc3468ceb135e26c417f827910a6351463988590776236c548509f91b6259a75fc2790ef23afc0a5509b810226f22a8c0690aa213127b3c6671ecd1fbe38387ee81bf002406f506b8cca490a310c7230c423d7c5b787a90b8e41aa84bc7c3172a343487c50898e461eec3d485b10b761eac09a906b96d2197c01e825b0d8a396422b90a0838f199c0e34ddd88f237724e4c705139141a6013929881bf435c06f4ba1877e2e82051c6750145419e01590c2a0af198c809489f8aa2227a697c6671a5d34de0158d36a06300348974f9f8c1244f27bec53b20d53dc633187649e6b137486e4283887e0a0a792c489231d3ba601d909e9dbf10fc7744dd986e23df232ec2350cb9351613c8ced8a9e) (ReplayFast.packedGroup 6 0x12ec92691050ece05d247dc0a906621f143a786fd13821f144d889af137226b44db8b610776199447d43a781ae00e43e2869b015a12ec69c80950e6204dc3b785ed0be2486c62184570e99065e05487c50d1a0e9c2d785b3032e2fdc01e8db917923c2412a825b16fa1d3c3789092979336940688fcf170e34dc01684a517922df26d2c2f105ee3e841288b7c97ef2fdc0544d2d801a373a0cbc0a9074e16cc2d787c50d1a02b400d803d04e6065c09581e1031a3e620cbc0a9074e1f1434680ad003616cc2d7803d04e62df40cb80d10f8a00f4139876f0bca1d5412e82f6874f1a3405487c51a5a0e9c01d84a1069612ec6de8bf71926158c2b391d31b4a29f26dec4a10d1a1f140568c930ace474c5c382750901324e2fd812302a62b6e08082f0874f02a469683a717ee36f401e8adb0ac6159c8e984bb1b492b6e3e284bb1baa2b6c6494ddb897607fc6b94dd59f420c6c2528f6c9b7b2fdc6dcc68d0f8a29f25fbc68d17331f14286876e874f02a41d3868d0f8a02b400d803d04e62df40cb856701a22ca20cbc2730d1a2e1c016816b032e414c0f043a78f8a231c8d984b917ee0e9c25285f50a1a2e62696c68d01521f1401c80370ede36e469687310ace17ac5c3874c9b73231c25c8d3923662fdc8c54b8d941628dc4f48a3d234a00f44c689710776182411c866d0022313c5c68cd711fe11ac2d48895124136be5cf8a33183a27926d2c19b24b135f6089835a9a7312e406b84bb235e003a696c0d7249a310c8d9849c9a530b1c6be4d2591f2313a672c4f91a5910162028a36979f153c5e781471bc12b9e34d8ae699273b7406881be97972f2c4d741bf837e0bd259ac2f9166931f63ab874d04ae09da636c5db028e256a5ebc54f17ad30f6916893a98731e043bf8fd90d92453a60bc27303c92ebe59b8bae97bb153c4ad899117af3f1c60a4bcb8a9e2ebe3be8c1524aa1b244cf40a9896602a25cac79b1e8249548d24b5f937e2bae60a899095cf0b1c6de47ff858a36f23f2c9cb13e2259c4ce82fb11b51d265758958875b0eb44e1474795ce313a316c1970c69182e11a832e8443432c1774169916a309a054c9b1135e1d740c3860b044218b40548e7516be1d740c382cf0a3226e44df88fd136a05a416289b70a9e1d1c373877d128224ec47788b515f63cbc6e584c5070a01143a4898f12e601947b34749925a26ea3a3c6c91375088631680a91cea2d7c47e86cb044227d44f889f313fa1f644fb89fb0b2a31343648c99129e25342a9855511de31fc59b87fb20d61dfc7ad900505f21fc48af888102ee384431446cb8f721332110c9b9015239d45af82c30c5a1d740c382cf0a3226d40b4c8fd0e9205a44df854f04421df44a6894111de22d42628059054a05dc31289c11182190462641698e9205a451086c9144905a63a488fd050a05a467a86d30daa153c2ca822118e2421c45f88df17ba1d1a0b4ca4522ba28f48d28ba10f32376c36686cb129e25344a98b9f0ff6238c18084df1c0a01241de87f10fda1ffc44c816918711d2650e8a31145e1f942a7874918992d7e3ae818701522d367cc8aff840a2bdc89f8715007a035c17a8aff1f412bde38b8203227d18b63ae81870c1618b255ac6ef1a491bae0c98c668c5b1d740c380a90dd61a34416862d001a064c562802923820c6c068909305e207fc1a58039086e462a316c82d0c5a1e9a416c02703362b123d3cfa1005a0344939462d8dde18b23a4c221129918b631686328dd702a434686db250618d2316c39b2209175e162842c8abb1a54754442d9f423e8c151819b00ee00b206dc4bb1db902be371842d0c72036c31a40a99362175c3ae8187135e15744d0862d0dd628dc904830f0f02250445a905d0d1a33ac1fe87b90ee21d2405480af007a170c1a18d288c5b287c51c862d16be28dc9048c1512762bec5a78b73049a2ad2316ca39143e2d7c51b9209105915762eb875d030e1e9c37e862d0aba2bdc513455d8dfa1bfc2ae8a208c5b1d740c387a70c5a1bf457bc3fd0f722acc3a490be8c5b26bc3d3862d13821c243858991156b16542a78c151d8e25044a288b5173e238c72483010b2e22f254dcea7041129f6164877094870ef45a6462d8c5a175a436c82f05911e9e4d785d70f4e21b44ce89a90d1a2d7c4d3854f1fc23132436c9b5135e1e9c2eb862d0a9e21b2463c68d051921b6187878112762bec62689c08f67170c1a187ac8dd71ecc6dc86eb21c921160a085de905b30545d58c4c8f47143c34f8f648baf1d740c385d7079b1efc1e68f908baf26444df89b1135e1e9c4e085d7143a45448a78ec7182a25a44a08945116a2e7c4718f2f1f3a137c2ec837b0d32143c38145d78bae287c9048c15128224ec45a8e9715f62d3c7978e4916e60e2c19c87a28baf175c4da47cf8f3a1e6419886fd1b41175e2ca854f182a250449d8945116a2e7c74b8afb11c639245ee85d90bae176a3e0c6991a711e9e3ae81870c170ff43dc8749217e182a3d1c5950a9e30544a08945116a238c6e58f2f0f9e47723b3c4331485182e3dc83fd0be729f43d64369935626e44c88e75136202042d885af0b66162492f89c10f3a253c01e89bf173e41dc60e86c706d226b2297c54f16122cdc05d8f2e888b1ed45ca8a85080f44e453d4187830e26f20f6c50f12d1061e0c389b88383))) (q (ReplayFast.packedGroup 6 0x1d7404180ab06d1020e0548f950f8a065c0958083006e057406c871704ba098c12b88fd05de0be47d084a50ac61aec2c480db0cc2067a06dc7c5209e1d5c36381a302d5036605487c5032e04ac0ae808304723e5406c833104aa096c06d866115ee099425287411f42424c10691e702ee26fc4e088fd136e26b44d78acd11d623cc54a8afb162a250c3ce89b116a616a47fb8387108509960548f95010605740cb812b0f8a036412d825501b62bdc3308e410d8e3ad41328589138226dc4d689af071646f48cb426584b607d47e681bf1dba08cc8e985f50bf6048e286812283eb3e84173865d08ae14da0b5ca45234a23ea06dc45d0e9e3e848498fcd004e0bca06cc0a901b20be47d084a502d6162406d866104ca23f40cfc19f03ea27f44f58a3117be28fa0fac9b7135a26bc1c589b1245649446d7894e833f282c51b8a4513d2469466c40db815203647d084a50f8a413c06d40d985e20bbc06880d921963b7206dc9c1007600dc05487c50ba6036c3aa874d0b1209440cf82ef05f22e340d1c9ad135e068c5f0831f1451068e4db838b136249447f5415d810602a47ca819702ba1bf438b89bf135a068c4d741d797c226da0d1c9b7136226e46cd906e82bb020c09580a91f2a065c3e2815d0b1207d4198825504be096c4df89c104e21e744a7894d11de2cdc0d181d71c81068e33086c70efe0be48c88fcd034626b458d89ae84e302a43e287550bca1dba110c79d17561dfa0fac15d0b12020c09580a91f2a065c3e282210bca07d43b7422182ba1624041812b01523e540cb87c5044207d63308265137e27044d689af245607d44a742658406067c35f42218eaa1d34128819f1d6a0e9a0cfcd6501a20bda0aec083025602a47ca81970f8a067c330815d066226fc4e0822103af12440eb422193820cc472086c70bda26b44d781f5044105760cf8661010604ac0548f95032e12ec0b5874b02ba26fc4e089ad135e07d44a08ddb04ca06dc6a082f91b361dfa0fac8ef18fe2c6c8bc416b806e1f1435d91d303ea09c43a982650cba05aa0cfc083025602a47ca81971382036c248819f0662075e4c8906503ad08864a7894114c622143cd41a3806e00ec25c86e1001e068c8a5419f8152036c2528f950f8a376c5be80d1005a09c43a782650c1605ae6a081b682bb36846b940db806e1f143aa825504e2474c35d40838256065c05487c52432067c04180db0e7a05741a584bb0d76158c2b38fa1044249620aec73d007205ac398812715fe1fac25c87691f42003c66791d281b702a40cb812b010648640cf815d094a12843a0803d1f42035c24082f50ace432c06d415d8f8a05741a584bb02ea1aec3a985630ace474c179c23324b105763e2815d024e1da42fe85630ace474c286876d097649640c7891a82bb035c0ba82f11d4e0bdc3a9831b23a62abc9264083815248640cf82f301061cf4399834b0072049c398876923c6474a041c2f301523e540cb812b2432067c4df834b01ae049c041876907b2474c116822305e9020e095819701523e5490c819f137e2704179834b024e04c41988661003a12943a084810a72159c8e985eb02ba12ec4d689af136e020c1c580b322fa0ee44a0894f1729120606b84bb249a310c3b386be87b302a43e287690bfa1d4c29c850d0d8e26b44d789b718220ee2179c0a91f2a065c0959219033e19843e282f30e7a05ac35d8539137e00f438a89ad135e26dc1c58c0916350bce0548f95032e04ac4e082f302ea0f62179c12b01ae120413b822d04460bca1ecc0a907b2128401e43d9815248643e287530d8e17b44d689af1d6a182c1ec82f30be21aee649850d0be917c6296803d23d20ec44dc89bb0dfe41b44db43d99abe2abc006803d07b247a22f6d0691ac9120609580a9243212ec0cf87c501ae34e424082c9012a04dc3b985f10bda486c3a9845718851206054850d029e43bc92d91d2833f04ac0cb80a91f2a1f14448819f069600e406b8481169a1cc2240d115094a3e8417a90830452474c35d86fa833f02a43e28891209e04ac0cb8f95097605d40cf816b007a1284240871519263ad48e9807f1a6d067e22e874f1f42067c37d8eb504663b72448c12b01521f144488a7c91f7282c4fd8a37145e41bc4f44891973202a20bac277044608b4177416b807234e4398412b81521f1434d80ad003605ac2d785b3007a09cc09582c30eee07942f282610ea904ae0548f950f8a1a6c056816b0b5e16cc01e82730036065c09582730d363e543e2876f0bca23ec3aa416b81521f1434d80ad003605d4139816b058607940d68f9882d705d4139803701521f1434d80ad0036065c7ca816b02570cc4784812b0eaa0794248889082d705d40548f9516fa03440b5860b1bb60bba0b5c27301521f1434d80ad003605aa5becddb05ed05ae0b588fb806e00ec12e905305ee0bbc89181e082eb02a43e284cd01521f1434d80ad1f2a05d41a5803d0942324c2b391d304ea120411483a78c160bba0bac69b01521f1401c80d7074e049c0ba873111f62d842fd874d0eaa08bc8e94b61894a17ac62148fb8d362b520bac0a9074e0cc43e2869b032e3e540ba8d6520d212443b88891855627040ebc9b1137e26bc4dc89ad136e264473c83bb07161994448417581520e9c25c80a90f8a1a6c0cb877111f609d40eb81d123a6) (q (ReplayFast.packedGroup 6 0xd0425684450b7e15b400985c30b82162456d81c10ec60aac19480f717120bbc17b800f1f42149c5fe86ef073602aa07bc34104b2094454d8b0101ed0706495892912662c2459b8b9b11c62ab46a284df0ca2153c797877d0bb2131422488f10da2070256dcadb171a1d7a56dc92b12522cdc5cd8aad1a8a19448578f9c952f12b44d748eb8b7e15b4256858911d6061c57b8a9715fe2d8456d8ca91fb246dc2a783bb0c1216b46394a978ada004c39085c10f6a395c12a8a9695ef27b44fa89d915ee265a475c56d0b7e162425689af0bda23ac5118a09146a279c5209263183a153c6a64adb93322b6c5e948eb91d62aa6524876291d723ac25685ed0b1216fc2b689af002624ac4948b9b1552351256dc999239e1f6c5054aa98b7e1624297865091d717b42df856d0b122aa450488eb13cd2aa625685ed0ada16242df89af169a292465491cf236e2f143b145ed86822aa486f45e5925624a459b8b9b09be07622b6c56d1a522fec25d85e48adb16fc2e185c10bda3e620aac56d133103de00e85110172055407b8ada8ed31a2c3b44aa9950a149c5544d45943e277c60e8a009a8300dc01d831f22651d163a28d3984a21afa69bd0d10ec132063b18c811a6e312c4cf4d37989630b44b44d298d06004a668c7190d061962667cb871981327633189b899272a6c4de4c599f5235c261cc663136d304632e90c096ef28bc5bb8a36981b05dc8dc4c098d2e43f2600c67d1c6d2fde7d081fe8893112422185d897c3275494289a697bf28f43018a2e979718d43a882511eed2f260cd8e22975f1b1c3604b9994522784501866917252e561a09256832b09d40ca81e6971b2ca44dc4b6196c2480c4a08b590ebe1d8c6408b7d8cd226b25b0ca37147a269c4ea860916bf2f446f8892a96ab28cc6748a28969b26fc5248763175e24aa5a5c01d016106460c886349653198c33489e0963723ec3af4aff946e282c4f489a715ef0eec6fa8bd095bf312c55090c691d728d44758a41134a298c738894083ff00f40ff8b4a95930b0485b4ac1945e269c62c898c955f1c8c557843307aa3a645b482591ebe1cfc35f4aaf8c1624dc12d8f5e9537440c3b1491b8f621d0418f48fb935a19bc4db4891912226da24ac4951bed23ce8cc8a2e91d728ec51686c914812246337867112f5211e0d8912a8fd70f1c2044769836219623b3c3750ca91d2e1ea86548e831cb47e847338f72365a398c71915651c9e3018c008e2f140c5aa47158a0e0b2235dc5071d95194e92289ce8c5f0f540d1460b8e4e1b122f8c25d0be21ee43d945f184ba1ee41fe8e1a8bdb003401e83d50e5e36422f4c2c512291796397800f078e19522c3cc1f02a913661a0909c893b1cb41e7865489032fec01e445d993a1e621e6d0cb05e90976091858901021a041e683b91f322fec01e85b301ae04d46b382f7235e097417c81710dfa27043cc894d166e26fc61c877f0d8e387a213c94f07f72e7c1fac4df13610fce59b832e87731224246865485cf2a6c17b42658a1a34a20cfc25704a6195a0b5c5e50bd21dba091c16b0102067c34087c50e3612840cb87550e9a08bc8e985fb0bea048c29b420d91de18a4145885483eb35144fe419f82d6020434087c503ea3e64004800d17f600f406b84b30ee21dbc284850d16c2067c1ea865b02e60bd417b8127059217ec2b18fa083eb1f143408ce7097212cc0fa41f983fa1b8435f41f58ede14241ea41e19f9609920b5c0810d0208347cc8bfb22c20ee404086811f322fec00683cd041a0cc418f80d7096605ac0fc83d505ce0fcc1fa8fa1063207d4251827703c2194c3a841e185f2195c37e81e087eb002417a81711dba00a48e08b2887e72ad404181930b0e041c8dc42e780120b0c0c582e683f31a0432a865b0dfa05bc0b982f505f20c6c56281e193821e6c4a68b37187226fa0b5cf99041a0f340408681063e12cc06b83b917f6003419883f305ea07a40fc817102e6196c32b83d50dfa078413b816b138226d43cd894d166e2f2c4df416b801a1a0455a8e010e6a05aa0f0c6810cae1bf40f089c1136e1e6c4dd89bf129a1b24301914683c31a0432b865b156a18dc70083f50e7207821f9cd7916520f660148ade87733e641e68081041a0cc438882051b1e1afc06886c705ea0be425989c1137e488c11043a7a40e26fa1b4c1f905e90cbe4df920716bd05ae3b8876f001a00240b5884705922af40d7818d07f6078218fc1a316d22b0432b42f38d6218bc3cd420d89660f3425d80810d020bcc01c803b0e363b4c5ec8655079e003c6d081af02e6350417b80d105f20ec434081751a361b1c5c3820d13fa289c4f5898f148a28c42a7838b17ce466a106c9bf1872250445a8b9f041a26bc4da854f1182130c1c589da85e70f3425d80810d023e640068bfb04ba00f438880d71d4e0bc417b817102e6196c1ea82f30052042459442f3865e0b9c162809502b204da173c7c1181909c61ba800e84cb38fc4f2425d8cae06cc0b983f2841b280c518915109bd068e32d90530ca9067e1ea8abd001d05ae1ea816b1585065e24384830ca905ae72d865a810714dc59484530939020605480830b62020426c87bb19a105761628ac8815b1f1434d80ac810712cc041412b824e17f2041c0a90106036e284869915a9036630486b28157109c23240838152) (ReplayFast.packedGroup 6 0x1b443f843f380260fcc4df4445800e16c458f43f387e6068c0038b4900790fce00385b10f5a1594096918b1556310a197c1930c69068e4de80070b62004c0d1832f07e607cc4dc87210f5e09543a787550d8e129c222823792562cdc11b44458ada2ca43af41a3834626fa1f9c72f0f51068e00385b103450cbe00980070b622e52009c7bd000f001c00984ad03831cc40404141a3823b72066c37507a9026e3788750810706bc5de4013896626f40418013019a461479540838282020c0668007013607cc4d584ad03820aac52483291f3105062568083019a026c4dc89ab136e0cbc0a041c183821d8a04dc4ad01060334009809b000e44cc391803d0f5212e48318127135e0fcc673865707aa11144d581c10ec62a6c1558a4d035e12766b78d42888b29243b1892b166e26fc4da854f1ac50fce39186830d0a1cfc1ea86bf1d3203de0b981b4819b004c066872908622afc7cc40cd819a0d0c04d803c819b001c00987130f61020e00380cd002726f404184ad01ee004c54b83f3137e26d49038c2b132214bc495876315362b2452643f3937226fc4da89bb136e42bc197cb391895020e25680f70136001c19787410e321ec475e89af137e0fcc4958533166e19e429780830a72381a1f9c7630ebe19847cc8657035e2932197c0070e321ec41a184ad01ee026c1978661007a12742e090e7088a29243b183f31255170604d8719000e1ec41a18661007a26dc3388977080a3e62197c0f7137612b43af892b166e2a5c00387190f620d0c04d85c10cf2439c01e849d065e111625684448b831d7c4958b37136a26fc85789b6888b4a0c5614187844a082207bc0f7095a111467d8186888b26ec07b8cfb088a26e22dfca491c6511162df8609088a38ca2dfc445149110160d78ed283cf0e2c5dd41db93e2298450e409b800e12b404d80810e5e2aca0d6cb37028226aa04dce3d137a076c25681ad000e079c0f98405135e26fc4da854f1356026c2b6c7630556292485b8a4c880b076c0f381ad152e26e44df8c39136a1d7c495854f166e358a1dfc9b90757312c4db41e7800e0d0439087b083bb30e44dc41db895a06b426e80370076001c84e84d90e5e097c25c90f303ba14cc0ed89bc83bb427412f8037007635045ea8aae83b71d7c330891a835b001c0d1c7210f6a1ea207bc00719b5035633d81a2800f2a3400380d51a7a12b4040872b0b8617042df825f04b60c7c74c86c50d0e41c206ac4ad0b7e03dc06a8589000e0eac0c389af136226ac4dc81db03821d7c3b1863f056206b20e0c1c11255076e26f88bf03832cdc0a0c9bf240e20da06ac0d5000d03de4de800701ee0ec406a8f89075616fc2c484ad0bca29343b140f78e56170c2e085bf19ce361c55740d58e561ed406a40ab9fba2712003c5c1095a1c8400380811a7a1ee4340825f04aa2cbc32c8e5707ee2fa2003c5bf136215b425681410b1202ac07b8285135e26e40d689b5137e182400389d0835b26d44df8213135503de25680ab0ada16fc0a081870b1203dc554892b12522cdc20281ad1442268c7868a3c835b18245f081dd0a9e480a055c56d0b7e12b40a08187088a29243b189bb095a162439085bf0ada004c0a081870f6a11140e080ab07ba24ac494893311c6076c30481dd035a2e6c26f83bf11da08e44c88e050c124a1447589cc83bb267494289ca83b724ac4d089cf04f239840ee41c1a30627145af8996835b347c3768c64828302ac1ee85bf0ada004c25682390b1217b40d68a3b1446282451a89f9148218242a78141134a242451690af1282251445a8b9f11c6372c26f85d90b2e0efc69941418a9e28d45048c15128225145cf885511c6050426f41ad895a17b41a080ab0ada004c2df8519035a281450391cf1416182461589991212299450141ad895a17b41a080ab07ba16fc2b680130b86162428c81c1097624240ed87630ebe0aac86882731536025c00b9055032a079c12c81ad0f4e0bbc014829f1d75076e1a08aad11fa08e44958929126623b459b8b9b11c6137c4df8adb077e076c5108a2b1fb238143318e1d196a499a0edcb371612076c50e914f1fee3cbc3c0859708923eca56dd1b716a92ab64fb918313ea27ec4f98a659896076c49549098b86170455a882d17ee1e9a0edc66303b5070655484ad0b1215b42f680f701560f7411c892b125224cc5848b9b11c6137c27081c11212153c79785d90bb61124234849702222992484c5ed137d05061de83bf04fa09ec75887c90b2e0504453854d1f5d23ae3318c3b0b0a009453b88af14ba125c42241c1966e287c510899d144a0ef4531891d1fea1b44367827d04f629ba07bc9f113ee460c4fa899713f60c3c1588bd11ae224a45ac86d10d9e2e6c67087ed10a6137c13e827b077a1f22055c56d095a16fc47584450156061c07b8a0513b607643348cb081ef12b42c485bf0ada23ac22280ab030e03dc14281c10ebe0e6c4dc866913ca270c4f485278c12084a1cdca1f0cd2277a0e0c92b12522cdc5cd8e5f183a101207bc9ed13ea276433483bb1bea1d7a055c8eb088a15b42df82390b122a5c0558a23141228d44f38a410a9e307445f8b9f166e23843c0859706222422055c4ad11d611142b685bf047216240558a051402276c8e78a0b0cd21d7c4958933166e238c3c085db062249fa055ca9711d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x252e09185f100aa06b403f87a11b5220a41e6c9b1028e176c46e8afb11be2cdc47088b5136e26bc4e089bf169e372c65a917516e506b63df8f91063a1e3453591c101fa0f32091c07f024617a40d68e75136a256c4d58da9136226bc0a389c11366233c29d8b6a835b01fc09185e9135e20a40d6897312ba258c5348970905301fc4da41ad8de620a44e08b73035a2532414ca0b241e28344e3892f1641048e03f80550d0220a41628a8b0246289c52289fd0a9e1f2a091c94b136a1bcc2ca8b73129e2e7c09184de9297282c501920f13da276c89381d8905301fc02a86810a263c545248e4f055620a4505920f12c6283459089c6905320a4091c3b119ce048a414c9af0de626fc2a78ba30f97004c4eb915916f220da091c2ed024501fe03f86810f8a317c3c9c00d06ee2fd22ebc9b70c0626ea176cfa9137d01fe34087c50ede142462f8b0305da01fc82086810f8a317c581876f0a120bb45fa44bd85ea0bbc0968f0887f70cc417786f285db0f54885803b07f501fe34087c518be01fc5fa429d8aba0bb2091c9af136e26ec4bb89ad137e1734339838b232901fe3408ce70f8a1dc43b784ff18be413c02a80090caa196c37e87190e36414c14e807f097a16cc09185d68de7497c4d545d78b9a27044df907d135517366cd89be897b1a043e2876f09fe002458184bc8b0f33d4522455d942228643648a14884f3c4c263832d93d20e2c51742ed942227bc4c08a1505da277203fc07f054e0c8c757829b894a31f203fc29b00fe041c3c9429d8e321a043e2876f09fe142462f8b0300aa1b1c14e86f31d5e0a9c02c89af136e26ec4bb89ad05db180c1c586730f950a760048eb51dba08d4196825d097901563408055001a064c70f829d1b621cd43b782ed0a1213fc56142ed853a36c438c868100aa0ca400681931c3e1cd4213876f0dda1b6c37e86ef086e2b1436382c5238218dc2ae89b505da27042c38fcf137e17342c485371b5517363cc894d166e31044d74587854e46e417c89af247625344aa8b370fc631042c344279c26218c56142ed89ae270415391b924760be44a68955166e1f8c176429d8762109c3e2829c884f1a0402a81930c6e15745fd800d0ede0fc45618e1322160f541fdc71b22290a7602a81931c3e1bbc37686c70d020ca416282ab158a2fec00687b90e6a40940b9829d0956252a14ec55d053a01f44e082a72372380c17c8d83129a255459b87e3136a0bb63bf8586853b2b0c87389c1136a0a7412e80cb1b520bb419884270f390a7654b89bf1052256a02ac0550bae0f4402a85d706de32fc55586810c661cd481281b5006e2e1c31b87bf0f720ec455787c507f6393c15582c505320a742e6815714a6048c51d8a61137d28ee51d8aaa94c326bc2a78a6494a716044e0810b017a294c4d845d78d0236c45308a8c87f72aac3e2868100aa2ac455785130ed61ee43df800b197e18cc546801d170e1bbc39a83b100ee175c81281b5006e025c058813909721e846d483fb11c2253c2ed8d83144d2ac61cc83c7197e2a32557c4af00a92ab64b18c8314012aae02a868118be0ddc5464a539366167c26f88bf10f6147c49fc9af0a8a26fa02ac6810aba294c02a876f151a2aac281850907e2374449f4aaba2160f5422c81b51da524fe340800f0aba0154546877105561dbc5d98a53105a144c55a802d07e20f241fb88c70c6e0a6422c803d036a03245ea84bb24e61e845324459833e2fa202aca530d0215744168055170e00b431983a108b224fc38d871d20950156340855d00aa2a365f98db08b0f25c44c6928913a901563e287bf0d02003c25884bb0b02294c3dc805700aa01442ae8a8d0b0e055c085831b1555161e16285e90b0e2d2a555c7a11b5226bc4e089bf1fc2360a546c00f096212ec529805700a2157401c803707aa06d45464a97938e271446089d4951b1f143df87a10b021ee46d486810cae1cd470f863306f60fc45248e4f0532042c09c89af14db37e42ed4a65936a27044df895b164226aa176c31b05d9298626687351d4529263b78a3b8f8a26d249fc6570ea2067c0da4923861e306a48dce0f136924264a388eb8fc620664da899112b636fc4d547b38d361efc70947a789fe2b523d0d05b1432289429d89fa8f0b19bc52b47419d9e183c36b46119d2209ec36b861111491cbe18788188de31a243b84437832e10da31fc8031116138426f88bd00060f0a2e7c94d0f42270224dc9f9219e13121e2c4a30de21c6c31f4395872a00f41e2849a8b97172c00385ce8bdb17b426246f18792126e24d840c8c7f11843a845eda0b614ec50c433384d60ccc655405b856e09f402d82928bcb23b47e58b370c062ac22e1c1930b8312bc258800e8b7f09dc128825505dd16c61518fa300fa428a2b6ca6d098d11165ff87350f210fce6c18bab2405070637286390336064c85484550059068e0f886b4802727f461b8a30800f12b400385b10382068c00983f287ff1b84491874e87e7001c2d88784865f066c31a41f38cfe3a8a0d1c9bd0ada001c2d88013127e12cc4dd83f30ada004c0d18445000e16c43d680070b620ffc37e803d03e6049c4d589b905fe18242df8f99065e3f746b889410556440c63f8b5906522f6c6258b98865f1b1c1978d9a87ff0ffc0034445802611122b6c1a300261ecc70d45338d9e) (q (ReplayFast.packedGroup 6 0x3c422587ed0fae009440588831222139c2ae806b05120f843a088a48abb000c0228fec89cf2c24261844b10f60e2c1be86d707c201ac0228043114a1aa488343e19612130c2258e490c221f221e6c0030086441c28f83af88e2107a17ec5950b16270414ec007136509c6634895283b73ef45c9412380fe26d40ed81230b121cc44e04215895200ac13b412383b61de403882c3042a09c409184ab141909c610a8271092a015400387b91d8a0a744ff8a110c4233a450a429d8d02015424a8071042a09c476287190f720b0c69d86c70e9e1d3424885d911be21ec3c082f90a3a147c20a80bd0d7a47ac17a82230b7d09c60ed8071058a125402a868112e625a44b182710f7225044318e13116a257c5498960842b076c03882c505861254340821512e61ee438c8271128225145cf88e309be17641d884910cb24454129875484e301c416281db12e6001c4b287190d0233ac3dc805512d212546748d3b12da1b1c5d48ce70e9a0fdc1bb8f24842b13740ed80710586125403f8681028e176c46f8b37106e27044d587b90e320ff453487aa83b71de403882c300fe01543ca8123042a076c4db42158f2a380a0edc82900e20b0c3bc879502460b1424a895b028e176c46f88dd166e2bec674879d0f32360c4dd83310dfa36842e04071951601c44df41d985fa21aa038c1d9135601c402a8767092a20dc4a088b51c9e13e410a89ae80e326c403f873300e22abc4da41d980e21d9c54587331c9e125403f80550be236a426e84f904e2076c0ec8a2483b7076c14e877d128223bc45a83af0b1e2f8c00984c2875f27bc4ee8a11142a38e41c5860300b218a40bb82a4853b29142c78a1883b7161c2c7855c80e3015454587670d02393c24a807f03b601c44f889fb13da1ffc4b081470bb6237c59b8271147501c60ed805515161a04727849500fe0f840388a0117da076603f8055143a1d9c727849504e228846748b79053901c63408055092a393c399876703b601c450687ff09f225cc00983cc80e31a0402a807f092a393c545876703b60f842f48b09116a237c4a085db0bb21df4223807103b21ffc5e740718d02015403f84951c9e2a2c3b381db07c222d44a08781043e0be4458887515f617c415180710ffe09c42ae85690a3a106435291750f3d09c634084e719cd01c645a89411612237c5018aad075e01dc0388271140d17a6340805500fe12547278a8b0ece076c1f087cb140629b42f884c30bda0e2c02c89db054617a417c8c95155929b683a89c68f971a0402a807f092a393c545876703b60f843ff84f909861f2c2f88aab071625a45368a109557257c4ee8a6d828e3c4c2ed805911be2cd415147cb8f960e2c4af8ec51cbd1f2e4b48ec523950f865128a0b0ffe13e44b8832d079b051c53641db80aa2a2c3b386810e66125403f83cd0bd2076c51289fb148a28bc4f4832d098622c445b8b0915f62e6c43a8a9511be360426f85d913aa0ec41f085f119ce28645ef8a3d0f321474352862283b70f342f4805515161d9c399849500fe076c4fe80130f96130c2f888b1116a286c43a89410a3a1df420a86c722da161a0edc05500fe12543998767079a17a40ed80990c7a2aac4a0893b128a22d45cf8afb11c636d46268b73049a26bc6bf84df1e5e23c431f4aab8d02015424a8767079a17a455591eb19ce0ec483a89cd138631bc4e24aab8d02125402a87670f020be41e682a300b201dc0388271155628ea138cce70e22363c1388d8c955713145ce88b107622bec55541db943a289c4f881db20ea130c4e588b1116a17c457d8875169e2504507879d0a3a1df465a844122e90f3603f89b500aa12543998a8b0ece13741e6895a955f16544e047679c9e13c480786810e66125403f84ad0ecd0d3e3c0834f0f391d9e4e089b5136236a43b38b9f09be0ec4555895311c631b2555c7990dfa19523b3c8e118d91d2e3b381970e952a5e6cc8a44951b2804505853f13fd12ee25c84bb001e06bc6db4495892a0b0c545807f136a26fc524920694d32acc88a834308fe172a524c53f129712b44d9481d801a36da24ac81d00fe14e424a84ad136a26fc29f89b29177067c13b481d8a7201fc2038123092b1efc87c44078a72001c3dc84070f41021604281231e2a13e454582ab00aa06b473a86810ffe01fc4da895b135e047e4d981470de6047c2c785db11c20cce45a82158986341c4db411f931e275c5f389eb0026004426188b711762c243ef8893103a1f8c46f8e2102860ccc10a811f0929048e34080850ffe006403f80551052252c3d089bf024625cc0a38a49106e1df44eb86c70b0e1c44530c6bf14a7081452a4a4993fa25044a288b511c6130c2f080130922321a091c6810ffe256c03f87a100aa051c48d89b30bb6237c59b887b0efa147436381230b99252e340807f010a1ffc2f8894b125e29924a5c82923fe26fa14ec9f103b6130a091c71105c5021603f89b51362015409185f100fe36a40d6894b0f420a744d789b7137e256c4d985e9010a26b45b98c4d071643fc126833b08da3cbc3fc88b51c4e25047ad429d8d02015452289fd131e25cc2f48be700263cbc8cd88b118ea339a042c95311c6253459b894f173e22d403f87a100aa1a0416285e9003a138426f85db010a0ec409c8ce70162016414e842713f628ee4f98ce913ed) (ReplayFast.packedGroup 6 0xd1c36e8a9121f2082c08080fb114212b43d985c9095e12c40078095026e116c202862e82d71efc54881ed21f23e4410580a914d61e3c08086dd11420fe451d816b142208a42f39101091f1c6422dc8fd137226d44d889ad07760bf4639416b82d63d5c559416b8b7605ac680422987f2001c3df8a3b114228442f3871911fa08a44d743f792b6236c4c8422984161d6c59187e508b614ec4d941ed81521bd436e88a10f7e2fe468a83f70e7207b41fc87ab0f52179c12a85cb04ee14a451d41ed81521bd468a8a8511421b745fc848f03da14a41148a910ed107b645080a90dba1bd45fc8a85091e34541fb865d0d8e1efc45d82290a7216fc3b78da911fa264445288bf109227cc7ce8d0f03d921264248a9512ae45a45a4495790ae2c544248a95184e22e41c58957191640624abc9570a1e25ea2dfc5bf041522ee05486f511760fda436ce43133d123e3df822901521bd468a8a8511421b745fc85391382123c48d8b54891f1efc3b784fb045229f21fbc0a90dea345454288a10dba2fe429c87bf0452123c548852907ee1da45aa891b13811da64c8876913810fde05486dd0dea34544508bf9091e14a411487bf04162a4429c83f912ea28442f3871911fa0fda2f3c7ab026a1ea2247c2290f7e1dc42f3886d091d284601e85cb0e422aca247c48f01521bd468a88a10a721b1c4dc89b7135e1e244d649759aee2a922f3c0a90dba228424782290f7e1dbc37a8d1517f214e44ba8a7d09f626bc4dc85e7136925d63df876f0ee223a628782c89027275c13c89a88f2704d43d545eb92ea25e44ab8f0312f915e627c84dd144226744c189df17e21c9c4e5448f84521efc3b880a90dea345454282c90ede13ec71a879316e232dc5fa42298f7e1dbc05486f51a2a2a1445086dd0cba29ac266848f07f208a2247c539010a08a427c91c102ee075c47e89af1a2226da114ccb70451116e10583f790ae2c54247422d940a167c50941df932226dc474897681531efc3c5878d02121dc43b7845b005a3abc11687570bd6077c287850307ee204c0548f99157a0b2222dc7bf021200ac2bc857d08b631f429484cd064d2286376868d0f7e29a2420ca110f15094e13082530e9d07c623881f11082228401a85a505052ad63478ab48c1b183445281670c91118e2318960979b167c6c04bc58582349a138c2711b012cfe1d88b3e9767368452a4bab801a3ae259fc6fd12912ba61928b3e959f1a5462f48138f16204c3c646f984ee1d42191c6f906460c9459f8ace8df31edc37c4acf9a1a3dba0e0cae90dc63e3c5728acf0212070237cc78d0f1e1be4686407380e6003a5ccc6f9065d16f61f791448b7716ec2de448d891a172a5cac7bb0edd2e2636d8dec8b7b16f401e4b7187aa442c5b84489891204cc01e406f814a029c020806e94a73b4c32d8db7234e34b239dc73d0e7617fc09485f48c9f00340048e5b0c9e18d23b5cc130ef90e0e3e6838314ed1ca635f84870d8504b6096803b04060bbc13184b7896a12cc22bc6bf0d8a115c21a412d825a0a8415190cb096e0bd2096ca5305de0bd41a5812d1d1600f42e2872920b21dac27684830d8912de07c84b696d70c3c7f44b61a1ca1efc2be8f9096bf141c162807b016d132647788b510aa2b3414584c88a5317c42c087bf0a510d2e17a82ef025a0d2a5a6c5970bb20314207c467081d14a64da89af0be214e42c081410a522d342f88a910b012d564d78ecd136a2d364c88ec712b514a62c485f10b022d343d487ad04c60d0c2944b4d938217c448d4b4b8b1e326a2f6cb9f116a35142f69210969325f44f989f50c02199c3124b459fbe3efa1c3cf1309860e1c032805d1e392d0e10282f4867b1c2c19e879a966b14fc6098d3a96431ef48464409896212bc00783a318110e5e1e3839708112c7e31a863303362d12195c03d036a0caa58ec67f216d1ae622b90a10d721952580c7110dbe1d4422886bc95ff15142614af78a8a27f256dc9fd11d7151461545fb8a1a3c422fcc5fb0bf2129c28b47698f2a36a41428d8311d625522e3c5c50b8e0f2c3b4803c95b324a457d892b10f63f02564c7191be52ac65788d828f3f142c00b879e955f1bb45cb4aab90ea24ea34bc69715912a86337875e8d531aa428e4a8b8f3209343ce4a7b8b3e49e2536c9c11efe26c2534c78b0c66284622f8bb693031e3c2bd8be4921b26044868a10947746143d5848d0f59134668a84d121e905063df814088c70e2c4af4141863a1e3c2318141000e15ac12e4463863a1e343c7846315d200241148be5005a3a9402790668453009c0838f7282830c743c6878f08c62ba47ba82291a2a00b40a0810702e23dca1bbcdb706ee196a50ac55713ff1b3c3be49dd8892130a441c0111241191e3ac827b04fa1f4470587fd0e16191a435c6690fc232ca414d2850cde2b62405c59f1bde137c1b3841e8f970ac473c479f894e42423b3c27916851d061be87d10a65184628486108e3b15d445646118d322f322f4c07902a202ca2c3c6ed14f515a6161807089e713cc1e584ec8abb27f42a78a44842b395c10a911488b311640cf871d1639139e7cb8798892b0be478b4085892a02121f0cbf31291054e00c8412820717d42fe810302a50dc632e81090c72117c1b8923100590a26338876515423f2a078cb3716123c5c3be84c3043e))) (q (ReplayFast.packedGroup 6 0x351c24b40318a3e14741e680c50062107a279c5c31b25023e2dc808f09e522860328b4690db1d8c4958b370aae46342eb485f9fee28543f691751dee1e6a424cef320ae210a3f5c33b1a391f9e2cd81130bb503c658480f11e251f9613e806105251efe66d8685167a28ec18f438390e61894311817d07051b963728b1e87bf0f7c26140a98c0202a23d9ce2b1bb91da63bc8a72828701940a1414b8ef2052a3b3c5ad0fc91d6e006912c8e930abc5b547458e462f6212bc2570e8903763888d8c810b15a404240cf8e461af2007c0cf001d0326064800e81a7034c007405780ae003a028c051001d013e027800e807f00fc007400b80160372004c00901b9024e00480928e7325844b28f1712e11cbe29d8c568e5701e42bb83a309b51c9e50c8a250b16282a38ac0591e251bde3dd87ad0f561cac2dd46f593f627bc4e289611e4227c2378c59f13611b9e2ae8a2680e70ca403982a28d13477c6b845eb9bea1d8a2ebccc30ec517361cc87ea896319c484540ed81da03d42ed4097803a2d7c1628507193e049425884ab012d172629f8b4a8b8b3b0c14b45bf805e00c438645b797060a3a294ce79061e241218fc135063d12ee29d838b0ce6302a0f2ca1f1bf6289a0f1c4f1165505b607d89bf138217344dd895b136a26444db89ad13620bf430187070e0a051c531830f128225144a3822110ba2e7c47187e30676431414a8dff0bb60d7c77b87fd0aaa1fb43e88185041e09ec0b641a183ca078c40e827503410bf64da82fd13610976256820c849f127c208420d810208341638915010212cc34484ba841b001c12e80810a520834344809516061bdc677890902950836294800704ba025412789910de627044df89af0416261410680671b36248a106c96d12be25a473c872f0c061b241c5820c849f025429485790102001c12e824f0a123c42265c65703a21d52127cf0719de052c4a0893b15f6481430186c90b6e132c12789c48997132c5008bd71331132e57d88b510aa16b479c8595099516de4b0895d12ce256413c86e68af3001c4e045298ad202021e8c3d10ca9144e16386f0891f097c0dc445b8b6e1ea2203d05b1fbe3052202cc270986118c4b443f98f8a3bf20a1c1430a8e2a2440b43f78b8a2a8a100ca55040212da1d6c331217907b62c78d34835b3d7c6718155826a28ec2e540a98776335460e4095812a1efc7bc80a9135d0256054809503da26ba04ac0a9075a025434c8681035a278c4fa84ab02aa08b422d8a38835b101424741419d122652054c4bf012a1a0445087bf01520fe40a081ad1476116c84b8407142226dc2f3838b0dfa130c4588ad1136241ac4dc41ad87ee02a41fc84bf012a1a6434d88a10f7e3e540d6851305921dca1fbc0a907f2025434d88a107ee3e540d681550b123ca4552834314210fde0a080a907ee116e1fc80950d021a6c33088a102aa082c2c48ab317521bf447e885308b621646e6865287ef050405483f9097e0eb404a86810cc222843df815d080e28ec50885e70dfa1c4c47e89b70716130c4d888b107ee2b448358a1287ef26d42c58cd91371050672e80948153025434c89ad01520eb44d940a987ee425c1fb8141075a12fc29480950d321a6c450892f015114a61fb848f02820eb404a86990d0219843df8c89212e36a44e08529143e280430083bb18e229ec29c8f8f144114a629d8a9311622bec5cd8c531da1123e45089b687ef025434089b9114205544db8095075a1a6c4bb89911382246c7ca83f682ab22840aa89b682d7089c5414155812a1a044dc815507f2264404a869b0d3226b40b580950d3625dc0c186010cc21efc7c881ed0a72217c4d74155914226dc04a8681137205540f68405812a1a6c4c8897707ef1d9c4d54155935e025434c89ad114226dc3df81551f2214e404a86990d020e2c26191db1161055604a86810d321a6c450820b136e05544e389c3091e273a0aac3f7080a26dc10589b90c020554247c60121b505ae0b589aa88b7280c4e3899912fe1d9c502440593c226544e1897b0ece278a1fbc9f3138a25f44fa8767132d0eb604a8681045312b404041ed8f7e2d845ff416b932225dc59989c0823f238c55640a99366256c4da853b023d025604a87bf03da43e43b8876f11d21efc3b78771012a02a40f690f91f221b7436388a102d60b2428684fb045226a45188a3f13ae27ac393898e8453082c45087bf1476284424785e682d70fdc3df877105561dbc04a80a903da1e3c17c90f91f221b7436388a10f2a101411484f50af213ec1d68f070bd619cc0b5899713ee1c9c4e2416b8716468447a8b230fc605ac6bd909f12b90eb61d689d8845310143df81ed21f2025405486dd11420fdc3ca876f1f221b1c22d850d0fce082c294822910a626544e18de512f514a6436860300022742114c8a5129a08a44d7867319f1116e3df877103da43e404a82c8880b1e543df81ed1f221bca1fbc0950f7e07b487c87710e2a1dba114c98316e625fa0b5c99d0e92264a080c98912f645dc4bf40fb930a264204ac0a90f7e07b43c78f910dba1dbc54890f904160be4450809509fe03ec42c85d710a503ee10583f7135d02563df81ed1f2205ac379877105562a443b790f9012a140c5b240958f7e07b47c8816b0de61dc41558a9121f22d940548a6b0f7e07b43c78f9102d6) (q (ReplayFast.packedGroup 6 0xb2433d8719177a25240e791a70c6d029627a89b1011226ac27f85090a1a1eec08880a5111e22fc47c8095242a162400389af135a26cc4ad89b9077616842ce84e3010e06944bb866d00220fa41be8e0b18c6192a0d2c1bd159e1a5407d8142814b044404489ab008213fc284850d135e26b44ad89b9014a06944dd40a5800e26cc48e80a504160c8c4df41a58db639642dd8ba8822326dc27f8509000e02544dc8111161226b44d789b3137e0e2c57f4111812a001c45f92150b122ea44dd89ad0cca26cc4d78111137d022602087bb06820d0c2dd8aa30079010602080888343391c4c840d594a605b401d8037036618bc06a836f1b9d05b63ea8a528223151405340d98a8a0e1a053c38b0d92130c5888938814b15145848b37123a09fc1c383070da21e0a044c6f71376022405289b88113029c27f85090a1a1eec2e98609012a26ac003808902220364155876d028726fc4ad89b3135e25dc7468cf28223082c365897681b318f442b8877242a16243d786fd0ee2198434d8dcd12f5022604a800701b202544df89ad12b626cc4d7866d0a8a022458484c30716345c3b840d99356001c15589bf05fe26b44ad89b3135e19b400880890a8a050c5848b37123a130c3c1828104fe1d02053c4f5136101063dd83fd008102963dd8071a1e201062dd87ac803726dc4dd860303b6256c6cd85610036010400c82c900e226d40a38123137202944d686992202140c4e080a711da12ac311837b07b502964da80a5014e270400389b3120a4372053c94d095624b44d840a5936a180c59b84ab1a7626c417e89b3000e494c4e0407192ee0064038408980220222038c92309fe256c0388699135a12ac00889b90ba626c405289c1000e26cc053808991f20222053c779166e1df43bf853905f20bb453e85c116421cec0ff40a587761d1c19c811080e3248c4dc84ff0f8a180c7098ceb1362270437f8c3f20fa01c447c8a9d11da1fec4a88fcb0c461ac406c8d351e8205ec12281f080e31bfc6278c91076218444d6404180360aac2b081db12b626ec4db8d9b037a1a6c161899100821e9c4da4041861e180c0a3886914c625044a1894711de217474f89070fc6188c862817d1af640541af884b109a08fc41c87c907060d8c61a81a2803715844db89bb0c06076c4ad8d9b00821a6c00d8071136a1dd427885030af226c2038c7c509fe1dda00dcd9b03b626dc2b080410d361de44918e4f0e6601c448c825d136a13c44e08991003626cc6d481a1061e14fc0d2816d08b901064ad892f12ee3a840208071132101064dc89bb0c5226b40088ea1132219cc4d884f10ee61ee43e289c1136a051c47b8817111e23e44a680a5014e124c6248c4f11fe010493b4673937226b44dd8603077615e44da8f37138223dc6924579935a26e44dd8147120a26cc54a85788c531a6428187748ac326dc2b0862912ee19cc33389ad123226e2314c5610cc226dc4dd86292202140c48c8ce513821ddc4dc87c50dfe26d417e8a49193118a62b08661137626dc0ed8779135a006c3328f8713721dd43dc87c500e2097427889c1136a26cc0d082fd0a7e06940b68c988ac326dc0ed895b1b3618a42b089ad0cca26e4491825d136a26cc0a3853f1a76251447185db09560bf22b0c1db136e18a416189911b36440428189c114c624ec57d867710c62cbc4d8922b0b12167c17e8561136519de6cd82c31322298c4a387e312762bec1ee830f12b626ec3e289b51af619dc4968d35136212cc48d467786720cec0de89bb136e1d7433b825d120226cc77b87f908322ada314c2c912ee199c09189b883b712fc6cd8507136e26ec30181db07ba1a6488089c1157a1f144da8ad5162a0aac16382c512ee26441878a630306250449d88ef10ba2bec314829711fe0dec02c84ab09b626c417e84ad0a7231344d9876b1dee21f47084b15a01e26e43d1866712ed2b563e082c7058a2b5255ec5071d961ddc5418977058a26e43338abc83b726dc6cd89ad03b60b1c1628977132219cc75041db935a26dc4dd86031b36403c4dc866516461ee43e289c1136a1bfc0ed89b115ce2c52591c9b7135a403c4dc86650a0e366c7658b15812e2b564bb8abd9d42264254ac6ff03b523fe19d8d548c8b0c4c2aa904c849719241258644912b0cec6be42d58f720ff41fb8bee82230eec627874711fe2a7419d889512a23d1444140ed8b1614fc495892912662cdc5cd88e30f02087c43d84e101da176c452851f022201243f682d522412a463688d351e823a3c6274a89a1563e2a542c54b1ab12a0e2838b2e94fb1ef453dcb0b0b761ea253cc38b1e8529ce3b18afd1efd29a688b8d0a94a314fc81b84de94332fac2fa4a1585921cca4f7c54501e126165288a548b5316a47fd49758b761eba129d02504a6408a223c5d90bb6111c53c470997161c24785471d8f861c724b2c75f16723fd24acc70915e516962d2833b0f39255e1878f168c430ec47a8440780ce101a0d6c6210359248e27f8f10908b140c681419d82de06722cdc59b108902267cf8088924313d4484491589fe24263468ad4920b14fc47ac58b19463d4a044c3bb111e22fc2718add01122482474c5951282253c6ad8f450fd62a2c42148bb8a0e1dd22bdc69d1a0105ae38988ad0af634340b589808b87100c806447988f209043fc43cd8722) (ReplayFast.packedGroup 6 0x325a2c9c30f028e325c2aa8553128224ec4a2885d173e2bec4718e87052a2a2c47f8593242d095612a8e56864b00ec01b85ca820f041c19282a28167053c04680b2872711e43f641ff86c610fc0ff839294fb22243fe4a1b87460f6a50bc7b91566085423f911494272afc7d08f72941f49d420f498580fa2546535879089a313442e0494780761c7c37c494383323bb2492c2c91661243e03d82c103320a9240ec09b0b8118ee1d2863a813706bc40e4027804e026c1158ac4921b43dc2e049078d1e394a482c0790215240628284da872710fc1c9463b8dde18ea47cd0d11995236e6cd877c83ab02d405981d50595227617e879c911f1b4436787ec90ff288c50491550b16001c50b48699b5a26f226cc8e309b10e8636d83a08eeb00943ba48619a9627d2397c72f14091dae1cf84648c83421c2bccba10b3e15147bf879d1a6a2a2c2d28803114615e45ce84df150e22fc273c38509cd15e6300859f0a8a19041de8579083e1dac28e86d510f225148ba47698ed21df2426c8ef06c921166cd8ca49033293433b48178ea6390413b47dd8f560bdc097848c8fb702544df44bb936626dc4da8977097626b23eac8a906051f0634583cb13091eee3d587a91cb233f23d7c53f18551ce617c87388f5b1f1436d88c70e9a12846ec86bc8f4f1a0c5f48255167910a610281fd01a6032c214802c8eef00dc1a547759146107a2b0c5610be248ea3b8c63706de2b0a3aec7ad0f520d0c38f8a108e8f155c6e4474194aa05bc31a41118f7a29f4585871f02211ce60cc82a08e43058c58b400f801e00b2371c92b1ee1121e819818b0b81114e1d88eee84c719f442282630e6a21821ffc6db03e102be65e80af17321b8c3198eb3090e114c8d98d1500bd02be0578d5284a31afc3a783ff04a209da355c2271a19183e52291a516ed0c0e78f85da85c30b842a585490fe90b863c0877d06261b4c3fa41638e422cdc1828781205a1134433885b04f20ac461888a505220c0c0d2861b02c61fc4459860f0d560b8402187d08e5f1804501472183ea26f21dcc007166e0c143c083b9124e40b422686c710b609e43908af50a961cbc5698177043a22cc70f891d143d1cbe1828b370f02001c0fa82b11b4d1c860038b37060a1e040fa8da70562001c1dc8b37141e356c1828781205a113442d8ad3043a09e40bb89270d8e387c459891d14250ee600381f5166e0c1481687811b4e216c182827905621cba0fac3b901d207d44338b37205a1b1c6cd865380821ee45d487130f560cc409a8e2503d21b0424284ab142103a632980e9166e0c143908a1b1e2e27f2390c653166e1de402087a1182907d60fa8653800e0ee607489c083eb07d44d9431f87720c7a0fac30501d2194c0fa80410e071f6c2f9c53f136907d659b8b090ef2286c2f984ff0a1a27f42a281f48ca7216c59b868d0eea0aac8168ad30d8e37f2074c867166e09e453183370d8e38940f480e90c2a366c38181f10ca6370c4fa4653895a2cdc53186c710ce0cdc71281e901d218546cd81f10e42185442d8279050a0b3c6e186528e431a6c25587a70d361e546d480e9166e298c13c885b060a1c84155872f8c362292390cd8112aa1f8c14282cf11762062381c85b166e0c1413c84bf1e1a236c78b870303e20202381c85b166e0c143bc890d141e02b439c40e9966e298c13c8867066e39bc60a844d171e03a43fa890f0dae38943558df08c5f18bc60a46f78a96413234ac3991b1519de17f904c8ce719ac4c746659fca2952317c53909b511be2c8872e87830f0423784750a3918a6303827f10a518463eb87f1104a1f441b18ef08be72a5c3c08a448b8b1b3c54845618ac21e622dbcd2f0e160ce43ee45798da6303c70e43a18c6a0e8431945618de226ca284cf77007637621d0c8d307420e641c344d989860dec2ec870309bd124e3498b2c890f32f43718eb30c6637641d0839900763ddc1c3446d8cce0ff60c182ad061e305475085b712821b5413e827b10ba17147c643eb858a1f021f4cf5313de22fa1c8d02100aa0b221c3c6bf0d86121c21a425f85de12f41a5825f0cad0e0e01d80370ba10bae43f839084c7098c84a42b3807600dc2e584d884c70e8c2e0816f0c6d097652a86550cae0f4c17542458fd62b847f3413d867604f488c423f8cf618ca0ffcac7083d07c638886be83670e1431341a5862a385474e415d8b4a1fe477b8e7c8287162c44e8f3082571ea43d5834119f904462dd85f281133e8409640418082242404480410f762e5408887ad04c61c7c39e812b0079044604487210b7502962a289ae81131eec22d811101121eec020877305862e54330815d136e25dc04a89bf014a26bc00d89b70f7601040448095137e26c40ae895b022226b43b982c312ee00445ca866114f626ac2e9908913721ea430083bb0b1231cc26f8cd7050209fc45f88c311da224c6238c4507d61f3423688a9093102964d8895b135a001c4d9838b0a8a130c05388b71376224c8448f4d1371022604489b900822e5434d89b70f7601043b982ab014a29ec3008095137e26ac4298859124904460208699172902963dd8a7b041502267888041814a01fc286895b014a1ccc1558681012a010404489ab09fe142428687bb000e26bc4d6899102860acc4db4041814a022402084f50a1214343dd8fef230a)))) (q (q (ReplayFast.packedGroup 6 0x218c00c812b0eba2c2c0738d67026a3e8418c87ab0fba128c63e8713041211840068d85081904ae05d80090f72038c43182fd050a02144da89ab02562ea438987b914761e4c508412b937626e429389b081cf1ee4585875d0d322844246849f2229038e00487b9017612fc07180e720721a3482140e7810a002405d86cb000e039c07182fd001202ec3dc8085000e26d42a784bf0ef22ea438987ab026a2844242812b0d8e1b8436f8cb71b12284c02c85ed174d04ae5d4847f090a1ee438987ab0d961b042988223102d039e47e8d9b0975038e00480bb0d961ee4644892f05aa26ac00389b3136a153c3bc895b05da051c79083ad192d02ee4c880bb0012050407180bb001226d481d8fba81c7038c05d8085001226d42a7812b01ce050616a8d0482571ee400389b311fa2ea4389858919fa04ac3dd87ab04b6477c36386c50f06105460940e799da26d2071c0bb010a00244da854f1342267c3dc82d510c6082c0a040bb936202ec04289b88177038c4da80bb05fa002400389b301ce04661dd8a5081cf002441789ac81c702ec04c80850012001c4d989b513420fa44178994817726444ad86b1001102160048007136612fc04281231322101c4ad408580121ee42898e3500121a0467584fb064900864a0893b128a22d443a88e3098a147c6418e05008601aa004c4bf136a00244d985f1135602044e0854f010a1fdc1f9920323be0cdc17e894112764044573885d10ca03ec3d98990801300844a788b5129a00244da854f09861a342a78b37017500864da89c10b1e00242a780e30042130c1bd88c7245500864da80210012038c4e0858f097e153c33d87990dfa252432b83b10ee205bc07386c7197608fa073c9c10b1e2a2c3cc879d0a9e34ec59a88c1128224ec23988750a3e04640738a5c823f010c07280c481cf1bf431e89c10b1e12fc4d689b107a2130c839803f06fa021435687cd1d2a2642071c9c10b1e153c45888b510ea25043be87810097087c28f80e70a3a11043ce8799151604642398842801300844d689b7136a153c01080091366449c0254009801227042a7858f136e26b45498b09116a237c4a0834f0bb500262a7894d166e012c00489b2809712fc3c080810be202148ef4009897e153c4e0894d166e236c35187810efa087c43d894f116a163c28e851f0882039c4598a93061e41d44ca89ab010a12fc2a789c1129a2cdc2c785190f020be44a988e3129e22d454989e3061e320c843899512be276c5738008804326d44e0854f097e0f8404089b30b1e41d408f89b507c2270425f80811366163c1ee854f13560b0c4a0893b128a2bec43a88e30f321e7454589b70a3a147c4dc84730232180452e88551042012c062802101c6285c2ee42c387c212fc04089b31e2e0b4c1614009858a0022169c30f07d62642161c4bf07c202044d989b513823c5c17c811f0a9e236c2c78a6f074226443ce87cf06620fec17881fd1f9e3dca08fc46d136a0b0c1f08699138212fc04089b30b1e153c1698a6f1322047c1d08d830f321e7491586fd0662231c36d832f1a46367c10182768743153c4a6895311c60e662ed814713dd047e25f8699138202044d9858f11ce0e644a984d9023d0e666c1879d24561f3c19888c717120e6414c805705e10b4e34c89c1097e02044d9858f0a9e143c16989b109b20e82236c9b505860f8434c89c1097e02044d9858f08da124c3ff84e707430e8491544e78a9e253459b8aea892711b464282ab0ef226d44e084bf07c202044d9858f0a9e256c5328c8311ba2bec91587cf14a911b64da82c307c211b448189b505860f84236892f138212fc04089b30b1e1de42a7895b14ca051c6418c9711be0be459b812d11b511b634c87ff137226dc2a7899108da25da1f0c687058626d44e084bf0a9e139c04283e105fa26c41f9852f0be23f8445f89b30f3234fc6a843e18d0e124c1e585d507c2196c39a864e89cf1a1c4da89c109ce0f2c2598b6d19ce26cc37e8d9b0b91139e34383dd136a0bf431e89c1097e153c04289b1136e0fcc2f889b309ce35441d88ce71b36236c59a8991168a25040308e971bad0b0e16187a314dd13e661e88da858712fc1618081010a2642161c991136a27044d982c30d3e12fc0428b0709f226e44db864113610b0e4da89c1097e153c78c8a6f157a26cc2c7895b1322051c1618739192d2af60408055132129be142890397ba26d2358c4bf000e101c4d9415981fe05620f5c90310a61ac4359827f0836105c0f58a6e89cf22fc5cf8b09129e130c27384c489b3253c26c8952956f034c1784ab3929a21ec4a788b50a8e1314072851e954716945458a5c94e327ec3d08a92942f2d8c69940978d32025a398c8e111ba2e7c57d8d51167e3dfa07bc25901ed0c9602087190e620c9450b43cf801a0f3c89842e7806e0d0c173457d80c229c22b5c6e1065d037e2be8d150ad6439406f8368952b1a7454a4a97835e3a0254ac4a308250f2619b8fb6849f0f24127462f861e0a5c74e80590c4e0dec317491f8622402c6b848598a72175a329c6830e321e9c88a40f9855a060c48f8b7b1d4221646a786c710ca194a004c2a30542432c17a87771f9e03e4004800b1add23a62ca8e7111d1136645a8b9f09b10b1e34d82c695231f1427f869b0edd0b1e16388ba950f234c83c45cb828e) (q (ReplayFast.packedGroup 6 0x7d2040c1f5012a26fc04b84f1019a264480b8080819b025c0f181f4812f01fc4ad8147012a26fc2e981f505fa26c42ed88e111be2e7c59b92150e2e2baa03fc09700fe264204bc0cd03ea025c34d80cc80ff033434d80cd0d1a25dc066866100fe07d44db8095137e3a8436a86d30f721f143408699138226d44dc82231359033606681f480ff07d4283876f1cba1f6c0fa85070ede1a3410689b900fe26d40fa85070ede19845da89910d7625dc4db81db045a270400380f9175226cc4d58589028204644d8422d936e07d4283876f0cc22ed44c886bb12ee3a8436986d5041a26e403f89b5044723a486e420d950607d203fc1f50a0e2ed44c8876f0d0201fa0fac9af00121f6a066c4ad012a26fc00489af058e25dc28389b311761dbc67582ab058a1f144e08991136a246c29f8aeb128224ec42e8afb10ea07d40668183136d03360bb8095137e2e244dd922b1c3e2b1436380e1061e41dc22e8705019907d61878b7b052e147c28e845d01ca11cc06641d7801244044d741b9966e21ec7f941b78cf20c7a0cbc343068200f438f86dd154a121436082e50f1905a6410811e82830fdc67f412d87963342095c6791c3e1c6412941258efa1e047fb821f089622ca081c313246901fe03f87da81d31a3c1d184fd094e10240a940a7985a0adc49589331ae2355c59b8d6111c60c543838705014e3172073c0771589038e20b85430a39036e49988e312522bec3f340d9828a325a066cc15127621d43ce833b061e2a8c410851f023e3bec13e80c48103270403f8009135e17042568e03136602044d580ad0e06253205dcba5136902b63e7922a814f154c4ff408193820b3c0fa894d1b0501fe4dc807f095601fc27f84ad13661f143b982ab015a029c06d81d70082270418789b712ee26b44d88601187e3a842db81830b3e337c3698081182a152c3f687f901120cec4a7852911de3a5c13e8f3f0f9102b603f84ff050a02b41fc40a7922a01fa049c30f1282253c60a877f0112152c44740898b4a3a0c3fc4081855a18044a0893b11de217463f8afb1e7e0a3c38485a50c8d01fe00489ae8097167c3008ad1173621d45d88d2f22ca3f9c28e83bd141d00e60cb80cc8013012c25f80090082270403f80811366151401c89090d1a13d47f085610dfa1eb4915859f121608b201cc09300720024020804b00fe13d425f8081136615143e2877b099a02ec4e08779014e038c363814101b202244d586f120e90366015829a8113133425f89c11f420d2c86581fd237209dc02c874f084e1bf44588afb0ac100e605d804b00121f14266807f03ae1dec01c8491094a039c07488ef0206036404488fd136e308c4d640d9801212fc025807f010226cc3e28039094a124407380e911de040c7df893b116a1dec26680bb135626b44db895b12ee26e43148e6301b1040e02580090f8a1dec2668d9b0112366c074800900961f143bd807f024a24ec0814125916a12fc04089b3017626ac4d689b70c521b5406c895a8207012c004807f097e02044d987c50ef613343bc8f1705f204b417640e98096002403f84bf010226cc2a287c50ef613344a08f1711b60be40968fa881cf012c004807f008212fc04089b30f8a1dec26680bb1382038c074812b129e2a2c2b0870b045900e604980390096002403f87c5097e02044d985450ef6133405d80a701c61b1c06a40398096002403f80410f8a1dbc25f80810ef602ec4e086fd0e7a00e42b080e9129d00e607380390b7217f409284b52425039e01e85b50205024e02580090f8a01fc25f8081136615143bd8041138200dc04986fd21a6236c49d8afb0f323dfc2c489b109ea2c0c39e8102812712fc025800900fe02044d985450f8a1dec05d80411382039c27a8a55006e00ec006809307ae13b4100858909f1039e07380bb0012012c3e2877b097e01fc0408041070608e401b89b3099a038c09581410922040a095c0090082012c03f80bb0f8a13340eb84bf010226cc2a289c101d225044a78f170ac2087c4db86d302560e2c26188b711260f9c7fb85a508ee210a0a0c0090082012c03f80bb0f8a13340eb84bf010226cc4e0876d01d225044a78f1705f226dc0958b810c0226e2095c9e30af2276a074c9b30a8a02ec19940e7897e012c004807f010226cc2a287c50ef6133405d80a701c61b1c69c874e81c7151425f8fbf168a250447788b5098626dc2318385071a0e2c02e806512f63d9c4f140a783ae366c4d689b70f12029c51940d58d7e42043a9404b817612fc00480d50f8a012c77e84f501c626cc04086811b2e1c4467382c9099612e4885404b80121f144c8804b017612fc28685fb1d9602040eb89b9136e26cc3008545061e1e044d689410716132206ac99100120354286804b1b3602ec3e285fb1d96075c4db8ea112ed035602584bf0012038c4d98081041a0b24340901e8097002449080e71366151405d84bf001201044e080e901aa26c42cf9215117e2e7c59b887b129e3c5c025877c81d3002413280e281cf002405d84bf0102039c33d8b0301ab19ec06a40e7801212fc2f889ab010202ec02089c10f8a365c07486fd01ce32e2074c67b225625240e7877081cf2534074899081c726444ad854512ae05a44a040bb81b60022042c1b70372123c1308da0801302ec04280090f721b2c071882f0d32) (ReplayFast.packedGroup 6 0x147439380f11b75003e00d803900a20b0c38986db20361af4007820102720a3431c868f0d22007493482f105320c6c14f8ec9045a144209cc7130db61af40038dd9090a4432028c7130db600e480d85c10e261b6c35e8039032e0b0c80d800f0406001c2c082190f620d0c172803d02ae10bc2128051021604e210cc039032e001c3d082c50e261b6c35e841513661624242851d1bb2233410c828c80731c4c36d86bd0586001c01c868f0c6a142414640398e261b6c35e82c3210a2f2c33087130db61af41008039210a0b1420a82c3226e1ed4169800713661d7c495892910f62e6c28e800713662a34328853f143e30744ef42d3800e26cc393875f12562cdc2f982c99c0e20dc6e042018e260b2401d803704010b2638986db0d7a29840038cfd0f620b246ec83ec85931c4c3d886db14c24612092c12509850b1e00d8007136621fc5208da70a3900e66d8867900710b1600d89bc85871b6c53f42b79b3609120bac1750ea10ab600389b30f42147a14dc6bf001e1af214acb6712e1099626184c500ca3b020c3c0c105bd05c60b8818683030604326426384063d8435c860a84c30d8c21f8b4c84a708844e042479f4216c2122cd3b0efe0c3c4ce417982f21f3211fce83154508ee6a4834a84730ac476d410f995a043c34882f91a5508b66d08d230db6073c35e800f05e108a62ec84df08d2111a0f1c30f056230ac3b18d710aaa154c4948b590da22bec73c8a7711fe0ce40f142238db61afc66086bd210a44da0becf231d6102fe15882950cde1f342c28f6302fa02fc4e440c7866e3e141ab882114ee083c063420d85d629720ffc61d177503ee3f88ec1101203ea0fac07b234506de66d81b703ad07ae3c882ef03fa34520cbc7130f6a065c3d541e383c6166452e41e3925624a459b8afb0fde1e620edc6d1060e35c206fc57f01bd075e3da8b3c83ab49f442f41cf9f420e9448641c58cd235720d0cfe50b81067625387bd0ca5054e0c1862e8273221c1c3400f840607f4214803d084a3ba400741318da629da091c6010e122122087c7b50dda2a047c8845f21c9010e17d827910e221bc42e886705220b6c73b82470236010c0728b50821b0bec13c82b1129e25344aa885d16b2219c3f18c3105221d8416d8e7706b63c3c1ac81c501d608ec087884e81f7131c906806a81631d8c4948b4f10da210a004c719001101064fd8c2b13f1002633e831f000e01e48958655108e439c0d783c70262049c02887a90162002478c8017008102c61e380790cfa293c0cc8ea30d2e0dec2de83f1054e1e1c32e89af0bee1e842618b0912560332020c0b103aa073c1f8863680130c7c66d8343000e0cc40048041135e26fc07d820b23be26f48c4876312562cdc0b18f171335002607d86f5021a00244df410d8f4226fc02a89bc81972bec3ce89c0814f445c812407980f210241d18c010cfa18dc086819d212a1bf41a488d3095617040bb8b7f0d8e0f743768711170e098c5ea84810246136c27e85051c061fdc05380cb05ea0bdc17c8331137e24f42e740a793a6275c4c989d513a2271c4ae80a71395048e36385392156197407e8e030fee0bd44eb8c9b13a901e620483a3180219f431b810d033a42545bf84cf07462e1c39b807902a504361d185c1032618da07cc7110ea1033600d8c92812f229414081ea812b44a43da90e104150206495887b166e14fc69d86a901d901fe3008b7504963eaa02acc2b1321006e02a89c1000e26cc02089b5012a26fc29f801b137207d403f895b03ae051c4d688f521b901563ed801b03ea08a44d980550b3e437202ac08112ee006c4dc8055136e16dc04b807f03ea1f145ad89ad0ba6199c300895b19be12ac4d883bb048a2ec44468882812f01540fa801b137226dc04089770cce01fc4ad89b5187e16dc0a384ab13620bf452486010bb6325c47088df11ba0c4c63f8b3715f645947e287eb108501560fa801b137202044bb807f12b601544e080cd135a19b404b89b1077603e44da82fd17622234357837b118e10044dd40f9922a07d2066c0190d26140c2558a1a80ab07d402a91011359015604a89bf008226d400389b30a7e18540fa84bf003626e4040897700fe256c008866d0d1a1ee470989b105fa0eec7a988bf118621ec449851d1cd61abc0ff866d07763d4c45f8b370c12335c3528d3a8037006c040807f012a1a044df8009024624944d7401b819a01fc4d889b505fa03e401b8081012a1a044df8123001226bc0d089c10fee26ac25689b30a7e006c1c8826300aa1cc452986fd0bb6371c0da816f08ba04e426a84d7158a0be4065810a803702544df853f024606844e08009135e03e4086863d00361a8c839893b15d50686040807f142903e6040807f012a1a0488b89bf001226bc491805500363a0467380f702460b24598891905fa26c44d68039175e03e202ac095137e00244d789230d02020402a82631cfe25248128811004e067470f86c7012a26fc00489af010201fc1c884f11362248c17e8263135a015407cc095010225dc03f81a1132226fc00489af124626d44ad82c914c61ccc2c989c0810301fc4ad808101f226d404b82fd012a15a44df899100120c3c0a389af1492325a08cc4ab135d03e604080cd8fb6002449189ae810307d40408a911369020604a808103ea29244df40978956))) (q (ReplayFast.packedGroup 6 0x1c4d98b370f2a1a8c2a58549124e0b6c74986630c023a4480d87f10fda00fc3e8891301fd03b64d3853f133902a601780071366003c01c8197019e05cc0ba81350e2602a434e80170a0a0f6c35e839f086a11ec0dd40a981da30ac4cc899d1ea62652017c00f0072065c0678173026a1c4c0178487015103b668c822c8153001c4d987130072065c007813502e6033c0ba82c5050a12fc3ca806f0be626fa037c06f144a1c9c14a406f8d4601bc50e8a0112ce198c3008c4b057a48844958931125219dc6658313062221ec54e8b9b13961b4c3f68ae31e9e406c40f8899122600fc06280ff083e1482037c0a914061cbc4b1866318960af40a38b67244224c449990090b2216341898311153a206c47187f10fda178440487f91caa01bc1f1824a8153162c5b389690c02011e62581ad125603b45ae402f8036001c4d98175097e00bc5118a41145a282443f898b1b4e18040548047037222fa054c1ad023a03643f6881f01520ef47a888bf173e2cdc43d88e1106e147c2cb80c481531fc444086671ed21f440d380a9071e04a41b28fb915b9036618980d8835b1b4c5ae8b3511be3992094cf690fe2395444085d9071e2134470411d996a2964731404789c20124726885710f2147a017c007136605d43ca86a321a21d7c4958931125223b459b87df153a2e6c0238a8d15ba01d429f854b0a92249c4c186010576398c52d82e10fe2245c07f802f050200fc80d89ca81ff0ef407f8a42805f1f440e38c05005e1c3a03ac75f12522e6c56e89350fc624c454e87df125623b45128a2f131a150429e8f511e62180415d83bd14b601240e38f67023a3f5c70b4047a1a21d7c49588ed1266238c4948b9b12622a743ef887b000e26cc0ba8075144a28bc5058727131a176c3008f5115c63cc42cb85d90576051428e851f077a011c21e81c680eb006c86880071366488417c81ad0252406c03a920a825343443af892b166e381c1648128835b3ab486586be82eb006c50f8a35146e28a4502853f0b1630ac5b389a112d6121c4c390d105763cb46659221125624a436a86d3062621ec5cd87ed01da147c7268ece82e705cc389813514c102ee58b800713662cdc05d899082e700e413189b50072003c0cb80cf058a001c4d98173044e24ac59b82ed15e905ce51789cd124e0b0c41b4129a1a22d9c6ce89710cee2572067c1350e26001c0b9901b1ec2033c54c910f02ea0862067c1350e2605cc80d8f61019e04a43a58e7302eb1a140da8e988253006c09a81731ec21c4c80d80cf032e00e4003905117aa1a0c6c38745078e2a9c6ec90a1156e1ec458083d908a205d4244812903a607442e08a95093a14520b9c135019e1c4c35f8007035a30bc12c8173005642847c18ce685cb216c47982db966e001c4d991df15ea272c1dc899c85ab006c0038a4113a6369c1638aab106d06b600d8135019e065c01c800f000e2f5474c8e8106ea120c33083d5035a290451689d31b4e279c41b8941116a2a4c25589f8835b06b43af892b166e001c25587a1106e472c4e28203138506b60038a2f13d22a844958b09095629c209ac039000e1b8409a82d5035a1cfc35c8e81185e2aea16ac01b026a1b1c0cb8039001e26f400389b3137e0b4e12d82c392822d641df425b9fba34ec4e541358dbe359436381970072003c389800713660b1409a8a9902821cfc131821904b5098e0cb89be826b0b1401c8d650dbe1b1c0cb800f000e26cc09a89bf04b70efc49588ed166e1df41228d3b0f42249c03e8a1f0c02198c6068624844f312c4dc413580721b1c0cb8713000e0acc09a86550d720ec455f8227154e1ec42c4825b07ea169c45f425b8b821e82113c713000e00e415981350caa0ec416286c7032e003c4d99051045a17cc113422d944a282c4f48f5110ee24cc5508a2e844f1df44a08b9f05fa0fd209ac7130d0a1cfc3d4840b0f5604d42428abf065508661318bc10079065e36e8a810f6a22b410c81970e26042419382272159086636e87b50e261e347c78eaf08aa1af2101c66f1fe105ae4dc816b136d080672a85d882d71804625892b166e26fc4d88d3b02af1b4c07640ff84961c3a01cc71300721ef43d54039822200e438987bd230a26e4028c00719c604d42dd8b6904b63a64305837508ad00e600d89bd001e30e45908aa713561c4c00787bd06622c84553816b00a2116c00389b302ae14e4100803909fa24fa01cc01b019a129c3de85ff0bea3a6c09490fb0b7603fc2bd8e41059a1b1c4db8f71125600e44768fdb0551080625387bd0a1617fc2fa81510b76359472041578c7a129c4df82ed209a2064066809d8d3a005c2858fac80a3116c00389b302ae006c04e8099136e26f417689ab135a26c43008b290eca2d5c1dd8a57126a01444358cf7022a0a043f1859d047a22f20abc01b000e26cc04e8099233e26fc4de8b29149a1d7c49589ef0273121c4d7409d813a033600d91031379027600d89b1136e26f417689ab12b626b4066860116522d5c1dd89311252014452b886b022a027467b8893153a18a42ce828100fe31147054051925226b45cd8c1d136100e6495820b1b8626da007c00f0f7a1c4c36d82c3226e128435e8007094a40fa007c03900a202640cb82c30e261b6c80d82c504021af420a80071366003c1728a4b0b821e843b1892b10f6) (q (ReplayFast.packedGroup 6 0x3cd42e0894b02de27041fd84451a420fa432b83f487b713441ed43f595fa34da1f8cf7f0f32163c50043db87e225442e083db21d50fae1f58f4714410e761f4859f06620e721f9ca0107de2ab21f8c4d113090d0e1a1800a87df162c2c78a0c87db1bcc1f489c087d7163c8b543e9964e3ccc50041e58de62c9c0f2923a87c728c456f8a3887b301ec1ec43e1854e0f6e151818b02510f661cf890087af0334243837487ab2c6c49489b1136a26ac57d88ce87a704847fc40298cf22eda006c00d1b1e2afc0148348879f1ad4359870508390f3616486c2878b03441658d8f06650b2e16586bc87730f4c32a418d831a06bc63343b39f4a0b1a0e1c72503850b5616a86bc875b1af40fc82d5859200b215cc6230c56181c10d911284871d6c16341c385aa1af204dc09b058d05967bf8a8b0b523e6c7228a7c806700cc304847508e2313c32686b70486059417f833703560ae40e1835886fb25044a7837c874319e42728e1e873b147c05e82f087370b6c172802c873310442458fac87230dec65741ef8a3a20342ed41b585460a9c0cc8128833f07cc33c8e1f038e1c643198193036a36c40f7819f0ea20fbc5fe42df807a120477c82de870f0e7431943838cfe18b21bed1751e810cd615182a11f9e06fa17bc1970d2e0dd216fc33305ed003e57d8b4f001d06fe17a81bf02e1061e35381871ded07be39681ee85b31ef44ba420f8f6e01c20f7cdb108fa07cc33c882d128d04ee50585eb01e1014639187b71dc601447af408b88d20f0c44588150116393428f41158ff621ec3ac86b505b21482060c33501820b7c16e835906b6083c0f78281027604546018522847b182411e913a842718243808af281d303a41098cce812f24ac04b8928810324ac04086cf16b90dd652682c4814f2da405341e78cde079a1abc15105ca17da156c0cd055903662aa80d88537406c14d424f8e5a093a1aac5190ba10d3e28c85828017146400543498a3210d21a0c51908710cce8da89b2865f14944d9432b8ae226ca193c52d1365034606889b281af035c4d943258a6a26ca18ac56f13650c1e2d989b285d716bc4d942e58ace26ca170c56513650b6e2b189b285ab10c44d942cd884626ca165c43313650b2621589b2858f3e644d942af896626ca018c54500610ab61d38a64852b12fc20242638f7a1efa0efc03b08b104f6157813c82eb05d40ef4261958203c212cc4430799093e01d83ce845b1a0c1e242278956207210cc683049d084e282872a840319f42e641d38e3641420e8c5010bd1071e38c90248377001c4e041b9873604920d6c36f0b79069e29b89b2808326641a689968037006c02041978036467a0bac01b10d105ce00d8e6882d7006c2fc413580363232094c01b0599049600d8a22823b006c165411b80361f1a078c01b148103b600d89e6819f006c50440a98036145a037c01b13f1011e00d89a48073006c51a402f803628b2010c01b0d41003e47f8a8b0ff1001e00d86a3000e26cc389800f0072065c09a80cf02e600bc3d0806f0042288c5208a2d146a282443f89f901da31c406c81ad06f602a42614021800e1e844d989bf004227d46dd89f113da218402389f28043008450e8a01143e198c62586012442331452d892b126224a417f831306220e141c6887b153a2e6c3f68ae3103e226403ac41f00e900860108db30b1616341018a050cc6312c9108cc5125624cc1898311071a03c44718e5519b900866158b6713de237c49585db0bb21d8c1aa8781128224ec01088b510ea2014261851d113211241b1883c81db006c00387a11366288c5208a2d146a282443f89f9035a036463889e70d3a02a4261838501da238446f8b9f166e21ec56e8cb50eea0b1a076c01b0bb2320c248896f13de005c45f8621081902a64588b09116a2e6c46f894115ba176465a8e5480df006c00387a113661a8c0548a23148228b451a8a0910fe01bc4fc898b035a180406c8c710cce0ff408e87ed0fe2084c40f8899101226ac80d803f01da22c45848ad11736237c571820081db006c4fc887f1446126c261806b070a320c40680308153001c4d990d10ebe24ac4988929126623b4584887b0fbe2a745cd88e3015228945178a0b0e4e28dc4fd82ad131a11bc7a88add06d6381472682bb077a071a054d0d10ebe24ac49988e3166e2c243d086a301da02a450f8a0513ea162c1cc40ed824a27ca054d0d10f42488418883130ebe24ac59b88370efa21ec36986010fda296c40f82e300eb1474290811b20fd00be257802e80df006c35e842f082a00340038a41058e0b546d3887905362a9c4a28ee6805f006c0b980cf026a065c01c800f0e26001c4d98175005e01bc4de800713661a8c86883ab125624cc476887b05ca238c167901b007e01d40548a25145e282c39386310bb6180428e851f0c4e051413040a992562cdc1228781182a46444cc899d0766055a03ac3ab12522e6c4988a9d1256001c4d986a3151a03b456e812900e901be01780071366003c01c8197019e05cc0ba84bf026a1c4c3ca80a902d63204495893112522cdc54e8b9b137e01bc54680ed15ba04a2037cc1500dd05ae00d8a23148221fc931896f1b4e172a054c2c5005e001c4d9800f0072065c067817302ea04d438983ab125624c44948a9d173602a45468add01da04a40b58a248253) (ReplayFast.packedGroup 6 0x3a44452827d1d82131c145914c801f2704071800f06420244000806b143a27cc515853b0ec61d7c1c5894f129a254c45a887b11c6130c1e1c51d0bb20d8c20c83e504b101ae4dd80e300020c8400789af18aa180c170853b0ec62a84158838b129e25344a98ab3116a215443d88e3098a0dac28e85d9008a106424b806b101e22ba1c5c53b0f321e742d28d810e0a0d4455185db1042238446f88b502d321ec262811f0a3d038e0078091064224a457d8799125621ec58480010b4a36040718a1d13e628ac29d870502d21312071c92915f6003c04885a50642000407189f7144214ec698907281c724a457d8a8b0f3224ac43d815d0e0a229c1b880e305c2076649988e312562c2429d8e1920bd003e007832103b10bce1c28fd283b348bc1df400f936e0dc41708321055e18f40078c5515423cb43b1875f153626b44bb82ab032e0ac44dd86611362005c301819520f60e2c37989ab1b062e8c4a78953116a2e7c42a88e31b960a0413f8e051bae076417986cd0c3e1fc47e484c683b30c0438287070c7e166c08b81d91ca90e2e647831d24e60c5452382a2801f26ec49988e31c0a24ac584892917362bec47686030f322a2c47f89b10e0a0c044528dcb0092003c45e8c25028e285c2ef43218642163c1704321855e0c821b8c001135d0c8604882fc85c302444da41698a3e05a4551400f8b2a1b3400787ec842309e417d82111861019e03390c50ada31420bac27d1d822a7c313410587163d72048c2c502ea02441578105212e1b743e18f9515ca1e2c1908d0905c23432082c371212e3e5410583c3136e04144dc43c3832e2bba1b8c0910dba1c4435f83218f8622b43558980812327040488f950de626ec4dc86091e82253c42a9097041502467ca817501220c8463b909702ee1d8c495885b132230c44d54091a12e065c1058091136e26ec4d686030f090b8611887290d860dc41a4417582ea425c0cb87631f2a2704379892915f60f843e182e111590e0e34280d482eb0c840ba89c08643425c0cb417582ea3e5437980010ec624ac494885b10ce2bec8e8879d24763cec84b83c9064222120bac1750dda1f0c33c8841195d05d64e09097032e05d447e876312563e5471643678de248aa1aec9f70c0627ca190c2fb0f6505d684b81970ec624a457d8f950416360c1ae832105c224ac42d87c30f1e0be40ba4321a12e065c3b189291f2a2bec6c1835d24761bf4342832086bb0fa44c84321999a0b1a16ac10d12561e7465c885b10ce1eca10bc149201507e61ae821706b507b6234846b0bd506e67148b0d1dc106ae0b381aa82e70e1452f4125863a049452a8205097905be4768b09114a2a7c5664125976629548b18205096d037e2e98efe81871ba416a40958a8e2282017c92b136e3dc44dc4029954e1cb453d4001858a000401780290b0e32b43768d150462241a014c4ab02de000404a81970ec624a45cd8029136a0a744d8858b242900a6017800101861ed473f802881871bb40174001805e1bb466080c302e600bc06f816f012a252c00089eb13ae47544098a390d22329c495885b186205dc65e891d147d00060b7819715de05bc04a802f0002163c7bd4001832e16b44e581b905f600043b08691125624a442d8afb051e0fac0bb8cbc818727040b7802f032e252c061876312522bec376858f0f3a1e640f683310dfa04943e781f921ca0c841b341ed8706030c4a581ed13750e0e06f89b886cf36546b58691150d09ce13d87a483d73ff450040df82de02540cb802f18ee05dc0b980df129607ac58c8c3083d7065c4eb89cb0b1e2ac206fc02f0cf21bb41c38c771cfe01e40b790e50f22345406f83830456089452a8a870eee346c8b18a6882e705bc4c8402f805e0b1205fc7b519b61c640aa868516de33f42e382731cad00be0178007017e05bc1058173032e23f48664173895600bc04a80bf02ab1ed459e815519b502fe871802f938207ac05f816f012a252c25585c106ce011c01789ab02e6033c19b82790fee3edc30080390d162a5a1b3ce03032e2ac20f5c9c102de025405f83dd059e380c162894b0b82056c0cb90dd0ec624ac494887b15f62e6c5a78a8b0f3a1e642d48d5109c229743fe80ed0f9a222402483c30c862292092c79d066207aa076c00306ce37ba061c095136902fe0b78095017e270425580c301da033c4d58125066e1fdc650803905bb1a1411340c38186252a05fc9c1058a025425585c11c06252c0b781970ec624a457d87cf21ba26d40cb876312522d3c57d8b9b0b522a2c52e83f11266238c495885b11da26444dd89ad136e02fc301827d10a5030e0cb8ab1032e163c2d68a1d139626741eb83f505f61d844958929126a219c57d87e305ba1fa41ad80c31f0a21cc6f843f5943a19bc4ef43ed8b1e26d21e2c3c501ae434a1e4c76312522bec8b5859f138e28144858cb882e7270402380cf135605cc13c83c887d3167c4e38e3b2509025616283e90e3a3e544d5816f0aea161c7ea809505f226440cb8763125626dc56b88a511fa180c131898887d33e5425582c50de605bc0cb876312522bec4e0894b07c33ccc4d843d7944e0cdc4e5416fa2520f5c162816f063a425c255876312522bec1f6894a82df44a40b743db87c217020b7c4d102dd07d657883e882df0f6c756909709e607d486582c507ae))))) (q (q (q (ReplayFast.packedGroup 6 0x434447e8a56805313f4209400f939a271461289c280030b14014800f195a161c084853905f21bb4003806b00ae2644158829d000202bc2e9834f0ec610ec684892b125224cc16780971612216c5cd88e3135e1544237883f137202fc48e828f021e281c4c48f51077a394205fc9bb05fa05a2057c029001e161c29c86ed195a001c02b899105620dc405780bf136a26ec68686091c1208c445c897706f63bb205fc05704163e544da40af80d626e2045c66913b101ae01481b7001d0146062852280530b140078007005100be2be82930c2e07fa014c00f0002015c4c88029005e01440cb8763125623f44528097041501464d789b7136a26ec4dc82fd17a2198c44f806b125500be007829d005e0dc402b8029032e264400087b503ae1c6466d8097017e0fdc2f3820b023a2da40968891003a1d944958b0910b622948e284e909d6374c3b3853b052900be0008029135e003c31e8057032e0a743b1892b125224cc584887b1736238c4da808b136100a6162800f000e00a447e805713220ac47ca820b114a00ba014c00f224a003c028802900ae082c107918513220ac43db871919b6098c2f38589033a2da44488765125624a44528b9b1c76331c8e240298f6e00a410740978f6a0502048c1290669015e02b82c4811711bc02fc53b098613142c58f511e623df40a18f8107be022a02bc00f000e017c02b8763155e0dd202bc05706e2025c02f892b1612130c262837b00b229547f28ae921ed015e0488057001e0a741b8809700be1854170892b125224cc5848b9b11c6130c1bd86ed12860dd44d8858b1ea23df44788f8103da096202bc00f06e2017c191809102aa003c14e831d00ae292c02c8f048123003c02f83231369015e191831d05663c6c7f281bf02e2015c0488fa6812f003c02f85390b0d02461278aa680bf003c00389b7001e1ed402f89bb212e003c3da90f90a720a141b8800f053a080c30187b51356025c495892912662c2445280910c52238c1b584c305021b3430f8385136a099407d87cd028a1f5204bc00f0ec6312c1ba80bf1371024614e8b090c06229414084c3070a09fc3e888ab022a10644da836b040624cc0ec88e30b120c0c3d481450dfa025a02fd0f9063a2c9453591c101fa06fa026c58f0a76013419b8c5304e2454c174894d08860f9443d851d06c6119c20f8a67092d013629d858f009a253c4a68953116a21ec471823f098a130c28e851f08de17641b1840f023d013629d858f0b4a2c9c545879903ca0d44603847303dd003e16289c100be003c02686a3012200040cb876312522bec4d785a5136a163c29d907318a6079202fc2c513820374026800f00be0244167925f015e19841f6915281bb003c02f8b9106ea0134351809100021d8c4948afb135e16944da858f0a760794839405f809a003c36e80910002037402f82c5138226bc4da89b71a62163c29d8c5313722534388887b020d037606e82c4820f0b8c28e40dd9382065c35183ed01871d8c49489af136e26d4698853b01b641ca02fc2c51356270400786dd203a0134048800100be0aac083834f08aa0374061405f801e1b7480e8539063a0134048812500bd030e4d789b7136a34c44dc405f8ec62bc449589b110f60e72026c001001e1b74026815900be02444d587f70d22344c163405f8dba0704057868f126e0b248d9805f1792030a026c04d0589056600786dd02b2003c36e83c521ca2d0c16341858aa21804331876312522bec4988a9d125623b43848e9103861ff41c08273030a06ca0acc2c90765030e195802c809b270400786a3012201340ac80c30de6065c4da876312522bec495886710b648ec47f8b5313721c2c52e89ab107608444c841c38c02198c52d40c3801e05640008091009a065c3b1892915f624ac58489b511fe26bc06189b90672264481a87fd136e154433186011d220e04452818505e609ca061c6dd0f361bf40614159812201340cb8763126a1f8c4948afb1256219c00786dd0d4618f438886bf03d20564379820b2476070c47f90d9048226ac3f489908387272c576899c82b3003c36e87110187406c163404d809a003c06189b9075624a457d8d83012226d42ca82af1361030e36e83c5063a407417a832b062a221a026c00f0dba024438881c3151e0b2c35f82c91d5e017c195832f064e030c1d681fb044a07dc1a382a7007a35bc0268159026d08fe2a689dc801f003c162416990f614740b4841b04e6208a0f2c53b0b1e2c9c11f85a5104205a446f892b0bb60d443b14169961205a2007c28b001e1bb40488001054a27043798615135e0bdc0f2894d12a621ec47189bb136a163c29d82e90786454a17bccaf06f626d4174cb270a7631ea152c9c10516003c152892915f624ac5848091000226bc17489b50b1e48aa174c00f0dda0244657837b098614ec4da42a58dda1d8c54d82ab032e0dd4647842d08be250a145c9bb13820244145800f055e0a92170c76315360bdc4dc8ca713590a9617e922b129e2e7c5ac876315360bdc174428b86e2003c376809118ee32bc0bb837b05c20a2c0cb8763125624a457d8b9b055e216c584819711fe0bf43cc8a8b13622644382830118661f9445e428b8dda32bc1bd81f3055e02441ba876312522bec17e8d8310b24072071cd6f0549003e00782c480d723b42c28b090c06) (q (ReplayFast.packedGroup 6 0x1d844948afb12622a74809892b1de618044768b3700da24d43f1810302260cec8008a7503f1040e33186010e12404c091803506262144418904c80ff00fc4dc406d8daa1dfc10d862480c7198c3b0892915f624c454e892b00c60c2437b4063966e0b4433186010e123bcc4248dc51e9100be4c8806d007e43442e9802f097e34dc495892911da2cdc42d8b9b1d26018c51c898f0c02060c77a8c150c5e05a427784fd11a228344f58add00fd018e0368991007e34dc4958b371d26434449a87e312522bec4988a9d005e26e4031810f061e225409140638c021c248098b371d26040c0c181530a0235840918063027a258a031c60100c5040e59b8e9312fe1fac60a88490ff23c04081415390b62cdc476815283471d844948afb01121fb40bfc3130ded048614085a91d62200c52e8d5111461f34210836c81cb1fb46018839034501b6000803f146e18045228631131a269c86885d3005e12fc69b8261125624c4494893511da216c3ef8a9d15f61f8c07280010d4628dc4c6863106ca112c30087092026269c2e984bf00da1fac86e406d9006244436c830b04da402c7aa806d013e072a072c001146e23b41b2844b0c0229143849013234a183c51e8cd30f363014465812102fa03942d5403f812e05fc0d9803e82ff00fc04b8007022205fa0d9cc19053a001c15b40ed964e163c0768f5082ff366c344403f807e05fa0bac1750e99061690e8d8282ff252c01740c78672113a011c00113aa47cc13c82fb021a32e46c08b5300861fa444a835b048211e4425826f003e008c78788d5018d03563638d9b0e221afc35e82510d0642141a980d481d71c4435f8683094e019c3a88257210100fe4db89c10ec6000404b80eb132224ac4948933166e238c342803f0236091415b86c70e221d34248817082eb421435e4171a09226d201fc02f0956058c43d8b37005e05c433789ad14c61b2401f417182c621ec59b863d005e179401f8051935a03f44d8403f8d0a3a4c5428afb094e13f41cb8a630c7a366c36987f50fae245c41286f10f322a2c6c187cf0b7e1c3401f847300a105be5cd8afb0b3e3dfc5a785a91516301a076c0ed02c90576494859f15b241ca075c0eb136d01b600f817f04da0b5c14b835f04fa0524403806c82ab2e6c57d815507a63cca075c9c1132203ac793809682b316940ae40eb9322025c075811f8ce225da075c6d30daa1d84495892916b22cdc42d887b02c62bec5428a770fda207c1878e790b4a0ce452e85a319a611cc4bb8c6b023e148a072c76112522bec2d289350fc624ac43d885b11da05640b7830d0c3631ac1478627008a0394075827b0a420d6c28f83630672168c52f416f8b4a385c3f6815d9dee47640ae415982d20562014c683094e00a20b4c0f301ea0a5a0acc6130abd055657d80fd1dee3dfa0a0c0f50c4a100c63040fd97362bec7998f7f0b520edc1268c0680cf129c341874c805f0b144d781970002019c0178a2f229e30ac4cf402f80ce05044c8876312562cdc07e802f1e1a0fd207ec0010ec624ac42d8b0913d20cb4512866f1d22079c6e5816f0eb2181411c857c805f1d8c4958b0910b62cdc74980fd0eb200ba0a0c197135e00040338991028228bc8a78c2a82830004033876312562cdc0a0829d000e0adc4df414180ce1d8c495885b166e2c244c8815502b23a4c0a0802f01fa198c7868a1e82b300043b1892915f624ac5848a45146e28947f188ff030905563b1892b166e264404b8a631b361d8c4958ed7166e3a4c5ac892901f6270207ec0fd0ec50506000876312562cdc7fa8e9316121d6413d827d02823b0433191b7098500be30386050e8e00ba033c0670589051618b855900d23bea0a1cc4f18923d041248eb0828323b45848b371d2222947498ff502e901fe331875f1262224c4958a5b1d2209f403f410f950a0aba03fc0250fda22bc3e4849906fe0ed41f3406780ce26ba031c6630ebe24c454e892915f6415c384892b166e3a4c5cd885b14b63a442d4827d1d622124271807f117a060c15a806280cf019c0878096825b03446b283c480cf26dc0338c9d00ce264404b82b1025a0ac40338761125624c44948b59166e2a7457d8e9313721804779870924dd04b651c86011ee203f64958e910ebe24ac59b8e9312ca296c13e8ec111b23f4a057c0fd0ebd019e1628067015e264400381110562042409689d913e60d7441489c4825b019c057810913220ac40888007021e00045178bdf13aa20a44f4410f932223ac14e41098f7a1c6400386830a16129c3d387550e9a16ec1178bf90be902be4d789910562019c084808f015e049444887651256043c04c8107055d043e000885b161223b451789e9065a3a4408741258e221a1408acccd14a9043e000898d0c6239b46f48acd15263cfc74e844d043e15f2084c9b7012e264415889c10ec624ac59b8e9316b203ec49440b18ec624a45cd8afb0b5202c207dc9b110da2d3c93740af815e0ac407d41078ec603f64f7892a81f7025c05780dd9b363c9a057c0af1351023e0478683222e0972057caa912562cdc05789990002269c4d1899f125624a459b8afb017f2e6c5a785a91eb6217a057c001134e366c7df82ae80cf0b144d789b71322065c04b895b0ec624ac59b8ff510b62c240334097800226fa033c30f00cd01ae3828cd280af) (ReplayFast.packedGroup 6 0x25c2e9802f0c2a03c42558763125624c44948935166e216c4498afb0fc63a0c0be896113b2006c09e830f14c63f8c33485490ff2068c43e88a7123e087424c8297013e3572078c099095603be08389ae81af035c4c840db91d627d206bc02f0082005407480c5812e029e3b1892b166e255c4d74011910600440d481c90c95011e0be89f4808715dc562403997420ef41064033836e054c0b480238cd21f847fe4015858a00bc019804100460abc01c8043008e035c01780790ec624ac5848b37014e14e41cd80150f020be41b482c6814f035c1838679034e0b1c1bc8ab5086e1b6c0c680ea80870abc02180478cf20b1c4a58bfb008d02760d88c16808719e40e9809c80730abc33c894b007200dc0218047848605b2021c14f060e19e4253850b06ae17dc5c3839b03220b1a01cc94b0cf200e40218047013b12041634047855e19e401d816c808719e41214039894e142c10081d30cf2029c16f40238046011c0c14023932200cc31e8041055e03140a980dd03ce008c17d810d1b0232e43f5827916a6010c3f4835b04d611e47c290d9104e00e40e187631256216c7068cf11d0e05e201cc5d30132252c0a481b9038100ce16289c11322252c020802f013a00e401981b7146627d4502830f10da1d8c6b8892b12522d643688b37169e45d43e540338066054c0eb8763174218244988929219a2a7457d827b04fa3f8c3f581431d6200d4335864d106a06aa019c5d30c2a036c3b1830f125624c4494893516b22cdc42d87fb153a2bec3f18ff514c630547f18895089a03bc37f8de71a6a1714299888f06fa1fd43eb866b106620e4428882b0066052480a40ef940e22cc0788b4f123e026428d40db8ba627b44fb8763061e24ac4988929126a2cdc42d8a9d15f61f8c5318c151bce3d147f187eb089a00d4468885101e603bc148901504f609f43358142807326e404b8041013a00e4167894b135e1d8c26e85d301b503c64b688b3043a1d2206dc92b166e3fd449a87e312522bec4988a9d0ff648ac1878a631fc6225477f85ab13761e5c23884750c12379c44781810d6d027601c80970ec604b45ac87cb066246bc163406f894e0272030c061020100e601c89c0808f26a439089d68073252c02085d301b6011c01c806f135603c40b1894d10de0c1413c814516260cdc65c889506b62d4c385851a81b70abc4a580db0396070406e81e70ec60bec16a40dba3be03144cb89a11326266419b8763200235c4494893515f61f8c19e8fd70161031639089aa80d319ac030c66912f5007e00f892a80830b144da8041028e03ec2c7815d039607043b18f050a7624ac494893301b601a4030887b15f6238c28f8c531b6a03144108aa282bb163c29f8763185624ac5b389ef132d051e020814703061ebc4d44147812e00bc0a380791cfe010408d86790c7a05745e081df095207b410a86fd0b921b1c1d08c7c82bb14fc3b180db12562cdc5ae8c1502ba26620f6c0790cf2089a0f1c71104a101064a5804101f7078c0c140419296025c15780410ec624ac59b8b59125226bc2a7927b01f505d64478fc30fd9051e1628175028e060c51381e3841e30ac4d44147936a00bc0ba8615028e025c3b1893311c624a457d892b166e2c2401786150a9e40f406d87811b6a087c7fb885f1166112c26141478ec624d43f1892915f624ac42d8b37132e07044fa801b14c6356c81a830f03c63f8c47f85530ff222cc402891f043a051c823417d9612151461389ee82eb0b144e081750fee12fc0178615135612ac3b1892b126224a459b8a9d15f607b450f899d036628044c18fe30fd6007c33586090dfe313c602817c83db2bec11181ed048208e411f8b9b13ca48fc503423987461a3c11c42419342078c5194239847208fe49681e3133108e64d18bbf14c5088e2e08e030f9d05d6017811b095605d44d4899d1332355c37e8223211d05d63b1892b166e05d40c18a27149230520bac097005e26d40ba81e3137507b60db81ed1a6a075a0bac6910db6344c2e0413b8e223d8435e8175210a0e0a017c02f05890006000813a8037000400d423180021b9a108c00105d9083e000855c83ff00041d341fb80020ab200ac001002907e600090b283ef00047ec41ef800249b20f6c00122b907a600091b683cf00048f941e58002464a0ecc0011d69075e0008a3c8237000408d40f1800203c20e5c001134d070e0008970838300044fd41b7800228da0d9c0011449060e0008a4482d300044f441538002282a098c0010df5044e0008a2e821f00044c640dd8002275202dc6d5026100fe0008a2f1a76287200fcb37182a298c226816310f6216c494893516b22bec5cd87e30f963d143f58fe314ba1fe444d88c51192209c36b801f201608742ad814900b6202a017c9b7000200fc017810f053a037451b8a1f0a7e001c42240dd81ba043e01f89b9005e270400086630ec224a457d8931153a24ac59b88ed0c02043c4d3899d00da23fc3228122821f025c08786630ec224ac42d8317209a040c0c18168821f198c3b0892b166e1804476806d12522bec4988a9d16b2048c19d87ca81ff229457180ff04e501fe3698553199500be01f802f132201fc06ec007012e366c4c886e30c02198c4768b3715962294143877e80ff000451b800701b900be04b802f00fe27040de81038cc6))) (q (ReplayFast.packedGroup 6 0x1c4435f8c2f1d0101e600080a7003601e407d80ff021a07640898019025200a41cf81890261044e0008113046608d47564113800242ac1ec802c821b000400d80a701f603fc03c8d9b0de6037400c802909a640bc1ed40dd894e1a0c08087510dfa445c0a78113021a14e406e410d800213f42e085f7031e16240868eac822700040a784fd21560f642fb802d0b1204bc482810d85f2094a080c00100f61a0c44b827717f6170207fc94b01d61c44253868309fa0e5c36f8e8103a60d2447240fb80361f044a58af114da1bf4077c68301dd03ce88b9109007903c6341871101df33342e040df8a8a27f44e28bcd13d902fe3b1892b12522cdc7ee8afb138a271c05f89cc81bb2eb44e040db89fa129c7c58e9b0bfe05341aa40cf800227444bc89cd0ce223da053c0010036029c14e8007019e032c363819f1b35033e0538007053a006c03c8d9b0181032e3b180c5967200ca060cc1904b5029e00d8683018203143b1892b12522c2459b8afb0ed21b1c0538caf06f6456417e8d82814f1d8c4958b370ed21b1c4948afb014e24d43f186f30236006c0a587110e9e099c6d140c58182006c76b80cb03f6000455a8683105a00b41e5865b00ee1d040628664819730640a540c1803601e42558763125624a459b8afb014e35d4255876312522bec379889d0375029e0c289d6813f00041d1807b0a0a136c2e0890d0cba3f9202ac00105821ef4253869d0a161e7c00b857b08260dbc0ca85bb1512286200dc097014e006c5be89b88037006c04f805501d20a7400fc01f0ec5027e00d829d013e1d8a053c01b000e0a740538765125624c449a886710f62a743f189b9135626ec4d682130cee0bfc11e81db0a92152c060884280230eec56e8010818b1b1c81740bb936a26c47a989ac817344d400040a780aa029c074801b053a1d9400fc92b166e084400f40a780360a743b0809f92562cdc4da821115e900467a78010812702bc4b0408192da00544b14069815e26ba02ac01b000e366c0408069000e366c02a4089a04e1d82040c7650036001c6cd823680d3198c81589ce80ab40ac4e64047943e14fc665401b812e27044dc801b13561d8c19b892b125224d40448b3715f61f8c7ee88371d06011c19e8fd7089a210a00dc9c113721bcc02a894b003601a437e8af1247501a600086db0d7a0b1c0c990f7230218d202acaef15f60152031c7f321d2247a02acf411375008e03489e30cea261a00dc055004606dc06e81830226054c30086630ec224ac498892911da2bec5cd801b12960704866862900e1008e4e0802314521d8c8fc89cd125624a449a8089166e2bec3f191cb1fba3d047eb844d1165008e01189cf23ee0bfc3b18b571ae224a449a808900b62bec3f18f8506b1008e331876112522bec3008931153a415c49588ed166e01b449a87e300aa26ac031802301021fac0918089866e4002040ca0105fe0cdc44a80de80e3198c3008a9d22ca0a042d485c3067a050c0b9812080ab26dc4e089b9012e26ac3798f350cc626bc17f87610cee24ac49489352002155c59b8afb0fc60b446c08cb9112a0e4c1ac4051850a0002023c33f1e91010e1d78030806734ec3be854513e100060cb8000805f0c247a54023966e38c4772812280030b140198023000200bc33c87bd0e320106038831f0f51002638c87bd033a129c00487a712e9008e04b800113220a740538033000200bc07480071376044401189b8806700cc04b40398a7e27c2019c0bb0001009e5c38d6d0059008e105891d12562df43b240158b160202000c2c50002005404b89af0a8a015200ec09901dd006e0f38f3302a50006011802f000219e431e8015008239fc03c80330086047400d803901c22b1401681ef003a08943bb401da22e01e473f8679170e2b140168387032208ac0138d1b094229a4543401b80f2007400d4043805e07b4000403993820b1454d892b12522cdc57d8991012e01446f3803582b205d200dc035029e006a01ace7f0cf2140405c8151170e00b40c885c080671bcc0118015138200cc2cf80cf02a6271c3908998803700dc03c8679003a006c81183768037140433c8ac5003604cc0e84033819624a43b182c480470b1400a84ab018a264200fcf17135d006e33c8e1f00861d0a000c2c5002a01042e9802f0c2a006c0008033004600d43b18c2b12561514023801f13f9008e4d489a1132a008c4cc40338066060a01ac615007228e450689eb061e19a41dd8ca7209a35c44958931125224d42a4854b166e216c54e8b9b0fc62b7460e85a101121ff452e80350ff229dc48b888f034a03fa044c30f047a092c0d288b280730c3c01c8a0513c61d8c6158d711252152c0b78155111d00e625f85d30c2a007e1878763185635c44958931125224d45ac80390a92152c42d889315f61f8c7418fe30112024c43e88a70fda007c24c821d2016276c14b809f038900e64958929126a2cdc57d87e3150a305453185a51fc602242a48827042e1fb2000c01b002a0104017861507ba03a400089a9039626844cb89990a8a167c43690b50bae17ac19c833b00710006074800115b6060a000c0db036e054c2cf90b5174200047ff833906760ef432187fd04e6433206dc0e901b623ac07485d30c2a27b43b18a730dfe007a06bc44b062222ca00dc9c1132226e406b80150082) (q (ReplayFast.packedGroup 6 0x26c2638b790efd030604e88fd0d3a005c28584a708260dec3cf83b10ebe24ac4768623145245cc57c40bf80021a741608017032a235c016809d055e04b4017806e815302a4055805f11f6029e3af892b166e029a02ac2c7000204b402a40b5971a1d7c495892915f624c454e8b3713e627644f8886113ea3d6c7e2895911fe404c42480b386c20362054c9c10002121c054801f00be003c3e089b1069a26d2007c00f0586236a054c001090e1d7c4958b3700be029e90388da80bf0004004812d058e01561028b431f421b7c1e6401f82720002007d14f0cc607a2004c009019a00245268001003e243c0cc800f053a1a445cb8097158a293c3638bc506f60be44d785451d55007e0048a4d00aa23ec04b800f000e02ac00f40558002025c007829d000e01546cd848704b6250449d8945116a2e7c43a88e3014e18f43e0800f053a025c01c82fd0a3e26c42708117136a017c4d740a7801e0a7404b8d9b05a5026e4fa866313e501c6062875e80cf00046b4900318b500be16d82eb059a069a007c00100120aac0388a4d163a002403889c10136003c52680cd012e02ac04e82bd11f600bc033400f8002002452680cd013a1a1404b82ab024a02ac58e800f129a48ec37e8114813b000434288d70166359407d409b8002002404b89c10de62934038811b013a026c17e80bf07aa360c0f9894d0d8e2cdc3b4409b800202740048a4d012e03341558f35163a029c37e87111b36026a053c0010d0a0f446668d6f014e07948d140a78d0a029c3aa874d04ea049409840a7877212a204ec001001229343428097019a0aac3e084870d2e005c17e809d20f606546c18207129a2cdc3b4814b0d8e07c204dc79b175a253c06f8bc2805f01c431e80a90ebe24ac4948b37005e27bc4f689d913e6029c0aa82d102e901c600482ab149a1bcc4e0809b016a02e41df89ab137226c44db89af125624c449486010c5223b44528afb173601c205ac0b5000102fe0008009016b03342438a4c813700040048097019a2934155809b09ee02d434881991d4620b407382a9158a1b1c17c81f902a2033c11040b580122934066809701560af41df89af125627bc15740ab890e000204dc0971e6a026c00080091e6a033452686910d2e2eac52a409b842226e44db81ff0cc64882020c2bb12f9007e0078bc68037263c15f89728013025c00d801f0012022438c867901361ef4020409b8012030414e408980021b1c0f9819f0f7a04aa004c08900121d8c4958b37013602ac3be409b8036007c04480090d8e32bc1bd80a501690026000801f0012022400d867917560b1a044c001003e006c33c80c91cfe00b403e8089183200043bf82f903410226000801b003e39fc33c80c9005a01f4070894b0d8e387c0c98a550de61d8c495892910ce2bec0d089c1013626ac17c8a6d0da2061c59b8174808b276433a897c8077263c33a89ea803f002405f889101fa02fc0048891003e366c3b0892b166e3f74000801f1b360024448876112562cdc3bf8b4105f223b4044829d199615242a589c3139a25e401d8311127205dc0bd87f106fe1f44258804500923ab4051895c817f007c6cd8009017e03e407ec01f00121d84007892a81f3006c3428009044d022600f800901122c5c007cd9b11da2cdc3bf8b4105fe2734301800e8113007c6cd8009017e022400f8d9b0ec2332c49589290a962cdc57d877f16823f744eb80f382b20c440ba4089803e366c0048089017f40ac05f4089897e007c6cd8761199624ac49488ed166e2bec3bf8b410112273407986030ba60502044c01f1b360222079c9d7139a272c91d8d831eb6154c38383608027004c58240dfa29e19bc29540bf938619bc4e6403b93a23f2c4e6401f8076007c00381bb0de62bbc57d83e08153270c4e28a791399007e255801f0075029e4ec89fd01fa27b204dc01b0c7a01e60b789b08073151401c403b80020a743518009003601e4448876112562cdc4a5809b055e029c3638d650efe0b9417c80bf138204a4054803b183e033e2c48742817f0004172815100ee042c153832521962aea053c2af003601e400487110d7a1afc73980f70cbd026e14e811b01aa1da203cc01b00121a14157809a80cf1a1404d403b80121d9449489ab15f624c4449801b0c7a1e746698a8b135a25dc4ad833f0712301a004c01b0d06029c253803b000e1c643de819d00121e9c3e080670eaa04242dd82d9045e2a241a2812717f205aa01dc0f90002006c34180f300f2029c075803b02521d8c495892915f602fc0678caf06520dec52a80df0169033e59b8d9b1fba033a05fc001003601e401d80f30252029c0758683055e02fc19482c68077006c05380f301d601e4341808f007602fc064c82d000100ee00080a70a16006c04780f301d601e42538683017e2ad46578e1f040200b41bd8193058e00ec29c80b58ec624ac5848b3709864a8201dc00102a235bc2fb803b04ee1d4488b808d019202d414c810a807700ec01b8354817f366c6b88b41017e48ca07dc001094e142c34b82c1002e06542098461026103ce07980f98d8e3162079c00100f2006c0f980f91b361d8c6b8892b16822cdc8f580f30157151405540f380f20abc05f89c08167000425386830a160b0400b879f20f608641e380f31ade02ca07cc0a7094e006c34180f904ea) (ReplayFast.packedGroup 6 0x7c044c0890195007e00b801d0956023c526829d0132007c08380628003024400040e1972e000206fc90d000103760da800081b32e4400040d5839e0002069c1a10001033e7f2800080e701cc00040c58ad60002061c6e50001030658f8000817f07cc00040bd848e0002028c051222502e647b8000816f46e400040b5826a0002057cfa1000102b67d1800081570144400407d80fa000203dc07b000102961538000813b0a8c000408586320002038c31b000101a614f8000808f066c000403d83260002019c199000100860c58000803f007414e84ab0169005e00e80090222025c0008009003a001c14e8d9b003e011c1598069007200cc0388021019624ec33082ab149a0bf443a8083002e147c0ca80bd24e60b9c7d0803d072a432411681cd01c501a6000801d000e366c14e80ab149a35c43b182f912563ab459b81771a7600fc4c182891441011e00f801d000e366c14e8ac90956008647d8070803f000400e80071b360a7400780ab149a434469b88f91ae2011c495853f05f223b450e8fdb1d59003e6cd89af001e01c200ec0971382000400e8009003e023c04c80210cc2008c04e8a4d17561d8c495804d058d0086004801f013200840428069013b000403d8e7f1f420682042c0210012007c0478a4d0ec224a457d80b509560d9c03bc001010a1bac2e040218002002400f802100ee387c0c982c680ef000436d8b870636034403b8fe51d49008600e8009003e023c04c82af013a174c4a5875f12522bec02a89bb00423d044dc4061940a16a405240218ebe24ac4988a9d166e24a419d80a500c20aec01040a595f628144fa8a33169e0752010c33b06721d7c49589350fc624c454e8b37125202947fb802113b6242c5038cd3042616aa052c9d913da1f648c18b92813b0abc004875f1252015491c408f80020b0405c408d80021b6c76c856b0df1018e4be866b13e900865a78063016100760008009003e008434b8a4d013e0072037c9830cd6287a010c05500021a3c55a882d1f4200b406880771fca49ca00fc0971382023400f806f112229343b0892915f624c454e892b166e008404c8009011e02948268ccb11b60be4363821f013a1c4414d82f106623ccc53080af13d9027604c809d015e27ca04ec099015e01fe4fa85a500fd023e4488a4d0ec224ac59b8009013a0abc05b408d8002007c0378891149a1d844958b3711da0084004807b011a000429c90ab11b60c6460881fd04750236000850100f6002426d85c106f62c3c1b983a91f4a47f2037c021003e023c04689c1149a02b4052806f194902b652690d11a6e01044958931125223e454e8afb136e2934826821f0b4a0c4c09189b8811b007c047808d015a2702046c00100f6007c01084a70a1600243418101072e02fc8558573182246e407587510eae063c6cd91170bde178c06e80d3011a0cc409b40bf800201ec1ec8fa12372432c12f40ad949a34dc4948afb0012170486e859f0159010686885450a9225f44f9804113ea30fc2db81a2811f008400f89c1149a1d8c4958b371296026c04780b70efa236c36380ea816f29343b1892b12522cdc47685d3001201546cd8d71016e047c4db40b79b36014c4db8f5b01672bec4dd89b101532d3c3f5885e813729343b1892b166e002404d809d80aa236a04dd0d1149a1d8c49588ed12522bec4988a9d166e2d640048055136e23f44d7840300da26e44dd870906f901be36380eb1b3500be4be867113e5008600f80990012046c017889100de008403880af0d8e366c05489fc804301bc00f802f1122046c004875f12562cdc01085f30efa236c363813a80432704000801f005e00840378a4d11221d7c4948b9b023600244d6809b18520be475690cb05de0d2c25e916304a9026e29f8f3503d6287a037c01f1296293402f9207108900be4e0811b003e00bc526806f01361a0c06586c703c6366a04dc09921a201a203fc313024501be52683dd00120b3c037863d095607d43b1892b125224cc43d8afb1736238c1f88171049a2d8c4da80ed136101be5268d37125624a44998b3715f62e6c47184ab03ea0fc41268797136a26c469d89b70a7e3d6c114402f8236007c4a58a4d005e03543b1892b166e481c3be402f949a4344017805f1b3640f44da402f8ebe24ac4948afb12622a7459b897d13e601044f889f511fe16dc61f807f0166048a00fc097005e007c47d806e803f007c017806f00021a74253850b002e104c1bd809d090e026c2a284c3161224ac1df40b5813201a2026c9ef135d007e000802f0582026400f804d1462289c4f5853f0cde488405782f91d6e27f2026c01f11f6007c017804d023602640048071014e02bc36380a9827602d2026c00105823adc17c88fb0be6488200fc02f1382000424383dd00de007c4db8663193a1f044da858f009a366c5ae8b35137622fc4a6841b02ca26c2026c6a30b1e0134061406f813202bc00f402f812e02a401789c111f6000400480551b36121c2e981bd1ad21d7c495892911da2cdc57d8b9b11b60abc029806f1456278450187eb06220edc42f406f80a2155c6b480f51a0e0ae2029c9f306ba0502017c001001202a416080170d3a027428588d7032a00b405f82af00de00bc1638053031602dc150805905f227040008d9b0d3a005c28584a708260dec04e84870182)))) (q (q (ReplayFast.packedGroup 6 0x1f400e400f8a8a3c5c7df80d7098500160078005005627043b0892b097e24a45cd8afb166e01844dd876112522bec063892b166e3fdc4988a9d0c123d04384833b004900ae00780150ec224ac59b8b090006002400f8054800b003c00289c0804b1fe452e888f199635c42ab8fb0800b0abc3b0892915f624ac59b8b09000618542a28f171f7e087c7fb84c308960014459401f9e2e0be438a80dc801f26bc08c800f136227043b0892915f648ac2cf894a803700ac02380ac802f00cc34880e10c762e1c009c07d016d003e3b0892917362bec495887b0006002406c811900ee1b6c00a800913ea27f44b089ed1fc63d1402a8009059e29cc85a8f3d0b3e1bf404382e31bdd000e04b8003053a005400480070222366c5c280cd125624a466588ed166e14fc01f8a210172180c09481bd013d000e0078d9b00361d7c6b4892b12522cdc57d88db01ea000c2a48545062227f44fb800582b21fb2001c00f1b36005400d8d690ebe24ac59b88db01ea23b44948afb1262224c3fd80051b3a005c2e980530aae0c4453b87ed115220e444c82af0006004c0208015004a00c449c8edf050601aa001c2af001e366c00a800300361d7c49588ed166e236c6b480170ba6014c2ab80f500120b3c00283110fda367400c801f131e28c45068a3f160a12c47e5837b02c202ac7b5804908a5010651580a9140500c600a8009059e078401286030d6a2ae40af8c20804b25b44c4810513c9005e007801b014d0016007801b0ebe24ac59b88db1b3635a447687fb037a00142e980530aae03d41578311003e28c451f8603002d007e6cd8d690ebe24ac59b8311016624a2002c0f51b3607dc118914f1f96180c10d84030fda014444c800502be0f3a00dc00f002a006c6ce8761125604a44db80b91375006e0078d9b0006252c00d82dd0d0a005400487c109fa129c0668b85072e332c4958539166e03bc2e0877f0e3600840d782f901b60d04052813f0e6a01f401684d308c9006e4a5800f1b361d7c6b4892b12522cdc57d88db1a76152c51080f3144d003e00786a300be00944d7400d8e2213f42e082190019004600480150d06078c0948074801f252c00184ab0d4618f400a81bb170a01e449440038006001c6cd800f002a23f40948067136d000e0088d9b001e005400d80031b3a007c47c40038036004447e8d9b001e005400482cf097e36744db876511f235c462d892b126224a42a4854b05f20c440bb88ed0ff62a7457d87ed0fe20294311888100b200c44c78a3912e628fc0bd8f9f01ca015c001804901460e3a018c06d02b228ca00dc01111fa366c0078015129636743b288f91ad20c444988929126603d454e8b9b10360abc00d89fd131e28e44b983e3147e28342ab8f9f09822b8c53b80a114b9006e007894b01350046351800f002a0044018805f00361d7c012892b125225844f989f512fa27b4779801f0095006e00a800f13fa263c5188a3912e6006c5068545177231e47428601071a0e14032805d125624c44948f6911da1f7c54e8b9b0c4a1f4c7a78add00b62972018c0110d46003c00a8d9d1a6e24ac4988929153a2bec157801f11f2413410f802513fa01fc4f9401f80822bda008c0090d46005400780191b3a34dc495893112522cdc3ef8893153a2bec5cd84ab1296013401885d30252007c29c85490022010c03ac6df017900460088fe303463d6c5018ffd13c1004600a898f12e6283400889ea80db1694091404389fa129c2e0901b21a61cec1cc4031801e00546ce8d37125624cc471892915f624c454e887b001200c447c904d07e60be41ce8a31144e18040ab403191da14fc2a58a01143a260c51387eb1cc6048a00fc00f002a367400488f9209a1b1c17c8d490696432c05a400f803e00c40048043053a04440074043800e00c2012c54500120b3c3af9221198a24ac189831116122cdc43d8f130efa112c01287d71146209477883630085005e00b8a30806300c447e8d9b003e06f400a80cd170a332c49588ed16122cdc3bf89b700f603d43a3806d002f316c00b8a5a8063007c04886a3037a002403d8055002a1d7c4958931153a21ec59b8b091252002416785451e263c5c02680931fee0c44261877d00ba112c30888b3004a1f5c002860d1daa228c412803108ea01d2048c4dd0d46007c0de801500be2e14495893116122cdc43d8a9d00f6151478b877d043e27bc78984c31fee017422588b304ca1fc41018ed50c320e140b38889078219244dc407b802a25844fe89f3012227d200fc01f053a01ec0de8015013223f40668b85199624ac49488ed166e26dc04fc54b0a921894036805102c2214a04cc007003f01ec0de801f11fa00540668b85199624ac4768b370efe03d44db840300da1894028815b0b81007e35184ab037a00544a580cd170a007c494407b9b36001c03d4091857a040a03dc015019a01ea047c015019901ee4a58d9b0d4606f43b089290956007e026801f13810136502816f1471007e08189b6803b0354069401782c2014200ac09700120074088801d002e023c526829d01321d8c495804d003e002400b808f003a01ec00a81c7056639fc81180b6802b005c00e8007011e293400f8763053a26ec0488a05002a287a048c017013e023c00e8a4d003e1d8c4948b9b01760a7200fc01d002e023c526829d0956) (q (ReplayFast.packedGroup 5 0xc4459b8afb13fa00d44fb401b801e0054066800b135d004e02f8d9b002a003c0668a9b1ae224ac4948b37055e26bc18880b31381003e4a58013001e006c00e82bd10890076001801512d219bc4af401b8956006a007c013002a033400788448027252c002801305b9006e00a80050c7a000c35181bb153624a40b789b70cde276a009c53f0a7200140018661002a0024255800f136a13f425385c101de0e5c01081af0e360d0409f80db0e6a1dac009802c801f03c4002c00300120014007829d003606dc3358669021e05a400b81c1004a14ec08881b280370024007829d0006005400d8007003a018c000854519922a6a00ec01b000600540078d9d00460a740028661003a03a406e806f0ec60be429f8b3a8037003c14e801b0a8a001400a803e804b001400a80cd0066009c7da80a4803700240028017135d003e04b801b000a185400180150062367401180630072151401e80250ec630a4495892906262c2459b8afb001d00960128002807b000c33080150012031436d8ab50d2a02bc016812900e500e6018801b0012000c0318023002a367400280550ec624ac58480370072029406781bf01a20ccc5c386948073009c01e82c6806f005400480550006198402c8fcf006e06fc1348636806f01a401340318036001400a8037006200e42a2803f819a2a6c5a3892b00b22cdc24a80dc8073000c04589f4806f001400d80030cc2090c018c0050066000c3308027014a18dc02c837b0036005454d892b1612131c4d7402780061984004808500e2009a012c6731471006e00d80050006005400480171b3a008c25580e900de1d8c4a5853f07de2d9c040401d80fa2e1c060401b800a000c33080150012030c038807d01b9002e3b1892b166e2c2400180090d4601542a289ef09863c5c7df80950896187c84c400583ba000e04b8015000a0334005829d00061d944958b090036037402c8f13135d006e002800b00120be40888005053a00e4910400b803a00240018017004a00240018005002a04a400d829d01ba02d403e803d001606fc1a1804e80170a7417782f10412013c01b800a804b000c00480af074a1bbc06f401d800e001604b808f0062009400e8761000600144948afb12562cdc584861502fe003c4fe85451996130c3638390801f00fc00789f6807f05640ba888f1eb1009601289c08063000c0188004804b0014001801d00620abc3b0892915f624ac59b89bb018e26c43f589af1fee2d3c0124031802a002433c8017005739fc0648129015e00b403e809c803b000c0028009003a0ffc33c80d90e2203dc146808d035a196200ec003000a002433c86db0186) (ReplayFast.packedGroup 3 0x35c43b18845125203d42a282af15f6047c1888a031456031c0584013801e000c4488015003200140048129002600a41cf80af09a60272009c94b001e00546ce800d0023000c422853f143a19c44c1400d801e000c00a800d005e3674005400d801e000c4488005002a0064004894b001a046c008400f801e0014001866100662b1400480bf0dde02dc00b80151f9e01c406c80c9002640c493940138012003c00280bf0d8e005454d892b161200cc37780b700b2005c4d78b45006d003e00a8009001e0a7408880071b3603340658005001e020c2e0400f801e004c00d8d9b002a033454d88451ae224ac49485450a96))) (q (ReplayFast.packedGroup 2 0x24a457d892b166e003400482af00020be44dd8ff70efe031c36880b11361004e006800f008a000a008c011000e2ad400480af001a003c00a80008023001c007803c801b001c00780050006198400a802b0011001e00780150012003414e8111000e3674008400d801e000c00a89c1001a366c009802f1b3a) (q (ReplayFast.packedGroup 1 0x34003800f000a00540048d9d00020a740888088800300440098015001e3674003876312562c2459b801f0022000c007803b002a3674009800b0ec6) (ReplayFast.packedGroup 0 0x2c5012e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441008 : (runProg 6 (evenMask 217) (s2441008,get4 s2441008 0) p2441008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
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
  intro h27 h32 h44 h58 h59 h61 h64 h91 h105 h120 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2441008 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3388,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1043,Z4124,Z1043,Z1043⟩,Z1839,(R u57 Z2490 57)⟩,⟨⟨(R Z471 u66 66),Z3635,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u57 Z1235 57),(R u71 Z1994 71),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z673 70),Z3793,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1486,Z2262,Z2818⟩,⟨⟨Z858,Z4039,Z858,Z858⟩,Z1698,Z2376,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3443,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1079,Z4142,Z1079,Z1079⟩,(R Z1876 u5 5),Z2560⟩,⟨⟨(R Z550 u44 44),Z3668,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1317 u89 89) u122 122),(R u120 Z2045 120),Z2697⟩,⟨⟨(R u7 Z706 7),Z3839,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1517,(R (R Z2301 u41 41) u61 61),(R u120 Z2841 120)⟩,⟨⟨(R Z896 u66 66),Z4057,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1731,Z2395,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3524,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),Z4165,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1915 6),Z2600⟩,⟨⟨Z596,Z3719,Z596,Z596⟩,Z1415,Z2135,(R Z2750 u125 125)⟩,⟨⟨(R u32 Z749 32),Z3876,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1575,Z2333,(R u120 Z2897 120)⟩,⟨⟨Z954,(R (R Z4076 u27 27) u91 91),Z954,Z954⟩,(R Z1768 u3 3),Z2422,Z3302⟩⟩,⟨⟨⟨Z431,Z3569,Z431,Z431⟩,(R u71 Z1155 71),(R u70 Z1950 70),Z2647⟩,⟨⟨Z633,Z3760,Z633,Z633⟩,(R Z1453 u61 61),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z800 1),Z4021,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1644 1),Z2356,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z1000,Z4106,Z1000,Z1000⟩,Z1805,(R (R Z2461 u44 44) u64 64),Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3415,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1053 u69 69),Z4129,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1846,(R u57 Z2499 57)⟩,⟨⟨Z481,Z3645,Z481,Z481⟩,Z1275,(R u71 Z2002 71),Z2682⟩,⟨⟨(R u70 Z679 70),Z3809,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1491,Z2266,Z2823⟩,⟨⟨Z872,Z4043,Z872,Z872⟩,Z1705,Z2382,Z3204⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3470,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),Z4147,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1884,(R Z2566 u58 58)⟩,⟨⟨Z563,Z3690,Z563,Z563⟩,(R Z1321 u122 122),(R Z2059 u72 72),Z2706⟩,⟨⟨(R u71 Z721 71),Z3858,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1529 u96 96),(R u105 Z2307 105),Z2846⟩,⟨⟨Z905,Z4062,Z905,Z905⟩,(R Z1742 u66 66),Z2401,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3542,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1127 7),(R u6 Z1923 6),(R Z2618 u59 59)⟩,⟨⟨Z607,Z3733,Z607,Z607⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2142 u41 41) u58 58),Z2758⟩,⟨⟨(R Z761 u8 8),Z3880,(R Z761 u8 8),(R Z761 u8 8)⟩,(R (R Z1583 u91 91) u96 96),Z2337,(R u120 Z2903 120)⟩,⟨⟨Z976,Z4081,Z976,Z976⟩,Z1778,Z2429,Z3317⟩⟩,⟨⟨⟨Z440,Z3593,Z440,Z440⟩,Z1164,(R u7 Z1965 7),Z2655⟩,⟨⟨(R u6 Z642 6),Z3773,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1462,Z2201,Z2787⟩,⟨⟨(R u1 Z809 1),Z4025,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1656 1),Z2360,Z3095⟩,⟨⟨Z1004,Z4111,Z1004,Z1004⟩,(R Z1823 u44 44),Z2469,Z3352⟩⟩⟩,⟨⟨⟨⟨Z161,Z3422,Z161,Z161⟩,⟨(R u6 Z1063 6),Z4133,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1850,(R u57 Z2506 57)⟩,⟨⟨Z513,Z3654,Z513,Z513⟩,(R Z1292 u58 58),Z2011,(R u120 Z2686 120)⟩,⟨⟨(R u7 Z691 7),Z3817,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1496 32),Z2270,(R u120 Z2833 120)⟩,⟨⟨Z878,(R (R Z4048 u27 27) u91 91),Z878,Z878⟩,(R Z1716 u2 2),Z2386,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3495,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1100 70),Z4152,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1892,Z2583⟩,⟨⟨Z574,Z3707,Z574,Z574⟩,(R u32 Z1388 32),(R u121 (R u105 Z2100 105) 121),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3862,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1534,(R u105 Z2315 105),Z2858⟩,⟨⟨Z931,(R (R Z4067 u27 27) u91 91),Z931,Z931⟩,Z1746,Z2411,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3550,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,(R u71 Z1139 71),(R u70 Z1935 70),Z2630⟩,⟨⟨Z616,Z3742,Z616,Z616⟩,Z1430,(R u105 Z2150 105),Z2762⟩,⟨⟨Z778,Z3884,Z778,Z778⟩,(R u32 Z1593 32),Z2342,(R u120 Z2908 120)⟩,⟨⟨Z982,Z4085,Z982,Z982⟩,Z1786,Z2434,Z3321⟩⟩,⟨⟨⟨Z450,Z3616,Z450,Z450⟩,(R u120 Z1193 120),(R u7 Z1973 7),Z2662⟩,⟨⟨(R u6 Z650 6),Z3780,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1477 u89 89) u125 125),Z2252,(R u120 Z2792 120)⟩,⟨⟨(R u65 Z824 65),Z4030,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1673 65),Z2365,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z1025 u5 5),Z4115,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1827,Z2479,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3434,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1073 6),Z4138,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1866,Z2547⟩,⟨⟨Z527,Z3661,Z527,Z527⟩,Z1306,(R (R Z2035 u8 8) u56 56),(R u120 Z2690 120)⟩,⟨⟨(R u7 Z700 7),Z3830,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1512,Z2276,(R u120 Z2837 120)⟩,⟨⟨Z886,Z4053,Z886,Z886⟩,Z1722,Z2390,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3517,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4157,Z1110,Z1110⟩,(R Z1904 u69 69),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z578,Z3713,Z578,Z578⟩,(R u32 Z1392 32),(R u121 (R u105 Z2107 105) 121),Z2729⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,(R u32 Z1543 32),Z2329,(R u120 Z2889 120)⟩,⟨⟨(R (R Z949 u67 67) u91 91),(R (R Z4071 u27 27) u91 91),(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1752,Z2415,(R u120 Z3295 120)⟩⟩,⟨⟨⟨Z421,Z3563,Z421,Z421⟩,(R u71 Z1148 71),(R u70 Z1944 70),(R Z2643 u113 113)⟩,⟨⟨Z625,Z3756,Z625,Z625⟩,Z1445,Z2161,(R Z2777 u56 56)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z4016,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R (R u32 Z1609 32) u64 64),Z2348,(R u57 Z2927 57)⟩,⟨⟨Z992,Z4102,Z992,Z992⟩,(R Z1796 u67 67),(R (R Z2456 u44 44) u64 64),Z3328⟩⟩,⟨⟨⟨Z460,Z3627,Z460,Z460⟩,(R u57 Z1223 57),(R u7 Z1978 7),(R u120 Z2674 120)⟩,⟨⟨(R u70 Z664 70),Z3786,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,Z2257,Z2797⟩,⟨⟨Z847,Z4034,Z847,Z847⟩,(R u105 (R u65 Z1684 65) 105),Z2369,Z3158⟩,⟨⟨Z1035,Z4120,Z1035,Z1035⟩,Z1831,Z2484,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3390,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1045,Z4125,Z1045,Z1045⟩,Z1841,(R u57 Z2493 57)⟩,⟨⟨(R Z472 u66 66),Z3641,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1237 u27 27),(R u71 Z1997 71),(R u120 Z2679 120)⟩,⟨⟨(R u70 Z674 70),Z3801,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1487,Z2263,Z2819⟩,⟨⟨Z860,Z4040,Z860,Z860⟩,Z1699,Z2377,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3445,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1086 70),Z4144,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1880,(R Z2562 u58 58)⟩,⟨⟨(R Z551 u44 44),Z3670,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1318 u89 89) u122 122),(R u120 Z2049 120),Z2700⟩,⟨⟨(R u71 Z714 71),Z3840,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1525,(R (R Z2302 u41 41) u61 61),Z2843⟩,⟨⟨(R Z897 u66 66),Z4058,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1733,Z2396,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3525,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1122 7),Z4166,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1918 6),Z2606⟩,⟨⟨Z599,Z3721,Z599,Z599⟩,Z1416,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u32 Z751 32),Z3877,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1576,Z2334,(R u120 Z2899 120)⟩,⟨⟨Z958,Z4078,Z958,Z958⟩,(R Z1769 u3 3),Z2424,(R u120 Z3304 120)⟩⟩,⟨⟨⟨Z433,Z3570,Z433,Z433⟩,(R u71 Z1156 71),(R u70 Z1951 70),Z2649⟩,⟨⟨(R u6 Z635 6),Z3762,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1454 u61 61),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2784⟩,⟨⟨(R u1 Z802 1),Z4022,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1647 1),Z2357,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z1001,Z4107,Z1001,Z1001⟩,Z1806,Z2464,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1054 u69 69),Z4130,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1847,(R u57 Z2502 57)⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3651,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,Z1277,(R u71 Z2003 71),Z2683⟩,⟨⟨Z682,Z3810,Z682,Z682⟩,(R u32 Z1492 32),Z2267,Z2824⟩,⟨⟨Z873,Z4045,Z873,Z873⟩,Z1707,Z2383,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3472,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),Z4148,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1886,(R Z2567 u58 58)⟩,⟨⟨Z566,Z3691,Z566,Z566⟩,Z1375,(R u121 (R u105 Z2093 105) 121),Z2707⟩,⟨⟨(R u71 Z723 71),Z3859,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1530 u96 96),(R u105 Z2309 105),Z2847⟩,⟨⟨(R (R Z919 u3 3) u27 27),(R (R Z4063 u27 27) u91 91),(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1743 u66 66),Z2404,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3545,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1129 7),(R u6 Z1924 6),(R Z2619 u59 59)⟩,⟨⟨Z609,Z3735,Z609,Z609⟩,(R (R Z1423 u91 91) u96 96),(R (R Z2143 u44 44) u58 58),Z2759⟩,⟨⟨Z766,Z3881,Z766,Z766⟩,(R (R Z1585 u91 91) u96 96),Z2339,(R u120 Z2904 120)⟩,⟨⟨Z977,Z4082,Z977,Z977⟩,Z1780,Z2430,Z3318⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3596,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u32 Z1168 32),(R u7 Z1967 7),Z2656⟩,⟨⟨(R u6 Z644 6),Z3775,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1468,Z2214,Z2788⟩,⟨⟨(R u1 Z811 1),Z4026,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u1 Z1659 1),Z2361,Z3097⟩,⟨⟨Z1013,Z4112,Z1013,Z1013⟩,(R Z1824 u44 44),Z2472,Z3353⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3427,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1067 6),Z4134,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1851,Z2511⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3656,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1293 u58 58),Z2016,Z2687⟩,⟨⟨(R u7 Z694 7),Z3818,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1497 32),Z2271,(R u120 Z2834 120)⟩,⟨⟨Z880,Z4049,Z880,Z880⟩,(R Z1718 u2 2),Z2387,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3501,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1102 70),Z4153,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1895,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z575,Z3708,Z575,Z575⟩,Z1389,(R u121 (R u105 Z2102 105) 121),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3863,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1536 32),Z2317,(R u120 Z2886 120)⟩,⟨⟨Z937,(R (R Z4068 u27 27) u91 91),Z937,Z937⟩,Z1748,Z2412,Z3291⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3553,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),(R u70 Z1938 70),Z2639⟩,⟨⟨Z618,Z3743,Z618,Z618⟩,Z1431,(R u105 Z2152 105),Z2770⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3885,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u32 Z1595 32),Z2343,(R u120 Z2909 120)⟩,⟨⟨Z983,Z4087,Z983,Z983⟩,Z1789,Z2435,Z3323⟩⟩,⟨⟨⟨Z453,Z3619,Z453,Z453⟩,(R u120 Z1196 120),(R u7 Z1974 7),Z2663⟩,⟨⟨(R u6 Z651 6),Z3782,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1478 u125 125),Z2254,(R u120 Z2793 120)⟩,⟨⟨(R u65 Z830 65),Z4031,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u105 (R u65 Z1675 65) 105),Z2366,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z1027 u5 5),Z4116,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1828,Z2480,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3437,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1074 6),Z4139,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1869,Z2548⟩,⟨⟨Z528,Z3663,Z528,Z528⟩,Z1307,Z2038,(R u120 Z2691 120)⟩,⟨⟨(R u7 Z701 7),Z3833,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1513,Z2280,(R u120 Z2838 120)⟩,⟨⟨Z889,Z4054,Z889,Z889⟩,Z1725,Z2392,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3519,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z4159,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1905,(R Z2593 u122 122)⟩,⟨⟨Z579,Z3715,Z579,Z579⟩,(R u32 Z1393 32),(R u121 (R u105 Z2109 105) 121),Z2736⟩,⟨⟨(R u32 Z742 32),Z3873,(R u32 Z742 32),(R u32 Z742 32)⟩,(R u32 Z1544 32),Z2330,(R u120 Z2890 120)⟩,⟨⟨(R (R Z950 u67 67) u91 91),(R (R Z4072 u27 27) u91 91),(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1754,Z2416,Z3296⟩⟩,⟨⟨⟨Z424,Z3564,Z424,Z424⟩,(R u71 Z1150 71),(R u70 Z1946 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z627 u69 69),Z3757,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1450 u61 61),(R Z2169 u122 122),(R u120 Z2780 120)⟩,⟨⟨Z792,(R (R Z4017 u27 27) u91 91),Z792,Z792⟩,(R (R u32 Z1610 32) u64 64),Z2351,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z993,Z4103,Z993,Z993⟩,(R Z1798 u67 67),(R (R Z2458 u44 44) u64 64),Z3331⟩⟩,⟨⟨⟨Z463,Z3629,Z463,Z463⟩,(R u57 Z1225 57),(R u71 Z1988 71),Z2675⟩,⟨⟨(R u70 Z667 70),Z3787,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1482 32),Z2259,Z2804⟩,⟨⟨Z849,Z4036,Z849,Z849⟩,Z1693,Z2371,Z3178⟩,⟨⟨Z1037,Z4121,Z1037,Z1037⟩,Z1834,Z2485,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3412,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1048,Z4126,Z1048,Z1048⟩,Z1842,(R u57 Z2496 57)⟩,⟨⟨Z474,Z3642,Z474,Z474⟩,Z1269,(R u71 Z1999 71),(R u120 Z2680 120)⟩,⟨⟨(R u70 Z676 70),Z3803,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1488,Z2264,Z2820⟩,⟨⟨Z863,Z4041,Z863,Z863⟩,Z1701,Z2378,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3446,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1089 70),Z4145,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1881,(R Z2563 u58 58)⟩,⟨⟨(R Z552 u44 44),Z3677,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1319 u89 89) u122 122),(R u120 Z2051 120),Z2703⟩,⟨⟨(R u71 Z717 71),Z3841,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1526,Z2304,Z2844⟩,⟨⟨Z898,Z4060,Z898,Z898⟩,Z1736,Z2398,Z3247⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3531,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1124 7),Z4167,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1920 6),(R Z2615 u59 59)⟩,⟨⟨(R Z601 u5 5),Z3722,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1417,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u32 Z755 32),Z3878,(R u32 Z755 32),(R u32 Z755 32)⟩,(R (R Z1581 u91 91) u96 96),Z2335,(R u120 Z2900 120)⟩,⟨⟨Z964,Z4079,Z964,Z964⟩,Z1773,Z2425,(R u120 Z3307 120)⟩⟩,⟨⟨⟨Z434,Z3589,Z434,Z434⟩,Z1158,Z1952,Z2650⟩,⟨⟨(R u6 Z638 6),Z3763,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1456,(R (R Z2196 u41 41) u59 59),Z2785⟩,⟨⟨(R u1 Z804 1),Z4023,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1650 1),Z2358,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z1002,Z4108,Z1002,Z1002⟩,Z1811,Z2466,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3418,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1057,Z4131,Z1057,Z1057⟩,Z1848,(R u57 Z2503 57)⟩,⟨⟨Z501,Z3652,Z501,Z501⟩,Z1286,(R u71 Z2004 71),(R u120 Z2684 120)⟩,⟨⟨Z686,Z3811,Z686,Z686⟩,(R u32 Z1493 32),Z2268,(R Z2829 u56 56)⟩,⟨⟨Z875,Z4046,Z875,Z875⟩,Z1710,Z2384,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3481,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1097 70),Z4150,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1889,Z2579⟩,⟨⟨Z570,Z3692,Z570,Z570⟩,(R u32 Z1386 32),(R u121 (R u105 Z2096 105) 121),Z2712⟩,⟨⟨(R u71 Z726 71),Z3860,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1531 u96 96),Z2311,Z2849⟩,⟨⟨Z925,(R (R Z4065 u27 27) u91 91),Z925,Z925⟩,(R Z1744 u66 66),Z2409,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3546,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R u6 Z1925 6),(R Z2620 u59 59)⟩,⟨⟨Z610,Z3737,Z610,Z610⟩,(R (R Z1426 u91 91) u96 96),(R u105 Z2145 105),Z2760⟩,⟨⟨Z769,Z3882,Z769,Z769⟩,(R u32 Z1588 32),Z2340,(R u120 Z2906 120)⟩,⟨⟨Z978,Z4083,Z978,Z978⟩,Z1783,Z2431,Z3319⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3613,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u32 Z1174 32),(R u7 Z1968 7),Z2657⟩,⟨⟨(R u6 Z647 6),Z3776,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1475 u89 89),(R Z2221 u123 123),(R u120 Z2790 120)⟩,⟨⟨Z814,Z4027,Z814,Z814⟩,(R Z1661 u41 41),Z2362,Z3098⟩,⟨⟨Z1019,Z4113,Z1019,Z1019⟩,(R Z1825 u44 44),Z2474,Z3372⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3430,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u6 Z1069 6),Z4135,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1852,Z2541⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3658,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R Z1294 u58 58),Z2022,Z2688⟩,⟨⟨(R u7 Z695 7),Z3823,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1499,Z2272,(R u120 Z2835 120)⟩,⟨⟨Z882,Z4051,Z882,Z882⟩,Z1720,Z2388,Z3211⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3505,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1103 70),Z4155,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1900 u69 69),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z576,Z3710,Z576,Z576⟩,Z1390,(R u121 (R u105 Z2104 105) 121),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3864,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1537 32),(R u105 Z2320 105),(R u120 Z2887 120)⟩,⟨⟨(R (R Z945 u67 67) u91 91),(R (R Z4069 u27 27) u91 91),(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1749,Z2413,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3555,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,(R u71 Z1144 71),(R u70 Z1940 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z619,Z3746,Z619,Z619⟩,Z1434,Z2154,Z2771⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3886,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R u32 Z1599 32),Z2345,(R u120 Z2910 120)⟩,⟨⟨Z985,Z4088,Z985,Z985⟩,(R Z1794 u67 67),Z2439,Z3325⟩⟩,⟨⟨⟨Z457,Z3620,Z457,Z457⟩,(R u120 Z1202 120),(R u7 Z1976 7),Z2667⟩,⟨⟨(R u6 Z653 6),Z3783,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1479 u89 89) u125 125),Z2255,(R u120 Z2794 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4032,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u65 Z1679 65),Z2367,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z1032,Z4117,Z1032,Z1032⟩,Z1829,Z2482,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3439,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1076 6),Z4140,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1874 u5 5),Z2551⟩,⟨⟨Z532,Z3665,Z532,Z532⟩,Z1309,(R u120 Z2040 120),(R u120 Z2692 120)⟩,⟨⟨(R u7 Z703 7),Z3835,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1514,(R (R Z2297 u41 41) u61 61),(R u120 Z2839 120)⟩,⟨⟨(R Z892 u66 66),Z4055,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1727,Z2393,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3521,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1116 7),Z4160,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1909 6),Z2594⟩,⟨⟨Z580,Z3716,Z580,Z580⟩,(R u32 Z1394 32),(R u105 Z2112 105),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u32 Z745 32),Z3874,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1549,Z2331,(R u120 Z2891 120)⟩,⟨⟨Z951,(R (R Z4074 u27 27) u91 91),Z951,Z951⟩,Z1760,Z2418,(R u120 Z3298 120)⟩⟩,⟨⟨⟨Z425,Z3566,Z425,Z425⟩,(R u71 Z1152 71),(R u70 Z1947 70),(R Z2645 u123 123)⟩,⟨⟨(R Z628 u69 69),Z3758,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1451 u61 61),Z2170,(R u120 Z2781 120)⟩,⟨⟨(R u1 Z795 1),Z4018,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 Z1612 32) u64 64),Z2353,Z3052⟩,⟨⟨Z994,Z4104,Z994,Z994⟩,Z1799,(R Z2459 u64 64),Z3333⟩⟩,⟨⟨⟨Z466,Z3632,Z466,Z466⟩,(R u57 Z1226 57),(R u71 Z1991 71),Z2676⟩,⟨⟨(R u70 Z668 70),Z3789,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1483 32),Z2260,Z2806⟩,⟨⟨Z854,Z4037,Z854,Z854⟩,Z1695,Z2372,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z1039,Z4122,Z1039,Z1039⟩,Z1836,Z2486,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3413,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z1051 u69 69),Z4127,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1843,(R u57 Z2497 57)⟩,⟨⟨Z478,Z3644,Z478,Z478⟩,Z1274,(R u71 Z2000 71),Z2681⟩,⟨⟨(R u70 Z677 70),Z3806,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1490,Z2265,Z2821⟩,⟨⟨(R Z866 u2 2),Z4042,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1704,Z2381,Z3199⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3469,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z4146,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1883,(R Z2565 u58 58)⟩,⟨⟨(R Z553 u44 44),Z3689,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R Z1320 u89 89) u122 122),(R u120 Z2054 120),Z2704⟩,⟨⟨(R u71 Z720 71),Z3854,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1528 u96 96),Z2306,Z2845⟩,⟨⟨Z902,Z4061,Z902,Z902⟩,(R Z1741 u66 66),Z2399,Z3257⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3534,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),(R u6 Z1921 6),(R Z2616 u59 59)⟩,⟨⟨(R Z602 u5 5),Z3724,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2753⟩,⟨⟨(R u32 Z758 32),Z3879,(R u32 Z758 32),(R u32 Z758 32)⟩,(R (R Z1582 u91 91) u96 96),Z2336,(R u120 Z2902 120)⟩,⟨⟨Z973,Z4080,Z973,Z973⟩,Z1775,Z2427,(R Z3313 u96 96)⟩⟩,⟨⟨⟨Z437,Z3591,Z437,Z437⟩,Z1163,(R u7 Z1962 7),Z2651⟩,⟨⟨(R u6 Z641 6),Z3771,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1457,(R u105 Z2198 105),Z2786⟩,⟨⟨(R u1 Z806 1),Z4024,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1653 1),Z2359,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z1003,Z4110,Z1003,Z1003⟩,(R Z1820 u44 44),Z2468,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3420,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z1060 6),Z4132,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1849,(R u57 Z2505 57)⟩,⟨⟨Z507,Z3653,Z507,Z507⟩,(R Z1291 u58 58),Z2005,(R u120 Z2685 120)⟩,⟨⟨(R u7 Z688 7),Z3816,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1494 32),Z2269,(R Z2830 u56 56)⟩,⟨⟨Z876,Z4047,Z876,Z876⟩,(R Z1715 u2 2),Z2385,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3491,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1099 70),Z4151,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1890,Z2580⟩,⟨⟨Z572,Z3696,Z572,Z572⟩,(R u32 Z1387 32),(R u121 (R u105 Z2098 105) 121),Z2713⟩,⟨⟨(R u71 Z727 71),Z3861,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1533 u96 96),(R u105 Z2313 105),Z2850⟩,⟨⟨Z928,(R (R Z4066 u27 27) u91 91),Z928,Z928⟩,(R Z1745 u66 66),Z2410,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3548,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1132,Z1926,Z2627⟩,⟨⟨Z612,Z3739,Z612,Z612⟩,Z1428,(R u105 Z2147 105),Z2761⟩,⟨⟨Z772,Z3883,Z772,Z772⟩,(R u32 Z1590 32),Z2341,(R u120 Z2907 120)⟩,⟨⟨Z979,Z4084,Z979,Z979⟩,Z1784,Z2433,Z3320⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3615,(R Z446 u2 2),(R Z446 u2 2)⟩,(R (R Z1186 u8 8) u56 56),(R u7 Z1971 7),Z2661⟩,⟨⟨(R u6 Z648 6),Z3778,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1476 u89 89) u125 125),Z2250,(R u120 Z2791 120)⟩,⟨⟨(R u65 Z821 65),Z4029,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1670 65),Z2363,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z1022,Z4114,Z1022,Z1022⟩,Z1826,Z2477,Z3373⟩⟩⟩,⟨⟨⟨⟨Z187,Z3433,Z187,Z187⟩,⟨(R u6 Z1071 6),Z4137,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1860,Z2545⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3660,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R Z1295 u58 58),(R (R Z2034 u8 8) u56 56),Z2689⟩,⟨⟨(R u7 Z697 7),Z3824,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1500,Z2273,(R u120 Z2836 120)⟩,⟨⟨Z884,Z4052,Z884,Z884⟩,Z1721,Z2389,Z3231⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3512,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z4156,Z1105,Z1105⟩,(R Z1901 u69 69),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z577,Z3712,Z577,Z577⟩,Z1391,(R u121 (R u105 Z2106 105) 121),(R Z2726 u61 61)⟩,⟨⟨Z735,Z3866,Z735,Z735⟩,(R u32 Z1538 32),(R Z2326 u125 125),(R u120 Z2888 120)⟩,⟨⟨(R (R Z948 u67 67) u91 91),(R (R Z4070 u27 27) u91 91),(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1751,Z2414,Z3293⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3557,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,(R u71 Z1146 71),(R u70 Z1941 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z622,Z3749,Z622,Z622⟩,Z1440,Z2158,(R Z2776 u56 56)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4015,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R u32 Z1601 32),Z2346,(R u120 Z2911 120)⟩,⟨⟨Z988,Z4089,Z988,Z988⟩,(R Z1795 u67 67),Z2444,Z3327⟩⟩,⟨⟨⟨Z459,Z3623,Z459,Z459⟩,(R (R Z1210 u72 72) u96 96),(R u7 Z1977 7),(R Z2672 u56 56)⟩,⟨⟨(R u70 Z661 70),Z3784,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1480 u89 89) u125 125),Z2256,Z2796⟩,⟨⟨Z845,(R (R Z4033 u27 27) u91 91),Z845,Z845⟩,(R u105 (R u65 Z1681 65) 105),Z2368,(R Z3104 u122 122)⟩,⟨⟨Z1034,Z4118,Z1034,Z1034⟩,Z1830,Z2483,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3441,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1077 6),Z4141,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1875 u5 5),Z2553⟩,⟨⟨Z538,Z3666,Z538,Z538⟩,Z1312,(R u120 Z2043 120),Z2693⟩,⟨⟨(R u7 Z704 7),Z3837,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1516,(R (R Z2299 u41 41) u61 61),(R u120 Z2840 120)⟩,⟨⟨(R Z894 u66 66),Z4056,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1730,Z2394,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z368,Z3522,Z368,Z368⟩,⟨(R u7 Z1118 7),Z4161,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1912 6),Z2597⟩,⟨⟨Z590,Z3718,Z590,Z590⟩,Z1395,Z2117,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z746,Z3875,Z746,Z746⟩,Z1550,Z2332,(R u120 Z2896 120)⟩,⟨⟨Z952,(R (R Z4075 u27 27) u91 91),Z952,Z952⟩,Z1763,Z2420,(R u120 Z3301 120)⟩⟩,⟨⟨⟨Z428,Z3568,Z428,Z428⟩,(R u71 Z1153 71),(R u70 Z1949 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z631 u69 69),Z3759,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1452 u61 61),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z798 1),Z4020,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 Z1613 32) u64 64),Z2355,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z999,Z4105,Z999,Z999⟩,Z1800,(R (R Z2460 u44 44) u64 64),Z3335⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3633,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u57 Z1234 57),(R u71 Z1993 71),Z2677⟩,⟨⟨(R u70 Z670 70),Z3791,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1485 32),Z2261,Z2817⟩,⟨⟨Z856,Z4038,Z856,Z856⟩,Z1696,Z2374,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z1041,Z4123,Z1041,Z1041⟩,Z1837,Z2487,Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441008 ok2441008)
