import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2438119 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16175194345) (lf 286739) (lf 286739)) (node (lf 10920724719606218145828) (lf 3424633) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 1564735) (lf 12765570287955624935450)) (node (node (lf 117108257235091) (lf 140204310388927) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 1490998) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734412161093) (lf 69825364451359)) (node (node (lf 981871590655615122) (lf 3277083) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538930286629) (lf 136355146301546) (lf 33538930286629) (lf 33538930286629)) (lf 120410282221763) (lf 1062977070778040516)) (node (node (lf 2886000675) (lf 3162443) (lf 2886000675) (lf 2886000675)) (lf 12416622761) (lf 132505178595529) (lf 62129722662957))) (node (node (node (lf 13423149193) (lf 2023603) (lf 13423149193) (lf 13423149193)) (node (lf 128104984289417) (lf 3408255) (lf 128104984289417) (lf 128104984289417)) (lf 12819292319) (lf 990912328639266970)) (node (node (lf 1252030385236402194) (lf 16712081633) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12819226795) (lf 131953878499386) (lf 12819226795) (lf 12819226795)) (lf 125908377247941) (lf 53332690051105)) (node (node (lf 12684861595) (lf 3195179) (lf 12684861595) (lf 12684861595)) (lf 828761849185206420) (lf 7315529805) (lf 136904835899561)) (node (node (lf 55528088969251) (lf 3391835) (lf 55528088969251) (lf 55528088969251)) (lf 34638576115755) (lf 14698586323) (lf 139104127639757))) (node (node (node (lf 13825851550) (lf 16712130777) (lf 13825851550) (lf 13825851550)) (node (lf 129204227498147) (lf 138548666662936) (lf 129204227498147) (lf 129204227498147)) (lf 1564857) (lf 68725987057693)) (node (node (lf 101715094462613) (lf 3482023) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849705) (lf 123159530176596) (lf 132503030849705) (lf 132503030849705)) (lf 40136939708425) (lf 6778806339)) (node (node (lf 6375596059) (lf 3408183) (lf 6375596059) (lf 6375596059)) (lf 135802505322663) (lf 5436465227) (lf 61030076801067)) (node (node (lf 125906229469349) (lf 3375461) (lf 125906229469349) (lf 125906229469349)) (lf 855787295844221098) (lf 121510330785989) (lf 7584211023))) (node (node (node (lf 12013756563) (lf 16980484285) (lf 12013756563) (lf 12013756563)) (node (lf 3288703013) (lf 100067638165556) (lf 3288703013) (lf 3288703013)) (lf 5570617411) (lf 139103322218701)) (node (node (lf 50031738724379) (lf 3244303) (lf 50031738724379) (lf 50031738724379)) (node (lf 12282405043) (lf 131956025983066) (lf 12282405043) (lf 12282405043)) (lf 128107668971721) (lf 55531981545509)) (node (node (lf 53328528793629) (lf 3277119) (lf 53328528793629) (lf 53328528793629)) (lf 31339638497305) (lf 16040714443) (lf 1071986469458690218)) (node (node (lf 10846928735012546469922) (lf 3309933) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 12685107373) (lf 119311307448473) (lf 140203773485263)))) (node (node (node (node (lf 1335443) (lf 16175177937) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 3539321) (lf 97318121824421) (lf 97318121824421)) (lf 69823216705583) (lf 122610379350219)) (node (node (lf 99516339658901) (lf 17114833145) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 128655075131446) (lf 4228259887) (lf 4228259887)) (lf 11953868503918762827842) (lf 140202833862875)) (node (node (lf 2214830107) (lf 3293473) (lf 2214830107) (lf 2214830107)) (node (lf 11363464596172608782356) (lf 138554572243056) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 11208532131) (lf 3342667) (lf 11208532131) (lf 11208532131)) (lf 136901614280873) (lf 132506252353741) (lf 68726792429613))) (node (node (node (lf 147339658756124) (lf 135255098540210) (lf 147339658756124) (lf 147339658756124)) (node (lf 8560118005452542083208) (lf 92369177608216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309487) (lf 53332555817037)) (node (node (lf 100615985488019) (lf 1144052860462170336) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 116561655005256) (lf 16040583343) (lf 16040583343)) (lf 1026937276964839618) (lf 12986944728738600452128)) (node (node (lf 14832378013) (lf 3326251) (lf 14832378013) (lf 14832378013)) (lf 34638441930791) (lf 14027432139) (lf 132506789159081)) (node (node (lf 55528894308389) (lf 3277149) (lf 55528894308389) (lf 55528894308389)) (lf 11584825526706189451290) (lf 14698569875) (lf 132507057823917))) (node (node (node (lf 3422724115) (lf 16712016089) (lf 3422724115) (lf 3422724115)) (node (lf 129205167055019) (lf 102265856147496) (lf 129205167055019) (lf 129205167055019)) (lf 1548473) (lf 123709890978005)) (node (node (lf 119309428007063) (lf 3178761) (lf 119309428007063) (lf 119309428007063)) (node (lf 16174686377) (lf 136353669906516) (lf 16174686377) (lf 16174686377)) (lf 1477224663142154248) (lf 811043)) (node (node (lf 10805829787) (lf 3211577) (lf 10805829787) (lf 10805829787)) (lf 9076653869361651925158) (lf 5302214727) (lf 13355929156955920744490)) (node (node (lf 1026919682362613922) (lf 3539301) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 855786745484361882) (lf 121510599237781) (lf 8523735147))) (node (node (node (lf 29138736029715) (lf 69826438225983) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 1474612) (lf 7315234853) (lf 7315234853)) (lf 14161584323) (lf 9298167940976811344076)) (node (node (lf 10404368998033204142098) (lf 3178773) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550856883) (lf 125359358771296) (lf 12550856883) (lf 12550856883)) (lf 8560226109437932765320) (lf 1603336999258325028)) (node (node (lf 10805829789) (lf 3178821) (lf 10805829789) (lf 10805829789)) (lf 11511025036863824265240) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 100617059360931) (lf 3408241) (lf 100617059360931) (lf 100617059360931)) (lf 103916399665309) (lf 1117015867454554312) (lf 1080995317913600174)))) (node (node (node (node (lf 1122313) (lf 16175145137) (lf 1122313) (lf 1122313)) (node (lf 101716705222823) (lf 3391869) (lf 101716705222823) (lf 101716705222823)) (lf 11732412989545260630046) (lf 121510733373595)) (node (node (lf 810733705035423890) (lf 2089209) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449468971) (lf 139650191573046) (lf 7449468971) (lf 7449468971)) (lf 117111478853827) (lf 140202699612319)) (node (node (lf 2214830101) (lf 3227941) (lf 2214830101) (lf 2214830101)) (node (lf 101716973740181) (lf 139654889193596) (lf 101716973740181) (lf 101716973740181)) (lf 1053955576194228418) (lf 196819964149798)) (node (node (lf 11476983971) (lf 3277139) (lf 11476983971) (lf 11476983971)) (lf 16711622809) (lf 1080987069898653896) (lf 110016824881924623227781164))) (node (node (node (lf 13691617436) (lf 139654621749430) (lf 13691617436) (lf 13691617436)) (node (lf 32438613270563) (lf 109961363914776) (lf 32438613270563) (lf 32438613270563)) (lf 140200551866527) (lf 68725718605909)) (node (node (lf 100066162565266) (lf 3219847) (lf 100066162565266) (lf 100066162565266)) (node (lf 62125695672361) (lf 125357748158536) (lf 62125695672361) (lf 62125695672361)) (lf 5302198343) (lf 15101321433)) (node (node (lf 8117414157133615939732) (lf 3326257) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11437260579666835947542) (lf 14027432133) (lf 1080992018976014504)) (node (node (lf 95119098552483) (lf 3277151) (lf 95119098552483) (lf 95119098552483)) (lf 105016045559963) (lf 46734814781461) (lf 9298240007368016167084))) (node (node (node (lf 5570256915) (lf 1121531562716496056) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064430763) (lf 119858042454056) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1450145) (lf 121510733455565)) (node (node (lf 6789122479188201341064) (lf 3178765) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959857203) (lf 1835104) (lf 3959857203) (lf 3959857203)) (lf 119311039013063) (lf 15369789635)) (node (node (lf 10671579287) (lf 3440955) (lf 10671579287) (lf 10671579287)) (lf 9076653868811560468630) (lf 7449731143) (lf 130307900334283)) (node (node (lf 30239321546787) (lf 3457383) (lf 30239321546787) (lf 30239321546787)) (lf 68723570860085) (lf 990910679573217428) (lf 69826438324271))) (node (node (node (lf 46732801122323) (lf 1720444884026638398) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 128654940913716) (lf 12684992683) (lf 12684992683)) (lf 15235342531) (lf 9298167940976408625308)) (node (node (lf 102814874558611) (lf 3211543) (lf 102814874558611) (lf 102814874558611)) (node (lf 12550824083) (lf 138553498501216) (lf 12550824083) (lf 12550824083)) (lf 1663051) (lf 128108474425509)) (node (node (lf 10805813401) (lf 3342661) (lf 10805813401) (lf 10805813401)) (lf 101717107974297) (lf 62128917192783) (lf 62129722712109)) (node (node (lf 100067236438178) (lf 3359091) (lf 100067236438178) (lf 100067236438178)) (lf 12685058221) (lf 1117015867454455960) (lf 62129856946257)))) (node (node (node (node (lf 145140367032329) (lf 679987) (lf 145140367032329) (lf 145140367032329)) (node (lf 128104447402121) (lf 3506557) (lf 128104447402121) (lf 128104447402121)) (lf 12819325103) (lf 120410684874907)) (node (node (lf 1237015) (lf 2072825) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (lf 125908377182403) (lf 1144037465621381278)) (node (node (lf 6241361941) (lf 3408169) (lf 6241361941) (lf 6241361941)) (lf 103916265447573) (lf 6241755211) (lf 136905372803301)) (node (node (lf 15235113123) (lf 3473749) (lf 15235113123) (lf 15235113123)) (lf 34638710399027) (lf 5704933395) (lf 132507057873069))) (node (node (node (lf 148439304618014) (lf 25233924152) (lf 148439304618014) (lf 148439304618014)) (node (lf 10994736874783114616866) (lf 125354526933016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12819341497) (lf 53332555767885)) (node (node (lf 10330428896601853558792) (lf 3326211) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97318524526761) (lf 138551887888456) (lf 97318524526761) (lf 97318524526761)) (lf 13826064583) (lf 8302034753247350751392)) (node (node (lf 4228128799) (lf 3473717) (lf 4228128799) (lf 4228128799)) (lf 101717107859607) (lf 15906480325) (lf 1925227)) (node (node (lf 125905692565667) (lf 3408225) (lf 125905692565667) (lf 125905692565667)) (lf 105015911276715) (lf 12544200348022960848916) (lf 1957999))) (node (node (node (lf 14161191059) (lf 208915598770236) (lf 14161191059) (lf 14161191059)) (node (lf 3288703019) (lf 131952670539816) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 139103053766813)) (node (node (lf 7969822190145161576584) (lf 3293453) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405347) (lf 2031736) (lf 3691405347) (lf 3691405347)) (lf 128107132035269) (lf 1053967672365564066)) (node (node (lf 14966579351) (lf 3277117) (lf 14966579351) (lf 14966579351)) (lf 66524279136309) (lf 14966989007) (lf 131407411962027)) (node (node (lf 3691323431) (lf 3457387) (lf 3691323431) (lf 3691323431)) (lf 68723570810909) (lf 123709622493385) (lf 132507192090831))) (node (node (node (lf 46732801187861) (lf 17114718431) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 139650057355316) (lf 15906250925) (lf 15906250925)) (lf 42336097181763) (lf 53332690034719)) (node (node (lf 120407194820755) (lf 3490073) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638579221) (lf 136354743648356) (lf 31339638579221) (lf 31339638579221)) (lf 12175328513094859710530) (lf 130307766132933)) (node (node (lf 1335331) (lf 3342663) (lf 1335331) (lf 1335331)) (lf 16711622839) (lf 62128917192777) (lf 68726792478797)) (node (node (lf 31339370061863) (lf 3506547) (lf 31339370061863) (lf 31339370061863)) (lf 16980091037) (lf 51133398278219) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 548883) (lf 132507192074449) (lf 548883) (lf 548883)) (node (lf 10920724715757726105608) (lf 3449251) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 34638576148527) (lf 12765561280206010400794)) (node (node (lf 99516339626131) (lf 140204310257855) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 119858981978166) (lf 1433647) (lf 1433647)) (lf 55530505183301) (lf 12913153249393756454942)) (node (node (lf 981886983818403986) (lf 3178785) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 33538930286613) (lf 138554169589866) (lf 33538930286613) (lf 33538930286613)) (lf 129206375243971) (lf 1062977070778040484)) (node (node (lf 3422871587) (lf 3195211) (lf 3422871587) (lf 3422871587)) (lf 12416622745) (lf 132506252353743) (lf 68727060930637))) (node (node (node (lf 368669) (lf 1859795) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 3441023) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 17114325175) (lf 999919527894007962)) (node (node (lf 87421443301523) (lf 2040049) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (lf 954875284611965122) (lf 53332689952801)) (node (node (lf 14832345243) (lf 3244331) (lf 14832345243) (lf 14832345243)) (lf 846776247694688404) (lf 6241755205) (lf 128108474212521)) (node (node (lf 55528894275619) (lf 3440987) (lf 55528894275619) (lf 55528894275619)) (lf 11584834534455804051498) (lf 14295916739) (lf 139104127639725))) (node (node (node (lf 1204243) (lf 136905775456473) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 139648178307096) (lf 129205167038635) (lf 129205167038635)) (lf 12819243169) (lf 68725718556749)) (node (node (lf 119307280507029) (lf 3514795) (lf 119307280507029) (lf 119307280507029)) (node (lf 11879686313) (lf 125358553464916) (lf 11879686313) (lf 11879686313)) (lf 44535120453641) (lf 6778806307)) (node (node (lf 4228112407) (lf 3424567) (lf 4228112407) (lf 4228112407)) (lf 135802505322647) (lf 5436465223) (lf 13355938164705535475786)) (node (node (lf 125906229502117) (lf 3391845) (lf 125906229502117) (lf 125906229502117)) (lf 855787295844221082) (lf 121510330785941) (lf 7584210991))) (node (node (node (lf 14161240211) (lf 16980353213) (lf 14161240211) (lf 14161240211)) (node (lf 4094042157) (lf 102266661453876) (lf 4094042157) (lf 4094042157)) (lf 6644359235) (lf 139103322218653)) (node (node (lf 50031738740763) (lf 3260687) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550840499) (lf 136354072559706) (lf 12550840499) (lf 12550840499)) (lf 128107668906121) (lf 59930162274341)) (node (node (lf 53328528793625) (lf 3309887) (lf 53328528793625) (lf 53328528793625)) (lf 66524279119913) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 96218610196643) (lf 3342701) (lf 96218610196643) (lf 96218610196643)) (lf 12685107357) (lf 136903762026649) (lf 140203773485231)))) (node (node (node (node (lf 1597587) (lf 16175177905) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 3187075) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705567) (lf 122610379350171)) (node (node (lf 117108525703317) (lf 17114833137) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 131953610063926) (lf 7449485359) (lf 7449485359)) (lf 11953940561512800755778) (lf 123710025195679)) (node (node (lf 1946378261) (lf 3391779) (lf 1946378261) (lf 1946378261)) (node (lf 11363446580124630417428) (lf 139654083887216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314800843) (lf 7449894951)) (node (node (lf 11476967587) (lf 3178833) (lf 11476967587) (lf 11476967587)) (lf 136901614280857) (lf 1008921229322191048) (lf 110016382146554406048989228))) (node (node (node (lf 1417373) (lf 17114800375) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 98966247473176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309471) (lf 68725987057755)) (node (node (lf 86871620378770) (lf 3162371) (lf 86871620378770) (lf 86871620378770)) (node (lf 8781505959783715651750) (lf 1638472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026937276964864197) (lf 1585320401457250336)) (node (node (lf 12684861589) (lf 3178801) (lf 12684861589) (lf 12684861589)) (lf 34638307680295) (lf 13758980293) (lf 136904835670185)) (node (node (lf 55528894341157) (lf 3342685) (lf 55528894341157) (lf 55528894341157)) (lf 11584834533905444192282) (lf 1744981) (lf 139104127590605))) (node (node (node (lf 5570207763) (lf 16712016057) (lf 5570207763) (lf 5570207763)) (node (lf 129205167022243) (lf 109962437656616) (lf 129205167022243) (lf 129205167022243)) (lf 1548465) (lf 123709890977997)) (node (node (lf 88520954912905) (lf 3211529) (lf 88520954912905) (lf 88520954912905)) (node (lf 1080961229026328744) (lf 138552693194836) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 1477224663142137864) (lf 7181459523)) (node (node (lf 10805829783) (lf 3309881) (lf 10805829783) (lf 10805829783)) (lf 9076653869361651925142) (lf 6375989323) (lf 13355938164155175485482)) (node (node (lf 1026919682631049378) (lf 3359079) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1548349) (lf 119311307415701) (lf 7449960527))) (node (node (node (lf 46730922074131) (lf 210015244632158) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 119858847760436) (lf 7315365933) (lf 7315365933)) (lf 15235326147) (lf 8265136760400524181660)) (node (node (lf 87421711769747) (lf 3195157) (lf 87421711769747) (lf 87421711769747)) (node (lf 12282388643) (lf 128657893703776) (lf 12282388643) (lf 12282388643)) (lf 8560262138234951729288) (lf 1603340847750348836)) (node (node (lf 123705863954589) (lf 3195205) (lf 123705863954589) (lf 123705863954589)) (lf 11511308765289750265880) (lf 1712209) (lf 62129722712165)) (node (node (lf 95668787273890) (lf 3441009) (lf 95668787273890) (lf 95668787273890)) (lf 139100906021045) (lf 1008925627771322520) (lf 1144046262788145326)))) (node (node (node (node (lf 40134926082057) (lf 8892402629997261095088) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 3416479) (lf 128104984289447) (lf 128104984289447)) (lf 11732696719070832476190) (lf 122610245066955)) (node (node (lf 954848893111279762) (lf 17114734817) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243495) (lf 109963645616186) (lf 4228243495) (lf 4228243495)) (lf 125907571876035) (lf 1144037465621479630)) (node (node (lf 4093911069) (lf 3309861) (lf 4093911069) (lf 4093911069)) (lf 103915996995733) (lf 1679437) (lf 196819158614054)) (node (node (lf 12013854883) (lf 3375445) (lf 12013854883) (lf 12013854883)) (lf 136901614182553) (lf 1728595) (lf 132507057873125))) (node (node (node (lf 385055) (lf 2039929) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 116558433779736) (lf 58827831894059) (lf 58827831894059)) (lf 140200551833775) (lf 51133398294557)) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 1369121227842879528) (lf 128656283091016) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1468216364308684866) (lf 123710025179297)) (node (node (lf 1302559) (lf 3375413) (lf 1302559) (lf 1302559)) (lf 11437233557518980268054) (lf 14832771277) (lf 1117020815994978472)) (node (node (lf 99517145063587) (lf 3318163) (lf 99517145063587) (lf 99517145063587)) (lf 103916399648939) (lf 1531274456545771588) (lf 8855504637150434525356))) (node (node (node (lf 10134659219) (lf 2072701) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 123156577386536) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 855787295642878112) (lf 139103053766869)) (node (node (lf 7969714099905612644488) (lf 3195149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187619) (lf 1867876) (lf 3557187619) (lf 3557187619)) (lf 128107132035271) (lf 15369789603)) (node (node (lf 12819095707) (lf 3522875) (lf 12819095707) (lf 12819095707)) (lf 1515577) (lf 7449862223) (lf 130307900334251)) (node (node (lf 2751782947) (lf 3359083) (lf 2751782947) (lf 2751782947)) (lf 68723570860077) (lf 972894631594852500) (lf 8523735119))) (node (node (node (lf 29139004497941) (lf 17114783983) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 131953475846196) (lf 15906218155) (lf 15906218155)) (lf 15235375299) (lf 1826911)) (node (node (lf 120407060603027) (lf 3227927) (lf 120407060603027) (lf 120407060603027)) (node (lf 6863008549520194945170) (lf 139653010145376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 58829040083011) (lf 130307497681093)) (node (node (lf 15100813469) (lf 3162439) (lf 15100813469) (lf 15100813469)) (lf 136901614297269) (lf 53331750395977) (lf 68726792478821)) (node (node (lf 1384489) (lf 3391859) (lf 1384489) (lf 1384489)) (lf 12685058205) (lf 1794139) (lf 62129722499121)))) (node (node (node (node (lf 110512261243017) (lf 203416228479026) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 3539325) (lf 128104984289445) (lf 128104984289445)) (lf 12819325087) (lf 999920078253867210)) (node (node (lf 30238247673875) (lf 16980517089) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 123157785346106) (lf 12819243183) (lf 12819243183)) (lf 117111747322053) (lf 1144036915530023070)) (node (node (lf 6241624093) (lf 3457321) (lf 6241624093) (lf 6241624093)) (lf 103915996881045) (lf 7315497035) (lf 132506789388489)) (node (node (lf 8338730055520019054755) (lf 3490133) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638710399019) (lf 6107586627) (lf 139104127639781))) (node (node (node (lf 1433759) (lf 25233924152) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 128653061865496) (lf 102816082665643) (lf 102816082665643)) (lf 12819341473) (lf 68725987057749)) (node (node (lf 10330428900450345598984) (lf 3350935) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11879702701) (lf 139651399532616) (lf 11879702701) (lf 11879702701)) (lf 13826056386) (lf 1859683)) (node (node (lf 6375612447) (lf 3506485) (lf 6375612447) (lf 6375612447)) (lf 135802102669479) (lf 15906611405) (lf 61030211084331)) (node (node (lf 125906229436579) (lf 3440993) (lf 125906229436579) (lf 125906229436579)) (lf 105015911276699) (lf 1531274456545656852) (lf 7584211051))) (node (node (node (lf 10403111059) (lf 208915598639164) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 136350717116456) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 123709890928845)) (node (node (lf 7969822190145161560200) (lf 3326221) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3691405331) (lf 2064508) (lf 3691405331) (lf 3691405331)) (lf 128107668906181) (lf 1876069)) (node (node (lf 14966841503) (lf 3309885) (lf 14966841503) (lf 14966841503)) (lf 31339772715033) (lf 16040730831) (lf 131407411765419)) (node (node (lf 3154436131) (lf 3178861) (lf 3154436131) (lf 3154436131)) (lf 11658617006051033448476) (lf 136904298930389) (lf 132507192090799))) (node (node (node (lf 10182836931263069331474) (lf 17114718399) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12684992677) (lf 102266795671606) (lf 12684992677) (lf 12684992677)) (lf 46734143692867) (lf 69825498701903)) (node (node (lf 120409073901723) (lf 3162395) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661834789) (lf 138553766936676) (lf 33538661834789) (lf 33538661834789)) (lf 113813212455107) (lf 130307766132901)) (node (node (lf 2617548835) (lf 3408201) (lf 2617548835) (lf 2617548835)) (lf 101717107875993) (lf 12396644407632502292552) (lf 68726792478765)) (node (node (lf 31339370061861) (lf 3252619) (lf 31339370061861) (lf 31339370061861)) (lf 139100905971885) (lf 51133398278171) (lf 1657386792661942320))))) (node (node (node (node (node (lf 548899) (lf 132507192074417) (lf 548899) (lf 548899)) (node (lf 10920724719606218145800) (lf 3473785) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 34638576148511) (lf 12765570287405265141786)) (node (node (lf 117108525670547) (lf 140203773386943) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 123157516910646) (lf 3288719403) (lf 3288719403)) (lf 55531042054213) (lf 12913288357382577569822)) (node (node (lf 981886983952621714) (lf 3211553) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33538661720085) (lf 139653681234026) (lf 33538661720085) (lf 33538661720085)) (lf 129207314784459) (lf 1044961022799544484)) (node (node (lf 6644129827) (lf 3244363) (lf 6644129827) (lf 6644129827)) (lf 16711622837) (lf 123709085556937) (lf 68727060930605))) (node (node (node (lf 630813) (lf 1859763) (lf 630813) (lf 630813)) (node (lf 8560118009301034123428) (lf 3473791) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 17114325167) (lf 1810525)) (node (node (lf 100615582834835) (lf 2040033) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 138550948364346) (lf 12819226791) (lf 12819226791)) (lf 1026932878649893058) (lf 1585320401457348688)) (node (node (lf 10805813397) (lf 3260715) (lf 10805813397) (lf 10805813397)) (lf 846777897163456660) (lf 7315497029) (lf 136905372803273)) (node (node (lf 29140078370853) (lf 3490139) (lf 29140078370853) (lf 29140078370853)) (lf 11584834534455804051482) (lf 14295916691) (lf 139104396091621))) (node (node (node (lf 1543675923) (lf 136905775456441) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 98967321215016) (lf 102816082649251) (lf 102816082649251)) (lf 1564849) (lf 68725718556701)) (node (node (lf 119307817394327) (lf 3547567) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030833321) (lf 128657088397396) (lf 132503030833321) (lf 132503030833321)) (lf 44535120437257) (lf 876643)) (node (node (lf 6375596055) (lf 3473719) (lf 6375596055) (lf 6375596055)) (lf 135801968320663) (lf 6376005711) (lf 13355938164705535475754)) (node (node (lf 810742502202319010) (lf 3424613) (lf 810742502202319010) (lf 810742502202319010)) (lf 855787295844155546) (lf 117112149942421) (lf 69826572574799))) (node (node (node (lf 7748434236364146507923) (lf 139104060407996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315267629) (lf 109963242962996) (lf 7315267629) (lf 7315267629)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 50031738707987) (lf 3293455) (lf 50031738707987) (lf 50031738707987)) (node (lf 12148170915) (lf 138553095848026) (lf 12148170915) (lf 12148170915)) (lf 8560262142083443769540) (lf 1603340847750594628)) (node (node (lf 53328528777241) (lf 3350935) (lf 53328528777241) (lf 53328528777241)) (lf 66524279119897) (lf 16040714439) (lf 1062978719843958954)) (node (node (lf 100616656707747) (lf 3285391) (lf 100616656707747) (lf 100616656707747)) (lf 16980091067) (lf 123709622395033) (lf 1144046262788374734)))) (node (node (node (node (lf 1597603) (lf 132507057660081) (lf 1597603) (lf 1597603)) (node (lf 92919941079177) (lf 3219847) (lf 92919941079177) (lf 92919941079177)) (lf 69823216672815) (lf 121510733439179)) (node (node (lf 117110136316053) (lf 2089213) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 136351656640566) (lf 3154468903) (lf 3154468903)) (lf 11953940565911115702338) (lf 140202833862863)) (node (node (lf 4093878299) (lf 3178789) (lf 4093878299) (lf 4093878299)) (node (lf 11363464594523139899412) (lf 138555109113976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314768067) (lf 6644359207)) (node (node (lf 12013838499) (lf 3211601) (lf 12013838499) (lf 12013838499)) (lf 12416524441) (lf 1080987069898670284) (lf 110016824881924623630434348))) (node (node (node (lf 1679517) (lf 16712130743) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 100065759117336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866551) (lf 53332555816989)) (node (node (lf 100065759912082) (lf 3187075) (lf 100065759912082) (lf 100065759912082)) (node (lf 1450033) (lf 119860189937736) (lf 1450033) (lf 1450033)) (lf 1630279) (lf 1585320401323032608)) (node (node (lf 14832345237) (lf 3211569) (lf 14832345237) (lf 14832345237)) (lf 34638307581975) (lf 14832738507) (lf 1117024664621449416)) (node (node (lf 10773132750418941878306) (lf 3162463) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 105016045559987) (lf 51132995625029) (lf 139104127590573))) (node (node (node (lf 1812127763) (lf 16711884985) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 116559507521576) (lf 837765199746654370) (lf 837765199746654370)) (lf 1548449) (lf 139103322218715)) (node (node (lf 119307817394325) (lf 3227913) (lf 119307817394325) (lf 119307817394325)) (node (lf 1466419) (lf 139652204838996) (lf 1466419) (lf 1466419)) (lf 119310502125765) (lf 7181459491)) (node (node (lf 12819112095) (lf 3359035) (lf 12819112095) (lf 12819112095)) (lf 9076626847213796245654) (lf 7449731147) (lf 131407546245323)) (node (node (lf 1026919682631073957) (lf 3408231) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 33539064504365) (lf 121510330671253) (lf 7449960495))) (node (node (node (lf 29139004465171) (lf 210015244632126) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686315) (lf 123157382692916) (lf 11879686315) (lf 11879686315)) (lf 13624729795) (lf 9298167940976811344028)) (node (node (lf 102815008792731) (lf 3227925) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282388627) (lf 131956428636256) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443769480) (lf 130307766132963)) (node (node (lf 10805829785) (lf 3227973) (lf 10805829785) (lf 10805829785)) (lf 12416639157) (lf 53331750412361) (lf 68727060930667)) (node (node (lf 100066833784994) (lf 3457393) (lf 100066833784994) (lf 100066833784994)) (lf 139100906021037) (lf 1117015867454554264) (lf 1144045712696787118)))) (node (node (node (node (lf 145138219417609) (lf 811091) (lf 145138219417609) (lf 145138219417609)) (node (lf 101716168335497) (lf 3441021) (lf 101716168335497) (lf 101716168335497)) (lf 11732696719070564040734) (lf 122610245066907)) (node (node (lf 954862087519248530) (lf 2089201) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468967) (lf 116560715481146) (lf 7449468967) (lf 7449468967)) (lf 117111747289283) (lf 1008928926708908190)) (node (node (lf 6241394717) (lf 3227943) (lf 6241394717) (lf 6241394717)) (lf 99517816152213) (lf 5436448843) (lf 196819963920422)) (node (node (lf 15235080355) (lf 3391829) (lf 15235080355) (lf 15235080355)) (lf 9150418326558640242840) (lf 6107603027) (lf 139104396091627))) (node (node (node (lf 647199) (lf 3080313) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 1245208) (lf 58827831861283) (lf 58827831861283)) (lf 140200551833759) (lf 68725718605901)) (node (node (lf 18143619768329) (lf 3260675) (lf 18143619768329) (lf 18143619768329)) (node (lf 1369155862660497452) (lf 131954818023496) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 113812943986883) (lf 15101305041)) (node (node (lf 2214846491) (lf 3391797) (lf 2214846491) (lf 2214846491)) (lf 105015777091735) (lf 15906513101) (lf 1117024664621220008)) (node (node (lf 125905424130211) (lf 3342687) (lf 125905424130211) (lf 125905424130211)) (lf 103916399648923) (lf 1531274456545771540) (lf 9298240007368015970476))) (node (node (node (lf 10403094675) (lf 68726792364093) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 125355600674856) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1597507) (lf 121510733455517)) (node (node (lf 7969822190145161576596) (lf 3244301) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3557187603) (lf 1917034) (lf 3557187603) (lf 3557187603)) (lf 128107668906183) (lf 15772442819)) (node (node (lf 14966579355) (lf 3178813) (lf 14966579355) (lf 14966579355)) (lf 31339772813353) (lf 14027448523) (lf 130307900137643)) (node (node (lf 30239724216359) (lf 3391851) (lf 30239724216359) (lf 30239724216359)) (lf 68723570860061) (lf 990909030104334484) (lf 8523735087))) (node (node (node (lf 46731190542357) (lf 17114783967) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 136351522422836) (lf 11879686309) (lf 11879686309)) (lf 8338874188302428700867) (lf 53332690034767)) (node (node (lf 120409073885339) (lf 3277079) (lf 120409073885339) (lf 120409073885339)) (node (lf 1482805) (lf 128658162139236) (lf 1482805) (lf 1482805)) (lf 58829979623499) (lf 130307497681061)) (node (node (lf 15100813465) (lf 3211591) (lf 15100813465) (lf 15100813465)) (lf 12416639145) (lf 62127843418185) (lf 59930565189709)) (node (node (lf 26940786663461) (lf 3424627) (lf 26940786663461) (lf 26940786663461)) (lf 16980091061) (lf 52233044189259) (lf 1657386792662171728)))) (node (node (node (node (lf 11275534473) (lf 2023651) (lf 11275534473) (lf 11275534473)) (node (lf 128105521160357) (lf 3359103) (lf 128105521160357) (lf 128105521160357)) (lf 17114325179) (lf 999920078253867162)) (node (node (lf 30238650343447) (lf 2072817) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040468655) (lf 125356808634426) (lf 16040468655) (lf 16040468655)) (lf 125907840344261) (lf 1843297)) (node (node (lf 10805813403) (lf 3522857) (lf 10805813403) (lf 10805813403)) (lf 846777897163571364) (lf 5436448837) (lf 132506789388457)) (node (node (lf 1351717) (lf 3539285) (lf 1351717) (lf 1351717)) (lf 34638710399003) (lf 6107586579) (lf 130307900350669))) (node (node (node (lf 1695903) (lf 25233924152) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 131951596797976) (lf 129204361732267) (lf 129204361732267)) (lf 1564861) (lf 53332555767837)) (node (node (lf 10330428900450345582600) (lf 3416479) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030849709) (lf 1736788) (lf 132503030849709) (lf 132503030849709)) (lf 1646665) (lf 827491)) (node (node (lf 2080595991) (lf 3522869) (lf 2080595991) (lf 2080595991)) (lf 135802102669463) (lf 8707854109071898132676) (lf 59930565173323)) (node (node (lf 99517413531813) (lf 3490145) (lf 99517413531813) (lf 99517413531813)) (lf 105015911211163) (lf 119311307530437) (lf 69826572574827))) (node (node (node (lf 12013723795) (lf 1711436585126035516) (lf 12013723795) (lf 12013723795)) (node (lf 4094009387) (lf 138549740404776) (lf 4094009387) (lf 4094009387)) (lf 6644342851) (lf 139103322218709)) (node (node (lf 1269787) (lf 3162383) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 2080894) (lf 3959840803) (lf 3959840803)) (lf 119310502109321) (lf 59930162520133)) (node (node (lf 8191210140627843104918) (lf 3162431) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279136297) (lf 13893198023) (lf 129207851638955)) (node (node (lf 3691307043) (lf 3195245) (lf 3691307043) (lf 3691307043)) (lf 11658900734477227884572) (lf 123709622493337) (lf 140203907735759))) (node (node (node (lf 10182981046451145187346) (lf 17114587327) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906218149) (lf 109963377180726) (lf 15906218149) (lf 15906218149)) (lf 46734412128323) (lf 69825498701855)) (node (node (lf 120409073868947) (lf 3195163) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661834773) (lf 139653278580836) (lf 33538661834773) (lf 33538661834773)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 2885984291) (lf 3424585) (lf 2885984291) (lf 2885984291)) (lf 136901614297257) (lf 12396716465226540220488) (lf 68727060930661)) (node (node (lf 31338833158153) (lf 3375481) (lf 31338833158153) (lf 31338833158153)) (lf 139100905971869) (lf 12765570287955625001034) (lf 1657386792527724592))))) (node (node (node (node (node (lf 141841429446674) (lf 16175177961) (lf 141841429446674) (lf 141841429446674)) (node (lf 10920724719606218129416) (lf 3506553) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 69823216705591) (lf 122610379350227)) (node (node (lf 117110136283283) (lf 1148553160883421374) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 125356540198966) (lf 3288719399) (lf 3288719399)) (lf 55531042086981) (lf 123710025195727)) (node (node (lf 1286173) (lf 3277089) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608782372) (lf 136355548954736) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 1062975421309026468)) (node (node (lf 87650737709102135901454371) (lf 3293515) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 101716973658265) (lf 132505178579145) (lf 68726792429645))) (node (node (node (lf 630829) (lf 1728691) (lf 630829) (lf 630829)) (node (lf 8560081976655523119240) (lf 3506559) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17114325151) (lf 53332555817045)) (node (node (lf 100615985504407) (lf 1974497) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 139650460008506) (lf 16040452263) (lf 16040452263)) (lf 1026937276696404162) (lf 1585320401457348640)) (node (node (lf 12684894365) (lf 3309867) (lf 12684894365) (lf 12684894365)) (lf 1499191) (lf 7315628109) (lf 136905372803241)) (node (node (lf 55528357437477) (lf 3178845) (lf 55528357437477) (lf 55528357437477)) (lf 11584834534455803985946) (lf 14698569923) (lf 132507057823949))) (node (node (node (lf 1812111379) (lf 136905775325369) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 100066832859176) (lf 129204361715875) (lf 129204361715875)) (lf 1564833) (lf 105180088500219139439820828)) (node (node (lf 119307280507017) (lf 3383707) (lf 119307280507017) (lf 119307280507017)) (node (lf 16174686381) (lf 131955623329876) (lf 16174686381) (lf 16174686381)) (lf 1477224663142154308) (lf 811075)) (node (node (lf 6375858207) (lf 3178809) (lf 6375858207) (lf 6375858207)) (lf 7010591510958326464662) (lf 7449747535) (lf 13355938164705535279146)) (node (node (lf 1026915284316102818) (lf 3457381) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 846779546229620890) (lf 121510599237829) (lf 69826572574767))) (node (node (node (lf 1220629) (lf 2089087) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 116560312827956) (lf 4094009381) (lf 4094009381)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 10404224882845128286226) (lf 3326223) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12148170899) (lf 139652607492186) (lf 12148170899) (lf 12148170899)) (lf 7969930299079227113608) (lf 1603340847750594596)) (node (node (lf 1297054836638056472) (lf 3547567) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 66524279021593) (lf 16040845519) (lf 1071985919098699946)) (node (node (lf 100617059377319) (lf 3375473) (lf 100617059377319) (lf 100617059377319)) (lf 103916399665325) (lf 136903761928345) (lf 1144046262788374702)))) (node (node (node (node (lf 13020446866) (lf 16175145169) (lf 13020446866) (lf 13020446866)) (node (lf 128104447402149) (lf 3375485) (lf 128104447402149) (lf 128104447402149)) (lf 69823216672799) (lf 121510733439131)) (node (node (lf 117110136348821) (lf 17114800353) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 138550679928886) (lf 4228243499) (lf 4228243499)) (lf 112713432342723) (lf 140202699612367)) (node (node (lf 6241361947) (lf 3195173) (lf 6241361947) (lf 6241361947)) (node (lf 11363464596172608667668) (lf 139654620758136) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 981897982156300482) (lf 196819964149830)) (node (node (lf 15235063971) (lf 3342673) (lf 15235063971) (lf 15235063971)) (lf 16711622825) (lf 1080987069898670280) (lf 110016824868412175078228012))) (node (node (node (lf 1679533) (lf 17114783927) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 102264782405656) (lf 1400875) (lf 1400875)) (lf 140200551866543) (lf 51133398294605)) (node (node (lf 100066162573463) (lf 3195139) (lf 100066162573463) (lf 100066162573463)) (node (lf 62125695688745) (lf 123158724870216) (lf 62125695688745) (lf 62125695688745)) (lf 4899528771) (lf 15101321437)) (node (node (lf 14832607389) (lf 3309873) (lf 14832607389) (lf 14832607389)) (lf 11437260579666835947558) (lf 15906480331) (lf 1117024664621449384)) (node (node (lf 10773348923201055662114) (lf 3211615) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 105016045559979) (lf 51132995624981) (lf 9298240007368016167116))) (node (node (node (lf 5570224147) (lf 136904835801273) (lf 5570224147) (lf 5570224147)) (node (lf 1053937981860438178) (lf 1376296) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1515681) (lf 123709890977949)) (node (node (lf 119309428007061) (lf 3326217) (lf 119309428007061) (lf 119309428007061)) (node (lf 3691421747) (lf 1785946) (lf 3691421747) (lf 3691421747)) (lf 128106595147973) (lf 15772459235)) (node (node (lf 14966595743) (lf 3391803) (lf 14966595743) (lf 14966595743)) (lf 9076653869361651826838) (lf 6375989319) (lf 131407546245291)) (node (node (lf 1368103) (lf 3424615) (lf 1368103) (lf 1368103)) (lf 33539064504349) (lf 990910679573217476) (lf 69826438324303))) (node (node (node (lf 46731190509587) (lf 210015244501054) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 125356405981236) (lf 11611234469) (lf 11611234469)) (lf 14161600707) (lf 9298167940976811278492)) (node (node (lf 120407194837147) (lf 3277077) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824099) (lf 136354475212896) (lf 12550824099) (lf 12550824099)) (lf 8560262142083443753096) (lf 128108474425541)) (node (node (lf 15100813471) (lf 3293509) (lf 15100813471) (lf 15100813471)) (lf 101717107974313) (lf 62127843434569) (lf 62129722712141)) (node (node (lf 100067236446375) (lf 3482023) (lf 100067236446375) (lf 100067236446375)) (lf 139100906021021) (lf 1117012018828214424) (lf 1974385)))) (node (node (node (node (lf 145140366901257) (lf 811059) (lf 145140366901257) (lf 145140366901257)) (node (lf 128105521160359) (lf 3473789) (lf 128105521160359) (lf 128105521160359)) (lf 12819325111) (lf 122610245001371)) (node (node (lf 954862087519273109) (lf 2089185) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7449600047) (lf 1523770) (lf 7449600047) (lf 7449600047)) (lf 125907840311491) (lf 1144037465621479582)) (node (node (lf 4093878293) (lf 3309863) (lf 4093878293) (lf 4093878293)) (lf 103916265447589) (lf 5167996997) (lf 1612349146315407398)) (node (node (lf 12013887651) (lf 3424597) (lf 12013887651) (lf 12013887651)) (lf 1531963) (lf 5704933443) (lf 132507057873101))) (node (node (node (lf 647215) (lf 25233924152) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 123155503644696) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371806279240076607646) (lf 68725718605853)) (node (node (lf 10330428900450345598996) (lf 3293443) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1369155862660481064) (lf 136352864600136) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 13423403202) (lf 15101272225)) (node (node (lf 2214846487) (lf 3424565) (lf 2214846487) (lf 2214846487)) (lf 135802505339063) (lf 14832738501) (lf 9150666052578913616040)) (node (node (lf 99517413499043) (lf 3375457) (lf 99517413499043) (lf 99517413499043)) (lf 103916399583387) (lf 1531270608053633044) (lf 9298240007367613317292))) (node (node (node (lf 12013707411) (lf 208915598770268) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 128654135607336) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 139103053766861)) (node (node (lf 7969822186296669536392) (lf 3260685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959873587) (lf 1966192) (lf 3959873587) (lf 3959873587)) (lf 119311039013061) (lf 15772442787)) (node (node (lf 12819095703) (lf 3244349) (lf 12819095703) (lf 12819095703)) (lf 31339772813337) (lf 14027448519) (lf 131407411962059)) (node (node (lf 3154452519) (lf 3441003) (lf 3154452519) (lf 3154452519)) (lf 68723570810925) (lf 990910679573102740) (lf 140203907735787))) (node (node (node (lf 46732801155093) (lf 17114783935) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 138550545711156) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 69825498701915)) (node (node (lf 102815008776339) (lf 3424537) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538930286643) (lf 131956697071716) (lf 33538930286643) (lf 33538930286643)) (lf 12175256455500821782594) (lf 125909316706469)) (node (node (lf 1008894837821505688) (lf 3227975) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 12416639129) (lf 62128917192781) (lf 59930565189677)) (node (node (lf 31338833174565) (lf 3473779) (lf 31338833174565) (lf 31338833174565)) (lf 16980091053) (lf 52233044189211) (lf 1657386792662171696)))) (node (node (node (node (lf 13423018121) (lf 2023635) (lf 13423018121) (lf 13423018121)) (node (lf 128104447385737) (lf 3383707) (lf 128104447385737) (lf 128104447385737)) (lf 12819292335) (lf 999920078253801626)) (node (node (lf 1252017190694215698) (lf 2072801) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11745452199) (lf 128655343566906) (lf 11745452199) (lf 11745452199)) (lf 125908377215173) (lf 53332690051153)) (node (node (lf 10537361557) (lf 3162411) (lf 10537361557) (lf 10537361557)) (lf 846777897163571348) (lf 6241787981) (lf 136904835899593)) (node (node (lf 29139809902627) (lf 3359067) (lf 29139809902627) (lf 29139809902627)) (lf 33539064487979) (lf 12470404363979179180050) (lf 130307900350637))) (node (node (node (lf 1695919) (lf 16712130793) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 136349643374616) (lf 102815948431523) (lf 102815948431523)) (lf 12819308721) (lf 68725987057741)) (node (node (lf 88520954929301) (lf 3449251) (lf 88520954929301) (lf 88520954929301)) (node (lf 11879702697) (lf 119860995244116) (lf 11879702697) (lf 11879702697)) (lf 44535120453701) (lf 7181475939)) (node (node (lf 4228112411) (lf 3359031) (lf 4228112411) (lf 4228112411)) (lf 105015642742935) (lf 1695823) (lf 59930565173291)) (node (node (lf 125905692598437) (lf 3514795) (lf 125905692598437) (lf 125905692598437)) (lf 102816351084699) (lf 119311307530389) (lf 8523751535))) (node (node (node (lf 14161207443) (lf 16980484317) (lf 14161207443) (lf 14161207443)) (node (lf 7315234859) (lf 139649252048936) (lf 7315234859) (lf 7315234859)) (lf 5033746499) (lf 123709890928797)) (node (node (lf 32437673631771) (lf 3211535) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840787) (lf 123159932829786) (lf 3959840787) (lf 3959840787)) (lf 128106595131529) (lf 59930162520101)) (node (node (lf 1318945) (lf 3211583) (lf 1318945) (lf 1318945)) (lf 66524279136281) (lf 14966972619) (lf 1071986469458690250)) (node (node (lf 3691372583) (lf 3244397) (lf 3691372583) (lf 3691372583)) (lf 12685107381) (lf 136903762026697) (lf 140203907735727))) (node (node (node (lf 99516071190675) (lf 140204310388959) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 116560447045686) (lf 15906349229) (lf 15906349229)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 837756402579759250) (lf 3244315) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 29140480991253) (lf 131957099724906) (lf 29140480991253) (lf 29140480991253)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 6644080675) (lf 3457353) (lf 6644080675) (lf 6644080675)) (lf 136901614297241) (lf 114912858317001) (lf 62129722662989)) (node (node (lf 89462576903014139050622984) (lf 3408249) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9298010295745849426076) (lf 12765570287955625000986) (lf 16175194349))))))
set_option maxRecDepth 524288 in
private def p2438119 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf22689cb3d10d522fe4e788bf144621aa688cd05181226da687c7eb0ebd34363b486e4975b12cc5d680389a17280441a4d0980ee0c2a683c1d90e2134162bc86a497d3076440d871117d227ca681c32f1446250e50189429a031c4467fca2319fb280c4e74cfb86ee036267cc077192f325c41d4cf7819e032403249f1918e27c440d4cf58012002c36c4c2f88e211ac2744a01985e2802679c3cb10b533c60d4830e99df12b42734ced86ce20ea675c4850b6533a63dc881299cf063c4144ce58f721c3a671c7bd10d5338663c8b9e99bf058c3554cdd98f21b9a66dc83d16d61b9a668c7bd19a221aa66cc7c910d5335e35f86e699ab14443114cd3974e0c3a668ca1d118e27043734ccf8f921c3a666c2d716ad332e5918cb4999307d43fb4b2396462712663c37305c20c72662c5790fe9330e3e487109983120c3724cbf8ce6186a65ec63b10ad32ee3b488649973165c2cc8b42996f1afc3ba84870dc932d63b98858996707641994cb187960c72657c6bf169b1dac37248af941a22ba494cb4d007122ee49484f711762622656c74b0e8a146c27b4cab80e60c22654c5c9064523464688028994f0f2c652c8bd10b5328e5f78838964b2c945004ca180ee16d264fc4850dc9327663c86e493330d9441c48ad93321b92455c8ad1155326e3b98856993320d403b8c97940e271c2da4c9580ee0c22649c48519231b9459289c4991f1db4646c857117b22f4508498194162602645c4670a5612a219cc18906720c82644c5a10c39321e42d8a0f118e28745994bd787f22f5a642c3750691320e29b84a2990314dc2544c7f86c2004c05e4b558cb22d5263ec38d02ea036263dc3f5063d31e65b5883498ef164c63ac5b7132b265445ec8bd18e727fc41a4c71983a20d24bfc9ef12fd31be3b4870098db2f344ff4c6b90ae31a65df8a0e98cf285442b4c6597422702631c0390822258647189e512c1318636788288a8f15142a349ad941626b262fc2bf08a5317617183df0639316e1c082c908a5239e01c88bb11cd31661e883a498af15e43554c55904a1d82629c0fd0c45314640c85b6989f0b3c1854c4d8af2132a625c0fd079124763d38030918b231448e4c49977e2702623c7d310d5311624f8700988720bc2118be498832c8c49b4c3f9646265a61ec7bf18771af43874c398d7a1c4a61bc6bd0f7e1c42600c417180130d6174842d078530ce4368b3d967a2872618c2a5008130be45f89ba9187266c42d88c3143130b633d86ab0a8f151c4354c2b92aa0f7249aca13126930a63398c2797aa21aa612ca13138523e64df88f8975f2ebc4364c238f921c5a610c65b183f126c2e74c1d917e280247dca0b11f5306e3df886c983322fc60bca01106d305617183c2982700e407488df11fb283447e4c0b85d2302a608c77d1739303e27d8474981b0ba4417834b08920f0a605c3e5078530264638a1d180f1efc4354c05918e28744374c0387d60f0a600c2e906952ffe18d870697fb287446389e70fed2fee5028b650e212fe62508030923720b4170837306952306460891a97ef142c3114bf5892a173a5f9c7ad00612fc641d885b17df27fc5f6ca1314212fae20e8b3497d322f44e64be78cee21ba5f2c2e106da0d2a5eec5a117b92f8e5d3830697c3231c50e886c97bf14343114bdd8c9218725edc8df0faa00e249ec8c512792f664ff883897af0fdc0184bd5978220e25e9c83b13fe284c49a830a97a30b841b7834c938f230c4cd49998b6e271c4f78998979f0c2c4cd893b937e24ea5e6ca1313292f2e5ac893897931f4c4364bc78f7e2f1641e8bc390da2f064fe8bbf943e28725dec70f174227f25ddca01140627aa5dcc62b10b52ede258870e976b25fc4f78a04922b27ec48a4bb387462536463894c9763231c4fe883a975f280c5114bad91c225de4fd897697571b1440d4ba9895a1c3a5d3c83b16d32da449a4ba585c220b41b9834c924b27944924ba385a20f441834ba1943e272a5cfc4850dd12e7635e86e6973704bc337852d0a761d925ccc0870ba12e5e25085cb172b0c8c5c9c3f317230fc40184b8f850a08da5c6c4590a2e13dc2458b8b9302282c4b44b898e0a1c0c29c87a900612e1e38287030a72128a5c2c56516f52e0e125876697031afc3b5874496ff1afc3b9874296fb283c4e9ca1f13a52dee154804096f31afc3a54b778a5e09cc0184b75839e066a5b9c24507912dc6297862096df209c1da861c96db1b4c4144b6b93862da650989fe96cf28dc03b8a6c928b25145b2c9ef13a12d8e03385b496c306743834b5f80ce0c2a5aec3c302b618725adc0fd0c392d6646089c696af07641974b41800e06ac5a04b558cae00c25a9c3ef16712d463b0876704fe2d3e2978030969b237c5a5c029116322c44694b498f761c42455c8ab000d2d1e36a850d0ec92d1603c8b43800e2d0601488ab1416234259fc83b065e27f449fca1f127d2cee59d88dc967b231c4fe88349677282c4c54b398f461e840184b378a161a3c30d4b3585c60f7c1e14b33880e21b2598c83715dd2cbe2428aae965b12d42838474965707740ef8b29800e00e44578a0d11bd2c9e46f8038964b215c591c8bf14292c8640d883713e2287c4fe4b1f88d6119c3af4b1d86f6036258dc4990ba52c660d98320962f02342e94b1583821c12589c11f0061) (q (ReplayFast.packedGroup 6 0x2a1c5058a609c7b2b3c719c62b15a126964d28e3310ad38ee71b866f0b9d38e624c800e9c6f174c09685ce9c6b0b9c2d28828940719445014e3390b20f44536862b14d538c604680d49b2b119c24a8a1293f7002417389fa9817350c42b877d14dd2a666208858943f00b407f4a138ebe26fc3db4a0d8e0e26ce0c589b2941706a45d14a038c1219544df803093f7021c4fcc321063e09ec0e349a5934a215a4fbc6cf0b4212644fac50d08e927962ef89dd8e3e21424dfc75f04e61d9a4d9c26f0389269654d862b153126860d38b9c92cb105c605402992ca00a2003c965000d24c64b28930919f25944674039936600e245bc9b3116d261e4d98986921326cc48448d793ca235a45cc9e5117122d64f288b4916727ec459491193f62442479c9fb11e523b64fd88ec919b27ec466499f941a27724c1ca0d130524865068920921f283448748eb941a23aa4aeca0b12b9247e505891e91c7280c4714991942636520c3ca13030d259e50989a0929f284c4a74953943e267a485c96712a523964df89a4903727e440d48e393ea206a46dc9f71035167e4c8859e830f242c0c3403991ca00e246bc8e3007100a646d802891ab235401448b991ae00a2003c8b9000d22de45b8006916b22d400348b39166001a717c53b006125863df89609b131af46c4406380c2018a66ac5a919a9352e2d48d4a9c2f1b3c70b433985d60ce2606c42d1819308e3628c229b330ddc6cc4c0385c6300a6eac26f1ba936d61c28c5c971f0e046da425984b22e3a6c5c52b1b1538b639088509c57006c06c4e298a16186a713c50b0ec938962008c32975715fc27349f3942627cc5d54e238a161d7a710c4bf0fe927be285856893b327bc4ec4a11942220e270fc01b01b538760df822c9c372efc6714dfb930213da4eac7550c4124de501893691bf284c4ea48d39bfe1f3c01c88df141a234c6fd877b0ef200a270cc49308e9385e3ce875f0a561c02508ca1113fd38560aa83c2816f01a405b4e138fb638463ec80409c1f090c0184e0d8f2e1e640184e0b8ed21fda704c26304c20c1a703c243078136366c680389c0b1efc3fd4e0384e6093a700c15f0d59123626484cb08ae12326ffc6411bfb0f6442d4dfb90b2215c1ec83d70c7e00a26fcc297052a0cba6fbc40f1beb19f44374df380e60f641844df182320c2246cc029136623626f7c8150dc9305e5018359182d37b641383c29bd71da43834de98eda21626f3c62b157d369e6d387f49bcb31a46a64de38c7e215a6f0c7bf158d377e35e8ac2915f22bc003496f936625ba6eec62b1a9922c61598029116224b262acc550781376e014848911aa25b64fd896c9bb30a24143832e9baf0f2c1e0496b941a25aa6eac18b0395374e00d80d09ba3064c0c883c09b9f209436786d3049e0f026e6c62b10ad372e63488589423284c50888589b9309bc1e04dc78f72221a6e2c1dd0d921c424b0c7c10f8600e44b084129b8714bc3da4dc18afa2cee59d80389b7f090c1e24dbd84960f026ddc6731a2536e617183c09b6f1db45624db5838231726d9c149023a05da6d8c22f170136be3128d4c9a6f1fdc0ce82ad0445272e69b89ca9b5b1cac4284dab8d8a2b126d4c7f71b4f21646d2cbed13d1346624e8700923b0f241e0812116a1237650588dd0f8200e23d8c7a912391ebe3d7802f0f61018e0318d189b4700e46c6892a92e7282c4b94da18dce1bac36084889afb0b5c20383a4869f00b401587b2868f0d3c41083469a7328544dd86411afa216a5d7cd391665273e5d789ce970b10ac5c246638cce199401846618cc2198c0184d9f889210f41a44d9d8af21eec3b687f49b370c8418e812b0125366621080a70695365e50985951b2b27cc40d4d93897e1a926c8c1b50e0533ae2ca8cea9b1f0b441678a7a979706a45e58d169b1b282c46e4bcb97960c1a6c5c4670a2136263878c650dc9361e20e88869387284c4e14d8585a20c1a6c1c19d173936063c086e69aff1da442b48c7918e1c3a61fc857187e16ca4cbca03132d271650189c491ef280c47b49d193a228926b1c77d1ac525f6501897c9afb044c3534d7b8d8a1f246834cd58016016c66a4d798eba0f226bbc06101fd35d617488289ae71ee43b04d71871a114a6b7c4531adb10044364d6b8cee349a5d8cbb1139535a65e0886a9acf19dc6034d658efa32326b1c857142a280c4e78c3c9ac310041a44d5f85c631826aec18d0e0d27b64f789ec98db20d463685b29ab70b9c4144d598e3631124cdc6771a2524ee4cd893b0611355e2008bc69aab1dac66b48e191c200e25decbbd106927464f789d10e1d354e01c88e313ca241c0b34d5185c220a26a7c7c91a2526f64df89bc9a9b1db442b4d4b801603f466a4b7d96fa1d126a4c4910e59351e413850d168e0efc3114d458efa1b926a1c3d110b535063af88250785231e4e588c7141e215a69fc8370efa2c9269ecba1141d34ee40b87109a731fd450eca1d1a6f287c4f34d2b9a56215a69ac08d01b534ce634885a9a63215c697cc6910d534b659288369a5730245074d298ce6349e3df8d129a4b2fb44dc49c393862e72691c7bb0d8a1c3a685cd0b1a092e0e36b8b829a430b3c1834d1f85d20f02672c4ad19c9346e0338d1a9a3b021c1914d1b88ee174a68cccf51051345e0d48b9c9a2b11dc27347598eb2) (ReplayFast.packedGroup 6 0x16842e84a098be63e5c49e8a091f3320e456c4f97944625446a1863f1bfe102420582d107a236147748f8d033e2d2c46c83a9164e249c33d823911a621aa7c4c40908163e227cac49f0b9d3e4e6c28ee9033e2d0a7c4c83913fe24d47748b4b164e19ec7c44f918932173a7c7c70b04013e361688ee9061222e40238f8b920203a22cfc001000a167a7c4ca23137624147c48b269e232e9c7884f898a8e059c355474185a22854507893711c625341d283a3030a1d0411c8023034a03a4038830c97673ba412f8bb312653da652982d107a22bbc1b18f1f15d22cc44ff89fd17da253c5df8859074621b43b4873b045e1ee47b4876115d53e1e3a082389f0b01e41864f83861a16d40cf8f609f03166403885b49eff2d9446d4f7d86c60b441e889ff13fa2fb449a894f1a8621647888d851e620c24293819f00e216bc46888d5116627c447d891f0d9603a47bdc23907513de631d8d43143226f45078bbf142a24dc4cb840908160b441e88d851e623ba4184819f00e211f47a0c67b1e8111f66c6847d164d3dde74786a49eeb1afc5384f7394e21ef45394f718f7e29ca037cd8d164e3c4c7b08c970b66121c23f88d100de22ba7b7cd8d164e3c4c7b78f61192d3dbe03a806b08fb234423e88ae9edb260c5934f6b8d861b044574f698d9e3d9e3e48aea9ecb2bb43de8aea9ec73c4c6508f618b2e16644574f5f809a02827aec4770e093d6e36787029eb306441264f4d907227fc49a8ee91e62281c4de89fd177e067c5ed8f4d0816102443485729eaf0bac7a1c2ed001d3a9659e886e8ae73d0c0b38ea483ff0b4441c89ff126a0c2c03b80711dd23cc450389bd13fa2efc50288c1129e21b4437867d0cf60a2c7a58d8d164e2324481892b11a223f4789816701d21ab41d585730aee060400b82b503fd3d563df8b06852b12142d98815173d0a2e145829504013d4614889289e9720e44ff8bcd1e952f6e41c89fd177e21bc33d867d10da27fc49a8f31129e2f340cf82d11ea206947898bda9ea33d247a885970b663d4e22e89909ea322d4459890111c203a414883aa9e9f363459388d11e26121c2dd4f4d907227fc49a8f3113fa2efc5e6886b10da19f433d84091e9736344708b2711a23c4c23e88b31e9316640388c9688fb165c23e85b29e8f30744a84ebd866237e475e809e9e8b16cc35d84770e0d3d0e48189051b1a3c4c7a0c5470d493cfe66c8ad49e7b2b5c79dc7bd15a93ce657b87bd15e93cde1c8837914593cd63fb87f5055e3a3a799c6d704821d82798c2d1079e01e41844f2f8612042c1d24f2d80260812795c7450a361d2a794c8fd124208e41d4804701d13c9e4908b269e4b1b3c3cf87069e47004c2654f218efe15dc3fa4efd83521af468b87d51df93c7e0d48ba71b093c760d486ea9e371efc5844c138522304a78cc55f1b153c5e3de8b329e2b1efc5764f138c7a18e45a54f1186c63ba61688ee88b630c2c40a85b10dd13c3e2b984ca9e1b1efc5994f0b88ba122a784c19f034a32e24cec6270b2a0b441b080771942264c4ce8953127a17fc1ce8308979f0d8403b8bcf19413c1e2cb859911553c1631c8eec9e071f244364f018b3a22ca77fc40719993bf63748b270a4a2d2a77dc78d0052278a77cc8371782396268dc1a9184a24d43748d1b06153bde3658ef58b362642779c1670d593bc60eb81d316513bbe3148eed8ae61a92775c7050e0209f40e24ee9879a06941834ee795fe15e45594ee593022342771cac519c62b1a770c0770c4e16d276fc40706613b763de899a9db71f2456a4ed98b46126423a4ed7932231ca76ac6c515e93b4e15787fa9da31f2457a4ecf881610244944ecd904a0d2a765c363106d3b2647688d49d7f122c003c00712e1118e23185b50b6601c425f851d1d7d3b1e1aa8b569d8b1af44f84ec385a226424d0c77713413b061fc8b389d7f122c4b486c911553af647988e09d770bac0f54eb99cb226445104eb782ce22e44834eb58c723ace24385b29d5f0b447574eb191662612757c8391d5627fa756c6bd15a53aae35e89909d53240c0b341098b2a189c35286a70a8e235c4838167021204442ff85b5132e268a753ca4f06c629a2752c6a7185a18e44944ea394463074750c8371d3f3a7c1ae836314c13a7e5228359148d3a7656e8ad10cee2b3a74dc2d7065d3a6611e87629d2f15642b184ec9d2b092c48e4e9395de2c1c51f86a70d4a0594748c1631d1f15dc2b889289d1b2b5456b87bb0e893a2e04783f3063d3a267448a4706ce28b2744c35f06ba28a2743ca890ee62a1a742c15502013a0e579862b15cd3a060a781769cff1ec40188e7d89421c1a73dc2a3054e066a73cc24b1c1a1d8273bce0d0ebd39d601f855f1ce71d9c4df824c9ce3158c2af84749cdf28f46ce8a309cdb0564057458f8ab2163a735c5630975330e3628cc29cbf397c734cb050ee62bf2733ce591516338c5444e65960a2c2c731c7bb0e8539860aa80fe9cbf2c1472d8afc9cbb1af43b986e49cb71afc3724e439c862bfc3b98af69cb3101c4374e5780761faa72ac5670fd6394e01d86989ca31b5c34bc2e510511a4e34b803d0d25393e40088070ebd39362d186d51051392e0ac80aa9c93126c2734e4782b202c2722c31f064a0b940e34e438eda1df457a41058116174409885a50209390614f80409c7f))) (q (q (ReplayFast.packedGroup 6 0x281c4de88df129e3c4433d867d05a201b443683a507560f3c1488fc6933b227456b406d8cf619f420488691f86235c483892109e20b4444e8ad71de60f3c6c283090752067c033806d04721754457852b0d961d0c5eb8cba8213042456846298f7e1fd22b9c40b03ff235c4d8868282130b442b981ff10de21ac20584090c5229745288a5b149a1654313889d14b2338c3e28fc313063264084462990de1024205886b1f120d844ce8acb15922afc4cc889d1e2227fc5038ac7126a26f43e28cab1f862d2c74786290d492676437899d1eee2b8a5e7cc07158d04262ca8109137626e44cb88e312ce16cc2fe845d0a2e13e20ffc6770cfa19ec5288ae5157e2b8c5ed8f111d963f240ff8a0708123f0c4de88d71e26241c44e816715c23a3c3564573979e3a4c2b98fcd14b915ce4378409081621ac312857306c23d545658ac913323c4444e89ff158e3b8c61289350f8a32ac5938b4b0a26149c2918bd71f963c745614fcb8f3621927aac86b1eaa3dde43784090816311c7e7457390d615cc7e54df1879e37c27a6c1671d1e1aaa2b9c86b0c7a3d54437840908163c442b94e93949e1a7c33d8e9306c23d345658ac91e223b2c4ff8a05126a27b4655889d158e2f1c7b1c8691f861fd42938b4a9e9b17cc5ed8ad89d272af456c867b0be63c447898fc303fd2f6e33d867d1f9e10245ed4bcf8be60b447a68fd110de102c2048bcf14ba296c5268365133201dc44e89ff140e296449a89bd1e620c2435283cd1d1d2f3e437840908160d845e78acb15922664788889d13fe281c5638935137a32ac7bb4bcf86c221bc204840b10d60b447e98b0d113a2c1c3e28fc311fa3a4c1e681a51dd22f3c49985991ec2253411883a9004603a2749c36100ee02cc74989bb132e24dc7b18fd7833e0c2a7e9c9991f9e281c4de8f409fa30b447e88a5d14b629341b2899900ee27fc5028bcd126a27b42dd8f3106120f3444e8a591fa62f1a7eac79b0e0d3f4e33d867d081221a47e18d8d1d1e2d2c495852505661fe27e8cfd1157932ae16883cf19553f462f98fd110da3d545edc07706c20b444cc89ff126a2f6c1854fd18cfa19ec2048ad91f9f01dc1b082d113323c444ff8bcd126a0c2c0cf8f6e9e9b3d345274fcd90d622743df8a589e9b3d347c4c86b1f123f2e565889d1bc13e264358f891eab2c3444e8f549f1321bc204840b1e223f242b9cecb140e26f42b94f4d957a3e242f98ad903ff0d8c7a681fe9f133f347e58f889f9b30747658ad89f972b647e4c36310722da47984f8993763f240138ad906c63e22788c3631e213f26204867b0cfa2b6c7e3c89d1b1a3f1c56b4ef39d1e3bca7e3ce8f12063bca7e2c3d310b2097c1d14ed38f8e3b4a7e1c40b08122c9a7e0c5470aa2132276fc2d71dbd3efe43784090816216c42b86a51e820f4c29089289f7b17847ca4fbb85ae101c59fc1d9167d3ec6294858a834f069c3c48b9c9bcf18ec6f34ca395be2bbc65183d105a2350c41b8f9393fe27f44a78bbf074a17dc4374ba795de2e9c5778ca307a236140cf82d106123ba45778f1f15be10242058397134a350c293863716962364593892713c219fc5ec8fb11f263bdc3c587c5184d3ec64a78fb09d5318ac56741119e821a9c6c681111d5130665718ca3174e30647cb4c698c5619dc6a18c6910dd3de67bc8abf15923ee63158fb6827b04f402680e89f6f328c6a14fb585260a241024fb3827e3e327d8c04700960ea44c8828f0e7d26a632388b913513ebe65183d105a2350c42c89ab1f5b04647d5cba7061126ae293864713563c440144f51806608e2797c2d113fe27f449a894f177e36141d1886d04d23d425d9c30d008e01f201ac98d0069282e505898d85a20f4479748f78be60b441e888f7142a283c49b894d177e0c241d2886f008e19f407488ff11da304c03e48f78be600d616883d11a86216431f8bb3141621bc5118a21144e23dc49b894f137a361418483a507462d2c46888b9033e011c7c6898d123e23bc0198035027a04d403e82390eda1aac05d80130af93cbe6ff8a15141e24dc4a68f2e9be737fc6208df2982719ec33e82d107a2282c50a8a0f126e25345df8309074a0e8c43680691825282e33d867d05a20f446a188590c7e2ecc5a588d9164e2784505886d1446288449b894f1f1a0e92505c2d107a21f4414887c707461e2c4a8893714152ece1688bb29d933b2403e4fa995920d8c7d3c83705a20f444ff89fd17da24d44a78bbf1a8637fc1d2886f0c7e19f47c64eed8c7e3bb205bc40908160b441e88fa7107227fc4fe8a0717da24d44a78bbf11f2350c6ff88591b0a0c2431f826900d202dc5a588b911a223644358b271202247c4f088d30f8a03a43c583a9034608e27d3c3d1107227fc4fe8a0717da24d45df89bd1a8637fc42c8d850c7e09a47d2cb4b1f1e2c9a7d1c6cf0e0d3e863e48b009e53069418644f38812102c16883d10cf621a44708b2711662d2c79484f30ef21b2c3a14f9f8bc628d27c7c67b1e82151c31f8f5f9d6e1aaa39fc73f04711a86204840b11ae2c9c4808f8e816f1024203840b05a219ec35088d7164e240447a8b4b04be0ea40748f5f016d3e3e6a1863f07a221646ff840b05a22d2c0d2825f04ca0ea407480511f1e27c2504ca091f333e6450a4f9d893e1c22504ca091f3330747cc4f9b9592) (ReplayFast.packedGroup 6 0x128a118cc69046221bc1b082d11be631a4609423186c20b446f983d11446288449b8bed129e07f45d18ee91a8621641d283a3158e067c31f876d11b23e344938f5083fb0d8464a4111914604440fe8939157a19dc56b82d107a2350c50a8937141e25344cb867b0812102c7e188e111fa3e0c038807901d20ea448382311ec222cc471845d0b65241e6a1840b00f219ec20488d7120e28644de8ef2927318ec55e447998820c220fec2d106c237cc33b83d103fa350c50a8a17141e24dc4ec894d17460c24774847883fb0b441b08df310d219ec31f863b0d3e24e4563411194163b8c71c8a19137a283c5df886b142a24dc204840b03fa2e9c088863b1bc107f671c8a19137a283c5df886b05a20f4450a893712fa265c7878bcf1e6e009403c830d03fa067c0d48f4d1e163d047e14f0b932e25ac7b088e31e1616e27a6cfc10b6a3d847e14f378812102c7c78f2f9aa61a9a787c6411e1d3b8e71c8a19137a283c5df8a15126e3ba41e882d1126e0c24771886b0812102c0888f0f8c7e18ec76787c5158d38e6204840b07a2350c6ff88590c7e18ec56387851d9e22e43e2890710d6289c4de8f4c94170f441688361141628545078937177e0c2443580771bc1282e16883611be610241e88d4310b218fc31d862b158e1db43c28ecf11b21f14493886b1446288449b894f13a32e8c7d98f0e8d43168474e44f38fa612c44e88c4683f7127c2e9403580da2cc401a8e9d1146168427986a115ae19ec33e867707a20b440fd8d43142a283c49b894d177e0e941d1886d0f8e1ef401c88d7124e240450580e90046042c11c819f0619282e0008047174e08e20fdcf9f07a20b44312869f0ba2019c3df886d1446289449b89ed06120c340fd87fa8d433e7c2d0840710d23cdc56b86a11a86285450b89c513da282c3b4876d0efa16845408ad515a620b4367882905da0bac0078e39141a2d1a505cf9f0fea15e45408aab105a277468b8ad2924b0ac43c287f68ff31e0c3fa46a18d3e190431f88690cf63f0c76787f90d4113ce33e867711460f4416883611be62b5c2798a0b142a283c49b894d06122e8c77483a5074601a40cf80e9120224945df886d0f8e1ef411c44f386c20b446f983d11e5e350c50a8a17141e24dc4ec894d06122e8c7748069033e19dc2794f2f90d20b441b08df30cf618fc34f89399f863b3c79787f985621e1449c89ed0ff111e6034819f09e500d6598803508f2301c0368e0591462b5a23cca2117da38f46a141f79a863494352403580da228c59883d10b4211e47d38a231442289449b8cfd17da27b46a18dff10b2189431f8fa907a221643c28d430c7e18946ff85a10be616ac1688e05006a3e7c2e88067061a07dc0fd87bf0e2a1c443fd86c70ae215e446a8977096538161e888590f0a16846a186251bfe0b4420584091f3e1744747806706120c340fd8e049f530b4451e85e30ba2019c5d38309061a23640fb81a913c2330c3c54fa790d6228c7cbc7bf15ad3c3e1d4819f04711a86312863f0ba2019c5d38b4a88f317cc03688a30b562cc41e882d106c237cc23c8a23144224dc5f6894f17463ba46a1803510b2067c31f840b08123e3446883a9123e08e43b68ad688f301b459888a30be621ac3df886b1cb221bc16883611be60f44545882d06f23e9c55a80130d4224dc4be8ba306123f040cf80691f8622bc79784791e1d1a864a88a151f2e24e449988c112fe3f043504fa78bbe27743df83d105a22bdc6238bcb1f861e1c3c48b4a8c5315e43144f799e1a2a3a7b4c5790ff53cbe1b08cab1dd22d2a0b1c16312513ca64b984b2997732ec3fb4ca39cc218825d3c2d1079a3ca2598c99d00d928262ef8f94933b226456d498d933a186a05bc7930e0101b656c806d016e294c1b18a090be626345608b311ed2102c2048f7c94132e9c651498d8b560d8c2f98fae816f02dc47bc363149d02de5ea806d11ee02dc7dc8a50816f17cc05b886f179219f441b898d07a227fc5f68d4310b218fc79748f780da306447b8a0918d23ea260cc63b1f6d28265048f7891ef01b47ef867711ee30647d348f7941226342d58a0911ed3f7e4378a091f7230627eec70713661d927edc4930e693f662d482ed10513f263168fc880db01b47e9cb3d15b101b60368ad09fa315d43b787f49f9f0bac7e6c6d710512db61758b6c9f9303842ff4fc78bfe14643024f898f922c0a036c06d15b526760aa862080db01b44ce4f778d56147c353499d980e26727b1c1e906913d5608f805501213b8e437840908160b441e789b102220c22036c06d15b137c608f85d480db2b6c0368a4e821315e43fa87fb04ca0aca036c06d06ca20e44ff867702123c446f8886d1dc622743df8ae09dc7253c33982d10ca6322406e83ab074a0f2c43282910ce6194c2d0861b191219ec33e8b27113a248456b87bd15aa08e42868b3902f23a4e079800e9be33c441b2883913fe24d450289ed1d3a0d94655865310d219ec7e1889d16962b5c289857717ae32ec3fa4bdb96722192036c10915b601b474e8a4f06c63b2c4ff8935136228144f6894f1e2219cc3128c8901ba1a7c33d867d0b560b445ed886d07560a4459388eb1242227456b87bd047200040cf807d06152f6e7b1899c93630b446f8406d9d3a2b6c2d086730ca6322430d80dd149e0d8c76589ff126a)) (q (ReplayFast.packedGroup 6 0x42f60a88100a177165485cc63118d942de2298811115142d61a4834d084202aa859c1eb069142c635e8710a15f1b1c856c6c9116542ae30d90a98ace1d7a853c7e10d1e221a09dc139027621ba852c801110d428e1bb80aaa1430a940f5509f854e07aa84ec2d5132137ae35d8deaa13731c44f55099828e318a84bc62510ad42560b786b89fab1b3c7ea509385b616644c850918d7a1b92847c47b168542362428c9f102a16da845c3eb06454226318885aa10f165431885b4a10b10bc1e04cb3859e32ca841c2490791420648881aea0ff153c387507d849210bc1e4507b849e0f1a83cc47f116541de4378bc903fd41d64578ff0a0e71f3c6c650718a8e15ea0a2c40f06620514437506f8a46215a836c04701cd32561eb8c94a0d7103c04e8330a0d30a9c0f850679a7a330a832c5a10ba9418e33b886f0bfe1004830c0dd078525661ee88b912b1417e06b816d01614176321885688730c8421c8322a0b70d6460c50598a9a415e22c84f6a0ab18ec6b25053917225641ed50518d22186a05cc01901712fee0ec835d17f620da827c41d209b0f941e0504b87be0f025f4c7bb0d8a2fa26fac40b1be941261b28b68a08f37643fd50458f8a19ec435504387a22842820c1e7083e0d1a81fc8bd10b140f6803869f19c540ee2068df910d940e612487608dbb2fb436e8856a06f16b44c846dd979a264436e85b2a06b15f40b286aca0670d8c0d486bf19b540c60d48cdaa05f056c0aa83c4a05b3c1c48681aca0571b0436188aa927724ec2dd502983b20802813c7bf1b512a6654c8308988331046825025890e11fc5a150238c76216a810c9f1141d407e2af86209c5f09f4717501d8356335a80dc79f0f3a00c280cc08d063d405e2378557097540561fd83fd00613b862ca8ee0a02703d4310501188ca12ea807ca15138a1b92806c9cd0e21402e1e182710791345e16786bd1a2e07644e08ba1127e1c441999009865e050c4b050078fea2eec41b500582921ae2801c28d030208da800c1c10e053f8635d88231fc21b927ffcc2513d13ff621683c09ff7145c2444ff9838236263cf879d063a0c8409580309683068c5a04d6387ae272e3c48858897f1b0c169899089071df435e87bf097e21b443581471396120c3878d891ac6273467e8523184a2fb44f58b9d10b21fd408d826711a2151c6c644838f7e12fc43689cb10d61af43be848313d627a44e28bed173a1b9442b88591fef148c08d82671fe938861b9834889071efc25f886b0a9e120c43689cb028e1af43be87f51b1a239c4c589791c421b945ac8a1710ae147c34f857a9c43153c634c457096512fe3df86bd0efa288c5108a25138a33f45f689ed173a1b9461b8c6910ae21643fb82670a460a1c08d88b089071efc35e877d090621ac5118a25138a27b471086e4890712fc3df86bd0efa27ac4f489e7138a2fb45df8b9d0dca215c42c886d04ce120c08d89cb1feb2d2c7f844bf8f7e1af43be87f50fee15d425f86e513822d645df8a1710da215c42c89cb1fe2046c1318b4a93971efc3be8293051230dc4e587f69fe70e0c62e4ff18a9e3fbe0a38b269fdb0cc414983329fd717442e9812f17f12e467458b9096931b145a44fe98df61bf429e4e73904a39ca7f3c67f188d3f9678888a70e813f8e32f865b00613f8623b85ce9fbf19fc4354fc793e62f627e0c5950bfd3e367e38ece9efb014c0484f7b80ce3eaa79bc89b15b53c7e15a82009e2304445274b6980ee26645b483089d9705f412d8238979f3e3450b49ab82fe06ba088c741114a044239dc9c5173917de08789a8833f18c455e41119e6e1d045e7873b15b20f441688363106e27fc4fe8bed126a253c5df8d4310b233241838f850f061db40cf8c1b13620b441e888d10222247c2fb8f7a8e770f44168869d160e0d8c78f8ecb1e2227fc4fe8bed126a253c5df8d4310b226c429388d913c21e2c4d583a30e7621b24d5c9ff17da350c1e888590a4e24d41b189b108161024767867f1efa26aa7dcc6350c6e3b3a7dbca0f12a617f27d9c90b1435206e4e3881a9f5f133c23284a49f53168432485d09aab06a46aa4f8f995e31246714f8d93da1fd27c2c4091f071f1c4364bf38f562fca7b1c7bd10d92f3e56b8bcf15b13d462bd8029131d2f3e1b18bce9e9b0d8c5ec4f378e823c3e44f8ada9e1701dc2db4ef38bb219242d08f949dd301a47b54ee3999238e4468863f0f06215a71cc6411be70f5442d4d2585d63d8a0b1c5791a0a3bb4355864102c533261e98c958f0a2162634cc370efa33245ce4c419a4a215a101c2050406098415a4c138ef621623a0c74114d1302636481d30e212f3e41c8c0913f92ece2338ba78a561292598c61d14173d542ea49dd9eae20a24e8c6a502761ab24a6c5770a4a1fd2483c5950b651d0601a8adc8e7f011404f42918b42194c2e84185830a1cfa118c5e713b9044646c892707a20b444e84035806a2b42036cbed128100d65278b3100da00d408888a318d20f4411889070cfa19ec55e863b1a86283c5df886d05a2283c4a683a305220e9450a89370072235c593892712021d042cc8f6101d2067c7c2490787a20b444378a23144224dc5f6894f1a8637fc42c83a507463f1431f863b1bce1da411788d5158e23b43b6877d158a2b0c3678b470eca141422e819d1765117638187070e3e) (ReplayFast.packedGroup 6 0x187273dc1b51cf5496e177800ea4b3002c055522582a24892404c8090d71495e3b68a70a4ab03d41e352539f1e29c2907c729241d49461af8a60a49f056c91a524d886a10cc0204d9785ae365a925c6c50e854926801891f11a141b630185fd028241b2923c427248b1094020524382ae0192920c3931c3d3ec62aa8fb0a47f1d6c311523d83ce321291dc22f0e8948e66978c9aa46f1f2453852358d0e0102919c52d0a2148c65508a9d1492345c53d522f953a06a45244e3f9c7e291a916c6230c36048c07f522b88da12ea914c02b0ce1489e550877d1539489602d80fea4471af464850e5a1ca29ca6f3cde7158218c456f5221848a0f0290fc5330ce148762aa85290b19486e64586230c36048c29b86709eff3dfc691521983ce0d2290bc2a90fd1485625d921389d613b429884a8a423006c116520f803608aa906c2a7008144963b9877d15aa1f5c56b501d9bce215a231c81508c53f9617a8fe4822307cc0884f1190ce3c4201ac2f500691f9e36a91248fcb1ddc80e466d8fca00fc3f346698cd200b43364fe583e63f92649c6bd1925044643381109e230bd4788403590ce00d2892c4fb224940c61b190309b2b11ac6ca511d8d7e447273ac5671ce9333e3628ccea22f1b5c88b504186ea41027fdc4591ff53ff61748ffc830b097c0c24ed98da23b627acc29f1eb144c63799130a19f062c867520b89d6155c277520980b642fa903c08100c9481631d8bf0a40720bc4145201942a216a8ffc82d23fb0dfc11851fb833a47e641e83cb13fe24d46c251f7893e17528e0c36d238147d62038e9aa3e700240dd8d9aa3e3267c59351efa26a289a8f6c2ef105147ae71c8ecea3d319dc31586a4a3cf15e480351e580d20c2a8c2cf832309478e84d87f4a3c30c5441451df905e0ba42168348a3bb002404851db902a16d28ecc00b01fd475e5a58feea3ab18ec6964a9987a22a628e9c07706ae0c228e8c4990ba9473e04691cd870e0c828e5c625191947261e88858a38f07048e2c3810639470e1338263040144de35e9136a383108c1a451bf8316071a8dec3eb10c92ea65d484e6a377178427351b98bc217428dbc24b0ec137be5e68c251bdd46d60f28348a3670e1c2f0808d1c3d345e3be8d16926324c415951b18012064c0c48d9a9bdf37bc2d951af859e0cca8d6c485235718ec64851a98d8605ec37351a7884632128d2c6bf0ed633728d1c3e510c946868ce8d8ca33f19ec623519d8faa21b414990b0a33715c43e2900693970f4c4e5519988ee1b928cbc19d19b9270e41a89c313fd25be4b7892ea1af435c41a5195801602428c9c5270a421ab28c8c2e11c41463e3b986bf196a1b9c8c6c3cb033a0c728c5c189038d46263c088d0939f273c38851879086173a0e5c22d045606240e551858f8e1fea8c1c1f104452d863b48b609a6b177469a5181859e0c228bfc0fd191145f631b86351695365624c8d94a2f7002407f51798c8a216a8bbc643090216ca8bac0db01b2014c04a4ebb86963aec1a351738e021c1c10e8734a2e31b74245516f8b4e20a28b6c7c7081a21b25adc5a916b545ae0dd8322a2d31f54436516788ee1c028b2ca231442265c5f685b310ae31be23b8c6ea2c71df48a051618a8a154c3fa515f8a1a186a8aec6bd193d456e2348828a2b31b143a24c338f7e30ca628c32100a6366a5b4c36516d201dc628515780b618728aac4710975454e21e8864a2a30d4410b834aa29f20d45b586e8a29b1124111514b81fa0f1a4cac9950b6945263b986e6a28f209440e83750695451604085f099231df464851438c7630fe3b68c3ea28318c442b513f88d612a289ec0fd0c4144ee6ce863b13d22fb46a651398af212143fa8fff0dc944de31d8c92a26b26f4682513388d612925e5c355179544c623590dca25f017c02e88289faf0b4c7eb512d871a0362895c0db01b2014c0585129811a1742893c4ed202213ba48bc039122e0782892c79d092e1d7c2b28474a247105c890811f166944861b6831ea23f0fac6dc511d8ed61d0a5d3cb1f174d446e53d8aa71af62a7a860d0c1069944660058092a22f092c3b2510f86420c74095910ea22b0b8c18e911387ce0fa4018511185ca1b4c190831d0e061c140958539221f09fc018510d85de442e178800ea21309241e082a90ec13e0e1448f82a20f215c42d878307aa2342882c82107860f2409782710061440e00e84e8a203239451350ff8da61c1a87ec5a921f7169c0074f018a7604bc018459b8b363c0287cc2e3203143de08e8100a1eb175437f832299831e1c66050f382d200c2878ceed0d4a1a9c2b68113125143be36886d3001d43b601489e30f1543ae41b8b6b195d407e2d0901f191143a631e86a6a16b209c40f90b4a02f13bc80b84eaa1cf04ac04850e58f7629c2666cccd152d438e26d8c8280b30c8402c8d9aa1c329b45428be315dd437e09781230789345e1aa8d169bb72fb44c888571bfe116c31f863b1bb5437629c84a4a1b720d44f989fea1b3178404850d793fe30948484045808a22aa86ac52b0a1d434e09080fea1a3095414050cf84de093260dc401183543362428c6ca19704a40bb50c9824604025f1c359059e2f8a7f7c5451fdd431e2208c029683121c23f8b408517075c1458710a18b068c169830aa1870dd41a350c1a1420d2a85fc1510155)))) (q (q (ReplayFast.packedGroup 6 0x24a22ded0bf13fe259c4fe8bbf0b7e2b4c2fa868d15ba1e941e58a0516ca2fb42d285a3001e209c41185bd020e0fbc0908adb0792216442d824b03161da42938ad50e061dec38e8b4b149e1f246618ccf1e0621ac0eb8ff08b7b42fc4ff893512ce27f45df85bf15a617d434687a5079616845678bed0f2a16942d1800f104e207c44983c9113604047428adb02a2052442d86250c562b442de819d031206ec1a88a691a422a022dec8231712203c2de4893904639f23d2cadd0b4a168c00785a1104e208c3d28893078239f60c5823f1cfd224e20088931c670f1c0a981008f4b2b743d2840110de229c3504dd788320102449c24b11173c0c56a47a58b422b3c2d285a3001e209c1e083c3048a092c0c5812301da047456a80410f4a2b6c4458ad1112638ca3d2c7a51bad38ce2c185bc912719cc66c45bd90461ae42de8707100e1c12445c8270b2618ac831468d8bea16fc56990bf13fe259c2d285a3001e16845678827103e164c73e8893254200c420e83c10786091406e80ed1116010456d87dd110e19cc3468e330bfd371e413808f0645224e20e83cb0b7e2b4c2fa8e7d217e28145b289ff17da16942d185a1159e209c40f88231b8e0fbc56d885b0c56224a6e3c00f0f6200c494f81b904e22b540cd83c9039e3a143628dc70e2139f62d285a3001e1684413881f104600b40178e7f033a06240c581bb1e6e29a41e58be3150210b41a890bd079117d62df8ad3217e27fc5f685a50b46003c2d08827103e17d473e8adb1e1e1da442c83cb25424a8c016879d1e6e091420e83c302023a1401e92a58fd2221a951c7b504964492950c02b047e3cde1e083c708620402787c81f104e16842d285a3001e42fc4ff85bf15a617d478788230e0e1c0c24f84a11e6d4a7e1258761222e1f842874f379066209c40f8593083a1cd45c78a691e6e4a761f190c987c200c279bc3c11ba2092c6428ad515020b3c4f94f0f833a06240c581bb14d210741e083c907960f8c0808be302a20d445404e7d911a17d26ebc8230e0e12842e08b5390ca20261f7874787da00c22facad7217e27f45df89ff11be2fb42d08acf15ba202456a8ce30f7a1a844368b53045e3c3c6a6876d0bea1d1a60dc82300622fcc73e4b538802209c1e083cb1bd23c3a404cadd0b422b5c85f89fd177e16942d188271046306c007824b07820f2494e891c8b7f42fc4fe8bbf140a27b44ff88df072e16942d1800f02f2168456788270db63cdc6eb8add0b7e2b5c40490c915aa2d4c3dc886d08020f2494ec1210202468601e8e56a1931afc3b58ce30f7a1d14340867f0fee0a14593892104b12d4e4118b830ec22d4c13f852f0f6d202656b8add104e306c1e045bf9bae2b742d08acf1e6e42fc4fe8bbf140a2d944ff88df17da1694413882311362b6c82783cb21920f1c1e081530802040487b886d179221bc08387b90ce61a8434085bf15aa1afc3b98c9b0fa218d42fa8d8d0e92097446845bf90461d842df8808a09f32d442c885b15aa1da43c487870c6e1d8446887b910da21ac0a3867f2341226e56e85a1159e16942d1800f104e208c44d8ad11d3a2f9c43584010f723a5476d4dd79e6e209c6eb904f15b5375e79b90bf13fe2fb42d088271bae2b5c3be88590796449620e83c09baf209c94e87dd0fbe449402088590862375a94ecacf10464a7c56a87610ed24a7294fc773253b3734449c89315a13cde85f89ff17da16942d1800f0b422b3c117824b15aa3cdc56e929d15b61dcc6e68ad111262b543b986bf13fe237c746529d9e6e2b742d285a3001e092c56a822f217e27fc46f888b15ae2e0479b8add0b4a168c007824b15aa222c94dc7bb15ad3cde2d285a3001e092c56a90bf13fa2efc4ff88df0f92219c2d285a3001e092c56a86bf045e2e043a2886b15ae1dcc79b86a0a17f20dc3cad0bf15020d643ca8a68a17f0d4c2d285a3001e209c40f90bf14d20d8c52781e521f142fe1a985a50b46003c413881f217e43e620b8348a17f0d4c0c48c5c8f2b0d4c1af8a3507be43e22dfc5a50b46003c12585a1159e16fc413881f0b26208c3ca899b217e177456850bf8d7a20d44ff8a0513fa26445b28bbf216221b40e7832b08022a041e490bf06a11e5635e87b90f7e1d8456b87690f2a2b6c41a8cdd13fe06745f6899110b20f2c17d832314d14a664a78d7ca52f08fc1e052958ace0102949c35306423a7a948c7db00814a3e04091b8a51b2bbc3138ae2a51709ac82950c9878e0f040a990c8a513165c2cc8b2aa50f06ac5ce826b060d4a1632a865100614a0e41385a30b4a0c840d9800ea503023409381292032209c2e851498d7e452293fc27d064549f6347927b8d22010293cc1c120021c1429c910ea4ef07645425275903a207c717527397224062938c27f04fa0c92722c08907063912937cb390ec138562d3803116aa140430d4c2b824648924e4c42f07820a8c443493d82b638522b6c4b10ada1322462c35503b21af40d486e9138227245d0893f118a24f48588713065e0ccc1458201060e0c2c2a8814304c6045c6c68c2aa4db1af48a7526b8ba217542ec84a4a4d321c467f90b0a4cf194431052658eca1d7c151824ca4c71d7c931876291032074440875ea4c71b5c150824c9c5f127c7ca87010e0a38dc7175261801a1424127525f8a0a00c4327925d81de) (q (ReplayFast.packedGroup 6 0x135c29884a2a5db1fdc3fa885910ae15d408d826313514bae28f89a8a5d3148494552e78a761d7a972c0310a0a39da971d11324a94b860ab815107914b7e0a8805b01614b76016802f07fd4b6e5d890b0a2bf169c8af52d98806101459352d783820e0419252d585ca0bbc53c92d387a22a9a968c1d70f9a1c4278fc1d31e3d3dfe3628f7ea59f1df466e508b85c6422a966c5a1203e362c31052cb9e6e0c8a7bdcf7b0ba94b262ca8acea58f123c274852908e9371e0188b931b8d4b1601d803d0fd14b0e16f89f0a58320941904c6f93da25fc3fa8c6f098d4afe0de8324a57b232c00a52bb991613a295cc15505d20f2449e8271049d3ece1e891c91f660e9295bc2eb001d4ad61e88de8a567007c11152b183ce0d42957c1a311554ab62e98e3701214aae0f38346a553175406185cea54f0afc11152a3814e0d1a950c41707852dee2b3815b16f54a7e2ad84e6a4bf10848fdc41f008147e648888d4a2fb143493250db85c20dbc90c50bf806212842e750bd9b36024c01581c6a0e709d4165504f8bba3f8c2e84fe983760c827efc321063e27e47f48b929f93070c88787069f7310b44434f938d16497a7c6c193031a089a79bc2e71e1f0b940074edd8ec61d7c0cc824c9d5f1f448394e8586ee30026e3c089063d180e31886029023204440382809a4316543138c969837306c30e4ccd8b42322460dc61b01ea2d0e282803092170fb470348bfa16a079400743a787560e9c16e82df07aa0f4c5a14893836a1c123d2c7c9117e330a385c1b3063917165408ccd149d170e6828aaa8b7b06ec38341058b422b3c2de8a97020a2b6c2e18add106a1c2c44985c51502100460d8dc7121629a2385c83513fa2efc5028b6513fe2fb43d28ad70b862b740828adb0b7a2a5c2d285a3001e1684567882710461c2c0c881891a42101c54081e5149e3f94534836d063a3a2c1e583f1209e39fc5694d218b422b3c2e18add106a27f45df87a51d0a2b5a385c83513fa24fc5df89ff0b862b742de8a97104e207c2c98d2118362a0416b8407065e1c2c4c84c1b906a27f45df87a515ae170c56e85a1159e16f454b8827103e306c2008e8597ce39f64538ad09b8f27fc5f683d105a23e4c6a14c1b98362b72690cadd10da2ccc2008a8118370d24642836d1633293c7f28a689437288c51088df11c60e7e1cf87449217224c54083530b4a168c0078827031207941908a4f011a0d9c51a45c591262a041a985a50b46003c413881f0b891e962e18add020a2b6c2de8a970b422b3c46d87a5106d236e4ff89fd17da2efc7c288db12161f147ef490b881633247dc8d8d220d236e4fe8bbf1f0a27fc5f68cc910de2f243408d8d164e45f488347a58fde170c56e810515b6168456785bd152e16942d1800f104e207c411835311262a043d283490802108420f80410a7e236c53483d105a23c4448583a3045e2c640cd490b929e242c5108a1b1f0a21bc664885b0d0218d431b8928963306d444d48db904e169485a85c315ba041456d85a3001e023419081bb1137120c56947a591262a041a985c315ba16f454b85a50b46003c413818903ca293c78883670f4a29a22e1c5a50b46003c413881f0b86285460e883706a6224c54084230b8b0d241a581e5149e0d8c1b38a69146a023419c45c38b8a225456b88930b862a02449c3530b4a168c007882706b20d7c1ae8a69146a293c0468b188b8b171439dc89515ad17160828adb0b422b3c2de8a970b4a168c00788271046225c568862b177237346a18d3f07961da45348ad303761c1c2e283228b87041456d85a1159e16f42d285a3001e170c6e6889715a1170e54b88270efa2b4c44b8ad10c562ee46a183cb14d20db40dd831c8b83091c02041058b422b3c413889d15ae1cec08283f51b8e0c8c2e18865111a227c59c8add15a23b7456a41058e76227456b85c115a616842de8a970b4a168c0078827103e164c4118a6905a2224c1a9836506c60d6451a8a4f150236640f28c85069a066c211822f15ba226c56a82411b3e111422386630446219406381051671226e35f87bd11b627645c048938b7a2a5c2e08ad30b263abc534473b912616f454b85a50b46003c39d86630cba06c444687408e77224c534819d113a2b5c2d08acf0b7a2a5c2c9873b113621943b4889f111a2b4474e8add233620dc4ff89fd126a259c5df8d851f922f9c1e6839d1f19226e8fd8a688e77224c53485a50b46003c0c4819d0b822b4c2d08acf104e207c1b18359149e2a04642843d08462b7420088650ed2227c5688be70e76288a449c19d0b4a168c00785a1104e06dc0d98663149e22341fa8add113e219474e889306a60d9c80c8a3491271da42e08ad30b7a2a5c413883719b627f435f8bbf15aa396459c8a8106da3a2a3d2c321011a28d22e0c5bd152e16942d1800f0b8206ec53481b5149e0d8c0ce81b90cc6164c3d291f910c91e960dd8a6905a206d452783630f361e567e38ad48b8316f454b85930bea29a416887950b821e6c86d8ad48b83208c43285c10e0d1e561fc83f718351a360f287348beb17d41fd83fd183517d641383231b8e170c2dfcbf310c916f62d08acf104642fc4ff89fd17da259c5df85bf15a617d43468add0f4a0f2c2de8401075e21b45e4886f11361ee43408adb10b2216c3b485270c6e1d8456a877b0fa2) (ReplayFast.packedGroup 6 0x1c8438c9369063a4d8a9b4cadb08020f2c99e8add10de28849b3cbed1bd22b529aec7a515894d561d78ce7007a00fc9a5843705d61bf4369935526ba1a1c2b3875f26b21c8c24e936126c54d965eb8864a6c71d0454b536197264d7e1b6831ca6b30bac00684a30d1a4d629aec03d001a002430f80ff005a048408e84a309b6136435c886511514d660cd802f04a14d5601e83af007e4d2c21b82eb19ce1bf4369800d001211dc38d889d094600b401780ff0c3e188433986870ace164c97292f704a2066c0e787a515a94d2e67386fd0da60ebc01f803d001a002434793330c3603fc413802d0056128c26784d90e4615a43f082510336108c0f74ce7875e00f40068009080211dc2548c8b094e00b401780ff2666339c392861f0ce61a1c2b392631daa226456d8e4315ba21bc5118a21138a2fb49a3c6e510ae4c3e9878ac299cf0ebc01e8c8b00120034254802d01fe00bc23b8ce70c3e188434385670b26498c8a99330a6671a3c30f4ce7895200bc0168c8b080211dc9a3861f0c4219cc34385671046164c972889d26964bda21fc67326990ebe01f82ef087e0ebc80f85a1077a339c36986fd0e3a4cca673c3af0b4210fc006840108ee339c39284a50a56445c9a3861b0ce64d640ce8add26aa3b544e2935b8dd22b4a9acc5a10c3619cc88b8727203e0ec4432839708024d5e20b8db5118a2b749a99355944621ba9a9c9c515a64d4676a934f8dd2397453881a914ad339e1d7901f076221942008477083a339c339855f222e4d36978934b9d4a312299ccb0115f23974586533587064062673c43f075e407c1d8841d01ea0ef42d0861b09fa339a997c7732061339e01882ef082e0b1c4188ce7050131265808af9161a3c0c6248e5ca5e32c3c588883516d6397a7d0ced110d9273e76a934b1da2453c7d043af887e00341d787250e32129a1d7c43f08ee0ebc36989cf25e219cc343889d05de100420b88311052164c97b8adb10de288c4cb8c1d106a2b2457793018c7616ca97bcb0f16222b349978af2a5e310fc1d7800d0e36128c295871d0dfa1b4c177803f0c3e0ef497849cf8e361a3c3ee92f6875f10fc177800d08ee12a464584a7005a00bc88b87292672208c9a389cf0c2a0ebc0e6818b07be0f1a1d7c67305de0e5c01f800908020ebc4329269082e4cd21d7c2ef075e4bc60cd841703dd273e006843f19164d1c23b84a9005a129c39493391046445c76a84012602187c97883bd07621ee44e7819d268a4d2e4368a23138a30743749349906a2be24e7ced505de002420092690336073c4e79317a62e2c429a3c68f0fba4bc299cd1170c42186c1d886730d1e4ce29a2cb0f229e2bf299cc2ef072e00242008865082e4cd44188ce724d14cd676a88c5262e21bc51189c5183a20d45808e5d15f14c9e414819b068220c298bcb0f14be2bf4734903114f149a61918ff3012510fe177803f262e4c9c80f85a1077a10fc36986fd0e424ce4414443f85de4c5c99385a1203e0ec443280f5077a10741cb8009080211dc99a86730abe1a1c88b934109b6137c395849b0ba200c421f819d031e06dc414882d118a49a47218443180e288c4e286eb15ea295454381d90f494d069a08adaa6870e2438553419daa390c56b8fff180e4cee51189c50dca2b4a7ffcaf315762c1472f8fff1b394cd61779317264e168480f83b110ca03d41de841d072e0034004861b09fa129401884db09be1cac2e8843f031e06dc414882d1a2d231657d8a5d151e29dc16788c4a4d32c2c57f8a5915ee2a2c3e481d924d1345e56b8adb1136110e52f8afd14f2345c548443f807a0a0421f8443082e36d48958090a64f4c5c20e82ef007e00342008477266a1b4c38f86fd0e42128c993852b0ce61a1c88b933b0b264cc443283af0336073c56b8add0f7e21c45118cfd267f330c56a533d96161e9457f4e6f9cde28ea99dc2ef0c4220a41de9339905a4cde0f7819aa66b4c5c20e800d08ee12a464584a70a62445c267872b2652267476a867326693b5635e8ed4a66b390c200841715ba21bc51189c519fa1b9457a8a551af62a1a999c19b03de0d04414532d96221e94581532b980e2b7298bd3170dfa4cac80f849f09420ef41d880f500620a041618734a6574c5c37e86d3083a0bbc23b932d0abe1a1c88b91a32662164c414932b0c414cb698b86fd0da6107423b9301264e136c26784d92652142c9968593264a4cc68a18adaa65f18ec636532d85de20a430e932b90620ef41a0819aa653445c3368568a64f107400684a325ee14ac88b866ca64b111c35c5317a62e407c1d880f5077a1cb424d80310e5e06c4991c2c305014c8641a931f93fe27f46128bbf180e397a98ecb0b15fe2bdc35f886f18921b9298dc9c116b22efc502883516023d8c587531788ee322c98b531983ca066a98bd11726214c56414841710614c4e4188828a6234c34981530f8c762ba2986cb59140a4bca985c31d06460e1c04953098d7e453a983cb0916222c0c7c78afaa60b2b0c5668ac51f1e2b1a981cad315ae32bc56a514395a22af456b914315a94c0697f84fd16a54bfe30f83b110c94bf653e8a8b1512367454252fb8c76323a97cc2cf167d2fa61678be8a5ef0034251852b0a6212dc2b452f593fe4bce41a8ad8a5e3186c2d084a9094e14c42678568a5df1a2c0a686b889af))) (q (q (ReplayFast.packedGroup 6 0x31229ecc5a127b2187a9eeca9106b229e29edc35326414f669dc85d0a7af0db44fc53d3a74216849e94ca39fbe287c2008477194619cc451934ca7ab176c9e9c5d127a34ee496653cf943e4f362d0803f1b16186a9dbc4db0e594dfe02d80aaa0671d0454f8a9d154a2a8c5248a630ee640ca7efca1f259a054c7ef92458d1e49129abc387063d3f7e50f8ca3a59a054c9dc85a10c3614ac2338ca2943f287c8d18fdea67307241404fdfa672287c6458ce7075e100423b8fdf279e4d5c9e68673276e0104343937f1cd14ede9e782e9105a4f442d393b6a7a31b649d88d75905a35d29abc3af143e4ce49e78fdf072e322c20084770e4a1c9c25384ab0b4e00bc30d81c70ce64d5a9e7cfdf080211dc21f93cd99162d6c87d861a96d72dac72e53cb83b22d2299cc419143d4c869c693a310de288c60e8837267120fe41f8828943f322c1d784772642287c7ef90fd0c3619cc44e8899277b10049de53c785c231ea7efcc8b19ce4f1250fcc8b19ce4e6c2008477278e10dc9e58a1f2772010487e861b0d0e10fc1bc87250e562b6c9c182e11fbd4f2e64593c9a1fa18829e3cc8b278b01049e1c68f21fa186a8d6cafd159a2c1455d8b1116162bcc35f91aca78311dc21f5321a2a64c829dfd0d310c94ef676a8b4da77621bc51189c5183a20d457c8b01169a2c1a9ddcb0f18f24ed657e8b05195e2c2a990c03b19160ebc87e8621143e186c339840108ee4ed4212841f26424dfe395937ea643100423b9320a73f2c3c9cf8a78a773015499353218ce64c1c6248ea50ce64c8458553b788d620a29a3cad9106a27fc6129346a76b00ec01f887d2767229c34c53b18b52003a734ced51cd221bc5118a21138a4d1e5f693ad1c864d1a9d7cadb09062b5a9d6cafb16062d3458453ab9c862162734cafd159a2aec5888e69226e2bca9d4c483160d4e9e97893a5967a3e5a9d1ce5f1621287e25384ab0016287a9cdc4d90a6212aa4e7c19d229d21de2678465094d0ebe43b83af139e4e846eb5389836e0a0243bc3af139e4e8402082a105524e6c36986fd0ec24e246c592cd10ee03740908865109230c402082a10da6066c17282cd2745316641a89ff13fa253c5df886f154e316453c53a388024d2a9d0c15b02a632229cfcafd160a2c2c548835921d54e262d0800927124b3297fce4325fe2bea375ce430dd64e7642c8a9d07a229ba9cdd39b0dae4e5a9cdc03b139e16840068009259a03fc993802d19474dec25249cf875e003465189cf0da61bf497b939b008203ec0ad861f1b16141412584a30ec21c6c3f5539b85de0a949c8c24503354bde21784310081273e65183af001a11dc64584a725ee273a9bfced525de4e3c4378a23138a1b9472192ff96061dac58452f782b6375a4e7d11705de100497f861f0c3603ec1de8823008230c42178429033606744e7872b0e4a4bbc76a938f0dd24bdc4e0937f16054e3e52a8af5150e4e2e7818cff1af54bde37489c1177e120c7818afea5df297c5888b0516162a4472f81d913822e845a44ca3801a002497788230dde12a4645802d1946186a977c3af2716136426d8477271e1bf4391849d0e3e1c6c9c88d8b272e0104977815b272e01040a9814d080218742c9882727361fac3b08241006210849b292f71f2e288c4cb8c1d273a1d047508aa2a73b2e4c18e813106a6019c41e85b715913e5e7cb886ca7374e5c2138040a73328a459f8a2ca72f0aa41508760a723100443b93910ce6056c0208c310542066c16682e505d610949c9886f144630747508a5b15464e560888a74a727297c5878a7906c6297c5878b3f15214e4630f80ef008230c4150819b104e186a9c7c3af001a11dc2548c8b19ce00b443b8009008203fc154861f0ebe491434c88a5113e067420089cf9daa31248a789ce9893312458749cf939e2bf29c6c9c116b22efc502886f106e2c3a9c5c00d094e128c36986fd005a14ac43bc87719cf056c0a9861e90ef00240208c3101fe0a84310882703350ebe1d78ce710ee136c01e85a10012407c9c4d3270ba14cbe01a8aa514922a749978a9ea70f4e049c1c741154e4df654e848315414c9e08f80fe90ef00f41d7803f10ee10dc1758ce70b4200249be86d30dfa12849b093830abe1a1c2b3875f270a407c99380ff005609429c2c72126c54e0e2d08e290b4200f401f84370da60bac004901f105203fc416802b04a24c9a9c0c74115494dfe5df8f02a6fb00f41d78ce7001a0024252802d01fe407a43bcce70b420ebc01e80090d1e186c80f84fd01ba03fc08f812110ca21dc9bdc4db0ba14dde57d937716114de61688c58a6ef32bc58148778b42003425286d30ba221242008877059a0b949a5cadb25e627fc4a78a6918b22a5a43bc8771051450e414819b105e07ba673c3af007e00f4006847719ce1b4c37e934b09fa142c2aa855f08ba128c26d87230e36450c21b82eb26c24dd69929362a287225c4469142a6e31b143885143884607bc9b6937105ca450c40a8a9715ae4dcc5628ac9149a29fc3dd8bfaa6e72b4456c8a8120b629a29b8c0090336094401580ff0c3a4dbe2c99142a6db2c345848b0314ba2a3c9b5c7bb26d31b145fd5355a4ee294a9a5cce70dfa1b4c1d7803f007a0034004934b086e0bac9aa845d06f200b401780ff0c3e19cc34385670ebe09440cd81cf1132) (ReplayFast.packedGroup 6 0x16a47148040a267054c00785a90c3930169f88c0509452e9e9c683af0dd64a4c9d085a127f244cc0058041203e159c9dc937b174d44ce1d786eb25264e842d0913324c7124400751339766188407f802d005644cc9324ba7974e498c25253f98b42186c30e8bb327724dea9c6c3af0dd64a4c9d085a108ee00fc1549397143e2c7c5d386bb0a0a003c26d84df251e17449dc8c890ce6109434c88a50b4217449b2808705360a94200841f114e11043978223033a4e349d4caf9161e4ea4586538da7ea288c437938ca7eb271460e86e9106e4f86543835f14714e3657e93dd271a1ba29eccbbf1cb14a4e6458ce7143e010487e861b1cea159c89f9263805e498a602c02f24c9287e1548e9924c51bae50f91a3075e1bac50f8c0524a712649668e1b81fa003a602c3af0dd61bf450f929324a6100470d87190e421c7c9f8913d083a105c00785a700824ed434385c38ce64dd47cb8c0515b6288c4db8cfd27d22af431d85c315ad4f569e58cff1e05386e1d786eb0dfa287c94992530802386c20b93c50ce6454c5cc800f0b4e010424b86210d0e0ef41d880f5077649a40188281058e0b0c56c93f525f54f165ad90fb276b2d6c5cc861aa52700fc150829b21fa362c89e8621001e0ec407a849727c1454e020855f227b16a489e4e1b885e49f4217925316b62e649e24a1fa2a6494c37586fd075e4a4c50f84990b42128470d93b5086e00fc0078d8b279a4f649ea8698a7b34f642ed9384a76b2e449da52b595462c045868b07256a29d270dd2931c3610049f9cad9269b4e9456e4e1b8dd6287c250849925261bf41d784010e3a386c007934d0ce64fe49e6cb931a3b0b9c68e534da4a64f3421b4e1ba5261bac38e8a1f0942494c37e8401083e386c3398b91269a3f4c437534d954e0104343874097230b841b68b910639386e1d7841f04aa1bac50f84a10b421bf430d92cd173203cc01882c7087a0a0262ccad9106a27f45df888b15b9287e94992530dd61bf437783af0802316421b803f21fa362c70d87190e42287c410862101ba4ee421c934c943f287c9f993ffa7b62b729f9c67324a610dc01f8d8b21fa10041c293f307962b6c56e886f14422fb442c93cf15ad4ff65818a8f1af629729fdc85b0c762b146f48ac6a6eb2c145888acd15762c2c89d8af2943f43f450f534da7b62a9c5888a7926363ece1688fb29c374a4c62c88311c354d2e4ff89fd17da2efc4378aa726962c4270dd29318b21bac1d7840126ea19cc9a693fb1c354bee97d8b10a7f719cc38e93f9a49e4fde56c93f59d4621ba9a6c3af0dd64dd4949925318b210dc01f8d8b075e43f437586fd080210f49f9835326994fce19293b90c414bee5828acd161e2c2c97d8af2a6eb43f43778a1e818f031c111511ba2362922927caa715220b5c9c94c59a526494c37586fd0802107c62c881f104220b419b924f26ea1c8c24e936127f14dd69f8862101ba4ee4992867315b220d44ff89fd129e2efc4378aa716224de453c524fa4a61bf430d93eb26e9316620f929324a61bac37e8c590e3e4fc49f993f5249e4e129fac37905c24fd29f9c3790dfa187c9dc9325276b22949c252d38b2215a262cd2930dd61bf420093f30ce64fdc62c8e1b95b220d496989fd16062c4470d8b08a5a720d49da89fd27ce2efc872886f25a54fe69279362a72b2a8c587939514b5316637586fd25264fcc1d793f70dde1c6c38e90fd27e219cc20f9253080220a4166862101ba0104343874115b2316455253f785c20db49fac43d06394ed69da8834a7e70ebc87e86eb0dde0ebc50f53759b1615549f884db0e464dd27b9cf7314f14fc6295846709454fbe5888b0d161229dc5208365178d4fb63df8aa0a7d74d841b6852b264a4ee430f53e793fe27f45f68bbf10da2a9c9a5cb0516164ad453c5293a4a61bac37e83af0802108c94985a109424b3406e93b927ce20844158b952696363e6c78a68a7cf494c9dc84230dd61bf437783af105201841798b9308820c92949c4250846494c37e86ef080243f49f388211056220c30d861d0a56119c9dc84a30e462b64949883513fa24fc2e253e995da2bac54293cb14a54f9e9298a1f27cb1a3c02053e3954629d416883a4a7c30a0401853df954a2c447888a76a7b72a5c9e9cf1114d14f3e3b68ad4a76b27fc4fe8bed177e2164437931aa73f020c032534d8ce62b6441b89fd177e4c864378adca63b33fc667531b960a1db45855253807a362c6734fdf8e822a9a50fc8290c3a186c0308b988dd70ebc2008a1f0b421bac96680fd07620eec4328b990c3610749e08e43801e11ac41f4ca3880211dc9a64b9988ce003a375d153143e4e842d083af08023f7c6518e43086e0a9414d93cf27a64f5433992ff08ee4c7492984db0922003c5cc86eb273d494e23b867325fe4c7439b93db26361bac35893b48dd74c1c4378a2117da288c4e293210dd64eac180925314dd4ed689485d1003e021c0478223001e06f424a8030a6374c6c9da53d3a742390c21b933b807e1a627ffcb111ffe2c2a721d3a1083e390c91a8e430ce611dc9e984db26814c961708320a45f48bc5314e439c8622949db93a127b2362c2aa93249c874e8420084771daa4e9c1bc93df09b62b6c7218ad71ffe4cec7cb53df905a16849ec85d108ce2ecc007872b05da014c86053a7a74e)) (q (ReplayFast.packedGroup 6 0x20d44ff8bed1e6e50b2a08c2e7001d025e1d780970016169ca08542f958a3c0c56653ef917a4fbaa16cadb2857350ca14ca731a9a29c249dcaa314ea0f4449d542386460c741b88092a81f10e45c9809307060c7249dcac91546296c51f8a7500ee0d84168893aa69b28545078c1d177e20d44368b0e939f2b644e7809306e20c7445e8cf315b5273e992832306a620dc4ff89fd17da2efc6798b031e062c42375c12d025e0c8a04bc3350dfa0ebc04b86490b9a503c375934d139e4e129a6c6530c92173424f853708021cd450f934ca82700f4a09534da69a3692a0bc36f26491baea0783af012e173419a86490b421bf429b84010e3a1c645e293cd08721bac1728ca2978b1d0454f8aa314922a9c53187c906c62f12a07c097112a22441d786530b9a0cd424f86490a6e189439a8a1f1b4a493e9278834a80b2fb49f7cadb268329a456b8d431a9a2a7a6d2cb01161a2bbc55b8b07256a36946ce524f93fe2fb456d8a691a862a5a50fcb9325ad025e19a86fd0dde0ebc29b8c8321c6117426f84cf09b21c8c38d8a1f012e2d543268bd7088a11041409363063a0a841728254812f14dc2008097249e110467d8b93063a015c787524f8802273c67dd3db249d273e21c89cf1e1d025e29b9341025a19c49b08095012e014c0ba8cfaa6c30b849b053ed8336003a9a0c66d083e10849a0860d21414d06312840113ba3d5c19b83430872035c9a09394a71b2a545668f1114cd4d069f7883513fe4f9c5f690e510ae350c9f6931aa14315a40204a1f911a287a73acb652795287e29b845d112e287a6dbc3712649287e29b84010ce22b640968123025e108c41a89fd127e287c191882705ca0b9c651cb990c45287e74f85c4939f0b9c21c487d83360b9454b8ad726e636da19ac3af139e328c0ad8609143e0cd494a8b1e866b273c1d78ca30c12287c0ad90a1250a389c32985cd0c92182c303853708ee129426f887d1cea1a6421b800f0ace3d5c3b18065219e09b419a833f279a088c9c34e7582b64f9243ec15b1c4e1c94394887d0d3210dc73a8f570d764f5c3a08a9d154648bc8a750a18a6e320489f800d2719328e4e783af0a6e3ebc23b8ca309b6137c26c94050b42192432a85cd0ca64a142489341281e4284a11872b282e00f401d815702a6501c799800f00ca0b9c9c35417a50a168421b82a91e66505c1c884472255508e32992850b4218942009423007a00ec0ab81532852003c03282e7285620d49d0caf90d7a4e82a15cadb13fa2efc4ff8bed10ae3e5c9138c0b1615508e32992850b421894200843705520a9414d93971e661aeca0b872f071a508a8fdd14f15f54286a1088a90e5620b48fd82a9280e389c2858f5706f242843119225069947ee4f791faa84300f401d942128531fac7994e278482010436b8e26a847088c0ce9345274a4e82a07d2850c9216843928729284620c4a1487db086e054c3118757281e4d8aa14c649250a3ccc220800f13f6509e3a08a9d154648bc9365417a82e10daa11d4230fb61f642108040a84b0b849eb542393de3ccc8fd942182ae054c00782ed00c94d061d789cf1946136429b8faf084e10949a087e10081505e9cb8a1f001e02bc412861100c9503e71a8e51001d4e9e032800ea68327bc0205245967e2922651c537282e12aa4e7c3af0c4a100423b92450c921734329940f139e19cc0ad8ca30d3200fc21b88a306f210f49a084910e563d5c18f93a6a68311dc9a0541997260c7a651c9cf0ce6503c1d792450ca6328a4e7d40f075e491494286530b9a192429b8625080211dc4e7941909221cac9d38385172627eca0fc325283b06dc00753a78e822a7c54e8aa50ee63e824e7c3af248a503c329840108ee4e9c92294190922503c1d785a10ca619244e785cd0e5240cca0e93bd086d507629b8b931eae4482a0dcb93224150661d78537248a505e2d08bb3282e12924e7c3af248a168401f8d8b139e505e0059408a82b3e8456d49cf875e49143248537281e4a14329862508ee12944e787250e560a6c150843d08820a049c381b713f6003a4e7c2a1083e3b54978840128161ca4624938f087a273c4085413807e10daa08c4672811503e92283af0ca611dc4488625112a503676a940ba74231cc5d3d2ff174d50263758622a77b00f40a98d8b0c454e8657c8b0d19222c1a922c3af08ee322c640800b0b4e1bac9228623113221f4339889d277949161d78537095632046458625080211dc9229409087e1c949d08adaa8130ebca02cc8b1902002c37585a70c454e8697f8fa19daa215c50a8a0f138a2efc9d186e51f41491600586eb0b4e188c673c15b24892e9e6128bed10ae4eb2375c12302a603fa1d7c3af0dd62e9c67386ef272e501424c93a12526454c00754058dd6339c3779397174e0ebca05815b22a65014249800ea80b502c0ad8ba70dd6339c377939727e25022931d1130645339e67393a1174e502ca0691530dd60ebc9318bb316f65012a06c419174d110e2218b0aa8172e9c37583af2807457c949cb5b001d339e5d386eb075e322c673913d2526500ca04d2952809501e39287eaa80b1d7c3b18823077a1882a01c2a9163e003a949c61b0c3e208c1de8764974f1bac5d386ef272e0ebc949940182b64e3673a8040a6f7056c02052938dd62e9c3779397075e457c899800f1c53) (ReplayFast.packedGroup 6 0x100423b84a9094a168432992850e56090c20e9175104a1b5c83d850b0c220f1c1e59113088610ac2148040888723142218d331f2d41ee3b182a9280e159c629cc53001d0ec61d78537066a025c1d886ef0dfa11742d0910d107d0ec61d78537066a0cdc04b862508ee12a4329841d0761160e76a8a15142e27144ec843f8dca2bd47318af687633b5497f8401174e28847cb8fa116210eb61719262866f1c6439284a4866b025c1d78537066a169c233846508d64a549c9843f0dfa124c19b8b550c9a0fb414d8041075a16441d8841721c50ec69c5887b0ad10eb644e8337866a10fc24c84930dfa025c2d39295272611ac23383af0a6e0cdc1d8864f0062107420b883110520eec1d68623246a0a6e150829b05010ec62d38625080219c407a86230ce64e2c97d8ea523dd0cde21f86fd012e0cd423383af0a6e0cdc32780310d5e169c31183bd0762204219bc43f075e14dc04b833508ce11942d392952726126419b871d0dfa00342008671005603d4096812f0c460d04339858327ee4c5a2c1c42905d241ea19bc5a7085e0cdc02085590b064ef631181230ce110fe04b8335087e4a5623584670b4e1d949cb8b1f077a188c0ad9294887f10fc9ccc47726214e2e21793e4887f0cd42358467012e0ebc21f92851c220cd421f83af0ca611ac23385a7012e100420e8417278220c498ac623077620a2713ca8706b229ba708c2430ec910fe44e8097066a119c232939b066e11ac2d3843f1c22188a632cc651af538461dd9314887f025c19a846708ca4e6c19b846b08ee056c21f93971c222c7a21fc401087d0cde217843100821a3c3ee8568866b0ebc19b8649066a194c29b8e2725f222a26a2cafd1616351458852f98e3a1ca42524c8f960a2c2c5878c8f1621389e713833725f24e2a9c9c15b27794e2e713872ea5f3127c39a4e27875e0cdc19a92850b9a025c29b84011c4e1bf41a0841707c20b1c1408243262e4be45808a5b27162a3297cce9f1d4227f45df886d246e3c0c52b92f915114c5e5488a79059e4e4a713c3af066e194c19a92850b9a025c29b840108ee106420d841707c20b1c71382e3068209bc0db92f59c360f1a713c397118a4bd41218e2726714bd676a8c49262e3a849c789ff184a4d42931c2ef039127be34787e113dd0d061719262866f0ebc19b80970a6e11dc6408c830dde1bf426f84cf09b21c8c38d833525ea193c018834122eb4e5c12187610eca142c3f543418c9a193c31284010682105c441936d1d3e3a844ff89fd179a2fb45df942910b650bc220939902ea45d29ccc5bb05fa01dc9cc52f588ee4bd42c988270b52183c306860727aa500688b800ea7ab19b4998856916aa0fb41e382a1083601029d2c765077a188a97ac41711522d54871c445029a4c4a67dc7c91511220e5878b0114b62c1c9ea8a8c91032a243b68a8a8683110488a4335883a025a0a6c3b9075a0a0204bc3af0a6e0cd437786fd012e4e5c4408883029a1c8422e85a10c9217341a0936293bb20b44ee4883801a5004441414d9102025c19a86ef272e1bf41d78537029a16843068c830ebe1d94391871b0fd643f4a0982410062193c442414d875e33ec324814c99f70ebc4408097066a1bbc37e85370802320c391871b087220c45e28cfa88734d849ff43438c121d7c2b387ea866f171c871414d9102025c19a86ef272e1bf41d78625080250e424f85cd0b8e194c9428337086e055c0a6834106861c749d292f517da10e45118c1d106a50dc586443988723e5c55344399a862b6a1a1c0210e82034c53d8aa31492298c74492f886832f144108438866f4e5c200833726c61c74a108e2706ea0b0c7a1882906860d04111801f001e0354032843b01ba0a0411793a525e627fc54b894f05a20eaa9d2ca79274a29d219bcd51066e4c92a1cc6fd0dde14dc6418723110a50469b18831178922169b093629103025c19a86ef075e220430488850ebd220604b83350dde0ebc29b88832822193c01888810b5218343b28241001d22062138880a86f2a8c6a18a7491034e5c4405435863a0c941738092a8230ebc04b83350dde4e5ca0885a10caa109c440cce710522204285924699cf35dc67348838b4e220aa08c097066a1bbc1d794110c1a1d7c3f09246a8234e5c29b8427111a19c4a04c12319cf188c2858040967f0d7459f4bc590523944a08488380161434a044097866a1bf437783af0a6e025c303815b19ce220c38c8721178a1a1c327804100620a8414d828127e72e4c9ff4bc582b61a64a09882d1aa24e124e7caa915823414563488399ce0cd44418499001a025c0ad83af0dfa14dc4e78b550c9a1a6401f825517ae111414049cf88024fcc00584010e3a50d44e786af178950d60ad94132765273e31282e10dd6273a8f7cb0f156e2c1c57791ef10dd50ce3278030a6972aac5688ad522762b5a441c09702b60ebc19a86fd110619242e68ce726961a649c2941306e64c929a5cce7075e220c32983350c92025c0ad86730dfa14dc200869915b2504c5c88bc5106a1c749a54ce799ce025aa02d40513fd220e04b815b075e0cd437e86ef0a6e320c22e87230e36220ca198b550c9a4d8c80a9361088a10dc1508280a86719cc2009433269620d49ca54338c0e3cdc4149361106150c641a8b0e9107181c312888310522234a16cad9152e))))) (q (q (q (ReplayFast.packedGroup 6 0x1df47f0543f951629cca1ec359061150e604280410fc650de9f2800ea84331942e69437250931962e88087011e00c402087e318c947ee3488477190212a4645802d005e188482f922501ba39846bb804100121f8c93287630d7620741179421240247ec6c78adb27eb20d44ff894f184a50e498786e5244e21541d451fb87020c7c19080d7079606748fd5201961a2bbc564863b274147ee8a791fb27ea4c3c900512d86720ec47dd912d0e5a486c24d84db1cae18942e69285287a3cdca1b543da75250eea1c8adaa4db06c40cd503380761fac9e04e578c36142c2e893f91cae40ca896c33907623eec396921b0936136426784df012e11dc89686250caa1734942926d104250dc56d93a1287320d44ff8bed285150de0de8b94a8534d246058d6515394d265508d4314e54d1e3f1823d0ec149b64f788870fc649b436b87570c46010407c800ea4db0b0c44387e3274220a45e2914d19ce003c7ab805d00c207c40ae844f0446067441a89ff17da49b48fd86bd15f549b69368a9d18162bda8a6c2c3032e06c40c9914d050144b61d8861d0c363eec19c872d09b6486c24d84df0ba24fe4819875710e605440a48bc5225a3d521d8c33908ee4bfc1d885a10b52320425484a72736322c01684db1daa4d1ca1386730d124d22a13c61f0d72052407f5421a76601029dbcb2323914e7697f883513fe30945f693770dca4e729d9c1e706920d441bd937ea713221c9a2861a900b4bfc23b938887630ce423b8fbb276620149db83b0a63f06f418e5307a39229b2982c31f043a0c8a402c80508ee12a4645802d0c3618844c68e61244a018c98286870082410441853058ce64c149838ed515b2502c41a863b263e2bb29a4d3bb1e7a21ac51189c5183a1b949a4541589062b1aa09c48315d9201623b880527671894a064805a7664edc40253b3a5fe11dc64093899916186c76a868915b2502c41a89ff184a4eb4372930e87630ec496681550ba14d162b08d8aa5f309c41914fbb86721cba402c3b1259a174434893b886730ce440288230b42322c7274805867211dc44a88050a6e32042e6928508864be440094271e66003c17389fb279a4f5c1a9819d04de1d8435d934515b2453c54e914f150e3eec52a535d847a0102402c895067211dc9d9898d0a0a322c5d992f909b64d74402875b114e509c2e8808f010e2e4c0189389001d4d7619c93b3131a2ecc26d850525f2322c44a8477278232242e8868b284e023c043935ca767225419c93b325f21ca4016802f0a56129c871862120be39842e880091c261ac4a03c763267609329fbcaa7162229e49eac3d107514ece19c8e1306721ccc26d889527aa4fe42e8905f0a164eca9f2c6d70b821d829eac4a9191600bc30d875f0ec61b5c126803f27654f0607780f926bb3194018532f82a203e41a88191001d4bc60189237810a003a82fc61b02aa1882819c61d16260154632cf33001d24ee5778ac90c7624ea624d3b906450ce604b8477112a417c2c9881f104e16842d48c810952129c9cd8c8b09b6137c394889d005a31243398c6525e20ce43458687115a003c020837703d202ac1a848ad8692003c0f48040867319cc76a800f206648dc1a58349039e0ce49ae806727822be45808b0d0ee622b2624c61f01fe48940a486b925e240cc5f28c49070603628f7c40714fd417e44e905e85234b34148815582aa4ee2632cadd23de2be45808a5b161a2a346328e5ca3df47bc56e5317a082010282fd05f112a4c5a91bd23715460db43a052379daa4cbc1a9883713fa2efc435836d246d4c5e3398477262e4bc29e0c83513fe309456992fb15b547be41a89ff13fa30945df926323de21ba98bcad9106a27fc4fe8c25177e21ac7688f8925f7397456a5295954a101c54751ef9d0e101c8f7505f912a438c39488a721c6137c26d847724364bec1d886250b9a4c548198c490706036c4fd905e98934a54624531595fa2c1458893a31646326a97dd0e32436126c7ab903317260db41d885cd063d4a56744883513fe28144fe8c2516ca24fc88d93fd1d0e101c2e25263954a2c0c54787c9166547be8f78a9c9d0f3a1c543523585ae101c6be8b33028a3f145e483d51bf224a28f7ce5d153d3a1e5448e871cb5454630d83b11915438e5d984a50a6e186a7a3d22522a131265518a8d080e31225d3c1a914ed170e3298c808887192464043b18c364fe41d7c03d1b150cd641a8f470751053607f887500c5025e20083af0a6e025c19a83b10b4e119c232846b252a4e4c0a686fd0926126438c87211aea110c33685c300561064020889907c219c434386230ad20ef42b58281055a2b7479e886d144a27b43fd8ad68b87169c2008b55006203d432785c30c45053604b83b1252a169c9c9846b08ce0cd41d78625080211dc5d38653029a4bfc2219414a0f719cc311414d812e0cd41d883af174e4a142e6800d0e4e0f840a683ad0392390e1c2831e829b0ebc5d39285012e0cd41d885a7058e0034005814d1c853e861d6814c974f025c1d892950b4e4e4c2358467066a0ebc29b847709561c9439585a7088618942008d7511322e9a699c6870ad12e9e97792ff1daa3e845d389cd27f9110e2d3938b10564c521d8c335012e0ebc29b83370762110c37786fd08ba4a1420e917488870ec41d78537066a0cdc04b83970c4a) (q (ReplayFast.packedGroup 6 0x429440f90510c3a14ac6c587d72781031e44b80c68327010407993470061031e0a68193093e12842d086fd0dde0ec459b889512f6208439a822100821f8c9a39449057e1d8401885d11c8203cc0634221812e05340c9849f076222544bd882f0b421cd459b80b10442322443f943684434ee407f85d10242047411085f0818f17c467b80c700c925ee44a81930b420ec459b814d093e128437e86ef012e11dc2f98829059a3b2443c93e50ebe1d8430b822f0e6a3d0c007804300ae010472085d1268e0a642f88031071a041c0b88223026200441e58ad715b64adc5518ab715de2a342bc84cb12f62fb44a78f0aa56f20d44ff8a0517da253c4bf8a811e1645465498c4d15353c2e664885910b60ea41d18527080a22e47c54ec98b422cdc78543b1829a064c24f84a10b4216ac37e8097259a4ee42e88895256e208441787350be202cc8e68d8f1b4a20d450289ed14d22b6c97e8359071a0ec441a8adb13fe2fb439a86fd012e362c01f9151006203fc12b82c30012010c12a828107962b5c508885b1f561e0c08c8ec8a2a31bf43778121023a4544a16c21308a54ade9dc86ef105235dc0308121023a17c495b92df0e6a08861c680d10442114aa14c0ff005a047425184db09b21ae20c9c897012e064c40f9429214e01043f193e521f950a62c98477112a4cc2a13d36f15b5508653f93cb1499501e413881f03d20d428fdcabd127231b243ecb4915d5064e0a6819323f621d43778b3710fa127430e887327eb4f947498fe1006147ee0a686ef03262cdc43e849d0e46137c26d847710523d5c8fd887927ca003c02b804105ce01749a3803127ea2b6a9fdc07718e94fd69fa93bba77624ea9fac17101a54eee750938993fe2fb4900ca9724024cbe1e88a68a40324e442d51fb966e025c785c8bf110d24e649c8ad0917f1f8c020487da7e20ce6a2380408327053437e86ef012e0ce456c8835140a2d9445f882127121a3c6c586211aee018401684a30e463cdca16800f0326065c175936d27d23a7c43e863b1e1522fe0a6833915b220d45028b6513fe2fb437e86ef105220bc45f8723093a4db49f493fb0762362c347861d27722e5454b937307a2299a8a8cd8b007e00ac079825103362e62785ca952086299a45fd3f1076321d430d4339829a1bbc38d93f10946186c310802d1aee0a4643a8828829b0ce40a688230b42322c148803d00760ec43af8f0b0fd51d768fc81ac8b8731d408c8c6c87630ec42e1814d0b5216849cd8c8b095200b425384db052247ec26f881f06724544432859307ea1124226809501b61d7445f8ed51b1e3b5c56c5151807600f404b869125490a460a685a1095200bc0168c8b0b52208c1d885c305221d7c3b28b5924c90a461d8889f076205342d08c8b0b8616a4254802d01fe187c33984a709b6219419c84771e160fd4224844d0eba025470f88bf1daa0a42785c88d076105361d885c3029a00f44c68d8b169b14149b2414d829a227c1d8414d829a0ec42e183390e5a2d3424d93649a03014c0074b4d8b86322c30d888d1f750a469dd8b4d1e16101c54e8a9f1f1e2a820a6c3b10b8645443398339012e11dc396872f09b60a442548c8b005a188407f9225029a3b5403188312776430c0e78f3d1a0221aa785ca8715123e3c545475d90ca0fd49b143b18672025c23b83b10eba208c2d085a9190212a4253939b191600b401784db09be1d7c3b2944724ca2d6478591fb8d16509a785c03d219e08bc2d485a1104e207c2c9872f0fd64804348861f01ba05240a8932f1e160254049838101b13c2e41a89ff179a034c8028d8f23f62b2c53b8f0b148147ee41a89ff17da50a49fa86bd261d40161c0832096b303fc2e085670c3d1d765ac84430eba1a2c871861d09b61364802475d86720ec45ac94210886025c23b94450ce61a1c396872f2752010426d84df23f6207441286d7001e512c24d85d120be02143ab875d00620ae415581e7280d512e3398477191618849d99407a80e20d2a0acac3282a2b2a8fdc041088611dca238c8b0082511c28293a90ba251243dc82a7053a47ec41b83530446512c01881b1001e014c02b83472625512e092812b08a55126a23850527ca1d8411e92f0a88f1d7c1518764a88b2d64221861b27f2322aa21c35906ca28b2a1fca9d16662a1aa10c4430d12438c30d861d09b6136464586b902924fe25acc33916b222a2a03c9ff13fa47ec6128bbf1a8a4e863df8a8b1cb22a828fdc9ff13fa30945df886b1a8b2bf435e8d44a25b08f4a1e800e9f7732042548c8b005a00bc310898d1cc2002472a940698cb1d8c01f824c96b30ec47dd83390e5a136c267912d0d2213644f784df012e11dc8fd8b592842209463292851fc34d1c0204c6588ee0ce41d88fbb0e5a136c89684cf09b227bc04b84df23f62d6424d86910ba231947f04b598d222a8c57c927d161a2c1c9d087e30d7a1df431293e50dca17440078b59010e285c8e48a74a8430ce41d88fbb0e5a025c26d84df225a133c26c89ef23f61a44a1092850c120104a1cc7e31d31508619c83b11f761cb426d84cf09b227bc8968691012e137c8fd849b284217447f0c067287200c47f08c72a87b078c0cd4fe1812e309449a80410fc60ae411e93470556083c0f382811b1e0f2ca1f94411fc22a3ca1e8a76a8832a1ca1e8a6e9fc3) (ReplayFast.packedGroup 6 0x4dfc9665067829a025c37e80c707fe05bc21c914d252212845c88add2186073c8338835140a2d9499f50679602419c95a529195ba3cf425b866d27e2128c0169291244a187c33992999fa621aa948c53127e241040208d331151495e5508f1114e547ee54f8f1114e1453621c873499f7016c0074251a4ae29ca0b7c3ff018e053437e86ef012e00f46c5816f0e361c748a6803d1b1600ec251802f04a247ec0f79291001e03e430f867315ba2b6441a8a0513fa2d945df911b1cb233ec43552918336209c4c651fba40a084c45391faa40b207c4c651fb97ca4d8a8a8caa5153618ec54a416f87fe00f46c580c7029a025c0b7914d8b422632785cadd15b233de79e8a81106a27f45df8b33152d084e0ac915082df00f46c5803b0dfa1bbc23b8f0b229a1c8c251802f0a6209440b79427131905be345816f19ee187c06e80f902a2003c4c68593104e066c2f7821704260864068845300ce0f2c56e8ad9106a2a0463a89ff25322a528a8c1510c3d453639a8f0b007a362c23b84db09b233dc851898ca1574e8443550a3a6de4db2785c03d1b1600ec37e86ef1e161c8c9ac800f0b522632785c7350dfa136c26c849d19ee4d849c693df272a1d045318a9f14922a6c55083630eda4752602cce315410ffe063814d0dfa1bbc1ff8f0b0b4242a460290a3029a1bbc78585a10942031c1ff871d20665042851c14d0dde3c2c2d090a9018e0ffc37e90a3180b229c948876127ca3014749935d1cfd428e0a68f0b0942031c1ff871d0dfa2214819c68b19123d0e40093c09e1705341ff871b0dde4fc472745f795b647ec56c43ff818e3c2c1ff814d0dfa1bbc04b8f430e6a2d6425085f71151301634c8c888d6704746bb45f78b4242a485185f7191220c441486b30b4220c4414867321523cdc17993e500821ee414e90a5006205cc602845300ce0d4c56c82cd184e40cc96a8b108bef1a742d090a90b5617cc9dc8a1f106220a40308d7705e6041c9f287b915b220d44ff89fd17da2efc855886d252a17dc54b90e187a22ccc53050ab96224b542fb50a38b42428c45446b380ae01042e886b318093d0e0638f43115142a628590aaa14b08f484ac2bb05013d0e0a68723018e3c2c3778f43106220a479b93fe9e87136426d8cf7029a127c37e86ef104e16a49d888ad0a161a1ca14861e915b17044564f0b818e053437e86ef08722d642d084a111521cd476490a3214a003c175868d0b82066a720c50b21513016a238617026200c411e82b905012ebe170836f063910e6063814d0e46127437e843887ff3904063814d0dde3d0c5ac84a107fe30143398b931b1e0f2c39c8f0b15462adc5868aef161e2c1c54685790f7e101c72c8baf269a288c5108a250f0a3b8c67e894f13da247c6e283a30ff60a1411c4f0b8ce62e4c1e585f3106a27fc4fe8bed129e2efc72a8761045e09c40188107212a4e849ee8d8f154e2c2c5888a7915224fdc78580471f55425684a8d8f184e40cc5538b0b16222a449fb80471e15425643593dca067309c7d58a78980b168430d861d0a1640cc84a931287ff2e4c2d090a3106220a484a8c8907fe015c35885d08bef216442d852713521e141348a8b17c629ca1ffd095191219cc2d08ec90d3a16ac1e585f305e64f943dc83ff15462adc5868b0f160e2a344358407190e28845128bed129e27b466492ed27c6149c2fb43ff8ce61ac434e85ab0796174409583ff04ae20d460289fd154a2c449ec8a8e980b20d44ff89fd17da24d45df885910b621ac2938aa714f24f744d889a896b34fc42518c050ebe1d94a23802d00122d6401e87eaa12b04846bb4e41818e053437e86ef012e43848a6873506ea425496e84a30b4245447ab8e410a161d7c72a861a9c8342947205151807a00ec81987eb19121d840ac82711eb20d1a8a6c3cb093e1c8c24e8b93271a1d049ca93df14922a6c531836324094386063814d0dfa1bbc04b8f430e6a425496e84a30b423b2485190a51eae3902852c3750082079c82082bf014a4aca851cec90d1640cc30e509597260fc417094170a56417c3b29265103e06446424f43818e0534391849d27e53b2628586870c35390645685c1001d22b63b0920d27d90996413881f115a428c1324cf78d164252063c88d018d25ee30e86210d1e362a3ebc3a907630e8c09f80e884cb0104a03800e8443221c9a2861e81a71fec13287f4818f025c063869104420ec40698593103e209c2d085a9110e003c44b87d692770ea41d2828f04711f5e01d814d0dfa1bbc23b87d70e46127467b819b03de4d846cc897b12762c3267bc75b0482187c626c0ef006125ee9b08adb271220d23ebc14d0dfa11dc251873527e200b430f922502922b6c2f48ad9106a27fc5028bed12fe1f5c900487f952e24e46a147d7870240148f9806701b231d40088aa9158e313456040d3812e031c34882210762414430e852b278221cc06386910c3a03e400780ef20a214ac0188097029a08841d893c10eb605440a480dd0e721bf437786db08ee20a45e28f5701a6127c39a889703e60b340bc8257229a0b0c008828107962b6c56c8ad7106a27fc5028bed129e25fc8a883a9074a0a3c11c8923123e24440d78ee321c1034e23b93f1012a136c26f84d90e46034c35c93bb15b50ec6348803b007a362c30d881f25490886348803d012e))) (q (q (ReplayFast.packedGroup 6 0x2dcc02053ed89b2209c03180970d7211340b993f2a7d708fc0184e57904e4d1430c8dc984960f22063c063012e0b8c0638e570a6e173494291131b920d0272bc0c70b42018c1718e5727d64fb426d85cb109e210c5d98321105244f40c7800ea7db031c2d085d1010e003c72b8063018e16849f6818f1b694fb6171883ea7d70b8c37786fd094220a44229114a7470b8c1ef93349caf031c0318e5709b6172c9d182e3176644f4399800f036640129d1c6fd09420d0272bc063018e168404b91290ba2023c04393ed1cae4e8c29592671b66126c39993eb07be316a9d1c2e32745395e9f582e30dde1bf42508e7f2226395a9f5c2e327d64fda9f9d29700614fb60638063012e16842e893ed010e44a4a0393f317661ccc00f90e3131a1a1c00782e30366010412281e305820f0418c8222a7e716842e88087011e0b8c9f95407a7da021c04782e327ef1cb49f9c49b27454fb6043808f27d70b8c25093a3a22600c472bcc590781031e0318097018e14dc6408c832226305407e8e56a4f70c8c067831c82df01040f19390818f018c04b80c7227a49ec254802d2746003c1ef82e30782062c0b753e38c762b129e8cbed27554e8e93d8063094e025c06393d10e524e8a665cccb1cb94e8e89e84a9005e00b49d19268a7bf01040f49390a7b32b4c98686e8a7a349ec254802d00c6025c063913d0e5e003c0d9913d24d14e8e17181c70316412a9aed19d12514cce07d868b0c3d49ee03186fd1b6a4d72110c3b7048a0884999927a9f772a2c7dd8a8ea7234e44020535d8dfa018c04b80c7227a4d7438d84a3005a49a29c7cb651af549a617183df24d14d760318097018e44f472b91ab971e1cd28c5c75f288e1faa7ddcde9142a33f45a44e578dfa0b8c24e911306820f0460a8b1318b308fc00740c785c614ac64591130dfa0f0460a834101fa2c4c11f8b9880c7031c44c8062894b084c0554063a7a2031c7dd85a116b231642528725066e2ecc016802f0a6e462c421861b0c42263473086990012018c01f87d92355394e01f8e52894b4f440638fbb16b2316472b8bb3094a00b4017853726b94e1e7ff937d95b6226e44d8ad6a6bb16848c5884318cb186c310898d1caa398434c800918ca018a8d5c24d0ec5462e2d0905f0ba1395e9e88b5918b2031c39593871f76126c063872b16b20e145c989fb1cae1734a0f92849caf136c7dd85a10ba24dac7dd849b09b616842e8808f0062021c9e88b5918b2395c0078e551e65446e68090c09f772d6462c80c7094e1c943958fbb27a24e1a7ddc0c716b2129c395872509be136c254802d1916320462c809727a2446c40e88230c3618847dd80631cc1446e23b802f005a322c8c583852356053488d831d038e062c3b28adb26fa4ebc5438407271d446e1e5935d25fe4bcc79e8859142a283c4e28cfd177e3a1c599911aa6bb0e1468794470eca16a4867935d1b3546ae57e8b1116162b3457986bd2355462e1c28c8b08ee246c41682e11c42084c0e7918b27d60c743398e5507961d7c56d933d2756285450789c5177e301c9d153d1914a031a5accb591132031a9ddca2319fa2b546618a81271307645274d3d9a7a35329bfcd8f154a2c2452e8a77151e4a540ec87bf16660d546814b59818e1c8438c8c5916b24ffa9b7ca451a0e29829b6d2f316214dae2d0905f259a362c9acc03d27712d665ac84a1018e1bf41c28b931e6e0c72687d4472152343a5acc0c70e3e1c6437e86ef18b211746418b59005a1c7c64187210e324ffc38f93f1029a1c6437e83850642417c2c99358a6bb0e14226912b042603629acc477114a4cc29a6c72127fd48c69188a62a67f0b841b993251052063c4fc524f95664f2c5254c599122031a21cc93915b50ffe584863b15d905be191831d0716024a0a6c8270c4226346bb40c7829a1bf4063816f0ca6320c391871b07fe2b6432693630ca614dc312847718b10ffe446816f82de031c29b814d0dfa0ffc38d871d1906173421c4f47a79a3c3c5ca44398c9210e49b143ff95b205bc06385370c4a05347a38c830e6a17341ff4f478a6e189437e8477093e1c8c9ff8c59952e4d8421c8067106a27fc4fe8bcd177e16ec5668ac71e1a29fa21ccf37172905be56c8895018e053444b816f093e173429b87350c4a0ffe50f924e82df14dc37e867115b2189454b883515b627fc5f68d4314d23cdc37540c795b2031c21c814d02de219404b8c5907fe4fc4251802d113a2b7479e873519ee20d44fe8bbf10d619cc30d861f103e209c7a34439829a031c0b7886507fe1bbc21c871d16b231662508bd6887321941ff889d0e690ffe24e8bd682df031c0a683ff08721c740b78c58a5e74ff467f926298b32b6456e8835140a2d9456a911b106a27f45df8f03110b101c540416f818e053421c871d07fe1bf40b784a1110a2b642f98add0d3a20d450289fd16ca2efc56a8c590f92333c661886b0526153c0a381fea5db0d24060835082df031c0a684390e3605bc1ff93f1094600b456e92dd0ce63c2e30f8f0b01fd4b7697992d593fa2efc79f4f0b8b52186a21cc3ff018e10e47854bb5976a3c8a95bcb3d18094ace6f48a8aa54b1db43fb529197264712602ce67180a2a7a8a6cb331501419e5858b0f160a297c9b58a908873031c0b783ff0872453494885a120ce4f442e888a90bba) (ReplayFast.packedGroup 6 0x3f6e72f809508ce352423580c71f7711dc24c8491270d397e45282529ad31bf424b8583a53a160c0184d499146094e04a84670b4e094c30d4c499f06098c8eb480586ea50b46424737a1a6312215ec80f0d71094e04a84670b4e002c15e82530c4226349df433786ba29fa129c2bd012a11ac2338097018e0cdc6a485a708ce26343478041001a002c3108e610056094c08e90d31ad23f6c40284910e6d35a643c8b7c9a93225419b4b7d857e114c10b82aa96d71dac35f87bd22711f7e53381a914991d1e6b48834875b219424a8746857b0af41f28865057b0254233846b018e169c31080f5131a0cdc347804116fa0af46a48804857b02542d384670c4203d423580c7066e1a244c6868f0082025c15e4339875a204215ecb7d08d611dc76a87df27b2067415e848f15b62b4c5b58b01156e2b2419c8aee96d720d45b58ad4857b00c411d82bd1cbe0a023efcb7d0fbe11ac24884950e6600c415c82211cbf21d41da882896fb1bf42498497006208ec5be8ad9106a27fc56a8bed0e6a2b6c56b82b91bd2395e1e5828096fb08ec37e82bd050221d41da9220918b444c1e043ad875a0f02456c3e10b0708ec84a43b780820ae494e822086731dcc89b4221847608841404337812a119c23580c71f7509c694e8280818f169c4c690a906710256138809500c60e5c063809708ee22b45be83cb1cbe2d6c30d861d276a34cc5b784f10a56362c1db83ed04f60cdc01f929321c6322c97f84db0e56174472b90e7103a0654976858311894a4e37787211cad397e138889904e2224472f52218dde20a272fc063012a09c45be88ad1e3218841da83cb0ce611dc72f922119973b546658f3d10d6288c51089c517da4eac9d652218dde20fa72fc8a304e1395e6ba933696fb22b4138809500c6031c04b886516fa4ed469982ef252d2df678c913d131a2df4347800f05de48840204b7d9e32188407a898d0ce611dc72b8b7d05de0f0411f8245033200c4020868725264bfc9c38ed50e56126c56d8e5f10ae4c3c1ff934f13822efc995529380621c8438f84a11aea4dd479fcf3d277621aa72bcf190ce60e5c23b87190e4e21dc17783c1033235d44628add26a6288c79f48ad812a018c72b929316b6186c30e8c1b16de03ec13d850b001e1b5c45652939cae025c99980629caf018c04b8dbd2526025c0318dbd26a221da138c271012a018c04b92fb2662395c04b806304e24bec998887704e2025c03192fb26624d42999d331012a395a998d1170c2e372272bce5710ee35e641286171af1395e999852b1cad36f61778dbca2a74ccc30b8dc922160f241218249006204ac007933122a54f7e8c58617272344341e153518c2e442c1e14e57a2164ccc30b8e56a66718841db87649b930bbc6e44e578792090c72b533182b2019297dc06304e2025460d824316b6025c97d925b07814bee1388063012a0f8460d497b83c60aaa138c27112f611dc56d8ad9106a27fc61292fb15a54b76569877315a9332e57e8b0519962c426b4cf3d1ad143260f28349043a066a72fca15141e27145df8e5f21473cf44354ba796022c346658af88b07160c9d5497b8dde1bf45d3897b0e3a43240318095012e428a864c063012a0bbc414887505de186c6998d8b047e00fc8a1497b80c602545d3809712f6428e5fe8d331f7719cc743d2dd15b934ce30d861d0a5603d40184bfd85de4fb24bdc063012a1bbc5d382ef0dfa025c4bd80fb01ea2ff430d868f272201046e881e30e6a12748644bfd92f603d4177852b27e52e9e0318095276a2df678c8877a27a003a392c3ed10c9185667187bd17f905be11f819a812b018c2d085a916fa322ca00816f11320252253cd55148d025623b85a102de2df42538725174e2b6c2d4800f25fe031c254802f0e560734016809509be136c43b8c8b2736209c40f8063012e212c30a80fb04260f0c30f834b079619cc97788591a5f3cf469746159daa16a4413881f0b2618541e5844d10b2036c50a80ab138a238c1a58e87059e29a25d3c89102dd2df62d0816f0b52018c38f93f1280205bc44c882302de168437e845d0a621c7c25b93f10e32018c063809708ee4ec4448866d0b42164c5be93308c2b209c41183c31ba21854994939096fb209c2c98823266634cc9c893df039e37441e58a6915aa3eec16786c511c6285456b8de915b517de3b68b7d1bd105be03191a302dd088610782aa82df16840b78c8b0b52018ca00816f0442168406384a70e52164c23b8ed515a64f6426b9351138227c456a8a6905f6332a26bcba714b908860b780630b42322c2d4940108ee3b5456c92ff193a2b4a0b7c5a9001e018c37e822109b6168426b93f10bd24ccc45385a127e205bc03143ff87fe2b1a110c6fd0b5208842fb800f114e16849f880632666128c298816f896e1cd40b78687112e4ca25b9c8df0e8917de2d082710b2611dc2fb4b53801e05be413882302dd09c68d1806284431684031849d16a61bf43778063012e133c26c8723093a1c6c5b985a9001e209c23b822115ba09c488b90a315b24fdc96ac8350ce64b529fbc61f265203ec9ef4271904e18641e183c904e2395e1f180308443209c40f8e570c26185488b83c304420f2272bc827103e361c72b861f01ea4fce01893ed87c24a5a5b9c5a9001e12744138063012e4fb4343868b0c2a)) (q (ReplayFast.packedGroup 6 0x12a400684771daa09549869363202a20440ce935a812f018c1298c8b012a14dc25485a708860edc3118b55273644fc7d7809707da384407d83390e5e19b42b480410572088219cc06304a6322c04a85370952169c22183b70c4603ec5aa83ed09564e6c7d780970e52200479f8338876f018c04a853704a60edc25485a70886229490d43b780c6094c04a85370952169c221921b112e025429b806304a612a42d384432436193c6458623001644fc23b83b701fe00f435a8e4f23151ad64539310876f025429b806304a612a42d384432436193c0188c8b0c464e6c89f8faf012e03ec70883b7012a14dc03182530952169c22188a724350ede397866d0ad20eda129c6b51132094a35ac0950a6e110c03186b516b2169c23382530c46048c452867084a73f6c44682529fb71ad45ac800b012a094c32c84670b4e110c31180ff007600f45aa8493001a1bf437785371fb5434680a94229fb722745eb873523160b0c86842538d6a2d6423385a700c6110c04a85370c46048c338889704a5329e5028b651947293c56a8a8103b24dc2129c6b516b2119c2d384430c46002c04a812301fe00ec01e85370062124c00686fd0dde189412987352316095456c8adb0586329c14046b58dfa1bbc0318443012a14dc35a8ca30e3e117444793f10b4e22249de4ca38d6a22346514d69958215e45544ca38d6a3f6c37780630886025429b80971946124c6b491ad0ce203d409790df220a0f0c4438827247d46b63278ccb006135a6312922099471ad40318443012a14dc9f884a30b4e188c09188970ce1316641b89ff235a2b5a35acfdb0dfa1bbc0318443012a14dc04b86b516aa196432685831946133c26c8493199619b462c84931a9635a2651d3f10946164470885a708ca19b4311856901f6010235ac443012a14dc04b86b5006203d409783c3104e0bbc1788ca2a3af143400746b59fb61bbc2218095012e1ad426784d90926332c33691d718b315a4306861118b1475e04b80950dde1ad42498ccb00561bf422185371a96160c6b4c04101f620fc00746b580c6025429b802b0ce23f6c3778443012e4fc42518e110b4e19b462c80fb08ca00ac6b480410d6a15a27edc6fd00c6110c04a85370e364fc425185a708ca188c09180fb0062094c1f6880f10023cfc4084d17949a076453f425380c61c6c9f880950a6e110c25185a70c46048c29b88a70ce1018e12988910886025494c91d70ca619542d0862508ee345c031800b08ce11ac31180ff007a462c76a8adb15ae32445694d1784a6110c04a853725323ebc32491d70ca64a142e685a1012e11dc1cb88c51fb619b49c38c5909b2124439580fd0c2203ec007856905de08fc0208d17078207a413b82aa9fb74a147ed8243168d4a6612980950c92475c94286550b42110c29b80970dde1bf438f84990b22018c6658c590c2203ec2c190a18cda12dc85051d79146094a462c34105c609bc4624f8f99e60f02129c0950ca6189404b847704a63e3c396849100c63f6ca064fff83c649b27edd2851996209436b8e1b20153e3e04a92850b42110c04b849900c62ff470d8c58999738443088cca9e7f08ec8504e87a53a0f0262cc623107e402c1788b9884a7025432982530c4a3164233846b1c9e2b6c56c883513fe2fb472fd2dd10ad316604a92850a6e025c031929d221a0f0c1e080fd18b1072694e82431b7a07241384253812a4a1429b80970dfa1264031825304e30b1c138425389324a142d08537047e094c70d91049a93296454581d926791abe51090a28887110c4488d488887352444c8e5f1a9202543398537012e1abc2218e531d0e12a489f84ab0ce20034395802b0686093c86f8f3e9097212c2294e87888602549428e8709221abc72f86730c4a11dc72a8f8f15b63ffc56a8f3d24722b4a743c0950c16025c7434f8f812a182458f87630486018a221c6af1cbe025430486730c4a11dc221846b23ae511c7c746af9cbe352404a86090c0e19cc29b80970dde1c8438f86af1caa394c3af929909463f6c79f5299812a182c04b8499250a3a1e66580628d5f1abc04a4e5f914635267438e5f08ee4c447438095253219346a486730c4a124c56c8ad715a2342c55552fb85c2508a94cce5f012a1894743922195b22b6c56b883513fe46b65f68d4d15a9464609c90f09d0f397c33988951d0d3e3e98a8ad515ae3e3c5694fbba53a0f1272fcd4908d602543048b1f1c82511c3dc80410d2219cc94c8adc9a93025404b80630a6e182c88286071a92094c2544d498c164a14665c83f2216402a41fc2ef047e0f22129d10d2441025604a800b0b4e119c2358253107e332c30d483f90ca18844c6883f076a434a665c2531122397c6a4809508ce11ac0638253012e332c01f803b114a1a62734c3850639332e339847723ae3eec97d8f3f0e5646b479e90a315ae332c54b8ad51cd228841cd88df17022b4a79fd2fb15b6003479f882d03d646449c152fb801a1c840f58f3f270a20b48c84fbba3ae3eea977c1bd25214a5e54b9293a39229a28ebc6870d16010284ac2e310513f6e23587211aea3cfa72fc2531122397c04a84670b4e26346a4846b018e094c04b8fdb2676425289cca850c7629fa859d3e315d542563398477212a1cac3909386a12b003479f82e9105a0de48594f3f88ee3cfc9ba871f25dd) (ReplayFast.packedGroup 6 0x10ac12c86bb088619cc8518a231442289467e88df13da424c5838b0d160243bc12987a50eda010c3a187450fea150428a845f09ee0604758444390460b8c79e84431bc91ad6635886c88871bc4171844306a63172221cf3d104620dc4fe8bbf10da10046d490ee84b310ac18b8f3d072e018c2f987070382110c33990a3144628845128cfd183a237c4f6883514b62c1c5868b0104a630243b686c50c2a1d0c3a287f504b2150428a845f1175110e21580630e0e06ec0e182e3062e38945838b0d16021db435a881f08851ad6586923f001e4efc91f800f05c6189435a861110ae11d450a84ad19fa094a712cf3d1c4a46b29fbd2850ba948fe17180fd0d6a2d6a8d6c1bb21fa06ec1718da9038648fc30e861b01ea46b291fd28526760b8c414923f106110ae18b842b277a20944118f3d27ee37965838b0d160243bc6d48b5b080218946f2886ca7ef20944118f3d21de38946d4442b862e3cf49de842b08023f4e7e9886ca77b19cc7e990a2a12719cc3a3442b88560c5c03190930e0e06fc41393bd277618729dec2f105de209c9de53ed96b64f8e00793d98b4e4efe30e861b01ea1404018509388560c5c8499329036a43f44148da9277e1874311852d22094efe87e93bd81ea00c400785010c364eee99d88a8a70f2c0c6918b08a12710ac03181bf0e0d2cae31284f10c3517de55a8aff001e2a2c3628cc3199e115484984b1165510ae18b8f3d07d210ac35d881d1046209436990ef01fa36a41e4900b078619cc117824f0796428c14f8a23183a4e1c5838b0d0bee2c029c3cc271d420d4c1a44da981fa2d6c80583c30c464a1499d812f0a5a19c2401c6d1001d10ae18b83e90e6a018c2158707136636a407d88029b531c1c4d983e9270e071417783c90782182c30b929d0a7a15642c28e53008110ae18b83e900c610ac07d87071366200e19c82ef07910fa679e83e9100510ae9948063062e1cd49c381c505de05e44d98f3d072e0f041e483cb024200c42158a5b160e2c345808de90eda1b1450a8a0f1b5217dc67e8bbf05620abc11b8253214621b44908ff0885707140c489b30e6a19b4215804108960aaa9cdc5a1250a175486c85cea70f26cc79e866d005e09d413d81b92736200c7dd83c101fa209c9c353ad83da0aac020539b87d20f0441382f1270f0ba49c1c1ed05564d4e0208b2d965a003a994c0630e0d3f6e5f68de8941b0f846e8816e9007100420b88828c0f113435c442b8afe13f499484ad106a28145b28ccf15a90fa6200886d082e3a8a19cc9b30672071218bc42b1fb61b3c81c871d00c628341718707038606ec0f5935302b6056449e83e922260c5c9728505068e200c29e88310c0e20a29adc3831b8d2836367903925aa28345a387650c2e01040ad8dc922160f22215cfdb0d9e40e496a871d00c601049ad82e30e0e070c0dd842aa6a3055c9a8535b8d9e4b5481c80410e0e03ec4d98b4726b6071420d8dc8a6b709ec0dc910b078d10ae87e80fb18c2306c31188310a0a10ac88253538d9e40e496a8040a6a304b4032534f88021ee45e150398fb640e299dc64b28654cde20083c4a5ab142c3ec875e9fb73f6c56e51918c4a4a1442d86a704ae46427edcfdb25aa2b62998c6490b9d304e1eb8c12a62b0f5c42d4fdb9fb62b728f8c0fd21dd3f6e8f88fdb0b421c6c0319315261a4cc4999c5cf0baa02342f85331a50a070c8778706a62b2b6456d85a12662186c2788ad5106a27fc46f86c50f921d0c3bd9314a66320d44ff8bed0c4a4a1442b825715aa4c5641a89fd177e28145b289ff17da1f246678cc31e061de4568886b052629a46ff8ff4a61b0b8c2d0800901fa2d6c04386b50ca2070c1a05299a0164a1215acd8d12560ad28f8cfdb0b42018c3248bdd16b6186c2e785d50bba3d548778707038606ec89f8b129fb71c6c38e87ef00c6229c8f8923f10622b741718fdb088716a4221523f87be0b8c20b836d22462cd41e08c5d063e42dc07e81c30376024c05f824f24530a7c1a3521b8e0e06ec87e51f195ba2b6456a883513fa2efc5028b6513fe2f343e48ccf19862b44435854f0872293c55e8aab14d219f47c084af1de13f6e1ef82e305ea0e5c2f98fdb1592296c5868b0115de2a3431d86c50f9207646bd87a5139a2d9433d867d179a2fb446f8a25197a216c78187790802103494583c1164e045c11789830b76415c3a54fdb9fb62d6c30d861d01ea49a40e181bb235b00c489fc501001d3f6e41a8a0516ca20449fe8a07137a27f449f8bbf13fe2fb45e686db0c4a216c42b8f4104d63f6c200886d285e21bc78187d50cfa2acc52b8a89164e0d740ec832f133e20648bb878a9fb72d644fe8bbf140a2d941ef82e30db62cd41e080fd01ea184493490ef0ce206ec289824f0506003c23a84ad199e2a243c58df723e13ebe283800e9e7f141c0204c1581fa0f0a5acc02f245120465298aeb1af62a1235ac6230a5a444c255cc15078e0a841274443a1de20a438385a7076f06ec007433984f60f12129cccf160108865c98280812f169c02080fb0c45025655d8af31ed22c2a031c3b711320edc446806304a6322c04a85370952169c22183b70c461964005913f08ee025c07f803d0442462c988422180c6094c64580950a6e12a42d38443076e188c0058659012e03fc01d864d16aa44fc72784ab0e52)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c78d840115b63ebc40f88270b4e16a4007868d19093c6e4fe8bbf10da3c6c1688f709f5f1be412c83990ade1cd44428a9713fa2efc4ff8bed0d9e10047d7886b1ee20dd48e48b610ed20d9418b8707036a083c0078347014a28d27d7c9ff17da1b3c33990a114d247246a187690c4a3eba5b0c93517da47245b08ba2a143457c21586251afd22161cc856f0d9e09646c78bc3106a221478d4faf8e0e186c30e81b5037e141400780f300613c6e4fe8bbf10da3dc478d895193fe2fb460e83d123921da44a84bc384b22a5a2b7c259073219b49ff87230ade2a5c41a8f3d0df227fc4fe8bc317da253c5df840114d22b6c85182d107a2350c8e486730c4a1da47d788230b4e1c1c0da93b09f5f1be430d861d01ba0ea41178faf0e0e43bc02d91469f5f06d4107821b21860aac0a8805b1f5e0102402c11d100935ce8ab9146941730549428a0a8adf17cc2b788351e7a27fc4fe8bed177e498c8708b3325662a2258cca6706b229fa2b7cf3d154a2a4c5508a9f14c629ec3b68359106e401c61393e70af215bc207840d03fd0e6656e86f916320e643c986cf0e0e070c12c81bb1ae6070c0dd90a0a1933a4c87e800f0c3a3544041812f00ca0cf418f50a185c21b3c3c992650a0a00c4286800f01e6020c2d480651aa20cf4a0c4d73a4ca14346b94fd38b423f4a6add0fd1ab6003a7e9c08f27ed3e8e079861c9ae7003c2d482e7262525464a88a23074621b41178d729633096438e8b19152d3cae1e882d107453ac61b1836714550e6656e8adb04b20e6456c4e6587a60f541cd8f2b1d9d0e6641a871d0732293a4dacb130c390e6654b89fd177e28145b289ff15aa2fb42f987c90d8a333c78192d110d6153c1cc885b10b2149c3bd840b11ce3b3c4da86410d050e662a786c50f92237c1cc839b13e61d2c795846109ee260c7e14de594920d7453d46f98df2018a6b6c3d1190d329e94e8cca97fb0f1c3aa8bfc84b3094c12c901b0f3e1e746b68ca69baf0f1c6a4c8bb24b5329e07a929d277615145fe87550a163eec8178dd697fb44f431088270b4e0f1c125800e8a8b306c30f88270eaa0f1a12cc2530df609642a2836d18b9151612c8d6d04a61bec37c86ed17fa1c8c1718ca70f6a00b4297853b227a15149344ca787be0b8c017802b04e62d4c45d940f083610642d081ef02de4d4a647c83717820fa25fec2591ada46aa2a2c5a126250fa679e886c84b32b6412986f904b21bb46b6872307d20ba420b8b530f6a14ec2978769072e151489e841705d2186c40f90fd094a37441e5883513fe2fb442c8ada894b0d441a4837709492d4e1f085f784e60f021f4c66d20ce0fa42fb87b50a5e14ec5a9861b0ce635248518a2319fa30747508b0114b64f2c5464b538b262d4c5838b0114b629d45f48a8c96a73cf46538ea08bef00bc1f0827904e622ec1e08fbb104e0bbc07d938284b335b412986ed0e6a096420b8de515ba1ed4297853b0a6a4ef41748eb10c36207c2d390c9276115168498e6484b335b42a28ad90ce609645888a77151e3cf41ac8c2684b30e5c84982588a8b35b439a866d04a61bec2a287b50a5e14ec29a913d0c3e186c07d85a7096e15a45a9454595b20f841298273117600ac6b686f90ed215142d085f70c4a19246478f3d23962ae453b8a8f16122bc41ac91e68bef17542e780910bba22a22a2cd6d04a61da455e85f716222c0c53b8a8f16123cf41ac82cf200e20d46138bc71f8e1514502814725122d945a445f784a609cc6b68769072e096439a8abd07c222ec12b81f31e7a2a0441a8bc308022ff479e89ff140a2f0c5f689ed16ca103c206885910ae17dc08d864311621fda758c2e90c3e186c07d881f0b4e0ef49d990a09bcb09cc13f8de49ccb2c4412cc25914f1379617483c115ba100479e8fd29adb201c1294ccb85d24a8260ad2851911184e55c8443955218ec557425380c6094c22186cf0e0e184c60a831719962d547e583ef0062141489e940099971b3c13d917519963f2a60ac6cf0e3a20044d9876088872b7456c84431bca3cf412991a316aa0fb441a89fd177e35b44128c1521dd110e12980630e0e110c0df8e648887094c03187071bca1cd422181b91ccb2d548d144438e0e184c4d9866d038a09ec45d800f1366071413d88bb0b4e2cb42218e258836375a6f2c89d04a5222e5df888a91770bc48a54613a37a070c5aa4443838a09ec13a89b307820ce417480fb27590c5e2d3842a84a7094c367831708863904309939726f5184e720918b0a1a184c304850522a64f7a221c2530d9e0c5c22185a70b525004285861921fa092c6e48761272e1faa221c063062e094c7d186cf085622eca0084430a0a142c12581b90ec2306c01887eb272e437a45dc2f101fa36a45ad862322ea4e5c282850b00624d44020444380c6003c215c50d08ea1d7c2b2918a850b445c125819b0a161d8415387ea84a70c5c1298b0f16220a1436886d3001e31cc58286c526362c2c5f688df1a9a399431284f122790a161cb8b0f04b229e403187070382297c41a8b0516161eec362931b13fe28145f688df13da2d946a68de91cca1d144928711023614649244259960a2c2c3dd86c5263631cc5f688df1a9a37a464a8e650e8a046c28c88d9124e24bc8018b4916ca33f450289eb106e1fdc1b182850565094e18b85f31e7a) (ReplayFast.packedGroup 6 0x28145b291bf0d7a27fc5e6867b0cfa01bc8a988e0a37f075c3ea90b0a35b149c372512397260b8420b91231c1e0f028d5c2431e66463e5a3800ea13b1e5c282864b0a7941be5f68c250f0e41bc8484fc98d7a27fc6128efd034e28145b28bed0352455c3748b4b11a2235423f89751f923c1c84e88b2a2f31af44fe8bbf140a2d948ce8869028e452c38751758a0a14f28abc3d922f1454e4bb8fc8a297153c0ff511b80522d2c4c78b270afa04ec35550678b4217649984d0d88ee34340314ff784de46fa7edccbd0c7634e47df928b10b50e861d08ad480df19f40374fc9800a074c25987129dfb121c3c386e49de3152c82b43a1812a1ccc3e48ded07423bc46894ee590d6288446f8bed1446271491c91491cba32d45bf852304ce046c2a48ee520ad3bc644e8a5d16f220d26a7c461104e1a325bcc9ff140a27f46128bed16ca2efc8a48e5d193632d4667919d1fee3c0a1d0cd4f18e63b5425e8835140a27f45b28bbf19860e846674461984a2fb48c743a19e061f240a3854f11be07640eb803911c2258c4bb841108be0e844c8445f8a9e118425943a185be0e84778845f16f137b604a8ad2969b333c2a78cc3106e27fc4fe8c25126a2efc3f28cb71e06051c1498ff500722c9c798807912c643142088f61059e2642595c96b0911286e3e98efc900b29546838a868d1b237c5f68c9b16562dfa12cca2114363f6a129d25f069505860178fc881bf22f48e440958d1a096437c889f012a1b3c3cd82530e0e220c5a68fde812b1a3412c889f15e622745858b0f0df22c143dd809507ea037c391838103822aec18e8579104a1c1c3b491e281bf1a3412c8095100a227483340958d1a096444e8b0b160a1eec44f8af3161e29e46f68aa71fbe0b440f98723157615e441a89ff140a281c4a789ed16ca26f47e8809501a6348c5a484b1050e0acc495892d1b1a2d2c1e780df02c20e940a386aa9bdb1a345878259113a2c2c58287bb113e2bcc129876917e603d44b2906727ba1c8c803857915752c5e043906491072c5c6f6468d8df20964346879b0d9e1c1c441911b169b06d40df926516aa2d3288dc6f904b21a343cd86cf0e0e220c44f936321c30fd46f6c1c316aa3f2a58bc27b0f361b3c0dd90150a0a4992346cad91bda0964346880585c20db41fa831d0df6070c5aa88648d1b37b458b888304b2438459e889f0e463cf41f490a3080219cc346876917e6217c430880509e220d46cfc9ff140a237c4f6924b1ae5201630d861f103e209c4024d7395fe2bac77387f48d1b1c8c37c911b10ca0fe41fb8e151b3e083c3468707001e208c6b94d9fa186489430e881f104e367a88dc65716aa218c0df82c30e0e0a04369914721de095401f8cd4a1c3220c12c889f26c537b66f68ad8a1930d4c7328e88a18f0fd443250a197aa3012838caa116662a2a6f6cb1719ee220e12c825317e61eac37d80f51106431c88a488384b2094c5f983ef0cb203d458b879b0ed2220c3918f3d1bda2c1c55b8b010d8a227c57785790fea27a44f388df177e1d14436822f266d3de627887429bdb2cf41f48ded2145220e12c825317e60fbc32c80f5162e1e6c79e87ab0ed23de458086c511060ba41e383c3045e10043a28f0313b22892441cb010d8a296c5838a8d11064f2c20089cd1f76237c91d4f7992ca3a7c75089fd177e3de27fcca571a0e2a227bccf3d184e0fa46f6c673080237b430e4b17913a09624dacc7113ad096612c8adc910b191432188d088571b3c286842b22be15be31181232035096612c8ad88733178458b42598ade221417083990df209641b78bc3136a20d25e1c1c10d9e3fe438349b593fa2efc4ff8bed03822ebc1e594170df20fa42008adb10b21da438386d10da634048a34259978615bc442825907321cd44da88349bcb02940074b3b85c21c1c190881d0da21b4c88d49b5897a379456d86cf05c21be459d87b9136a0c5c383875f038606ec2828031001e020ca0d4b3b8d9e27f45df82e10df221b44358409081619cc56b8b3b0ed20c5c38381c30376499428290c9006137964fe8bbf07d22b6c4fe8bbf2146102c2048f3d097a2b5c9e78b3b93fe2fb450289ed13fa2efc42b87f522c2147c34f8b3b20e126d637d879d26c122162b7825907321be44da84bd0e4622146f288349b131bec6c44e6581120c926f2ce6513fa2efc6f28f79161137964fe8bbf1bca4e8443490a10f7e2a2a850c2d70f7e2cfc52c4de593fa2efc5028b6513da27fc5f68b3310da21ac5238a8b081224946048de510b2215c3fa916107aa147c7674de595161b3c3b48783062e1c1c0e181bb24ca003c28280430062041c46a8ff511661b1c38748859542292453d8de50f7e2fec41b8817140a27f45b28bbf127e2212732cf3d25e62eb473288349f5f22041ae8a590eda295a58bc5a1162d3c6e8b0854f13d633f46674e659e7a27fc50289fd17da237c4f68bbf21460fa45998a89151622043628de922c239925d6ca49153e4da453d49b58ade09641cc86f90e6a33dc4da8b09252a30ca4dac1c11e4a1b3c38388350f3a1da44ff89fd17da2efc42b8625136a209c1c08ff8936b2eb44da93a0975b21ac4dac673136a287a2b7c259073215bc39193da910b292453d87bf17f607648b6814510d61b1c38a854f175915be41a8259073215bc39a8885152e)) (q (ReplayFast.packedGroup 6 0x3c1f88dd69f9333cc74ac00f1baf06c4120828093bf2ae45658a770d7a1214670883518da068c4ff8a050b32165c4598f07179a37bc4bf89df119216ec3c680771d29151636a850d137d050655c8acb154a1af42428ce1106a31b44ff8a051032253c5b2902d02f605f485888690aa61f541d5814103fd09c6339809500de1ca413887690f3238340d380f5106a27fc6128bed0a8a337c57d45458ed2215c42c86250796151266fcab922ba2b2a60dc505222d09c60378c1b0ce6069c121802f19be06c41384cdf8ce6069c1219039001e0f8445d4c539bfe4d7260dc06f0ce63f2441a8cdf13fa2efc81c8c531836375c12593b09baf209c41187610eca1ee430c886d08020f22629c6732072375c1258249276245fc338850518a545fe09680f50c46142c0078da985e236a492180409baf19cc81c8dd70ce2141488b87651046314a6ebc0f5025e375a85bd09d0a0a1d9281cc6d50a1a4b5481c8096a13b0b8c971803099bf2d64162915f048600bc66f4fc980c63334339806f1f924cec018915f16b6306c07a8823106a003c1258dc9269e1d827e4cccd04860b145a38cdfa53a337a74ac0150a42132a66fc281117606c40074ccd8b1242725fec3e7058a090c0de828097230b8c8898bfc96bf402c60a4b238dae0bbc74a4a1ba22e36f4282929c93f70bc46d4457d80522d2c4c78b270afa337a399c1eb068d01be0378ad8874322ec00742c7a22e386a0e4c7871dfa2c8c65e41a7a50a3332037cded113a201c04a87ef0e660e840378a1b058e018c8bf81a714ba294c0e4874114924a744fd8a23183a3a8420b82e91c1d27ee435886f0f7210044fd41c9897a20d44ff8a0513fa281c60e8d3920de2d945df89bd233a311c88d82571fa600c20d3c0950fde1ccc1d0806f14360b1c031917f034e20d43a087ef143612f44ff89fd126a2efc435886f0f7210040e489fb1f924e024fdca1b253a383c6de882505e2475c3af41c994da2a6c0d48363253a383c0e482cd16be41920d3c4bd106a2e4c39c89ff140a27f45038c2516ca2efc4de91bf188e21bc200923b034e2bc455292951f860b841b68b91133e42dc745819d02be00c45ce8f772471069e4fe8bbf10de311c4ff8c2520de069c4fd89ff184a069c83789fd177e311c50389bd183a34e488d49fb880248ec54d8e591d9e2a14083836d172200c44fd826f036e463a8bfc063012a419c39942c7812a1ccc1d0806f058e286e3cb85050b0e126c328853c858f0e840378673058e1e649428c15162631e435e8d0d20c90b1e5278b3d106a018c35e80950e660e8403788a70fde17cc4ff8a05184a2fb45b291bf058e286c434870f1a0e2b6c0d3906f0a9e051c01c8963082247ac0ff4a1b93fe30945f6886d22fe1d049c08a631536069c6ff867d143545fe43687b9140a2d948df89ff140e26f433992630c4a4a1412b8adb17922fb425e906f10b62b4433e8b271b1a479c5a542c78ce64a7416387b910da10047078fa19a8e4432163d29d0ce645fc0e48ccd058e090c799933883934a74942924903920b1c7d052639912457c58b906527824c9a8d5d11305c61004707517f8ce6444c171924922fe46ac6665249a50a090c924876280df2274037524b8a861c3a924c611078d262e35386a5027636344c5857d090e14843724cb1a02a2192037c09515a6293c453806f012a1ccc25e87ef19622b2c56088351f9327fc50289fd140e3074612906f16ca2efc4de8d39034e46fc623911a996320d47e4836706c60d741a988a70d7a01bc04a83a10e6627fc4fe8a07183a30945f68bbf137a3434435886f0f721004924802d005e144c3cb85050b0e4b9429e881d104a1b5c36a8625038e32c45478a771482003c0528be499633f6c42d8cb114d949260378095114e0e843998adb13fa2efc62384bd24913f2645386bd00de02541d08733097a1fbc41b8c2713fe27f450387b90fa61f546128bbf137a3434931924b005a00bc28987970a0a161c972853d104a18943058fc915e21a9c352813b1b813f264fe8bbf10de10044ff8c25140e26f45f68c1d034e3f2442d8fdb07960f0c950ca9b24d30f54767524b897a492a931c0950e6612f403788a7106e27f45df886f08021af44ff8c251a1a309c3dc83a124c600b401785130f2e14142c392e50a7a208c41286d70daa189431181c724d2003c6d4805527024f5c94a5269906e27f44ff8c270fa62efc50389bd17da30747e4885b1fb60f2c536800f00aa0c8a931c0950e6612f403788a7106e309c3e983a124972b6c924c9fd177e21bc20089ff184a281c4de8bed183a41bc0d38fc91fb629b491d923f95363b3c6f9c6451be548ee88982e31c1f0f0c1e080f51c1d01be44e806ea473095c3c650358f2e018c84e406f9bda025439984bd0fde01bc5268a5d114e294c33d867d106a18ec4ff8a0513fa281c5f6906f16ca2efc4de8cbd233a1e245938d8d24722d2c4c5903480df20d44538ded012a1ccc3f7806f06ce2af456d8a0516ca46fc4ff8c25034e27fc8378a07137a27f45df8bed097a2b4491cc67b0cfa18ec6c68fa510b6479e4c581130afa1ab2037c7ef15b627fc61281a720de28145b291bf140e26f45f684bd00de2b0433d867d164e36345a5898b0c8215f48a9c85b02261ab2037c9ff184a069c25e806f15a127d636a89f480df) (ReplayFast.packedGroup 6 0x7260a0806f0e522ae40e48729152631c44dd8a151446272c623886f114e2abc71c91eb0c7e3efa0e4c06f0e522ae40d681410fde072453288a7155e20d44ff89fd17da41bc5df8d631bfe2abc623886b0faa20d4500911a8eef0ba420b8589a53a383a0e4c5a10e52096c94281c90f2e1624031933283934a1491d909d00620ef47e98b9100c506b656c8141012a01bc0e481ac8b870b441e889ff13fa2fb449a894f20de2efc6a189cb10de3f0c76789210232043c18681a3127506b656987390e5207cc3f786bd0b862ae456581ad14ee121467081ab0346277c293878d13b627847838ce48b871af439487ef114e20d44ff8a0513fa281c60e8c2516ca2efc4de919d188e170c55e8bbf20de2fb45e68c250d7a12146708c9f04d21ddc7ed8a6c8b87170c5544777a2ae068c4688f0713e2184e17f85b683931ce40a0809500de1ca43f7861303922bec55c8acb035a2a9435e84f319c220d413489fd140e2efc4de886f1f86229c4cf8af11e0a1e320e4c141012a01bc0e482f50e522ac4561883513fe27f45038c1d17da2efc4de88a715d23c147ed41c98c260bd40a086bd039213cc453883513fe27f45038c1d17da41bc5df89bd10de1ddc5608a950fb7272c8f5477790de41bc5f68c250d7a327c3c48fdb247d072635e82f5028201bc39488a7039116262c4903483932aa441a8aaf13fe27f45038c1d03922fb45df89bd1fb5184e04a806f0e52184c55c8acb106a281c4de89fd177e2bec0d686bd19c209a439c81410fde13cc43587db0faa2bc4782878d13b627846c688d9027643a2309c141012a184c17a8ac3106a27fc4fe8a07183a2fb45df89bd10de100491d85130f2e018c6668fdb15d1184e03786130eee2af23edc83513fe27f46128bbf1a1a21bc66691aa8eef1af41718ce1033a0f7c8e2461380de0504394883515521af43f789ff140a27f45038c2516ca2efc4de8d0d233a311c4378401247633342e1c61313162aba15ec02f25dd09c62dd85b300f232e20a0c14115b1096e3cc8bfc82d7090c45d8e9482830254037872903e617cc0a08ed502d63b445588af515f620d44ff8a0513fa237c5b28bbf1986333c78182930a9e3fc4257814711c224844c18915195a06040f084070652400c3bd825d142105ae0a080951daa01bc39481f30be605ac5818ab91f1220d44ff8a0513fa309446f8b65177e330c6678f030526153c7f884af028e23844908983122a32b40c081e1080e400c3bb825b0dcd05ae0a0816b106908862d085ce843b00bc0de82e3252106b663c8cde82d72de456a4141900e37b4110806304e21ce4339806f0e5207cc3f781ad02d62ae45658aa50d7a338441a89ff13fa309466f826902820bd416881a313be27c4783852713b61e320a0cacb15721af4670883513fe309466f8269140a2d944a78bcd090a2a9439c87ef0be60504578867b0cfa087475a85c31df5087640c8599205a05ec0be90b110d21f541d583a311ae04347c5414195962ae435e8ce104d21ce43f785f30d3a33340a080310a4e041c77d41ad8b424a1460a861b0a0a2c4c832416b906a09c41108fa30ce601bc39481f313fe28144fe8bed16ca2efc0b5821d057a18948a88b4313fa2efc5028b6513fe2fb400786d70fb604cc0d6867b1c7218ec31f8a67233a36342f7cd6311a106b64ff85f3035a0b448bc8950857b216c42b826b18a508767d180630ce6333499d8031057a041c34e89fd0ce6087400787db01de18742c98a6905a23b1210ec9fd177e28145b289ff17da17cc531800f1ac641bc8ce87db11a245e40998bc91b1905ae11082710ce601bc0b5821d0bde2d0e2d4861d0c3603cc5a145ef8e520bd42f789ff1f4607cc0d6867b0cfa10e44ff8bed03e61ca47d182f5035a38e442d885704d61e1c72747db8dae4b543ed8040835b30945578ac1001e1af4837848502f2327c5cf8789035a40b44898ce58b8623622f7c9ff17da2a4c54a8a9b22a244dc2f7885a843b01bc138822113fe2fb47d186730c4a339442d82e7079640cc2828031025a0874375503385ce16a431180552609087610e831e9f47003436a917c99cb09c44ff8bed0c4a216c037872905ea08840b588570bde0f543c3826b19ca19ec33e8e4e9e870b940d9930a9c9f27f45df8a0516ca4d72672caaf1582003c24288d102f23c1c63645ef8f0e27fc5e68a93152a12142dd8117251505ae0318673199a4cec018816b057b16a47d1416b8ce64cec8af8063199a00c400788010dae4b5417281b30e524f940b582bd0bde02248e647db8fb64f92110c09515a6088456d4b198daa143423a8ce51ced088633982710442018c58c8c891c9e01548324e4f9912457c015802f1e8603fa58cc0950ce609c41108b1904ae01bc3128e4f106a27fc50289fd17da2d945df8c5390b6215c3c38fc90cf619f462983d526b93f2654d8d4314d9314e6298a629c9f18940de883513fe2fb46798d1d0c4a0b147e486d50a1a393a58cc5a1005e19245ee915f20664ee4935422184e219cc4538adb00de20d44fe893f177e27fc4a78bed16b2457c01582212072003c2d4861d01ba489407c8e2920822a5c9b98b1914fe41bc91a5039858a1b5c1208f331bae1ee41e5885b22a22ccc89c8f5703ca49b2110cb5922be01bc162802f037a40e42d4861d01f238a411e8220a073))) (q (q (ReplayFast.packedGroup 6 0x227c3d28ad7051a41947aa8d2919110a3641a8f3d13fe281446f89ed051a1dac88e87f509e215ac29e9364851b28145b28c371e7a27b44ff89fd177e24d45e68a3b15d62b141b2828d00ee431479e8c0707d2411434f867d0526034c7b747a594e629c43b58cdd106a06744ff8a051752237c5b28823104e169c2d48b81186e003c1178b74828301bc0b580951daa22ec0a682df0e5a12f439786250ca6195c5aa864d1e7a07cc4ea87a502820a345608a33158a2a541b2876b05a243ac7e38bc7200e466c22d8fc30a3a2caa0a0c83513fe28144fe8b65177e30f40a08c3693ab3cf440489d508ff2af45a6828d906a27fc50289fd184a2f3449a88df16ca2efc61e8c37172228ec3b58caf170233647818f81235211fc1469074969b28f457f8365133228146138b6516992e461b28077193243147b08c0712ea117a4eaca7314e220d48d289ff033a237c16189d482d7018c16f809500de1cb40b58b91005a00bc2828c9f22ea15fc8c5881d1046468c6324b9185be05ac9b241418282344a3d2ca73147a2bb45638aa113320d9403b82d113fe2c842d88fab179a165c2cc81a303560f3c4598b4111aa18e42dd416b8d7a22ec0a682df012a01bc39684bd0e5e07cc31286530cae2d543268257106a27fc50289fd16ca2efc5eb82c30f4a1efc61b8c3d157a05ac4358935179a153c0a08ad1146a2a5c33e807706ca3e147988f4e82d7090c5a3816a8283153c5368a630cfa3e145998141172105ae161816a8f4b20d44ff8bcd14e62b1c7c08a73147a2b1c1b2899900ee32644ff8819179a24d42d885bb033a2d041408cab04862a8230ac76b21461e9430a8a23039e0ab44e28d83044532fe14f819103e122ee45d8ad8975327fc4fe88df177e447467184f1197d27566d88280917722ec6ed809500de1cbc396838d003620d450289ed16ca30dc0e78ba90ed62b5245dcddb012a01bc397872d05be0e3400d814d13aa138426d8835140a27b45b28c37039e2ea43b488bb17ae195c8ba48bb8f7e20d44fe8bbf140a2d9461b81cf117621925d4c7bf1a6e270a45dc38d16aa1e8c1618dd7044637545a3800f11762a5c5998f9715021004052834693ab0254037872d05be227c4ea83e517ae0fdc1fc8ec10cae1414031853d0afe462c40e882318c927566ed809500de1cbc396801b13aa1da45d449d593aa219416f49d59bb60254037872f0e5a0b7c44f838d0036053432b8b550f460b0c41a89ff140a30945b28c3713aa073c90e858d0446156c6ea87629bb701bc56b4d458bc2173a672c8190b69337e2d091b884ef09ec13b822297532ea441a4ccd81163ea25d4c7bf13fe281461289ed16ca1fd42b589d58d7a1efc6868ba8829b2b6416f809500de1cb439783f50702275476a8f3d199a337c4328769069e339441a8c5d063a27fc0a688df09e21d0c56a4ccd9daa0fd444f838100363334432834f19ca3fcc5d7831d064a0b9c0a682e5011a003c90e8c8b0a5e11b43d984e705861e3406681f1054a114a666c38107ea195c5aa81bd05861e349b0831d05ca07c414f885f0501275616f83f5012a01bc39783810e5a333466f88650ed2270c0ce831d104e0fd418e832505ca2752672c769232d27561fa88650f422ce43d189d50106475c82f49d581ea275484e4cdf87020fd43298b550cb206f4a1a4ccd87020fd400d8ccd10ca2ff459c82e1011205c409892df1ba533361fa865716aa217c0de82c30f1a42949b08dd703e132e63aa819a993f16148ba4bfd90ca4d5c0448b3896f3100488f42df812a01bc9d4883516f202540378afd16162c4435e82df15e61cbc3968bfd14f21df425e89ff184a351460881ab18a531e64df81a698a72fb442c82fb1bb52ff65798b0b15fa2c443be86bd275212f41c09055106a4b3c4ff819d184a2fb462e8d45154e38e46648d6510b218fc1e588d5063a25b479b845509110b7e0378095275220d434e806f16f22c2c04a8afd16221df435e85f313fe30946a28c1117fa2de4588809515fa01bc58589ff184a30446a2869d0efa1af42f982f517da216442b82670236148c16f89a897fb29e40d58bed10b2215c1ec82fb0a4640dc4d442df97da216442b82670c8a414c16f88d0973f4a142e74b7996f237b226cc6b909b2419a0f1c1e3254d2e4643689910526060c48b4b7980de4eba5a1c24b03352c660928127063d28062f091288b5b3c1c96188aa80df01bc56e42df88fe16b44c882df05ba22aa0b7c2ef02dd277e17783c693a738941e1498b85420f0a4a8c2d113e1203e11d83c0900f274c7bc45b1984a24d42d889908fb70024049478d870206f411145c399ea0bc4414422185fe31d2037c89d00dd072654b82d114d10506473897908bd01be2f98095028201bc56d8ad315aa1f244358ee5263906b617591b480df2b6404a8ad3167a08840e481ad0e7205040378729114e20d44ff8a07137a1e344ff8c250b421af4686933315b6311c4ff8bed10de41bc2e187db152d1e36435886f052e311c3c68ada8b872a6c2e18a6c8f1b4a1412b862517da41bc8c892a110b5088659e88a7035a050403786bd106a27fc5028c2516ca34343c6886b10de1ee42008b23001e03f4178900b250a08823c6c5a10a1a2c6407a86550c41088639482c90f1a08842f8838d253a114c06690648f1b1e5c282880f0a79) (ReplayFast.packedGroup 6 0xede4ff8bed0b421be44fb8ec51f2a322430d90650bc203bc07c84f11eaa3bec018852f0a020edc3834efb83861c1c3b489ff11be2b5c56a8e638d8a398a762c6251d8a4a124fbc5a11dca3e5464484e109aa27da772c655250a406c792826f0ec135fe03780450f4a33bc37c8735106a27fc5f68ee5110e207477d8625250a06fc6bf87069df720d44ff85a126662a04534835916c22a5a4fbc0ef203627dc8ba93c093a31be43d289d09dcb011437c87a500de360c21289d18c4a2744942425580de011437c803d131e4a1432a8625007e1e9467789d10e4622f401f8255110e207469b8ec590ae1da438381c3268134de28589be84ab1004222843d1a6e215c3b48faf110209540e1942b1b1e491269bd01b1a6d33be4178423110d274639a81bf058620d44ff8bed10b6215c1e5876904ab3c9438382550501138e97f8c8c808b01bc44b8044817b02f415942bd870206cc1924045808a2b6a119c381283101163d28045046509de15e8b1284672b5c56984391ac9086628292e6829b491c44340458f4a1cb402287af00c6419c3d280451daa1684396821916122bec58187bb0466053430d423395e22c0c57d8b0925fe16ac25e85f30c4a502c41a89ff140a237c4f687430fea3c842a08ffb1716415a10cc7a5008a08cc13b87e90076086226cd2ff239509de3d280450f5e018c97f85a10e5a1cbc0378277084e221c410883513fe2fb49d588570796189464490650b9e05242f08f550702114c10d831c84ef1e940228219a5fe472c4e840458f4a1cb4022864917ba176410c814909b1086632489d0808b2b6c03787a50e5e1cb411992470089085e1618452808b168410b87b90fc621cc020821922be322482880f901de14143a6875b001e00c4031817903620b0c14083cb08920fc40d68277039e20d46c789ff140a27f45f6893516ca24fc858871115ee2a745748a8714de389ca2086c71dc601148d7427784ee138c2e74219842e1f8c0208625106a27fc5f68d7f0c4a27fc5f6885b0796309494282c30b42018c6eb82190a1a1d6c3ab800f050238d40ce93491822302c54e421993fe2fb442d83cb140a2d943dc8623029203e4229800f07021b549a48475181612b461d8a9c842f221c40e8821043233bc8af8c89240a052407c80ef0a0a003c01893c1048249b4161827f042e114a677c625250a19444df850d117a35fc42d83cb058600ec6eb8761001e433c9e68c71a692302c91388568433221c40e89d10c4a4a144df850d0976086445e8d7f00c5086645e86510b1a4a14161862510b60f2c7f0827300822df415590cb043246ea119c06f112e08ca26fc01b19dd08ce11987a509be20d44ff8bed25fe2b6c21c885692df2c2457d91a5160508ce3d284df0f5e018c396872f007a3b544c785ab25fe12f40f98625250a502c12b8c7113ae27ac50a885716122bec5528b030f761d143fb911d04660acc4b78ffa89bf00f43d2806f0fc2142c26f8ee51df6284c3db88231d893bee016853b1e153b963d284df0a1601bc3f0803f0ebe1d8c41186d7049a3b1659b889716b1137e285806f0fc200fc01e872d0e5e168459b86230caa4a146bb93b901fe26fc00482c3103a221c2118441087a07c418f8ec504fa088c27184df0ba53b162d080630ec6174c6ea84e304453b0671b9065011617c275ac431001e27ee2d489fa9d2b070c94293329c9f14b431145c58b8a37b65278ddb86ba2a026d8ca670c7629b26c1cc8920ca054c9dc42558da6095269bc6cf272e344e3b090cf0e0d327e1788b74972330945f688df172131e62858c7897970b5c1e88bca98cb185c29e4ba9859e3dea5c8cc9b1cba32d43b991490a460f2c08d82670782234411789810e8a41643a44b758c164a625a6d0b316052d064178fb896573cfc28849f585a23dea4eac42f1646003a4e8d3f9131f168430e93b90ba9031e36a850d018d24c60158fd2925f208418f48cf8b4e27d245dc07f001d1e9644a806e8c9b022c66f457b96ca27b43e190b1050e1fda23fc77f11a243141858f070dc616da16fc7c30fe22744593428d80e22d020b5c77f04e101be0378adc829b13c44da911c812b417c832406f812a01bc5694141852607fa05ec987125d01ce35e8b9d16821b92037cad9012a01bc397872d097a0b7c0a688bb02820a343b481f30be6193479e87a50af62b5c0b585ab0b4220d44ff8a05140e275423f8ba9184a2d9447c80251476424461e836502ca01cc22b80bd09120064467897082d720d479e86bd03e628144fe89d508fe27b45df87f502d618f434f8cd9158915ee44f82de88ff281423f89ed16ca008c01287f70fea30f461b82870a8615ec498898e8f4b1af43d2464d812a01bc397872d097a0b7c0a681410ed207cc59c81070c9a376c41a89d58f7e27fc502847f184a27b45b28b9d21221fd44a68c3d035615c4014845712f212ca23fc7bf13fe281461289ed16ca2e7484887f5187a06ac28e847e8c9b1af45398f71113e29b441a8cdd13fe281461289ed16ca1fdc7908c3704c246a43ae447f8a863d42146c7690be618943298b550c9a1e8c76a816b9e7a11fc79e8a7314da29c4533883513fe28144fe8c2511be37bc4f68b65177e32dc88e87f7187a428c781904520ae3e0c4c18ff0828322ec0a682df012a01bc396806302d63b540a08f3d097a)) (q (ReplayFast.packedGroup 6 0x2616170882d007610840f58e208ae713dc2b98ada908b168432485db0b9d15ce5698d4f15b913de1708373105a16847288ec51c9a1cac871800f162e021c94281bd2649096612c88910089096656d8845008a3c2c390871f1e0a17cc56e8aab1f122b5c79e93cf0d3a2a5c55e8a4f15aa1b142b98a231442289412c8cfd11be27b42cc8597199e30247318fd1116612c44c284f68ae721ac4368f851e3615ca7c4d37515ae2b54555876d1e7a10e45e7857915a1356e17291f2908b3c2c7828d5b085701147c486cf0e421c7c01086f9103e20844228843085605846c487070376499428585051f1600c401d800f1632020c079912b1f5f02bc0324d5b808a1be418b86cf0df23ebc2158e511ab53ebe41383851b110c5e3678707062e06ec6ad4f8b8fd627da7c4c6cf0df220b41b982e11aa2362490d4f7989062b725e7cbcf10ad3dbe67e8ca29e1701147858f2191222b72785cf0526f9353e1b984831a9e2bfa782c8a300893b164168ec49db706240074ec586e63944170933f1052430436a8d009a9f20b43e482e11a9e27345108cc31e06073c2008e209caf47bc54a4e239db62b726d8cab30f922aea6cfced115f935fe56287c9159933561aa8a749857186c6158622982f06fc140428d80f20a32022c04515b12ffe3d681b90e0d2d862b0851093df2ffc43249d1805a14423f9c1c1282d1d36329898e8c3320bc21988868c1b00f4005850701fe188a252cfcb0c3a09ec0908030808b0114446806e87ff148c8d6439f8d7a29ba14ec1bd175d09969e58a4484ab305c50a414d8eda398a02ec7e11c450116037889700ba053402286f90f4a0a741cf92170fd20a9c2528adb106a28145b289ff17da00ec1ff82550b4e16a487e874d04ca35fa12ac83513fe237c12a922087ff20d45028b6513fe2fb440e8823104a43bc306835115aa35fc6a68ad684ab18941ff8b4d0c361db412a460d80b63354311852d0c3912960a687a500ba0e7c3f4803b008a1be44c78651094a14443688adb117a3b121cfc7a500ba0534022806f007a1584252883513fe2b6c46f8bed0ac200f43dc86f90c1a18642c990fd0e9a0ffc8a88b4d1bd21b144f9876d073d1d3642b87690e0e06ec9a046198c46186c0918d7710e620a2306c823104a1bc4311861b2772189442d83cb06464d02252c6f90b42263c311865501fe20d44ff8bed15b619443128ec50de24f349a0429d80ba011437c87a50e460a7441a89ff17da2b6c21c885b096e215c1e589ef15aa0e043b69348853b05343d2805d094a1fa414e82a30076011437c898f0c4a4a1456d81bf106a27fc5f684b710b61bb472b44a5808a01740a686f90f4a1584252883513fe2fb456d8439096e208c41286f121de188c02a90052681129601f803d008a1c8c37c898f13a22b6a02ecadb029a01bc439805d008a367c391814d00de1f8c3f086cf0df21e9441a89ff17da0104252874d0e0e433c8398b470eca14143f985a90c1a186400781b9037600c474f8f0522a22d846d84f0590b6109c0b483cb02ba114c09880c101591fce4148bc5031a003c0e280f916b21872252c6cf086a1fcc41385a70b52366425d800f0bda0074273921d0b1a1e742998707031212923f9c6cf10523d5c8af8b590add017656d806f008a1be40a68d9f0e461e9443987e10fc601040998f050b421b3c4148bc51eae20d474f89ff140a281c5f688c1137a1d343838427033a06340e2800f04ae03e402e8c8902ba18940af93491f92215c35685710fe62fb47858b61220e29145308d8d03be0802785ca49205229ea782c5a10ade1e7c7928efb84de2d1a6cfc045029a2b6c37c806f0fc21f8c3d287350972233c41a89ff17da1b3c020874d0e0e06d400785a901f218743128d9e8e9b1da480d874d10ae03bc312861e9b3f01bc21386f90f4a1cd45e186cf10b6215c1e5876922e61c1c0da821b24ca114c28290f28adf14348af856f1f452f0e0df8f2484ab13c4731414d95b601bc3d28cef008a09540a68723178620d45028b65244235fe9f483ff169a18eca104bad975a2a843dd8a9e9a272094378831c978701bc0228cef04aa0534391883513fe2f0c5f686cf0df2491c443881f1042344c31291510c3618748af85051afe00ec9dc93f50ed21bec8e48b951b6135fe4fb901b01de0102689c6cf10ae216c3b483cb0ebe1d844fb87070a0a143411e8247007626cc9fa8031001e020c18f8065070602ba5e1c6cf007a00fc28587670ebe08bc3b4901b17861004443881f28122cda5e1c94f17da215c31291512272187c16b80dd075505360a682550f4a1cd40378045106a27fc5f6843910b60f2c37c84b7103a27bc220888693df20d44ff8bed104620943788ad513de0c746a6934893df18941ff8b4d0c361db43dd84f11b3d12de42b87690e0e07049a0414d808a01bc3d284b7248e01bc02286f90f4a12dc12a814d103e20d44ff8bed13de00ec4fb8769212e497480d49f78d9e344a4f7c6f90f4a1cd403784b70972233c0a6881f0d9e01044f7861b0c3a14149fa901b0eaa04740908b7c93df1cd415f86cf0df208643388129024604bc5be84530c461d548b9459187022f0a25bc6cf007e142c69b87670ebe09343ce800d076f164425b89ee84ab0954022806f0f4a1be46bf9247110e207441a89ff17da0edc4c78ee51d89) (ReplayFast.packedGroup 6 0x34ee80d929d24a9286e2868d471caa1d7a16dc6cf105a105c17483791d723f641a4800f1ba2286c1f1901a85b3265c47185b305b60b6483c432f83b22b5c7cb87bf1446250c67e8d3b065d47ae03f80a300c92dc63db831716e1479e3488eb4a3af1e9c68c51cd805a00ac3da4b438d9e0b8c0dd8b42a38b00ac0e18b88a377444c01880f5095546e66798a2086870e2c8d642c78d9e1e7428294472316343c1a187e7058e188a8dac721071249e28d6c2e32226445418f81c3011200c284ec79d213946ae38380630e05469e805824ea33720b41748348802f23244688017034a081a8cbc63d23230594353518fa6562b5a67accf51fb145fe0209179886245e28bed2f722f241f602089d593aa0bc407e907ca2f303ec6e4916f80761a4475a850d012d27563f1824913aa1b54899c50d0ecd40a6437886b08021ee45914eb98daa45ba643c899167527dea0a8acc82f705ec56c487f85ae3ae222ec1c10e4621fa05bc6cf016d05ee44c8adb2266321c451889102f6395444c8e530d8a1aec3398b3b15ba2b5c21c8ad50f7e34c43b48e41231627dc58f87610a0a433c22e4c8794d22a5c44c88911146321c56d82e102f6395444c8e53070a19cc55e8add15a22b5c21c93af0f7e2b4c4358a2117da32f442d8d4d0ed20f2c56a831d0d9e4572643c89915b622440bd88a31caa2264729867315ba2af456b843915024ebc3df8c871a620b5c72c8ad307a60f543b487830eda288c4688ad511c63c1c4fb817900c640a28bac2d7150933ce5e68bed19e62642628c1c118a144ce8998ad8a2e70dec9555133914a44ca8aed0cf0ec144ce899867305ea228c4488add15ae1efc4358a2117da48044ce51498f762b12039cf8100e544e629a858ca26f0b0c0df9036a26705ec56c511b80f218f42da510780f216d2469c78103562e723e8c7d111a5434666491068ddf0b84868405d81f2017227bc6ef09ed3a560ad911a9c8b0fcc72246038b2a180a424c7ef109111fe3c0847e987f1b4461f4ce7904e339a6d4c5a11d292e3607e8da883270db45c6405d80ba064a7f2c8671fc912ae17184aa941b0bbc506511b80764ae2722c02b1c89044617a811083b71b240ed4ee58d9e3b92596d0fd165943268648e9e918b00bc46251118b9a4daa87dc15b226543de36292d095330b4454c4ccd8bba3332326c6550c9927563f189d48f1b0b0c3c650f385a24f52874c15b271543561729342a16b16949475097905e469a73dc6d31cf541d62d292069faf16849334ef186c63f5a73cc6d71cf12ffe3698bfe8a2f145c778506786da4f1a7f4c2e51fd1416601f9260a0af145c82b46b382921aca828c14921ed40e623390d49e0309fc780502185a218ec8108d42a06f0e349084f5b8f363d6a0edc7c303b61c4281ac7c1164d1f363e681df26e140ce023893aa05b1b3c3cd87011fb73f6c38148838d9e1e6c441870282f722640bd4b879046169c5c34dc38a5e1eca61fc7011b8611d25c6c1c1175e112c11645eb9fe2070411ac22d04520afc0f8417b914a2b6c0228f7902f60e1444888a31fe22af421c8a9715ae2b748148a81105a214411a91fd26961b3c8018fd921f508d656e8ad70f7e2b4436d85f31b3617ac80184bd15aa1db43628d4d142e283c50c89d9177e26f43a187451f2e3d045c682351f863d8461f50298f7e2a5c6438b3307a60f545118a2119fa2fb46a6885715aa1da43c186cf20021c0c46a8a4f0386341c6048fa30d8e003c02188b299e733cc5b1500583822eba801c6cf1aa13fc60dd91109adb070443fd2790e2f1c142498f3682f72b6c0228f791ada2244416837910a22294451832710662af421c8a9715ae2b44534887f15ba0b441e887bf142a283c50c8111132e24dc67e8bbf137a3e5c6fa886b1f0a3d047e18d8d11c2251c4bb817b016647f41b58aab1e6215e46a986ac82f72af42f58a35097a01dc650830d102a117c7b0817b0e2d35b64528adb152e228c448843915ae2a045348add0f7e35b27f0c5e724813f6e9f88fd3a88e3f2686787649ebb06747ae4fb9825205727c5c829031a1c0a7c4c39304613de64488f049e172bc4574941315e53c164518b3a9b370b842d485a7216a3b6c6cd409380aa047c0494ec594be3b7c5234b63859a20645b1831e82c31af40b04e2187e604b44974161890a058240dca6f0ed629c20b0c81b0b650116022889902c12f2e767886c82c301144488f0502c201149a68f0a974b2b5c7bc8ad2973f0a940f8457396121efc588443595ee1efc57e442b977e246a18bc53b0f6d09663be8bca82c301144488045070a3c2c37c82590b42011418b881d1042210c0b08b9e862f3c2c12c86f9008a16842b9804504b2168478586971e0a1be4498871f062e10d4390884515ae4db43289285038610ac0438b93001e344c306870709721da476c84f115aa398c4eb88df19fa27a49f492fd1b3a493a34bc6d30d2d10ae0e192c124e21c1a18bc6f9203610ac18b4b3b95a64ebc56e491ba87e2bf2424cf3d0f762c12376cdb308a510d612c85a1008a0dcc17084350df21c8427b8161250a15ce42485ce89ef1bc43768b3a886b0b840228373105a09642d08f050ae620a427b87af19ea018c498891b0db206540c78ba51c424c9421a808d0155246e170882d10521834239924d1856246a6a7c087001d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d407d8f3f001e0bbc02084fd27e5283603085a10c3600fc6c5803b131e1684030861b007e362c4489333084a225430e8d4b01ea486c50690ef20ca173c5a78f550e6a033c06682bf228a114c9ec8b6f001e39ec4bd4a0d80c222542d0861b007e362c4489333111a20d456d89ff17da18746a58425007641942e78f55019e03348a293d9001e11ac1e593aa907f20bc5b64061912a018225bc0f50256262c93e446b85de01041228255a5ee0f02030c8910d121a3c25c867308d6018431292850ca2194c3048ed915b220fc9478a0d103a20844178a81096e444412a8b9323e509565348255268112de8fe8735106a2fbc25b4a0d95b2168450686971726070c5d3cd1d001d283645e9340907f018430592850d1e283497b883e941b1a3c25c846b00c2182476c8691193e0102030c87500c1163e54b8ad71882319219ac7bb15a90aee1c3927880c3224423585a10b1e283488892cd01ba128424c86f9111a2b64348868f174e0184079805b008220a401886f70de610945ca82bb066a0a041e58ad718cb20d456d936713fd0cd654b822f053e0d446c7833518834cbc56d4ba79cc2003c8e686d31f15283643a858f0b4211ac832905f0d1e283400686d30a2220a42978d5c941b11ac83288910d1216842e785f10102022c954858f20be003c93e86d110522d3c9338735086645ca2c7c46b0d1e163c78c849909424b3489e80f50062003c0dc92f70da628322c7c87508d649f42d08dad11221a2434784b9085e41942d085cf0be2020400790ef1d8111ae34486731122163c448939908d6224434485a12666223497f8da5106a2a5c4ff8bed25262b6a235c8910d1219cc235858f8c4a194c620446b90ea2244874925b104a49f42c7847708d61b6412283c10796223456d8ba7106a4f444ff458fa4b649f4412889121d21a242c785a1266641942e780670be24aa4067808b069622343d78ad9150220d44ff893514d20b3c1ac830b1ef606741e5858318ca0f0a92dd0e911224e6492d52a19daa20d44ff8a05184a2d943728af716922bd292dd27d11221a242d0868f09723b0441485c324b53b062d084750c2e14047dd823b1d8200c26d3cafb14ee40c452e420b8586114c1058280956f4bfc9508835156e2bbc5838b0d154629d42bc83d11b4d4a864ff8a0511be27b46b987430d7e2bdc5588cc515d1096657c8b0d14b62a8c546825914e94a669838a9a98834bfc94c8ab715de2c1c6208b0ca53320d44ff8bed10ae4a3e5848af11a162ae2938c52f10c949ae3b591e2a4cf002c24c933305e5498e0439260993f10bc64f800ea28b0f8415d8452993745142e7477396022be45868a5b0ee61afc64d9263142935c60b68d708ee72c0457c87731619498e4e28c1d0dce3a840d48a74a4c30b8c1a083e704de0f1a92ec35715313ad62d0800b05e203f475a80af16b6479e2e48064a023404469d516f8b42173c2e98a0301021b540074a0b8b42282a1c9c5e3072531e62d0868f0fc2142c63c86230daa386a5fbd16f13aa16845fb80410daa1a3c3f08c78a2df00f48b74bf793aa479c007804101fa2fda92ac7bb1b4d493e3678e2ea49b08f415c82aaa49316843058a030b92209436a93a6a2632ecc3b18bb322621d9a4e8c5a10baa417c048847313a1018e8988062a48f4a148325245a1ce0f125fbc68f17ed42f685e89f8a487169c286922ca4831da438092fe9d372a8474d8a8a8c1b188c30d81230c1948e601d800f05e2469e8d383c89e7348e4563479984861e643b04e4f9e722bf26a5c0fd16b6393c6a5523f93162e3291dca6f059e2a1a91cc7bd15893d967b28af2a46b0df419747b585320f022fbc2e3222617dc3da523383b216226a4cd491315340e4168d0298970bc462552219b9621ba90dcb5b048a08ec9f14f6f95ae301c7b78a22a433443441452138d9e090c80d8764a423349487e4b4fa3fa2d3c38051d3859e474a903ca3d090628e2902c8a5050947fe6d688031ae947f6382827d0e0147ce0e1832287270e4c71651ef81260c8a8f6cc0b269144ee016802b0f6d34be6978856a0f7297454781d9265941e629d87b49f9b0d5c6844e8d83e208aa160c2c11c83079c1154dad8da647b24c5c98b078d2d3642d8859169a1dcc9874d4785de3f3269dc4ed09d614c42c643898e420e242f54d0386fa36b250dc623246618721a1c4eb08d6484a197c2e90852486216dc81b14e5073613d81cc850b22444518284858f2c9c8628f60850b321c451883302f60a145c7838505c60f7c18f8db5038606ec56e889915b62af421c8ad70f7e0b1c56a934b095635340498a1523fe3dba163cb8f149e2b7416d82c7150248ec1a18401146a0d6c197428591322af421c883302f629a445182848b13340c436447988f2216a142cad115ba226456d839715ae0a1456a86c50eda44ec6a68a15142e283c67e89d9177e3a346718f97051e19f433d88e1007225dc4b18411059e27c4944845f18450a1656e889915b60b6c1638a81143616241428401149e0d541974a1b8d9e2b7456b87bf104e0bbc178800f0a1a286c3b4901b1a6203d483d4285858e1b3c5688add0b120a14200841b08323e5c0208a210a1643f45f68cbd0ed239049d24c1b8a164f22163cc1b058d0a16367824b036a306c69d8284858f43f41634231872208c260dc79d1835) (q (ReplayFast.packedGroup 6 0x1841798a0107da1a44832893120be05dc90e8523082a21d421285a105360afc007897b05ca0664414429b8b4211cc280882900620c4c18a831105720a6c229452388da39aa28ec5230a3a1a92355c3531d3e10941a545c396061afc57d42f387da0bcc2e18477111a12da2e1c0610086002c004868f097a1684832905f00ae1444289888d1daa1b6490185ab1b1e4bfc41a939d13fe2fb44c8845b091225a44b685c326824eac94c864111aa0f4c1eb8a628b8725bc57d92af14ed0bce1f6869105e611dc9668e6121a60d3c43284b79daa4e72179c68f00c2100c2c683ed112216842e790650bc2417c4e88e4b0a2211b400684150522410417944158e5e440a201c02d09360fba1f6c6910d1e0104348868f085e105417183ed222611ac1e0823b23750fb603082e307da4bfc201842f0be6126c76a883513fe2cd41ef8617078214f4117856b15aa237c25b8b910e8a1eec57b44b796122bec3dd926a882b21d42d084150b8601843478691253a11ac00784911daa0fb497f842f097a168483283ef00ce049407a84b7106a18847dd82cd13fe13c41178299184a237c22983530e922bac57a8b03212229c449a8f7b0616099c6294415882a0182306ca7114e637a453b4415893600bc01685a10829131e224844d22550fbe2d085cf21b241921f6c40300c216848de886510ea20241f683ef093610562e1939a880722343d743b78efa3eca030c89100c22b621d3c6cf27ea406c37f80f31e1e1cda030c89700c105e679985a1007e142c306800f0ec639cc04390cf25f1018644a80608267070c7924061882a224403081790d5601141d383b70e4a0104465813315561f5c367840308ee36a4382440395022b5c41a8a0512fe27f449f89ed13fe2fb454b8ad10af23b8c26384b11b1a1f0c20187f50b8a1da480048cb82f201842d0882f19de0b847e78e4d178a003c3ab888381f2188a3ebcad7106a28144f689ff17da2a5c56885791dc62b4c3be87f50af623723d1c6cf23f91c96448806102f21054355804515b61684329888322be438c99946ab882a01840bc81a707ce00bc171841d1c1d1a163f0850b170631e2252c5a116611056252888d02f201141d380610b42219c1db8725008204cc41a89ff17da253c56d8685156a2abc5328a931dc60f448e48d4312ba1da43be862515621874367870301ba06749bc90f317c60a3c20a468582661ee402285f3152e2b4456b883513fe2fb471c8a07137a28144f689350af233243fa8ee30efa1e0c4d68b4b120a2b4c36789ed0af21fd43b48c6f0e0612c40ce8a690d0a2e8c355836502cd1c9625283b7111a05e41d380610082109c443881d15b620d44ff8bed0b422a5c5348689a392350c3b486250ebe457c30e850527810ede0bc80610b422cdc285860d0ca20eda252c17900c2069c252841d07c236f45fb44a58ca61e8c39243a782f201844ea87e30d121094443881d074e189494293470ed220d44ff8bed007601142528a0c874f05e403087e3084a221c40e89d5007600fc2d0915f0c3618744c78505074e4fd23a6cd8d1dc51a26446883513fe2fb456d8ad702f201843f18425110e20744ea86890c4a4a149a3879f18162a5a344c0610fc6275401d803f02f216848af861b0c3a14149fa8769252d12962d086530e9a457c87184a1094a3d6a0bcc89115b22254348868f008205e455543a78a72437480d86ff011e3d1a0bcc6730d122244141806113aa223456d87e30fae20d44ff8bed0b422a5c0bc93330c4a4a143048857047a1da43b1417995b620d4502897f140e26f44fe893f13fe253c5f6873908ee36545688ad71dda38e42bc8cc91dc61aac26384cb1696247c0af84af096200444658b2702c604e409a8a35002a0e9c046838303e608e406885c502f237923ebc6910d1e010403087e30d12326c44686910d1e17cc41a89ff17da253c56d8c59156a2abc5328a931dc638e41e882d11a86472447d86250ed21df406393e51562003c36780430ec208bc3eb4c598ce61a240308c9b111a0a0c56d883513fe2fb43f18a97193e31643128ee523d9327e41a8a0512fe2b6c54b8a07137a27fc4a78bed08ee2b4456b8a691dda38e42bc8cc90d56131c5a584b1164e04e409a937898b31a244488061193620d44468adb152e27fc5f687e30d1e12e434888cf14d247243b493e518b1326e348868f20f9316600785a1193641922fbc3710695018644b889100c22b622c7c2c31c39018662c858f0ca2194c2fb8061008a4a14312889515b632343b492ff03864f348778702858b0b140de822c98cb15ac6744c59912a163c32985f7188318949f745f79122163c3298651250a17cc20e83e1112a31042fb82e3118a0f042e6826f25221cd441a870913fe3b545698adb17222b52620c0610b1e4a1432888950ca610744fd83e10c4a2b6c620882f19de0ba47fe8ca713921fa411f86110aca003c76c84e298832a0456d8a6906b231625b7d2ff156f20d44ff8bed141b215c56d458f912a163a359c6d303721c0a2c7ca0d0b42018430e861b112222345b78ab722222ecc9a2852b19de174496f85f10b1e2e4c50f93350706008435980d0956f01842d0861b0c3a28344468b6f008a13c44489333156e263c96280ef169e20746c18886956f2a5c97f8835156e27fc8728bed23922b6a5b7c41d16b6) (ReplayFast.packedGroup 6 0xd046778b611856108c1a89147213d0d0602d806105360734942814d008a47f436985a10da2003c41286530742188c1a08a1b243a139401e85e10b923eba1d0d1fd0da6207431280550ba617846d983e7037e1c24780827907da0e841a9887b08a50fb64438441084a07c411243e79d3e0e86a02883885e706fc112429b829a018425e88910b5617cc17986250ca64bfc14d8b01160e2be453a8b0d15464ad41e88a1713b21eec73192550a820bc214dc29b05e50d062ae846d14350bce02d82ef839a018212ad2c502a6221a108c38d1c5507362d08d450949053602d814d04224c3417982e3250a0f9c0e6825505de0102179c05b04220534030849f261a0b8c2d0861b0c3a419407d82f3005e0f9c12a82ef16550bce589852f27da0a460dd90fe8423053402d80610422124424d8291250a1734930834101fa5072148c0610936444c17185a1276a0bcc6994211829a0844942865107420a4407e926287430b8c1f382f3847e4492148c14d05c6084494283e704aa0734328889100b601841cc8041165a003c40e84711b0e156c977841484ab10bc4074211911a1ebc448805b029a01841cc82e30b42186c30e8b17243a03ec12a802f07ce0a4479f800f16c2144411f81b71b0e157488a8281103a1054108926c8523486c84242558b42187407d861b20ca2c4c27e93ed07be11aa0a6c05b00c222442d0814d093e0a4431292850ca60bcc12a8b01160e2c34546876d1a9a1b143dd8a15142e33f44ec93cb0e86296c27887230c4647c48fe42f38b420e8212ac05b029a018424f8291250a168412a85d305e60bbc07e80810c4648742ae84e509ce1c8c00e42f380c2053424f85a104aa174c033805b05220bcc6a583ed0ed222041288359059e43bc383819d17a50fb602d8255029a018424f829105e64a1431283ed104249d40e687231d424bdc4ff8bed10ba0f2c1e0823b00810fb62d0805b1a960534030849f05220bcc94286251b5a003c36891fd0e462c94750425580b60534030849f0522194c94286551122178422b82ef08620fb43b4881d104231143838723136609ec12a445780c217840048eb485df00fc030849f0b4243bc59691fd037208fc1778723228510c6030805b029a127c14891cb05e50fb66c392c50fd2485c877817723fa1c8c1ca914485e7194c9428061093e16845818b090d8a1eec1798a5d17f62a3c1d0c82f05d210b441f882913f6200a179c1bf0e4647f438486d30da23c0413983a0829b016c03084bd112216842d585f3029a2c045838aef15f21afc3b5888d161a1eec34689e90fea15c417886250c3618745ad84f101ea2dfc4eb89c523320fba178c6bf1a9a324450b89d90e4a2dfa148c5a10c3a2d6c07a83ee839b10c407d900a829b05343298625039a11dc17941cd829a1944942805b0b420734148882f19de0ba42168cf5258a20a494e80ab13923ff41a89147047e07aa148c1cd029a194c97f862500c212f42d58c8d25fe2c0c5848af115f629dc52087bb2886266480390eb140a15c42bb8b65270e115c2448f2912d1073603085a10bc2174c148806100b6053432985e1039a053432984d8839b3b5497f8da70036073467787e90aca4a7a0e6cb0916061eec53b92ff039a2a3c2b58359200d0a4602d842f052220bc67782e9054e4bb2148c061029a189432a86510ca6178401f858d1daa4bfc3d781cd18ce271460e88371c4e0a4437341cd94ee2a3c0e6835917610a460ce8582839b3b5497f8da709be4e1a0a6c5a100b6187407a861b16b601841f78477276a34cc6c59345047e0bbc01f888d1b0e4bfc40e814d24da073c950414d85de450c0e6912480b7224456c806100b6127c0a68625250a1944329829103860bc49e690ee85e3070c3838769156d0a46148814d0ca63102148c14d0c161944942806100b6127c20e8fbb16ea09bc13988250e0d0536030805b093e1684832888d0522417c2788ad5106a27fc46f8adb029a2b5a148c05b0b420bc4030849f162e0b8c877829085e3016c030849f20ca019c2d08f950bc21a3c7aa862109e2223493e82f107da015c029860d14e22c0c54f8a3b05a20f441b28f7a8c1b1094306882f20820d4435581cf107228145b28b4914e62a843eb89f48c1b183439787d7961229cc1e88aa08e5f20d44ff88df1cc6100e3b68ada87db168424f90651f2a17847aa862107de100c4e8802b239a14446228707001a1c8c0e242f180b61684030849f20ca3e542f08f550c4249f444685231122019c21783ed05e2014c4c583cb181a18363068a710e5e2a22306c60d14e62a2c397d443175118366398bed126a18346f4944323022a3a1f6c49f07da0a64122823b20ca16847ca85e11eaa0fbc20190e7001e04946538453187e1c8c1ca43ed98960fb2188ccb1069e1ecc6bb831080b7224402d8ad88e4b3fec5c5905680b721e402d44738c4a0bce1798c7287db16842e790650bc23d5492242f3a5fe0bca189c82f0866436ca1242f3984a2fb442b937680b7016c14dc6530c4a2dba02dc6910d1e010403082f305360b9c58b80871daa11dc24d92cd01e6016c018831118864bfc41a89ff140a30945b286e515ea2bdc11987bb10090c46658901524fd0a6e1f6888d25fe018417986910536124488892cd001e434c17283231daa067466e8ad2853722343d788910b42))) (q (q (ReplayFast.packedGroup 6 0x109415581cf029a3274713414d906e27fc4fe8c25127e1b941998a868123016c0a68091036316843428340812322440308057093e053424d849108ee016c2d0888d041645e400783ef062200ac10a8259012206c212cc5a100b6018402b84910416003c1f7888d22f205344488258842b2c1c57c8b0d0efa08520d8c49b0622011424f84770b4220d44ff8a05184a2fb449a8b6505de1ee41cc81cf15b60e841ca862503620fb626e85d0872b3a2491893891c7d06c60d88394873342c456943958586089a188cc4d18290966022849f093611dc2d085e10c9a4044018801b04b23a844ff8a05184a2fb45b282ef0f720c440338cdf0c4a0fb435e936f0dd206a491784d718162962188cea113fe24d46c78395062229ba1cacea1140a2d944ff8c251d3e363c35e936f0dd23eac91783d109ad0bbe36b8f330ed242445378a9d0d122bea105c2ef111a22440308057093e053424d849100b6168400786d700820fbc2e087e30572082c3b08b51104200c40bb827904fa066c8968c31072a114a177c06100ae126c32680310bc2224424f888d029a124423b805b0b4245f40229011001e006c36b804107de09649a38ea11d3e1da44ff8c25212229bc54e904315f50536448805b00ae11dc030849f092222340a686910d1e168493e87e3001e4f941f78769042a20d44ff8c25212229bc54e8afb1c4e410a10aca7515462be458693b721210536347917c81ff1df486b405780b60184448805701fe4a143288653029a0e6410a800b05ce021c17780450f4610bc21f84150fc205e220ac58d0976105221fc08708670b9c119442f9e0249fa177c5a113aa1a145c6421580c205341cc805b00ae03fc3298651250a189444885a105de01141a087a30b1a10bc3dc843309ca172410a4433895a10cc5838af9161a1df435e88c6886720d45028b65086508563d188cf09d2105400781bd0dae0b941208321042a066a219cead0e1d10c661d8afa885f4a1432a8545001e12ec36b82e5036e09042728b5119510bbe329805b13aa0bba1f3c82f1fb10ede02d829b1122168402080af19ce34dc032881d01ba221c200943b160e29d45518af9076e2c320a6c05b00ae03fc942814d008a1e8c1f343ef905e3f3a1f6caf7153a302c57d43e7912203fc3128653029a50ec56c43af9042109c44343a198e22b6a0a6c05b00ae03fc0a6865305350d0601e850b2459096612c8b0686232a7457d83d128810bbe02d829b8d0a45fa0a6c05b0ca24a1403085a1007e00ec4ea87e30b1a01146778ee5029a0a6c00582b9103a20844df80af097618448f384e485731094443429b80b600fc01d89d5029a08f43f180611122490c00793e5097609e420a842512f5053602280610b4217842e984e50102490c25d40ff80ae016c2d0915f0c361874282814d12622c5c01880ff001e09de36b82e5036e0904948914281ff00ec4ea80fe829b0bbc02bc05b029a015c3048277250a19543678ee520363c943f18fc884ef015c13b88910d1e015c328858d0c124a14348805b00c2432c93e87e3047a50e45018f01104a455420a82551cda0a6c272842516f90a6e3f192490dae280a13bc05b00c2178493e87e314061b5c8b74057829a016c03085a100ae28044988b1720ca417c2868505243a148c01881330d221a3c02d806111221054020800f047a1b5c1728ffe84ab079c84b420b805a00ac50987b70a1a50da02bd27d10ea015a0c6c7231125015e02d87e3029a1684832905f0a1a019c03085cf0bc2224444686910d1e082c367882900ae0fbc873800f27ca20fc0c687690e0a1c8c13b90c914d22b6c8218a968417016c3f1814d0b42419482f8523243a1414286806700c2173c2f08891111a1a44347841504aa021402b80531d0200c4414823d0ea20a6c1058b0714ea2a8c57c8b0d151a28fc1ab877d15310a6e21992b084170ae46c784250556082c1e5829b05e3510c9288a2a85373dec53442558b42173c2f090651eaa0fbc12a800e84ef29d45518b0d151a497451f425580562dc49f2414d9936016e44b80611122168402d814d053609dc5808b0704aa11dc24f849b15f23b54188876b161a1eec6488e5d0c4a2704403861a84ab22440a6827716022bbc583829b00b6018425e85ab0be61eec1d0882f0682095457c86250ca61dac58682f10ae22f3a1d0c89104ee2c1c58087bb029a016c022806105360e6425e85a10b5617cc546888d161a0e8497f8af90d1a27344f48d2316924f2c3fa87f70a86073c52d82ad05e20e0431282250c3a360c832831b0dd909de0308277093e016c0a6829b09360c4423b84731daa4bfc2d0861b09e220d44ff8c2511be10fa188d1110b42194c30e861b075e0c4213bc29b029a016c13b83a1926216840228341103a2d3c8fe92850c350d0602285a10d2e095494281c323fa1c243688f01174d09562d0861d04aa263a13bc88d25fe09dc3128ab684ef224444692ff029a018414d839900b6168430d861d162e263c83284f1243a00f412a8821106a27fc5f688df06824eac1e582772456105213bc38104ee0c740d9913e86832c0c7318b08853705340308891053611dc24f834116022c1c57c86bf0ed6223480792b48683053444680610536127c23b84b68537224456c805b00c20a6c0e68651250a053402291fd0da616843688825103a) (ReplayFast.packedGroup 6 0x55c3f588a92622300c42f8edc8a8317942c6803d0a8210cc058454185c208ca19fc5230456114c19f81f08a4700fc01d82bf045630c422944e5871a006c70f84ed09d605c429884df97264afc01844d9868a0e3400d84d9045640dc0c484df08d6366405281e7008212d425b446b83e200fc01d846a89bf0b9c17081f1007602c226cc38d05920afc2258451064a4b5c15e8fe11c3e067426c85e5104e0b9c17082e31c8e003c23684b518561fac74e8e7306222b4c56c84dda34a2b5a26cc2c9071a31ec15d8b3a896f003c239c0b1036607941144345871a006c4978345089608aa1a2c38d1042207493c8473071a208419081b3068911ce1c6844d125d11ae25d845d801602c21a2c38d125e0fc41ef8f5907e6208463d881d00363f848d980d11c3e0d142f2883103e2015c1538b51112a115e56c8adb1bce138a21fcde715b5109e051816d1ba510561b282d523c910160dd83ef8b46169400743ed870a3a2a1f3c71f0bbe49d21dbc3930042023c1c585e32502036a1d7c59515cd0e9e2d59204874321e443d815c87373bec7d1439983820e0418e882508b90e5639185ea866301e40898faa826f04e409b833086832b64849831380ae2b72188cb05256e2c02177d1a50d7e334458742ed83861c0a155c7e30c31086651791d314c502663c1905c80af225c02b92050131085607d8a1a830f2b2c5638d65158503fe171831e81f311dc2dd409980ae08640bd821901f2026407f82150fc20aac8538423030d0aae285881d103e34dc3b383410012093210ac057111a086407c80990556061c417842315b6010441a89ff17da4804801836d042a366a0c3c0f905561b3c02b888d043203fc0228abd15a210e456d8a9715020b5c82d889514d22b5c41a89ff13fa2f345f6893f10b6215c77187690e0240043818477149e17140ce85b303b20e6c40a81871e0d0ae6664888521a10aae02b888d112a10e456d829b95a6359456b42278f86089a10cc0f901fe015c446917d0fc2142c5c190fd2786188c5ac80f501fa00c400786d504310a0e81b818903e109de540835914d1096607483a884ab09bc127423d83820e1c18e422783be42c210ac2e1014e17da105c77105621fda0d8c48518e903562408928815f2b045978ae88133015c9028ad9112a03fc06a87e30c32015c4468099007600fc15c8045103a207c4108abd15a210e456d8a9715022b5c41a905b13fe29a46b28bed15a6215c70b876927ca4d1c38081b10ade4d6c01883a7015e4e7a0d8c03b2486003a04cc895111a275402b8ad515ae20d45f7809882f32e240df8030826b487495d40ff8d221a3c02080ff13aa015c212888d02f604d4417889508722b6c56b88351aca27fc5698bed0d9e48041b692111aa104d607f89d500ae05ec44687e3050619cc5688a9708722b6c540873b05ae20d46b289ff140e30745698bed129e26f469c86cf10ae332435286a70ed23a3c3b08405026a08bc1d5414d8f364ca47ad40ff80ae481407ccad901ab225402b8ad515ae20d44ff8bed111a026621c8d4d15b502465758ae914da355452940619ad22b1a02ec29f0781016e1bd801b0581015e44a889700b601842d08057093e126c048809901aa0b9c44680ff008a053402e8179007a03e430e91eb0b8e404421f801c82f3010471487e102f24a1202ec06100ae127c24d809101aa016c04c888d029a1f8c02e881d057105360a687b681ab018402b80990122126c248805b0b4203540d8800f04ee0c420d8c0570122026406a805b0362010206ac05b00c2124424d888d0362127c2d0803b13aa1f8c00793e505ca1edc13f827d0e6e0c8c2e6861c8133024403080570936127c02d85a10d1e1a4404c800905ce021c02087e30626035485a8e6d00ca185c07980311d32053613f827d1a3903569428609085e3a6204cc05b00c2015c24880910b42003c43a8e5081230264048805b0b42053406a8cef07ce1f843ab8883008103560a6889100ae026423b8061093e223402d809101fe08542d080d50fc2082c02040d5829a22340308057093e0264048805b01aa089c71486250caa4a142e683b6844f224402b847700c2127c04c805b012203fc10a85a1041703e430e86252875035602d80ff00c2126c2d085e10c9a42d404080310416207444384270882111c02080d50a1630aa105c0610936127c02d8d371426010430880a3075e41d20a6c89100ae11dc030849f111a026402d809101fe085424d87e30572207402e876921ae2b4a02ec05d268e305207fc9d50535026602d868f01221a4402089d500c2015c24f84771122223410a809905da0f9c12a86bb15a6435c8a7814d09ae06a43be8a728133015c23b8061093e016c34780910d2201044ea888d1122026410a86730fc600242128ad321ae03fc3b492850c1250e207fc477106a27fc61285a10be6435c35e8d0d01fe510c539877d14ed03fe23b849f21ae1af48a78269033a20d45028b6513fe03fc50389bd126a0a0c25e85ab14d206a40a682bf0416073ca1d8adb0e221c4c29389b113521df42a8857d1479082e24d8491249a089c97883ec829b29743be8a5881ff2a8455280ff15390266448806100ae127c446805b0d1e024434880410fc6275424d84770c9a42d4018860b0c12280c11e94390d7620943b4827920ea085404c80a51b1e)) (q (ReplayFast.packedGroup 6 0x179c066839509be04d42a28729049904d62f284330bc2179c00d80a3049a04d400790fd091e186c29984e8849b006c2c384e9091e003a109c097071a006c06b8c7d04260234126834305020cfc14280a3088d0cfe19f8447a24e13ac69d8531058a00c2140c09700360e3406b807f050208440b6834303c60934046821318fa003c237846d088e114419fc72b067d114604b821100360e3406b807f18fa084c046824d05020d0c0b681e3001e11bc23684470082410489382350bd606f4018858708e61362223c2850146186c90f912686870a04126801b071a025c06b807f011a019c1098c7d08a2015c14280a3088e0d0c16180310afe13f427784770a6e127430d93a918ee27da1a1c097003631f41c680d7011a0a14051807f042608ac81b8189001e07040de90fd096a0d0c963803088a300fc04b821102da0e3400d846b0e56340c263845121aa3a32235c24d012e006c1c680d700fe023463e833f088e136415dc5eb21de0b8415d4447871a006c1648581045640dc2768189096a003a19fc7230e521362140c24d012e08440af801b071a035c046806718fa19cc1408e970ac6156439187290e56028c2738477096e0cfc41a8b0715922c3457c928d24450cfe4ff8a07179a26f427286a71bce2b2a140c097042205b400d8c7d0865078e0d981e30081093604b821102da006c1c680d700fe02341098c7d07ea115c0078281088e0cfc01881bd0dde09342194447896a10ce34a80570d310a0600d838d012e035c03f808d0426115c007821102da31f414084b500824104037889d086501be02b82851c2a01bc0de82348867025c1088447012e084400d838d01ae01fc046821308ae003c0b684b500824104238846f111a226441891e100360e3404b80d700fe02341098457001e31f4108816d096a010415f83f51132223474e905118064104238846d095a4c2c11182cd039e0a9c14f876706224cf455e92c91efd0a0600d838d012e035c03f808d0426115c00783f518fa0cfc01881bd0f1a4c2c41282c326c240dc0f8829f0e520a0400d81f1054e0a7c01f926f2272345481b87230e564c4219fc48f09d6139c394857f227214cc432424d807e15640f884e70f1a123c0184213871a0224062c1711c3d030e5838b49160102fe5e090aa812f006c1c680c3067e025c05282e1018a084c04480bf08d610cc3948723049911ae1fa845725f634040de821b0062114c247925f096a2eaa219c21300ce025c17080c5067e1cac05184318e521c8c2a24213812e0b84062833f0e56028c394872301860e3470f906702ea1362062c0c3071a023494185d3046614dc500409781860e3404b91b3011a4a0c0b685d3140202c429b8432812f0cfc39580a30e521c8c061838d0036025c89580b102ea02fc1738c7b09b1028e02b806e812f0cfc395872325be1ca4061838d003600f401d80a302ae05b40ac8e1f00ce02242a1802f018a12b426784d322aa12ec236800d042614ec04b8661049b225c59d4097801a2af41268097180619a2126c625008a19a496485b513262f344468bbf13fe3a749328c052861084e0ab8543005e056401d92df0d72084c29e876908d612dc3d78b35049a1d9c3dc85411326265c5d08a15203a10c2235c76907ea22346018b3908a63a7476a82ad04364c2c18882cd157a4b244c889e915ae4a6c3fb40c582ae150c033872b0e521c8c0628d01091e139c2c285330a6a14a410990c70a8903160ab854302b21cac3918729001a115c23580c509ce487429982130a8b12dc56c883513fe2f342a0cabd09cb4b242a085b4818b115c0068c8b1902084c7a183cb018912de5778aed15e22ba46f38d6488d716142738c810d71115e0d982e507ea4c2a19fc0c3071a006c235803d014e05b42f591b3067e003490a433f81860e34235816d1c3e02248d980a7003617ac01e912702a2055c680833f046a13ac18a81bd06364554236803118b61614299853504260f0c7e9886508ae11ce4488b3a88d7030c1c6801b08e6387c272846b008212d425b8009014a07c4228822a88d7030c272838d00360afc81b822b0366079c235447381860e3400d807f011202fc2398d01067e13ac25a804101620afc720433f9a02123c5c9803105860cfa2a1cb93042e00c214dc57f09d10316254829b106a2c32061c0c5071a179c2f280c30bc2006c1ca888d112a015c26ccadb0537379c14d8ad8895327fc5f68adb1bce216a213c38d003640dc11482bf282e07c41728320818b006c1c680c3072a17842f285e7018a109c19283cb07ea12a21cac7f3072912a64fb8f0b275220d44ff8bed20462b6a213c38d0186031421381c10a862cec5c98c7b20ce0b9c05881571ae2086c26c84a8884f20949608c7b03822cea062c0c501860e3400d82c90e52483c81b818903820cfc5c983f30a86161c617800f0db2109c7068e131025150e0d981c10186150c007855d091e151459d455d8366150c00780c3071a006c1fa8c7b20ce209c05881571ae2086c26c92c68a8b006c394858709b213a22a1c1c101860e3400d82e7014a31ec59d87290b0e13640d981c109d2123c29c800f05ce31ec59d82c9102641a411545419bce189c57244a9a5be06cc0de81c10bce030c06285e10bca0e3400d8b930062148c19f8131059204d42a084e908ee12a400580b1007a) (ReplayFast.packedGroup 6 0x28f2330c3811d162e4c126465d95b62b7454b8ad711b62b3a326c5f10bad14a6294875e81df03bc310462d811e175223fc11b08fd1866566863115cd1856564863115c5183602b8ace8bef09b416545eb952e0b5c54045818bb23e522b7c00b255915a69428a008ac735ec4a284cc8abb254c5074095a50a02522acc86b052e21ba2a8c723188915162bc862b179d150e8a48ac68a7314e42e74531890a28c227ec373063d13ee2e785d10a722c4a276d15b0e0113a617183eb1c66447a26fcbbf12a6418a26ec77d1b99136e558876b156513663bc885689a70c2c183811704d62562267c51d0b6513361ae8efe898f076425bcc470fa6153c38a44b1903220546838869167d12ae3cd86cf1fb9123e5e68f45132111ce3e8886d10d6103433d8d8c88e33d04797446f87ce2792236c5851c9111ae2ec865d1f29115e015824324dd11462e7860908e91136566863b1621111e1709278887701d42da44379042207c04790f4886314dc19186eb0b9a19aa215c56509d9109e1ae83671522290c081c2e126b50346033808d00f716d456640498b4612642ea8f010e0d000e5f68bcd0b2a422442b85b304d6045c29288d1117200a4477897113c6109c001807b05fa034408189908007000c0249170884f2f342ca85b30a4a259c242847b0f16034403d8049008e264439e860281a32f342d985251f02034445544258006011c3018fc10a9613e21cacd6715210d1637c88448687176c7d4433f962219dc57243119d062c42177cad11d522b6a162c9f900a642f215ecadd00ae0aee9648abc8553154406942a183b212c43e0871485072a1433b8a8284c320249c8424da63e00c210dc77f2311084e54881d906aa0b3c42b8bcf142a250c8048cb31521083e0e1803083eb12bc2588b2883e318b48c84135973a1fdc8d4826103ea1d72081d02b0d961e2a068c4bf05a61e2c3668990819b393c48d409782b210ca03fc03117e63462037c447042617842f285e7012e0e3400d80d107ea2274037872309b6138426a810309be00c403f80cd037a1e3422b8543175e2e7a081c3f5071a040c63d82bd05ce003c11a852d24e1040e05183f5071a01fc0668457001e040c15f904108a60a9415482a1083210941118e9d033a093436a926e820701fc22b800f019a028c1fa838d026a07c4107888d0d26086c62e8223020611140ae421b8146223474e803d0fd600bc0ce821b08a6106c1268b390a063b72126c311049a20d426e89fd086a10aa126cb0715f21854587420f80fe115c00780cd005e0fd41c68041020213ec11a927b0436083c2294235904a209c23a420f8802010403383f5062a22343498e9d086e15a455e84ab0f724b245fe86250b6a264c5e68bbf13fe21c4a184135a5f6086c107845317a2108440e881f181e0102037c0d107ea111c10985e10bce025c1c6801b00de0b0c15f8031049a01fc22b800f026a123c617829b09d211bc11a927b04122234989828188420d1a11ac2e1062a08d2126c3f5012e0e3400d8c7b1ba60af4173816d057501be068889d07ea111c10985e10bca179c04b838d003608ac81b81cf033a07040de81b3006209348338c7b1ba624bc141882505ce0b8c0b68281001e0a9c14f8e5324de01bc74e82c515a61da499e82ef06210b1674e88650a5a1d9c99e831115a61dac177424d888e40dc0de803103660e3400d822b01a20fd4109807f019a3b6c2918431053504d61fa85330a6a2192068c38d01a2019c12682e7026a0c7a126c38d01a2019c00d8395042617842f385e5049a1ca405184d8849b025c1c680d100ce374c0b6844709be006c21381b3049a08ac15f82bb801e0a6e247829b0081093604b838d01a2019c6e9816d088e137c00d800f091e0934618829b896a0a6a126c00f0426179c2f28097071a03440338dd302da0d1421382090502111c26f85e117ca0a0c45482a71ca609342c3881308de11b43b4853b0c362b6456d8de719190a0610985e5012e310c141803f054e0a942198886826b03440338097071a11346e940d1842617842f285e7071a006c06884ad026a0e5416282c9241e073c15d8ad8826b084c06884d1099a135425685e10bca179c1c6801b00fe03341408135068606cc18d800f096a0104218833f045510c6104843103e10d0e2f385e10bca0e3400d8229206e073c164854500ae4ea415dc835140a2d9461c8ad2826b07047f88705185e003a068c38d003610ec03f80d10e460aea068c213087601fc22380d1026a00fc2f085e50bce025c1c6801b06860cfc1158283206e0624621824d115110ee22380d1026a00fc10985e10bca179c04b838d00360e546e98343067e0d141418be505c210ec18f4447812e0e3404481711ba5034604b838d0036034439185eb05c210848a3927881a3025c00d838d02da034401d82130bc217942f38343067e40dc141831b086310846b8433f85920b12141c38d00360a0c1154135842617842f285e7071a006c09a807f00820e5426f82bf067e0d0e39480a30a890cfe115920d058a161c409853909d10b162a281e380ae2cea09ac2130bce04d40f180a300820a0604b801b071a034415f8523063640da0f1c2130bc217942f3843100360e340f182130bc217942f38097049a151498b85ea849b0e3400d82c5049a00c209ac01b071a078c10985e10bca)))) (q (q (ReplayFast.packedGroup 6 0x1da494283431152015c56e8adb010a2a5a079c4071f6502163df85a1141202145108a2517da27b48e49299198a2992042c5a110d62ccc3398c8901e62a040cb800e80cb1e7c081901b01fa0d0c032800f01e602145ee86b11f5101963cf933b02061684764833d008201943c9901b01fa22947798ccd0146015c15f901b0f3e4cec08185a11d920cec19e80410d9e20a42d3819a857f007c9ff82bf1f190cf699d847e86771d5407785c080cb1e7c07e81030686168445280a32676015c80d879d0d9e24c404786ff00ca003c1728ff10d2e0c8c4188121067632e43104065811e168402b80f305ce38d48878065067a20c2123c697001d040e45280a30f361e4c07e879f20361e743b486cf048e109c5848b071542040c344c0df14e5040e1a9810314b2111c545835f0d1228f2081c35d06ce2a2c0818a3c884f229456c8247114a028c3cd80fd20361e7c3ce86cf26761da43c6835300ae2a9c588883513fe2fb48e48a79084e297c0e08a1f1ada1c145c393f120bd1e3645e8adb0f7e041c3b488590f1a2a5441a8099140a27f469389ed177e1fd43fb8c4910d91e363b488570f7e33243c6851f23c51e363df81070ed22d2c41a8a0513fa27b45df87f51f0a16a64358fef10d9091e45280570f361e4c34e80fd0be6406c083876915ae091c56d8add15b22a5c41b87bf13fe28144fe8c2717da27b45df9161013233245e5424795922a545658acd106e1efc4ff900717da215c66492ea83d33fc4455831e8337091c45280570f2603f4367883103d2066c0dd93fe8b4f06d4a1e43438b42143424c8094832f20b45b640fd8f3e406c07a89eb01fa48142d092850b4e33341a1878d010a439c3ab40fd81fa28043458687203603d43cf933b008216a4286879d253a065a2d4c5a9279128063c989fb8f36015c45445a99b922dec5c145a781fa406c07a879f0b424a14310901f0a1a1d5488688dd079103f680d80f50f3a03f494e875681fb406c07a85a7221a1e7c3cd940301fa003c780812d0b5248fa4f5d01b01ea1e7c3ce911313d61d5c3aa89fb0c46169c9d849fba03603d43ce91130eae0b8c4c58057127a010487e8c1b18c2448c7108385106127ae367909d216d03f6a0190fd0a16188c09180fd00621f9c007494182ea179435c49198ce6428a274c6772145021e09686630ca6021c13784e890e310346fc887091432074412834d032a4302408c08d1b6d1f4631587d089cb0b3c35e83551a3511460ec8919128227345108201028a46fc25b82b4868b2b1c5708b0915da18ac5e6800309c9014e90288510b42226402b834513ca1c6437c85cf0c4a014c5828b1115762bcc585876d0af221245e74053a40a168442886f90ba6015c1a289e51c5a114440893850b42300402991fe902348142d086f90b9e189438c889911422bb45788aeb1a7a2042450cad50e3222644508cfd13d62b6c5558d9d15ad228679e8ca288a348142d088510df2173c94285d311421c64189808707e2070c79e8d13063a331c62e870705ca01143b4800f0ce6114460284ad1446289467e89ed199e35ca450d205068a22824f1c5a1250a173c2e892cd09362c4a450c8a103c5277e7b38af283c722640f149d995562b4c5688ad516d62b5a157c3c71316093a152c2a503dd035615780d51e4515762ae85fe886332842d984311471275e5428a5315d62fa457648bf8fc222fa4eacae915d61dac57647e98fd22b324e8cf11153527266cf88048843010405384211d751a5634a8abe937f29442ca8a4c931f395c56649878b3623523f6c03d00761fb210cca7b04322a524c2cf7514dd02a6054800e875f0ebc566497b85c60fac84583c700aa047c274496f8a9608dc493898700721a0428b495d8e36475a3d7c53b1e021eba3dac2e908a614c413683c08a630ba43da82ca886314c4519414d8f361b3c7ea814d0861251638187090da2320c43246eb87fa00ac3cd8fcb1faa1bac43dc2e510f524161c38e6486b70d6c91944ed8d4e3a4435240a5814a43bc276800e91bb056c21948cf8da60712465c08906e20c7a218c43110c9231e33b8ce29157020c00747ad8f5a0bb2449c093063d22162b384329107083c18e487b85c60b9c5cc926490f3287443541979a92262c0cb910a8dc70dec95143118bbe493a109caf306222aec2bc821288ff3e4c4c6430f933227fc49a8bcd00ee0d943c0830f18ea2da440c847e861f01dc1b290c50dc61054187811b204921d63e0924b0fe9217617183c6907f1d842b08764901f1d843b3852f0a1d201e1ba8c00900714dc2e944298852420a3f4c62715cd1f5e9028e9c897712ec69d413591a61e0409a416185ae05823eacab519d62bda039cc25179a01ca3e8c6771a611eee32a92048f5f0f0c5a9812300611e362ed872f0ba23e4491b4771859e3f323a6c67d0e9915064cb854115a10dce1b98ff10382261441682e1015643020bbcb1902ed1d762ca90870b6645dc03a806b211d169e2d38bde8eaf092c4ef47518faa1024436473d8c563edc6e647378d8e3bd22d2c5a50b46003c411818d893e0632397cfe3217d1c4e381870103862fe2377ca430f7a28ea365c27d038d016641380588d5741c4585469990ae2c4234ac67715811a46410831c8d1f106c1e04689805a00ac1f9808925ae1eda342ca4306be2a42334ca8b06be) (q (ReplayFast.packedGroup 6 0x2bcc7b28b3289fb019c1e584fc940328044c5861d0c42157c0204a0181f62d724fdc7bd223927be1c18e3093d7380c1e249c78092070c7f585d3063e126479b40498642012419249bf80fa0004819458d893e1c7c2ef84ef09d6155c2c649a58f8a19fc61344fd85c213f2024c82500923cda465c9a507f7198c1fd88ca934b10144d28bf3011e0ff42ea86ff09324b2a4d2c9bf134a27bc2d3c6d30b4d26fe20285d5134b128465848cb8cce198c5f981c311960c8c49bc8251e6e233e24c87069197198c0e1866717e617343838bff0b4d22f63159314855f1c1438486d30da21ec43d483e3001e0aba43cc12b078921d613983c4908f18dc46a45f991be17e473147c38f8640d23aec6310eb913961b8901888a30b3c0d484511322164c27240d78102035a3f1c32b13211f4e3bd8cd91e063fd466747bb8c6e37f23c6c3cb20c11d3607d8b348e1b3db427c46fb8b2a121485c40038c62000a129c2e104a51ac696e8ada8d571aac0a880088d5733ec0a8800a8d2f20747664695988e1f4c83f4689906a2fbc8ab465f86b20b3c0a242fb8d7a30945f6899118220bec42c462d8b4a38ba314c157015517d67288d4e8b83178c8ca45b196ae205c683458d893e44e42c68c450e1200bc4674447888e1fcc7f885a78da2353a2bac5e310a115ce40b870d066515a60d183a1097d14c63299364880b10142fa45158c8a11fe03a8c96885341bc9ae44278cfa0ede09d86a680072f340019086875f0b54038830a8743205440c85b086e7406c38940eb815203ac9d3435b87de20a209ac02702690d0e35e8874867f015c68740958b42025219ec1e301450cee07b923886230b8446542e78b4215a2080c2e9085103c62d18f90801f03c400740eb81d6003a07bc0f7001d0206040800e80ab0154007405f80be003a021c043001d002e0058100815b002c056400980120402055c009015502c600480b0857f1654317848118d90aae84d8cc485431e6c56d4285807e00ec21982aa8507006c58e424780ca1e6c3c98769023a229421f88910541084e8868c60823b2294568879b00ca224456d8769159e37345078bbf15ba01b408e80650f261da47cb82e715ad049e1c78e2c823b1c842d2831080f7049c08e875680db1e4c3ce901b112201b403d879f114a4d8c1bc8417194e4a7408e853108a50216033908680db1e6c032889100f61e4c3b482830426091c142806d0ed21e4c032807b0f3622441418247114a0212109c8a5042501b653c8ae714be2a445668631059e0d5442b806d16ad084e14188910f3601ec3c98213048f2c4453b8a8f14ba15cc123421391221e6c3c9828300ca01ec3b4874104260cec4378a23144228944a18bed13da0cf45368a85057e294a19ecdcd15c218a4556433b80ca3a7215fc2cf1d8d084e1098b1085070a0c44880650f361e4c4528769087e0a8656b8e9d15ba34ac56d428385060a1638f83e70bbe127c1888231003a405a141c8910f36019403d901b020e1e4c3b488a5050a3f7c9bf89a5142e283c4f68bbf21560a0c0a38869057e101c35589251e6a2a6a142c79320362294448807b00ca041c3cd8769050a2c245888ae50ae62ae41508af0850b0e5c109828514e629ac7b88a6514da0a8633b887919890a161508a5314b20a1452542a195ae0b9c56f8a85155e1efc206840f067618d419e8b4b164e3f9c67f82a0867b0ac41eb90268677103442b8bcf1a62285c2ba8fef13da24945a542e7850a2ab43df87d0850b3aa42bc8857179e2864434913484272c2c53c821314bd091e16783552465066e89780ac82071f8c3f083a1008101ee448807a810738d4726800e80f701ec171879d22261e6c032879f20361e4c3b483ed070a0c7c58988a50786100456e808515b501ee3cd806520361e743c98769033601ec0478add07da0e145c98a1f104e0b844f28325076e1bfc2ea86250cbe3a741238c6b215501ee04182e505ce003c22a82e1059a1e6c03287930db601ec5848b11154a2b2c5728a8f0f7e16544528b33087e2bc45118a21144e0cfc4cb88e312ce26f42ff85fd1a0a1a942da85b30d92011c28a8ebe80f71e745c9838501060b843cd80650f261da436781030e3e1c8437d832500ce229421f88571432271c03d843f10ae28541428a5314b2292c15f8d10850b2a0467e8997087e215c5078bbf21561a542da9087102a0a12081c8a502050afe529867714a1020e3cd80650f3e406c3ce87930ed21b3c8da83851b12443c5c9935b114a0c7c21f806701060dcc1238857142a265c15f807b875e01ea15fc43f10ae283c5df8a1519fa265c8558695050616d48438815137e0a1657087bf1a0d091e5888aa514ba290494a8a8f05ae15cc1ad419ba03620840cd8f01025a390a0cdc821103e019480d879d0f361e4c3b486cf070a362488786ff0c5a20b44528adb02072b7421f8e9d057602148559165131d02167cb843f18d501963cf901b01fa0194042819b050a1eec2d08931011e040c37f85d11042211c190419b8f2601944fd4197889a2bca081c6cf0b420d0c71a824681bf265c49b85bb1eba1dc2042c79b0f26019407e8769010a040c56d8a9700ae037c53c8a6d02f720d469389ff13fa19ec5f68bbf1f0a1d32081cb090d122a82042c79315ae021403280fd02f5021602b879b0f26019407e879f2036) (ReplayFast.packedGroup 6 0x293c03e86bb11d223ec07485f3177209644538a8484b30964453843e84b31c7412c87030e0206d424c8f57274e37944538a36830b24d416883d1061a253c5f691c904be0ea40238fc510b604646c28b31111e2c3c5648407030a01f447589491fca0daa0c2c3a517da47243b48069111e1dec58086cf1ab20b444a78fc516622c3c2038a8d081224d41e8830d04be0ea402380dd027e012c0338d8506a602cc1b0801f14b62d6438e8259036a1c04160849913221b243638f5716524e9c29f80a981520102025c069126a0b441e8830d17da216c08c86252392149c3b483a500ce3614447894f0b5e012c0c2877b04be3f141d4813f0bf603a447f88fb11da269c03e864701660d9434e8b0115922b8c36780a31f3631142f84185809616bc2c981190c4a149c03388b911de01f40598365159217542e8849f114e17c2034c93505a20f441868bed10b604646c2888f00d216bc0258185076201f22f7d01f086506165f683d110b647242938b31129e0b4447488ef11f622e46b1825f1f8a2bf41d4840b0bf603a2034c93505a20f441868bed10b604648e485271b0a223c4c8818506ca01a457c902b0bdd0616168899117da472496e8739126a0f44186885b0232149c0878b31129e1b7c57e90ed04be3f141d480470d921b1c45a88b7120223bc4938185211201f236fcbed07a2216c08c91c90a4e253c1688d63097e22e446c890111de249c4df893b0c622caa1d2c10f15ad0966411881f104e0fbc0da8b2d2631043e447894f126a2fb41e882d12392216c6f48c950a4e0e942d5810f0c6e09646c2830d117223644778927137e0ec61b28ad884b3043c4a78bed07a22cc43f78de9192a216c8e485270c6e23644938b610bf6244c16889910dbe044456e410f874a16ac5f683d11662216c8e48527192a24d417a83b1021e07cc1b1874113621a744d4410f876209645f691c90efa0f4442d8c951bd2253c08746158d9e46aa1d8c39705ea214c5f6888f16621fbc8e487690efa0f4442d8625074a16ac2938c951bd2253c49a82d115c64ad457c93950d9e15440518703135606747cd830d023222e446c89a911de249c34e8b51137d0e965f6888f12462cc43f78ac90572247c47d9157161e18541e8885b2392253c49a82d102220ec418685af00e22cac4c881850749248e30a8bed16621fbc8e4877d192a0f446f4885b129e09645ae8acd0222043e1d8810f21e62d840be908112450ec65f691c90efa0f4442d8527192a37a44a782d11172236459789011226249c4c881af16c201441d84b5d84b22fb48e4877d07a2216c2938c951bd2253c49a82d122ae0ae446c88fb123e244c5b08b2b06120d8c0d78001076305f41d84b2b97da455c1e8885b2392253c16885af00e22644074813f165509665f683d110b647242938c951bd2253c49a82d11b0a0c341b281191172236446a88ef124e26fc2d78071215e26420c2c4090816061412c4b2b9e564de459581848c2b2fb41e8888f16621fbc42d91c90a4e32546f4894f126a0b442f990890c6e185456688b911b22354477892702222cdc6c2830d06ca26fa59bcbed07a2216c31b91c90a4e253c1688b3716b92da67658f2a96c30f4416883a521e60a3c7654b5d965e2642598c89716612d6e4f990ec96b31c74164837504592d4605985f0966f17ec2cd817d21e52cc61e88bed10b6015c71e448d8af21232597c26923f21b7a440c05711022b72447c88106262fb46a1888115ba223c71e4b2d845e06446b083a2910322944518880965700cc074488195a22fb41e8886710b618948e48769165624d416883971772226c01a8721159e16844d585d50942126444086cf15c21c0c72a8e5322b922065958bed07a2216c312839717722cb401a8721159e1684168893523921da44d585d5129e22046be80dd25992cb656b83d117da2ee442d862523921da459589351bd20f441688397006a1c8456785a11356175424c8ad513bb1b3c4ee4b2ba40a2fb44528853087e350a4d5c067061a06748d587090d9e444236fc6df13552c9622d8f528b732d2c28d852520da16e258ec83513fe2f347c08c6d2236409258bc491232a174a584ce4d1a9d2a46548835d14bd2bbe87e93c51e32188217ec2fd19c915c62b886750d4927be2f089ee95cf0b849af41d383a60cca572cbed22ad2b863678a6b23552aee4c684330c352ade41a8bbb0ff92ab60478bf295470b744f8416b979a05ac6f7412f859a27ca077d0fd025e04ac077850d274d2a6632480fb0d1632223e9c7790fa529ae0da81bf00623a4c60a4a0d91322cec2c6cadd113201b490288a51d3a10fc2c68ada80db481453586cf0e3e0e147f8806d0e061c040e1849d092621ec5c98a0d006129ae38f82470d9e29aa541c49d09dd29ae381870113661274249850e94a31b3c7ad879b1fa61c0481c849d092600fc867850e943f126410943ad8b4617442e7808b16720eb250dc4771fa9271e04689c68c07260427c8602941b22ac721415382a60022287c7610eca1584287469b807e00ec34d458d95ae15d69e78d2e84630f9c118846f88de0e141c7801d0b190dfe1bf85749413353c18f4849872215d23eac6270fa90cd619a8ad68eef21245854101820219443bb4101905a0ba475c85a1105a35d47e794031c360404310901f008243ec6bc4a03950a))) (q (q (ReplayFast.packedGroup 6 0x249c4c88d7d075609747c340ff97aa42aa058c18f11761b440e3405f80be22343238a8100be02c405984bd112e225407f41d391760c7a07fc83913fe015c1a280ff03a50b9e14c85f683a720e44ff8bed00ae10fc15d82f515b62af45678ad1192e422480e811701324a2a07fc4a905ae27fc5f6843f05762b6c42b8cc907aa1e0c55e802912e20e72068c3df01fd02c604683830bc20bb463d88ed1726126c2e983ef1fd2175c780882306424e8c2968fd30c4a164c1e5883713fe2fb405882d70cb902c65f6899110b6170a02fc0b100be178417383f111d9017e02f8a810c8e01bc1c180b3097a2b740688439107227fc5f68abd03a60b5c30c865d87960f7c42d8aa48c3320e44ff8bcd16c6074e568883913fa2efc49f903b028a281c4de89ff1e8236344708b2712d223cc5278adb23aa0e742cc8f61013e074a1cecbcd0b661b745928525091503463238a8101622b7403783f5106e27f4068812f10be2d541ce8bbf113a179654b8471880e3e5a1cec2e31fe6090c0db8b4725e904be1fa8bdb1f963912068cad50c8e02c444e805f106e27f449f8bbf13fe237c1fa8a8115ba04bc068862510ca1da456b8ad10f7a40f2097c5f3102a20645688ad7028a40ec82287bd1ec63c5c55e88e708022a5c2cb89891b7208bc65640d18c8e20dc4ff838301a2019c0978c7a81a3325c55e40b180be2a043238e9d0162034456e87ef0166227474e843f107227fc4fe8a07183a2efc4de886f081e2b6c1a08ac100062b7a1a0c5591a7211c2068ca810c8e0e0c2f0808d27460bb4476832118f60f2c5c9849b0ba6175c41186250a7614b44ae8fd317aa03445f88b1081a3396455292dd142102c602f8a810c8e01bc05883f101a20b2e2f088ec8163017c74e8a810c8e01bc06886470bc202349d182ed01624d6c56e849b0ba6175c411853b0a5a511c85040d19d3a0e0c15d883713fe27f45e68967177e0b2c1fa834105c63fcc63d8067011203442f28625073a2b422f2c86517e621bc7fb8b78873b325c8318abe81a32bcc3f480d086833a7456e8ef9152d0b2e41988a88163191c1c185e1011a4e8c17688ed064231ec9ad90cf15ba126c2e985d710462e6c850405f9502191c03781750bca02c444f8341005e144c2c288a7123e2504339869b05960e74176805e873b0e0c17a883713fa19745df839707be2b6c229839d080221bc30c439d906e27f45df89ff12ce2fb41ce491f914e227c1a0851301622a0432382f50c4a196c41b891f0cb90e761ce8adc923f0e5c41b89fd177e27fc4b38bed15ba2b6c1cec857157a2fc45678ad7251645b4086839d1f8117ae0069264868317945c988ed0162191c4538383106e27fc5f6865d235a2af45678ad715b6458c56940b18d3a2a04323883713fa2efc49f80b1123e2b742f58144816305d41a085e50162229c44f8383235a2cea48fc83713fa2a5c49f8bbf0be60b5c56e903b080e41da488c407028a41da1a0ca810c8e20cc33986870d16010445389110682227c5888ef9154a0f7c20c82491b7124461c186870d16010445381750ce62a04323883315ba20dc4ff89fd17da2efc72c886b0f7224441e58b9307be21649138c050146385a488ca97083223fe6dc829908a523be73a8a0491db0bb499a40b18b0a192c35c405f82ea023499a89ef07e2056422e904f0162017a323cddb0c8d23ae0018c7285db3cdc413808d05d91e9e368879d0a063f4a323c06f149d07a679b81e8819707041c082c90e3a3fc411682250f4e4b5c5d78647173e007c0658c5a8f4f0e0438e81c1059208b47f88b9307e61e9c5c487090da24b0424e88bb003d23a67ce81bf0cc516e63158dcd10b617f42ff826b0a360434876439d8cfe1a0441b89ff17da4504844826b0c6227f45df8967164e16e48ab839c8b7323f42ca8967179a16e21cec26b0b2a31b464b8525022e2d2c829839d0d0219fc593439d8bfe0e7443748b7a1fa3a4c9d348b58496090c07b80ed0a0600c2423ca97229a28844478ada8f5b1df4574472f8c863aca38bc3fb0baa128424c901525951b7e3b590068bf70b242fd46478e46070418e88250e2d17ee1c6920e8bbb003c01845af903e1774827808b0e5d111e01a8bd886df0dbc39184468a4f14ac293453f83820ea2295d1cf03660fba293c08d239e06f482743b185d243e21d4c2e107ea4d7a1d2c82f05c247021d1c2310b190dae03b8c7e86c312442e7430d9eb643843d6879b0e023f4c528852b27e2198c65842ed8922174a159cf83056509a60b4813084bf1b3c1764259806a3d320c2c2e1224104661c08c5c81d3176440f8c2080fb00c47f18c1e80d3143488640518796332a025cbb519d900d65988add17da0f4442d83a5006a190473e403597da47241e8885b0a4e012c134894f05a222e4480807d006a07cc597899100d20144000817d07460ea420580e880a3012c5f691c904d20f4442d852711b2249c46a8911117224044a782d1035e32d449d805101d200cc09f8b6880fb229c1d2406980962fb48e4826907a2216c2938b37108d012e168804b021e2fb41e8885b2392149c49a830d00d21b6c08c8b5b07a22fb442d807d074a229c2d5893880fb24d416883d1061a253c5f691c904be0ea402380dd1f8a04fc025806910b604643b483a500ce36141a98853030a0d8c1ac83651322) (ReplayFast.packedGroup 6 0x209c295426d811a0e1c0e08048832700cc1c9838f13ca007c0c98388841f083c9b04215904616f41f7421183821c8c7ce41f98dae1d920cccf37172d056e0ad86c50f7e3c6c4358a23144233f446f870f0a92398a0adcb3d19c626d40ad8c33028e238448a8b270f7e398c8ac8199142a285c67e8c1d13da330c41b87f7065206040fc81e08333216442b811b04ba14645a5415b8d8a1efc0ad8a251ec63e0c14782ed2549056e3df89ed16ca1fdc1438cc282af1efc50289fd13da2efc7c187f6829f386c57740fd8da21b4c45d40f3807e0dd492f8c5e81df16948fb40cf834a0f5c5f140c983660462060c11b1351028e077800d01fa2a6407d803b00ae106c3a680f3234e028c1748c89182a189432986511f7609b46ea80c1089e033c45480c90f4a09bc65f8224819f015c78240c995b63e6472f40c1883603ec0518c890ca23eec60a826d01e600f42d086231b160f84077800d0076469c1748821104a0574229819b019203042e940a381e6106c3a680ef001a03ec2d0814f0146263457785010baa173c19c929d1f7600ac1369195019e114a051c05701de00340798e95029e106c07d803b234e0b34412874d01fa2a642d083970c4a194c94286550ca2182412b83e11f7609cc1368453014618942e3884d08ea22a40ab84d509a21fb4409415786a617c41c68773107227fc5f689351cbe2c0c53b85c315f6369c26b877509a5028e0a7845302b219cc1a9803d00ae1fb47828ed500ae168445480a30fde204c2c58b17042241ec96e8d2d161e2a3457c8a7508a2296a079c41b01de03ec2d0850d131a3f5c94282431f7503be07d80ef182a443420d900a81df03cc88685a102b605645ba80ef131903ce88680fb007a168410a815b07920cec0cc815701e620a20abc5a1221a00f410a815b16ea2634288802d01f60f2419d8199032224f441480570b4203ec96685d502b2056c13f831902ad09fe02b85a101f64b342e785d502b2056c8ee80cf02af0d1c41840fd81f600f42d0827f02ae03f4886834d20160f2440e9285182a26340ac80ef0a220cec297818b235503be07d83c3201614146e480ef006103f61ce80fd168e031c1219284873b1264368827f01f60e7419c8c14873b028c8fe4339801a00ec2d09285049e26348178501253909fe07d803b0b4203cc6d6827f250a30544c6815b067217541a685010a1a00c4127812b205d0d366d6821306750ce62d0849904264b3213fc0f301f6168413f8499221a084c9c9900a84ff16840798dad01f6106c805882505c647f439083390e0e09fc43a415781f6056c60a85a1073a0d3407d815b182a055c2d086f92726126407e910d0d664e9a1cec0fb02b6322460a85a10b9a0d36051803d23fa1e8c368821484f73d5c13d81b7037a0dc445d8de5125e43021a2c77b0ef22342176cb7313d109be74f8a5b19aa2a320dac5a1140101b60dd8ff2806720ac0798899114a3a7456e881d15a22b3c1778adb036a0d345f6896711462b5c59d8033057640746a685fd1a221da456a84f1155601b43af918b0bce1c7c00d855b085500ce41580f311322b7456d88a515a23a740da80b311462b5c3df886b144e26f451289ed1446250c59d834d17da0e441778acf05da3e7c1f3826f155629a42bc8f69059e37fc64a85450d521e0c75b8033026e0d5445841b5836a29a4451889910562b744528ad101e60bbc74e8821103a2b5c59d8d11236a2aac237858c836b28d444c882b114a2b440798acf068a0d345e68ee1036a2af21a6c82b15ba03cc4528e9d14423e9a1a2c82b15ba03cc4528ad111320bbc74e8aab1a2238121a0c9bb068109be410881f22520234401927283732e8449f85b081e7229407941b587ce3c120b7ca5509062962079c8a31056226490280f307ce2cea079d20510420d140da8899073a06e43b487a904fe09cc13e8adb1cd20cd4176882b15ba208453480f3078e2a5c599888f144103ce4158a6905da2b7406e816f01e62a5a0b7c82b066a2b74410881f0782100435a862502de3d5421c416f90562b7444583e9144633f419a86b50c4a279c40f881d0bc62b5c2e880f100aa05bc0e78b491ae506e61ce81b511320d1490282ed10562b74410881f103a46ac0ce81bf038609bc13d834d0c4a06e4380871910860cd49c28a6915b6174c1e082cf00ce100456b888b0d6a24cc3b6830b06aa295a0dcc39d068a20748d581bf04f609bc0e1882b15ba20840dc83c7152e228c9e941b9a40a0d1424c839d103a46ac0df81b9038620ac70d9362869b0e741a2881d235606e40da9205103e0d34966849900aa10e21cec1b5068a481440f9285073a0d3496684a1162610e642085d0873b06d49029285103e0e74966884109f50e769029285103e21042e7434d903e20748c38700836b0d149028821103e20740328615069a4a1406390a91576141401881b5011e06ec45b8e93012e30520dad205068a207c032881d069a4a148548abb0a0a031c30a81b5006220ac0e29363034e03d446e8dc8869b0d140328615105620840df81c304de06e413d8b4725ea4d8a1a2c8a3113220ac59d42ed905a2a020dac821103e2b840df81b5012e185c0189237274d074e1ef868e831f0d343148348809f1d9c2af880e809b3cdc0e94039929e0b5c5998e59080e3b7c81d81450aa63af401c804f009a)) (q (ReplayFast.packedGroup 6 0x407c12480408683307416c834089cb18ac68544d9937628545118d390d4a215c42d8fbf25d1135629290ec894b0d9c796442782ea0dc41ef8417114e1ed21f6c0fd25810f6e1678fec874f035c02d8040870b13d431785fc85b3281c4de89fd177e109a0e8cbcd102a36ac2d985b5164a120436484ea807327f449f8bbf13fe47d40e880388577202c22942a78c7e1362152cb1b042509465388077147507be3be8ad283db06a43b840d1914a034209fc1ed03de0a941538b22821b391473b40e7a2ce16ca068c8911146034206fc677177e254c4378559233e17fc09f8c6281a3034456885ab0c7601149028acf0576039c5d2810d1442037c5f6896705d2216c3c685fe821b01148c740e790a62cec56e84011f2e034420b80df94422fb42d592050576037c568863b152e4d043a086cf0e42459206fc04515ba037c6038ad681bf16ac90280d115a2214c31d8a23144215045f684d481a316ac1f68ad10c762b740688a2117da215c33b859512ce17f428d885b04d617fc0868a27137a288c67e80df0db6039c22c802912e2122c6828d93199e16e2073c0d11446265c5688595260103465688add0cee165406f863b04a2421c2d9806708ee228c56e886b0f72428c85586cf048e1c0438387610e4226cc1c280d0808f011c08580e684a32b7433b85950c76264c4cb8953142a215c42d826b0bfe04342fe851b10de21ac2ac813f0a9a24a206fc0df15a22b7431d83a7159e165433b825114fa2a1c25286bd1926264c4cb8d3909e61e1c3c48bbf12a62d2c43785590bfe04fc593425195a22b7433b85950c7609445118a21144e2fb44b389bd10ae397c42d85fd0bfe146c39c810d04d60b6446c86bd12b6238c43f82cf07b509465688add0cee165431d886f10d6396420087b9152e09444c9899712a628542fe85ff10ae146472f425195ba2b4433b8e59152e21ac3dc886f0802165431d84e50a2209444d18a150bfa17fc42b851990b613c406e876907963502288c7bf0fa90946568863b15ba19dc43584e50e7237dc2ac85950fde09445589177233e16cc593847b1306267c27c85fd0e7a23943c58a1904d6216a128cdf70cee15642ca86bd233e0942272cdb119d63b42252ca7d19d62a1a16ccab11a0a43b2128c2d911c1037e06f88a304a111e603b800284a316ac50640df95ba144445180331f121cac5688add0b5618ec1c78045240a0aec06f825122ca29a45c790aa84a318ec35d86cf1a5e428c8dc825081bf2b7431d8ad701be1b3c2ba40df9502037c03b8a3481bf28d4167863b06ae037c23c89bb144634e41eb855909d90fb69028ace8747465486e439381ee0f0a0eac7c703aa16221aac5471b8101761d8841707c2065402e81ea8643229401988a3024e0e8a172c7f3218108c60c481ea812b0b948b540458a32228c1aa808710a619cc4488e9d15ba1a8444d8231008a0e4c25283211e6e126449891fd169e0252190c4a507260e14019804510a23fc41f687130642353c2e485cb23fa2d3c61f861f277200f425c4321870a390c1908f010dfe4192252c385104a169c72192c107e21bdc923439380660b8c1ef90950b4e390a022c033008a36d4378909486ab0d544488e9c86ab0d541c780870066228c0f1872113ca0e4c00f858f250a0cd402b8add0b4229a442986731416305424c84a11a6600c44238b6d1d250d565278a6900ae1d0454b852b15020d5416780870b422b7456a80330ce61f240ec8589080214bc5698dad09ca0d6c88684991dd612941c8884f0add129602b8add0ce6021c56a85a1149e1d0454b87c90a562a040ec852f15a629a416783550b1210040198dad09ca0d6c88684991dd61c6456b86c500a6178c38889cd17da36bc25244e5904a1392297c6c50d1a4032295c5a1006619cc1bc84171aea0ba41d8819503d60a7c1e483c11c360f8494293d8810f00cc33988911d3a2b7428c85a10a2201941a686cf010e0e6c7e98829152e141479b8a6b0e81146644887d68a232b4c2418e0489fb048435544eb80e22d12272c6d11c362d7a1b1cd8d0689021e01992050b423e84630406987ea0b8c03483632346198c121890b12f611040438c7a86c70b8c3cd8b390f423a2c04786610882422c7fb911e80d316843298bdb01ea404c03481b483970fdc225844903950cfe446889d15ae2b74555889f15a21efc44c889d15b2041441a899b140a27f456789ed177e194c662876910ca14c48d183f9087a11242828fd7152e0cfc91286972299031604580c484eb0d8c13a40c5871a03121bdcadb15a62b5c59d84dd0c1909d60d48bd283cf006c1bd80d70082079c13a8031093613bc29985ce8507029c14140d780360dec27280312416124413a81e51bca035a13ac22904ea08aa272c49b0afe13ba26bc7c5164d135627e885a89a33b4c50e8f8486e71b4c1b944a98da21b4c41187b10de648dc00785d51e020f0a237c23522191146171904a886700fc01d843287fb04b41fe831e889f2f5c7e5443f8b22128433042eb97ae4c8a0c7c2eb031d10e62b284b888570f2414f91a687cf127c27584ef0aae455480b8e2e8717178c1c5827e873b23644f0878e87131c8c3338bf311d10dce3688de511410d36032861486771b3c1b943398366505a18cc2e109c90bb61c392be850f353c2e8427f811a271c7f483ee84e7) (ReplayFast.packedGroup 6 0x384c44c87b680f700cc02e804f02a63934171807b0e9e0f1478080ad092a3eea056c5d50b9e04ac2e0407b8066013c02e81531c9a351c03d80c7024a174c2ea80ad0bb6040a092c495029e00c2081c5df0066018c726805d0b8e19bc281843908dd031e0198d47009e01740a9806300f6393417191950bc622940638103048609243ad8031092a11bc4488565006615fc42441038daa0f143b28b9b08ce173a031c063168d031e1d680ad90c636fc331407b8066013c02e81530daa351c02980ad025604b40458125078a031c432819b0eb601ec24c88a5020501ee019804f00ba054c726846f1c6e159403d40ad8066013c02e8153015a119c3ad90df0ba902b6019804f00ba054c72686d50eca0ecc05685df025222fc3f084b9046a171c13441298066014c027805d02a61b5405685e30336176c6a3876500c639341d994470d2604a443281310baa12640b481948253171c094846f02ba159402040ad8066351c027805d02a61b543b280630056174415286631fc604a4056810382061a4c0ae81959c262cea056c6d500ba014c22e80ad007a2244019839110a220048c54153a21a1d6490c414f904a44342338e10823b14ec29c407b8bbe12e202ec05d00f60efc88682e3104a00cc0278b2300c609241f78053113222444528693023a178c0cd814f232a00b4092815d008214243af82471146284a0a7c03300a601ec412804f16460fbc02e824300c64434452811d0bc6066c4488693077e09240a785d502a61d7c281850900623ee40204153809e2c8c1f7814f0baa01741218899048e228c18b414f80f6053c886411d913204742e78e3b0a7614b43af414f913204764518d9480f72264019804f16460fbc6308f7880c7092412180a3034e4a14020855f203e21dc1df8eb880bb013c591803300ba018c41291332219018e7268e1b079101760278b23006601740318e4d00aa0f22031c06300ba013c59183ef104a0b8c886876708ce173c2f191951eaa21e2031c04f21be01ec0318b39114a19ba031d29d18a9017602e806300f714ec296876280c7013c02e90df16460fbc44c929d0cde0f0462a85db221a38346ca85d280bb013c59183ef006617442ea85df143e44c2027c03300ba0eec02783ef18c2226420e8f04809f00cc02e83bb1c9a0ef46a386d70b42054c016850f1132013c3ff82472275013e0198d47083a168456e805d02a60eec712812300f62b3c2c986d71c9a0ef406e8b83009e13c42aa80631d3a18144b38a212051017602e843d0ead04063e88f0a80bb040420e8add11322b6c712805d159e00cc72686d50a120ee43b387650f721f643b482470fa222947854101883a22641f7803304263c12031c5db0d71017601985a11a8e16847128c1b0a1619449428623253a090c5bd83c7104a34da029c5b1023a04041bc835b023a0ba42d880330b4220a402985df00ba278a029c5b1023a0ba401985a11052018c1ad81950da61b4445080531a0206d42e3814e836b047417485b10066168441486d30da2386c2ea8651194d018e01985db108a018c428419586b6047417485b10066168441480a3114206d4200919b032a1b6492c837f11460cf20dac11d11322b6c02b8ad3008a4b7417485b10066168441486bb15ba222c91089c1141e0f2c37386e51cbe067423b8625198e17549548f5503690d6e20b835a86fb1c84393833c86b700cc91a837d023a0ba42d885a1105206b48d38e1b0da2228c0f1411d912226741bc85bd114600cc1d8811d00660de460083b1082e16c4174819106b61b4467d842a832306446e883c925c20f8c004411d8b620ba4019811d0d9e0d6c12585108b7b228c5d245b98daa1d4c00783c68b63226456d80d11579168e2e785c10ba916462d385888b1b06747ea458b835240c413a8307022e086a2c4c5d50e2e128437f8cb083031b5c8db400583c206040028cac8aff20043f5457ba326378a126c2e1202a0c4412642e586e20b8480a8311110503f6369881d01fa37941b882e48aef20543708c748913147424445758da2233a2b0c85f0ac115be432856198aa090c33144859d1e3d7a0d5c7110e2a1b1c259416b890a1af441a857919c2435c4ff8a05035206ac0d1897f02d6132c1878f132579156e468876f1e69155e1498c628aa71d7c7d888128a9b156427a42df8f820b7a2a4c5770ff11516206916886470f7c1718323063e0e040e345418c7e1de469645358ef60f4c508434986da0b841a44533939610a2090c1210011121e24390908a63165c459436187de0d8414344fd8126422a1a1c4fd079102f641b89ff184a234c5028b6513da237c6aa876b21d61d0c3fb83430af602f482b452f859e40ea295d0f70d8a1a546bd8f032132336227fc249048622d402084ff20b21772294c5350a51149e41b8bc11e2d043e0878bd882ef024c665414b86da0b8492f845302ee052c01d8231068d0fc699284bb0ba2062440f818e85db02342938827209e0fc417644bb87de2fd414343a79c72272c141cdf503cf1af434a842881af17840628283074e006c0f380d70b4612ea1d3c5e10e520e9a141c16d05050c06373830110b1146e08b90528a331c8c367862c839b19cc74e9285039914463b2876123421584906418d8da60632143c3ef050d13d650389bd05b23d0463140c78146031c8868e1b0792))))) (q (q (q (ReplayFast.packedGroup 6 0x2a5a287caa30b59015600580548a1b0f0c41383bc88db19cc1de446592ba47146e343bf877e207488287030e0e03ec1dd839b0e4611949698040877f0efc412846d07850efe41487030e0e0efc39193f103ed142e3688e188a0f0cf44358f030ce610041de83c307664a72282c6d31b2114061178450815b0a3c05644ff8da212643804469875a11a2279c09308b913c633b84d889c7161c54144db867a3d542ea85d109a3127c0a944a989e208ca237c493025111b61dd83910da220a2004c123001206dc234c3850061119e00580091175117642e898b018d00ee01d80c70d1d1126757886c887718f421d4155846605541e444399e32362c9ac83bc8863178460f442da34e10cc1de43398fb60ce2201cad708062b52215c4b3084b25d44bc88af03b6239a210c6272199101636287cb176d0ade38087070e4626ca159c7f70a421fea06ac2b101a904d615982b68047008c09a40f78b5603da032c18100c90a8e20282a282b71db40ad441f8d9e1baa07ec6d101f90fee015921287cf17cc33540098be60022005c5f300150f263108ace877b187456743bb9c362b3a1dcce93159d0ed62838ace8767194456743b18caa2b3a1d6c659159d0e6e3088ace8727182c56740f581ea2b3a07dc0fb159d0e463078ace871f194c567438b8a022b3a1c2c657159d0dfe3458ace86fb1a1c56743798c9e2b3a1b8c64b159d0d6e3248ace86b3142c56743518a1a2b3a1a6c505159d0d0e87e8ace867b168456740f78b2a03da19ac7ef1ae50c8642984e2862f0d6429741d5881a0752157c0b7055d0c5631884248627214c5a641e39e6e078a186c3d324d10bbe41284a885d70ddc2104187830e0542152c5c5023d01f62ec807c82f31c740bc42a387f6162214fc595070909e601782ea81d73d5c0754277906a0572137c41f247909361b8824c81fb3cdc07e40c58bc20312134c6cf0619074e17181d284a70db4129425f904a21ea12ac723226d091e2ec846c80b71ca402d4245849613fa11bc79f04bd08d613b811e8467186c56742138c3e2b3a0fbc623159d078e01888ab172a08cc0e34033806609ba0dac0330c99069e0199332832b00cc9d44193806617a20c8c0330bd9062e0198a8c82d300cc5834163806622a20aec0331619054e01985f082a300cc564414f806629d20a4c033147d04ae0198830825300cc39a412780661cb2092c03315f1040e1678a80818700cc67e8c1d106e030a080ced5106e27fc46f874514ae2bd48188a7080af10b4174882f00ae0d440818dd11ffa0a7c0f580570201040e02b882f05d210b4224834a820320bc4034057885a0ba402b810106860f02080c05705d210b4080810305462d0444b843282431b4423487068207469c127802b0d55040621682e900ae040c122810082074b840814101912e2b6c0808b4105d2015c216819123be0d4c08f883913fe2fb456a82ef10b635341e58ad7186a1f740a88040823f00cc56c410185d2015c216819123be05640804103878204841e4410186ee02aa068d10d072501963b084ff0ebd013e2f083e6808b0f2c0ce8ae68067229444c8adb008a224456e810101a200cc00988a3009e2a5c56b8ad10f7e15e443584d114462894513897d13da26f42b6892502c500ce51a810103e6228c2d8806501a212f4019884907161cc2080c8911132228c2d88065149e2cec390819281ef19dc25e86271a0a26ec4cb8ceb086229ba032c8a3114a03dc080889915b60114534805711322b6c56e9205009e2a5c4408a2121562cec2d0804f069a01941cd89dc8203229407b80570202226456d8add009e2a5c536804511021aba080c0f711322b6c02b8add009e2a5c08090a314d22204510410191322b6c34e804481ef3c8444c8adb114603dc567862b0cee03440278a9715ae15e40fb8a6881ef229456840d18b622aac44885df114622641908b3a8147234c747408789b62ad203dc3151611018e33d84f280a71b54932404f9146229444c8adb008a013c02980d0809f16c4452808705ea013c01980f70bc6177c00f8899071e228c4488add00c6168405181e306fa163c6d6928524a64a14832807b141503de4ce803310a6049c7bc4087914a228c44c889114d236d407b81c1010e078c56740f780a62b6c02280d1809e224419a8f6f15b9031e0c58254815b3c9c11b4087809e0cd456d92dd02022b7203dcf550bdd018e0278adb008a0cd44358a2117da2b5456b82ef1a99013e44c8adb01a2013c55e405d904a16e2027c899114a013c03183ef1b9216846de80dd07962b3c2c9805d15b6021c4488add015a01ec88b40ad8ed2372c814407b95ba021c3dc84f1018e1812031c0331a8e018c03d805d01ee22fc7098213190d018e03d804f0066393436a83bf015a1d94233806321be37c2031c07b006639341df86d5015a1d94233850309e2351c03182e301ba22942d18acf00ba1ee4312866f11122b7474e8601018f440443540ad809e01ec0198e4d077e02b486f8b390a761da402e87b9114a2b6c31280870cde34c418940ad80663934171807b015a17542e7811f0b8102b603d80331c9a0ed41718d4700ba013c24a8499015a00c413c80c70ba2465442488a510960524081800a818f00cc726807b076a013c2ed85e31b66031a081c8852805031e4268452815b017403d802b01da) (q (ReplayFast.packedGroup 6 0x24fc488465199c63d8c339840104662d4c6e1464f8bca2a02326cfc71589192e457809e87b719e409b86a6813f23c4593809f07b518565e6861505fd13f639b90ad132113ae275857706150fae1f58757036613f22e1c6750b85150e5268dab0a862fea2fed29b1945133e31384598cee16544ff89fd140e0b645e68967177e26f426785b30bfa15647f384590e19192622a83bd075a00c2323c6bd107227f45df89ff233e15a476b8f61164d18e6339867d077a1cfc319c625192d133e31c84ce808f16545e680468c5b0e14432461788d221922dbd38f14090bfe61286170fca2f3435f85691e0e264416a90250b6e0bfc984404792ce16d40238fc086ab1a9416c83548c5333645754623a5121f8a30bccb70c2d11561c28454865705ac41a8a0516ca30dc4fe8bbf0d7a19f433d886d07120cac14982d118c518866f0899a8c3f1e6c3b0875f13664fc47ea461d91be3094657905713f5186e53888c714d918665938f4b1ec2446a305c9fd177e28144f689ff11be182a287c9fd177e28144f689ff11be182c575447b890211ec287461385aa409430986e88c2f1f9446846158b2a18cc8834611871614f21bfc0fb06fe0ef2307c1470aad18165508a8b1d360b5c0a292891321143e28788d0890f0acc30241e1964e36345a5821b090d060e0c181e08c1715a4056460981ea00c2302cf510ff514be59c852e8c0303d43ab45ff838204a22dfc24b01a111fe2ca867f1d9e18cc23f459d81ea16fa286cbf310c203d428640878dce338404340ad99c63d8c3de9161028e02b222bc6cf0f36060422b83ef0cc61b3c3cd88650796202425085d500ce1712244cbd50bcd001e56b8ad3184a3b5456a93031322469477b84890b3a068c00345f990de21ac20087b90add17de5d981548be7370c8d145f18daa140c3af45ef869a0f242c8c59101f6384a2f6c1531eaa177c2e7408b81ea177c2ea85cf0116054a2f4ca6f14e20b6c72d43a3869e0e8a056c0ad1701176e332833d0872176c2e84439867a10e42e845e790d6178e33b8ad08bbf0f2478c83bc88730cf40aa84390b9d0ed633b8adc82730ed409c42a3955a0a8a2eecbe715a112ee25d80308bb70d340aa45cd869a0f22139c81f07de09cc2e5c1e5031d1726413881f03ca3212085c89f023e22743b48aeb1e7a171c19e838f10ca468c08583cb17ae2a7c57a84a113e9171e33b8c2682172bac08f8aff106e27f45df8f9713fe253c49a877f0f021da443291a307962a7c6c2904505a2171c7e181a31d9e2484085893a8b8f0b4441b8fab13fa0f3c5df821b1bea3e148228d8c8b8b1c1c0ce8cd28b8719e459345c187922ddc1e24261871e219419e8bdb0f4203d41a5855f06a2389413045bd86b208ca006c00d007e1f9c127422584460894394801e8b733cdc3858d4e8b63209436b86d5141116b67e98155064916a6413870b07dd168e1a68764887f070449b843e8b43025418f83ef23a23cda2ccc0651669164607a858f1cf20eea2c7c3510daa1d7a28cc519021d16262c0883f0afd160641286d507760f1a2bfc2431c2238941cd8fba8adb0d6471244af826a21b20efc63d0c722562072c639129a16ea071cdc50e221c3c0ef81f481c3038c07080e5169623543e18dc511661b1c257870e8ad745b42d4456585860f841218c168a9f00dc34144d7a2da37dc26b886a8a5f14bc3af4329906a28144fe8b65177e4dc4194886c8a971d7c3cc852f869a00c2273c86b18ca1a92180cc2517da0c0215dc7b102e20f8c15d44ad9e1a2a5a242cfcb04660d345eb415f81ea0ef209cc37d046504562008835140e26f44fe8bbf140a27b42bc81351a16315c0af81150272114c1568ab70ff61e043bf87c7090904d633e867b10d21fec0698f831b4604d2235c9fd177e19dc315834088ab0d34119442f87f201fa1c4c7bf106a2ef476b8d27140a165c2cc854f0cfa2d9421543578b2a189c4ca434b81ea0f2213fc5e104fd052617a810f023e23dc0a48741107228144fe8b65177e2b5456e8f3d10da428c56b81470d8a2d2434a829318c60c9c65141498292227c20142d386b60cf42c04149821e047c00e849f0292176456a88f7106e27f45df8a0516ca27b436282d30e1e12b4273856b0fea2c2c52c8f110a55052656a88f702920b4e3e48776829320dc17a874115ba27f45df8a0516ca27fc46f86c519b20fa48ac87430a5e051c147854b04ae1c4463181dd0159043e08f834b031a043c1c480ef029215445f9923708aa041c24f87230e0a06743b491fd162a019c2d2846b10a622345348cd3107227fc4fe893511be2efc185881705a20b4c16a88b312ae0f7412e852f160a1ddc3a2434b809e1c8c24f8149162a062e29c8a688293043c1c480ef0b4a013c0c6881d104a1b442c892371a022fcc432842f0696053c0a48357031610f48a3434b86a60bc421e834a885f043c1c4818d01de1b4491b8bf310ca0f2c391849f0e1206742d2859100ce047c6698a68821f10bc087811f15ba2b6c2aacad70a77056c56a452f839a428a217c7230b4a127c1088b15104a169c2ea842f20f1043e3068adb0a76047c0878ad515ae100c41b89ff0bf234b2087c11f0a7629a456d85551502015c087852f1f8d043e57f810f153d155616787948a7729a40278539823e0d9451a404f8e46006c027452f85a2) (ReplayFast.packedGroup 6 0x227c2f180bc815f001c057883513fe24d405f82271a4e0a7e57b8a8b14b22b1c53981ed1479089e1f282e301ee0eb41c280310486242c42e8441112507863df88048397077c650418395d22a145608a3714da07b452940bf800e227c057883513fa2efc39c902910de100407f8335017e2b1a07fc2e3166a242c0498322817f3a244d2883513fa2efc2ac886f13fe24d419a81cb158629fc5338a4d14661f7c26b840f059e10546c68f6b0b1502be0578ad6817b0e3c07b40af913e01a40038ea1140e26f44fe8bbf13fe30942d583e50bf21da419f84bd15a22a0426b8a4f12d629a456981a91e3a14746d040239e7a41c2003c0bd113e001c05f802315ee2a2c5638a3d15da2a84203835f0cf620e44ff89fd0d7a2efc49f86048047227c05780bd017e001c41a89fd177e28145b289ed13fe2f3461284bd03e6033433e867b08e2008c7c288e1122a3c3454387bf0d7a42c40c1838880472a7453d8a2f0f7e089c8588023251210ec0f040cd950a3c3454d40bf817a02fc41a40bd817a0e0444f800705c6049c63d8093166a10041308ea50cee2bb45428a3706be2f1a05ec89f000e08d441c89ff13fa2efc49f80ff053e301433f80cd0a4e19f433d834b058e301433b82351e7a3b5405e832a869719ac563429f81fe001c44f82351072281c4de89fd127e2efc4ff8935179a0e5c55e834b07d619f433d829f058f24d411a8af715162bfc5398a3d0d7e0b3c03b8991062e0b1a14fc89f046a001c41c80ff072e2af41a589ff179a24d44fe8bbf127e281c4de83eb0cf602bc25e829f095a3dcc5378a7114c21b7c30e89830ad512b644f8007046a20e44ff8bcd126a27f45df893f140e26f407f8397157a0d2c1f580af097a3cf476a832b086a48ec1c4443593fe30943b587e50c150cae1958af487d708d41aa8af715162bfc5398a3d059e21c403b904920d634248cb886b04ce1f3c7a74355846a214c6718a89147629c41678871209234248cb826703be13b21a5c9ff184a2ba45768aeb13aa29b43f2850e853f08d441c8a07137a27f45df89ff12ce0cd40e586770c4e338c2ac829f06a903fe44f8007046a0fac6c78435069603fc33e84ad0ac208d441c89fd127e2efc57b8a8b14e60c5c3234561913e08d46c7834b0cf620e44fe8bbf140a2d944ff839f0f7e0cac48d44f3953a2a8453187bf065512b641c89fd177e2b1c238ca7f1e1a2a5207fc3eb01fd10d611a883913fa2efc0e586772155072e11a883913fe24d4560859503950fae39c8007113e2af419a8260874716f41de80fb00810cd611a883913fe24d42ca84cf039708d45748a85146e29b45b382cf1a1215dc590412787ea0b8c62e84f318f502be44f8007015e276455e40af906a27f45df864f015e0e04003801f05c60fac63d8093166a11140938b9f045502be44f8007106a281c4de89fd177e27fc5e68c25046a02bc1308d8f15ae0cd40e58625152e45347c2834b208a0b643f88d8d0d5a2b4c51a81650435072e44f8007106a27f44ff8c25179a007c057826115ae0cd43b481270396219219acbbf095a0cd453f434b95da2a143298a9a866b2a1c5308a2d14fa01dc846426184c203de1f280f717b618041a1426187ca0eb41c28b390062090c1618dd70b1103de1f2886517b60d2c1a883590eaa4434712904c815f2af441a89ff179a09840578a3d146e03dc518426194da29cc07b8a64815f165477080af27f5001e00381f1967a193a07fc23501fd057e73693a68207301433b867e80bb27f45df87bf0bcd001e1f28007070201a410e811901920b8c2d48c7b0cc617cc22e803b1a9e3a2c0058f3d1b7608ca003c1f1046a0174003838f067a468c1a78103221a2b5c41c89fd177e194456a4103892246542ea4007913e08d441c8a07137a27f45df89ff097a16ac2f385dd14d23d944348103000d01761f2805d071e0cf4130815f17b5017644f82351072281c4de89fd177e28145b289ff126a30941f281f1097a179c2ee87b9052e10044348b230ac215bc1f78bdb0ed2041c02e812b14d220a478a82cd0f7e10d435e90910d2a4a1c51e851d0af907c619f81f085332a2c2388aa083e30a64082823503e2227c41c89fd177e281c4de8aab0746054c19a8cf68747227c312838f091217747b288691a090cd68d185cf0746174214cc3f5070216a414c41f1913e08d441c8a07137a27f449f8bbf13fe309457b8a8b15fe29cc51e8ab515da197c3f283171f2e10042038aa1066a18941c78f410cee2c9c0f88eef16950cd61f291a30ed20d3c72d8477036a3d548ca939085330a6441a81f3113e27fc50289fd11be27b45df8335180a033433f8f970cee04d4773838f095119fe5018a9a866b27f45df8a0513da0e041fa821d02320324171866308ba00ec1918d4f1d16468c00587691e7a194419a429987020fd444f8a8b106a27f45df8f970802101c550811908a2300c06382990dd919be7588a4e875f28e451583af145919ae5ea86588a4f149c539466787ea471a332ca8b15fe158c52c43299e7a2b1c562898f14fe0ca45e34527846a29c4530852714c5197652b8f17148d0e7e11a8a61073e3dc43888bc71a4e188e0a38622875f0b3c755407190a601c41d7830904ce0f7232ccac5131e3d8a32bcad50953338c4fd8673095119562ca8abc8ca720e44fe8bbf1f0a))) (q (q (ReplayFast.packedGroup 6 0x2b041b285691e2a1af45e392db1a4e1a541498147122d005e569818b00e2005c0038327113e20dc50289fd16ca2efc7cb904501221d0452491bf010e349a048c071106e27f45df8f97000e07cc41b89fd177e28145b28091146a20dc4fe8bbf1f0a37d44ff8c25126a28144f687bf184e29a409a8cab0145030e19e838f09220d440aa85d4812341141938c371a4e0a4c043c67d18c501c600b8007064e227c51b8a9b14da0d94088883713fe24d4655883713fa2efc7c28a0516ca27fc61288d30d7a2f1c61b86951d9e102c48b877f2351005e003889f12ca3d546d98017010e19bc84d8070810f227c00389651eaa005c6d98837140a27b4038883713fe237c003841705d241341178f3d02022e04085881a80e3105c1f28375042e114c79e8663055a382c8d1401785d2259420b83e51b7a242c1f7866317b6175419f8491001d001e00381f080133cc417f400795ae0f94003889f0012005c7278ae900e2017c1c18835156228144fe8a070af20aac4f68bbf137a1fec3b4886d055a46f420084530c4a3802038c009002e2bd45438007046a48ec0388a5511de3a82038caf5113e2ba472781f300e2021c55e8839140a27f44f68bbf10da338c04880ad8af204d2048ced50711021e1c68af507ca0e3c19e88650ed20aac558801b0bc210c42e787b309220b0c13e910d044619440e780c3144501c62e38ae8802f002400380b3113e01c400b805f07060b8c7f993a318f6067403391a515662b140568ce0802f0e5c11a8ea113fe30940488017157a021c08a8182810f27f45df89ff046a186c02386151511005e11a8ea113fe30944fe8bbf11be0e5c2d581a1010e0e3c19e84a9151229c48228016810f08d430d89a51aaa005c54440718012001c1c6807100be0b8c7f993a3106a31ec0ce8abd13fe019c8d28c251566021c056c815036101c60048397000e227c11a883713fe28144fe8c2511be27b45df802700e202b455e8117151210d45304117913e0e5c41b89ff184a237c50289ed13fa2efc0138071015a2af408ac83713fe27f45df904522da37dc6c688e7164e25544c482950c3a29c2056c38d03e60f94059838f067a3e5c43284a9080204541a785c1156617842e784fb092244345a94071906e27fc61288df140a27b44fe8bbf09d2009e5758f6513aa29b43f28b8119ae05f40564009800e227c0138ae9025e01c459e800880e3009c543812f14aa0d7444f8ae9072e001c0598ea1247629bc4ff8a0513fa2f3449a8b65177e24fc08b80bd158607843df81b91b8a076440a86c7081a103c25b911b0c9636344aa8070825f009c1308117913e35ac5744027800e227c0f68117046a20d44ff89fd004e2efc004411783da001c44f883713fa2efc08b8009040e2a02004c3e51c8a04bc7f98b391fee11440e9885d080238940048be70b0220fa103c89f000e07b408b83970166086c05e883713fe27f45df8a0516ca41148b68df7040e3634593839f12aa0a5649a8bcd059e15a47b0911b1dae01c47b5421b8f7e171a103ca4d002e299a08bc83713fa2efc4ff8935072e02cc4298a8514a6009c53682cf0352005c3e28547200e1dfc2694027979a309402f812f00d23fcc55786251582067414a4017906e27f45df916d127e281446089ed13fe309442982cf0cbe06a413a8d8d17c6045c4aa83dd04c6086c01382070ffa3c74262801683db0f94003889f04c207b411a805f00d20b8c41a8abd17fa27f42ca82c70c4a433455741ed913e098441b89fd177e07b41ca8a8483db20dc1308397017e011c0f68abc808f27f45df89ff0cee011a0f6cd6b017902fe44f8ad0815f19945504007800e2a02023c6271bee135c47e8046800f001c744883713fa2efc2f28007015e02fc5458aff14b216dc41a40bf817e02bc0038e8903da2a1c544883713fe2cf446f829e83db02bc0038e8903da2bd452a88ef107907b605f80af000e3a2441b89ff140a27f446f8b65177e0a7c0f642c78b2a189c26f429f9ec61ef42008501170107b679e8ed51ff1068641b89fd177e27fc46f8a5314ae338c3de89fb21d61dac822867705561c9205fcad7000e3a844ff8c25015e02fc54381839512129c53040bf800e227c75089ff184a02bc0488a07137a27f449f8bbf140a27b449a8bcd072e3a2405f8abd06aa19f433d81831c9e2bd451c8a6f14aa21b403b820b081a3bc430c418393fa2efc4ff88df184a060c7b982db14e217a4522898522da1d0c66d8745134206844b7418393fe24d421a8a5703da28ea05fc007113e3a844ff8c25015e02444fe8bbf11be24d47448f9715a602fc1c7833d0cad02fe207840d0cee186c4d285c719c6135c1678d8d0dde295c13a8ee90b1502be0038e89113e02bc05f8183044e19dc5768d5707ca36f407f4183800e02fc41a89ff126a0a7c00380bf106a27fc5e68183150e29fc5308a2d148e01dc13a81fd99ca205c0e5c30f2061060e057889f000e02fc41a89ff126a060c7448a0516ca2f341cb8853058e0cac91d8a3914de29540fe8d0904ce12c40e5432b858e001c41a89ff1d120cac5158a2903520e841d7432b858e02bc44f8007017e20d44ff8935030619ec4fe8bbf140a2d948b6832b03da0e7a195c0af113e001c05f883513fe24d40c1867d1d1229141678646858f001c05f8a4d1bc2377c5fd40bf815e) (ReplayFast.packedGroup 6 0x27f45df8a0516ca23044ff8bcd150a28dc5298ac122da16544d28c6d192e11dc03580751faa067454292771e2a08045e38dc50562103c23e4007913e01c40028e891072281c4de89fd127e2efc50289ed13fe24d400088530e82011c084812d000e19cc33e867b15020fa45348a9715aa28d45278abd059e1004206886900ee474c3b8820b1de20404593819d03be3d84247412f8a8629fa096c047113e00147448839022328145b293e882130424023c00500e2227c3a080010f36011c744883913fe24d40888469070a045c5248a2f14c629ec3128a0516ca2f349c687bf03b21c4440a8ca0822f1b3c2bf835907f504467e580f707960862085cfcb033a189407c8fd4808f00043cd8071000a227c3a08e89107227f45df810b0cee21ac1ca80471bc1042e44f8a3714da2b0454d80770b2a18cc8d140718002232c0028e89000201c408888391782042a088c14914d1042e038889f02a6042c19e838f0bda1742085cf3b0bcd0426002889f1d463cf430d84e9150a294c4eb881517f501c60028001113e1e6c3678ea113fa2efc19f849f056e1d843dc8e550bce0cf41c78484800b000444f800507ea199c0e092d7171e0e6479b80691e7a01c441a911913fa00b40968bbf1962033405c8769055501c6151857480d3199c79b83f525ae0704062841f223100160f980010db6227c4298235000a01c441c89ff13fa2f3449a88df177e2b4403486770cfa19ec5408a6915aa28d455e83e9081a3c5c3de807723a61dc46c688e704ce24344c481df035e16ec366817d0a2e1d2a080c85f0a1901c6002889f046a07cc000810f107228144fe89ed177e2aac79e888b00e22b440568ce2800b08d4002883913fa2efc6b582610c9d03fe2178fca818b1b3c3cd8551067d030e3b48bf30fee041c1448e09116102e653e8f0d1525028e22082f281430f942ce83bc80d308d441c8a07137a27f449f8bbf13fe24d4034407194e2042c6b940699cce001e1aa8abc800b08d444f8a6d113e2a1416780010f3620dc4ff8a0513fa2f345b28bbf127e45b432f80cd1e2a159413091a31b8a269439b86250cc623845608f811165000656b8ad3000e00041d48005033a469456a4005800201a40028ad280d3001c1d4906705c20fd444f831106322ce45ed80691fee01c40db81f90a5a4d6a038cff71176071c36a802f0eca0f9c1a8406987ea001c1888bdb16720ea4833889f049a06cc41a8385117627f42f88bbf002f1ee42f34005800e00041b683a920ce001405f883513fa2efc7cb84011ad6005c049806923621f6c0c78347075a207c0558159077901a67fb82e10d960b144508511068d005e1fa808f071e2f6a002c005072e001c000906706da0ea41fa829d036602fc6b58343002e024c6948648802f0fd419f80c30b710016003800107520b8444f80051fee2a5c004c417209900161d4819d07ea0a740d9800515361efc4cd89c30ed2185a002c41700d203fa000cad3017e00040038327113e00243a081f31e7a3b5441a899b13fe28144fe88df16ca2efc7c28df5208a2384473891513122b540028c3680132a5c0008f3d000e105c174904d045e20d44ff88df17022b52000cad3113e02fc00080170e8207cc41a80091d5a29a4168816b0711002653389fd177e41147c28df511c225dc6c6892b140a2d944f689ff1bc2377c4358c3d0212117c7614001913e001c00080bf0012005c3a0833f0bc203146b5838f0bb62f5c5ed4017817e001c54b80099ad6009a000c007064e227c00b800915d228e45378ac3133201dc1b289ff140a27f46908bcd126a27b44608bbf00022a740138e4f15ea338c7b190450cfa318c7c18293022a295407287fb04163bc4252869f1e92328413885971d7d00064cc8a0711f227f45df89ff126a2f341b2807702223e146fa8cab05a241145938d8d11c24124684890f119223cc1e681af12523c4c00085bb0142120405c402787ca105c4b282e91b7a242c8268249048a04ba004c89f002e001c41a89ff179a24d446f80710012009c3a08117082e0ba455e904d045e028c7b98b8114e1028e4ff8935184a19bc5e68853086a094452b827519e206a440b8ce51b02077a013c89f002e01c4004883513fa2efc50289ed13fe001c79e84e9022a41141f48027152e3f0c4c180a30c3a0d9451d4027913e005c41a89fd177e01c40038009140a27b479e84e9022a428c1f4904513fe04047e180271306028a08ac37507ca105c4b28db301ea114c10b8031055a0e1465d4027906a27f45df8df5208a3e14593898313fe24d45e680271e62045417f8a3a814729c430d861c804f2b1479c85c70c39002641a89fd177e28144f689ff11be24d46128aeb146e29b4560802706ca0022038c89f002e20d44ff8935179a27f400380710e82028c08b83e5082e25941748dbd121641341248245025e0b1c310412f81f603d41dd834300822ce401886d50ebe159c22a41178cde48bc9c68a49145e298c684807703f9028e3378a3714da2b045298077035209d41d0881703963262048ca3306ca299a038c89f000e005c038883513fa0244051411585a23cc403b9049079a3d3a080c4f31529028e038883513fa2efc693867d152e29a455e8a3503923e141b2864681230f941748261058e2af2038c1f3106a27f45df8a0516ca27fc1938a3714da)) (q (ReplayFast.packedGroup 6 0x19f46ec81f48157009c55e83e5072e08d441c89fd177e27fc5e6807503e6017401180050002214c8d1876917e6022c083817101ea2a245388ab31dce04c416782ab156e019c7d587c704c622c40ef84810b7501d602e823500460014000889f15d601d412a8469106e27f45df867f012f468c045cce31ec619cc200810080eb227c5368a85059e009c560805d1eca2bac0f9823500460004557883713fe28144fe893513da2d945df893f1fa219fc7b181450186468c31284691e92095c0e880e280bb2b5c000802300d6363c11a8027000a227c02e8741271a022c5248a6314f620dc4ff8a0513fa24d45b28bbf127e01c425e80751f9618947a487bf03b22fec5ab87150d8e103c822842a80eb0f2c5eb8307093a1632038c06b025240b2035c79b01ee11a41c2811680bb1b3c1c6805d04aa1c8c038405d84c21e6c367902d107228144fe897f177e02e4066857900d601747e58469037e0b0c6eb90a5230501ae008821f1436132a013cad7000a0004011833d071e3ef444f802700d601d49b1408b93a229b203ac0010046009c44f81f3021e3cf441a8a0513fa27b45df8ad11f2e21ac0568aaa80d70e3c19e91a301162fca013c38f018a3f2c5eb84a1069a12aa011c02315ad009644f81111d41001e0488074800b2b5c0028001113e001c012853f20ce0ea41b680930376070c013834308d20f241de855f012e10cc92f8732804f0014003802520ce024c4b280010752070c0dd806706da14fc170889f004e01ac4cd83571e7101ae5758a371eca2b045298a9b0b2a0d9c6768c97184e28144fe862f13da2efc105847f1ec5009e1fa879b0d9e3f2c93283fd0a5a0f9a012c89f000a0004012874100d6009c54b809192ca0ba400480f501f62fcc8d1846907360e4411d823f00820eec25a850a804f01ac44f8007004a19bc41c8a0711f227f45df8a0512fe27b43a08027000a000403a91fb271a298c54d8a2f14922a4c3de8ce3208a0dac2bc867d02ca03543fd407587ca2594174800901ea26cc5f9812912890096013889f000e0014193800103e63cf40358025097a01d4055809114ce29c453188350d8a349c50289fd071219f433d8b65177e0b749b88f85122d024654b82d1012202f41b289992092323c4ff89fd079a0f3c2058409126a2efc68490451e9605fc1c440bd80fe28ea048c2d1146602445628999191e19346938a050816102433d8b6511ae4dc42cf891681572bac51b8a6d15360d943628d27178e102c204914b177900960358005004e3cf40f9889f000e20d40128a0513fa27b45df811507d2301c09a85791dce0184050ca6515260b4403fc6c5071101ae0028027113e001c03540758e460dd41f2841712ca0ba40048db301e6085c6e7824f00fe079407680ab218501ae79e8327106a266c50289fd15d629b45608b65177e338c7b185950d8a3f9c9b8868112a2155a013c89f000e001400086db0f361b3c011802700d619bc3a0938d1072298c54d8a2f149201dc4ff8a05140e2f3449a89ed11f23bc403a84bd0f7e03940508fcb0c4a16ec7c08c9908b63afa050c3cb17ae12742e240759492298c03b86cf0e721b6c429861f15261ee41b58579198a03940b280d3073901ae01386cf06ea01ac3918f5b037e01c623480fe80d71e6c367801f00ba3f2c034c469075a0e145e181bf27e2128c090875f231646842b391d903ed01765eb83f70896168c1a68f591fa6088a011c89f00ba20d2003c0011196001c0028001113e008c1c7806b087201a43378f3d18520e3c19e83bd1eaa13442ea4069913e0004002802300d201ae1c784db12c901a6011889f000e0004087838f02a610e2012caeb146e29b4557836510762f1c6138a05028e2d9443e84050281008e0118677000e1d1a011c007113e28dc7b28a6d06ca1222003c0010f361b3c06288cb004626cc00385a3071e113a003c0010f361b3c06288cb004626cc3b087b90cde171c00340239faa127c19f40078002232c062866f113e29b4788848915361ee422b40058002227c0028a8b15da28f41af8007158e20e44fe8bbf00d20094539806b0212008a035c3f5177e040c2ca862705c6137a012c89f15da0d7c41c89fd177e2bfc6fb8a07137a24fc4ff88df126a2f3456380010db6474c3b88317004a3cf4599402584ce01dc770885303be32847c08f410b7620542cb8d8d11c2239c4aa89db116626241ee817d20ae00943c8874880d3001c002889f151628f41af883913fa24fc4ff8935179a2b1c57680010e7201ac53983f500d23f2c52c862508b2089c2668aa080d701dc8e987710796042a023c62501f1001e00088cb000a227c0008aed151628f41af800714e626644fe8bbf0532011c19e838f12320282023ca3d14e626644fe8bbf15160d7c2748007818a232c5399257017a115c3dc85c6800b000444f80051d1201c441c89ff140a27f45e689ed16ca2efc003804700d601d40848c050cb2411433e8f3d175a0fa47c2865d1f862ccc6c68a2d151230241058f610876156a084c3f5024e0b8c22083c3012603d44628bf308d2468a03ac3f515d619fc6718f6305c619cc20083c30202024c8d188c508d101ae27493e8808f001c1fa889f00e200140008fcb008e089c23482690266070c0a6846f1e6d011e6b58001000e0fd47e58625113e01c40028e891072) (ReplayFast.packedGroup 6 0x344020405590aa41b2013c001004e0154092819502d200040ae81510c1a18c435e877d029e324442b8a15138a265c608828d00020574306908702a10156000802700aa01c45608acb13ee1834315818680e301c456940759ed206aa038c02700aa01c403a80790c1a16543188c7317da12fc6b18857163a1df4576407980022cea03ac001004e0154578827700e727fc5f6837a80e3000453b8a6d20aa29ca02ac89700a901ae4368147006e3e0c14987fb0e221c5423186310d05017601b8f83090d01560008b3b004f047c55e8ad3112a229c0138a69004a015457980470d7a0af476b4055914e29a4568863b106a1a244ff8a0513fa0b640398b65177e1e248cf8428808f18ec17c82f711863392013cabd0002229c3f78a69004e2bec9878ae9183220e454e89ff13fa281c5e68bed15ca2efc4de885b1cbe215c1e583d70e7222543b490ed0a422bf4292919323d20b647a085bb0b2201dc6658d530a8a2a1a013c8a714d2225441c89ff179a2fb449a80551ac6011c02e802680d33adc3564047907227fc40b8819008d01560008839140e26f44fe8bbf140a2d944ff8935184a2c4457886bd0ad2467402a864713224a1c33e813b05b23c1c7bb863d11a1017640a86c30d821cbc2754055800220e44ff8819102e2b6c023cc25179a2fb42b489911ac6455c309403b87b23eb45f8403981ea38342c84027907627fc2b4883513fe2fb46b18c250d123bf44688f071dae0b548128221229d00960008ada80474b645ab401794a62a145798aeb0ac62a6a008ced51391000644e8001023d002641d8a0516ca17f456a4001911a0002003c38302e2022406d400589320ee2000cadd113e0004002800707ea232c004906707520b9403381bb03861eac45d883513fa2efc008862d106a27f45df8abd0bce0d5c7b240118f563f2c2f8801708d100260008005000e227c02f8009002220d450289fd13da2efc0118027015e008c01388cb07ea00940948f3d017233143b48865128a070c2344027870646b43d5838523450096011838315d619fc04b83852359008e1c183f5020601b41718ff3235a117463d803b005a0152008c009000a001c1fa8001238e070496b8b8f04da20944828067106a2fcc19489ff10ca1c1c5e6804680130014003805f07060fd40598001113e1ce47e588cb0c4a0024008806b025209a2008c835140e26f4008867708b2273a008c9ff179a2a145608a530b2a0d742da8067063e0b8c01c8a9a8013232c1fa8fcb0d9e1e6c8e381c1171e209c79b89051faa4fc424b8b1f23160f9c8d085671aee07da003cad7167a00440118001113e001c0489363113e00040088023000e024425e80bf004e001412a846900ba2af456a81c900fd001e05f8011064e009c0118001113e00243a080071526292441a8579140a27b47698071153e338c7b19045010d0026013889f017e0044011800103e601a479e800910d621b40128835140a27b409a857901423b9a004c3e5082e259417480f5001219b45f991a308d20e141c98391037e22b411f83be80d31e6c367806b00d201763cd806b0d9e3f2c5eb83f707f210f41a6852f24ca462c8d088850b9216f2012c835140a27b40308de1095e349a008cad7046a2f5444f80110e8201745d68075004a009c44f80110e8201740118005011618942348257046a20e45028b65015604bc03c826514c101e641c82d9208a3d8c4fe893f140a2d944f689ff126a2f3405980c31e9202f403c90f709e901e6822916d013e3a3c03c911b1de23d82061cf6319c6291c526813522da3a3c88d9289169102ae11a8839140e26f44fe893f140a2d9425e8a8914e2295c5628f49015619f433d8f3d1ff21b1c0ec8425035502ae16786a50d4e21c409b83311d1d022e1f28025004e227c008874100ba08d401180050002214c8d18bf30116041c0b880f5151229c452b8ac502620b3c41b806713fe3eac49a830b1de206940ef83dd1e92325c298895680eb0094013889f00221d0402e8235000a02cc41c8a0513fa27b45df8075271a363c8fd8a4914f62a4c53190451bee07543de8f63041615e45938f13017901d611a80271072281c4de89fd177e28145b289ed13fe24d4008802500ba001405980750c4a02ac33e867b01861ef465140bd940e26f44fe8bbf140a27b44ff89351da61ab427a8d53059e02f2061c235151229c452b8ac51dce0b3c76986ad1aa602f603c8113061102ae6718d05156501d61f28235004e227c41c89fd177e28144f689ff126a0044012874100ba008c002800110a6468c3b48bf30116041c0b880f5151229c452b8ac515663b9c6b98131059e3b4c55b87c500ce0ac41848ef103be3d2c33e8d0a804b004402e80248023017411a801117aa2a0456a8f17152d004601180050002004412a846900361c8c1c6805d046a0f948d18bf3107205c407a89ff13fa148c0988935177e019c0458a8914e2313c0ce822d045211146e889ea802301d40f9805d046a20e450289fd13da2efc0088c05017202b41f44011846a009c44f883913fa2efc03a8005071a0174011800107ca2af4055862508d20eb41c2885f037e0b0c2c1866d04f232fc11f82230022030c5388f490179030e1a18ce31ec619cc20083be817b3cf441c89fd127e28145b2897f13da2a245598ee7059e342c3fd84c91b8a)))) (q (q (q (ReplayFast.packedGroup 6 0x197c81d91af0802363459388e711ae01c46e4892b12f223d43dc834304063024613871503563d8426093fb0c7101de007807f0e8202d441c81250db61fbc8ea807714d227fc5f6863b10b60f2c1358bcd140e26f436d8dff025a03ba03bc83913fe2fb431d885b23aa09ac4fe8bbf140e26f47a082d9179a28145b288c10e822924531852b1bfe43b429291930b6616ec40a8077060a0a2c6a940b5824a1fbc53380d315822a54526883713fe28144fe8a0717da23045b28bbf127e26f46ff852b233e2b140878a7f1a2e151432f80cf235e363446882b5120618fc1028d2d232602d40b3410f93fa2efc19380a3014101fe08f800f024a1b6c03f8acd019a2bcc0858a79183220e455389ff140e2f345f68ae5137a043c42d826b07960bf40968b05057a27ca096c7ef0e7243b429085250d4a16cc33985930b2a052203fc07f15a102863678793082e053a03fc00f107204dc55e83970592049438e86db0fde04b40ac802500fe02845344159907227fc50389bd13fa2efc5f687390f26133c01280390c76216c27383cb0ce61d5c1a18148825b003c09b8abd1072281c4de89fd177e28145b28397024a0c9c0a880250c763d040968ad482a3105c4fe8bbf0e721b3c3c984cf029f01c401c87b9194e3724435834d068602ba038c0391b921d843af854b0b1e09241ac83e300e102864ff8bed197a18ec42d826b13fa2efc50389bd1e820b645e688df15ca0bf40a786c50f923c0c4f980a1022e318c2cb8981051e32b20a7c63b21da2a2429291930a8a16ec03b8d52829300e40fb835106b244344e94137952e29a4223802482433b3c781400f801e047a08bcdff054e04da050c9ff13fa2fb45df8dff0241003e56e800f0e822b440928839152e27f45df80a1107203be4fe8a0516ca2efc05cca4f0a562b52050c79301de0cf405080b9022e0ec401840f381e635ec0964141951214ac523412198260a9c09088d0814727f45df80a281df19dc3c986cf17ce21ac81484010f721e6403281c50aea39fc88683e30785028e5f386770c561532007c00f14d102060ee8238808714d42a08b4a801f009416481250e3a003c09980ef025620e404084a1093244340a48add008605043d8833d0145052638e879318c214141f74081907227f400780ef024a04cc164871d016e2b740a0888b01020cf4200815302920bbc2e786d10766010a040c38d0e3a02dc41c89fd025604cc164814111160cf42008dad057613fc021808107661752071cdcd0c560f6c1b140a381ea053a021d10d253a0b2438e85050086038c1dd83c713160f0c65f80a3049d038e4fe8bbf140a2d9403f89df0c522bac5578a850d021b14071414f8762177a0a6c3b1076600c20a4c83913fa2efc4ff893517da049438087050ed2067442b8625036a019c7aa8c4f06162a1454482cd00fe1f2428340ef95ba04940078133107227f45df89ff126a04ac38e849f016e0634164814101de209436882af077606fc37a81cd10de21ac20087b90786204c2c3929c828320e403f89df091103be2d2849f0e3a311438288290f62067416683b10616019c077413798262342099c83901d727fc00fc035152d003e16481250e3a111c075841705d204dc09d800f093e16940c68839055e06fc0e6813315b9003e09d8137082e0dd4164871d003e054c11582c116b2062406383ef02821bdc2508499253a05e400783c482831c742e98e370f623df48a3870082770ba420b83750e3a0aec28284ff07de37940409147274e1c0400784a102f104de38e86cf0f2602dc28284ff094205e40078ca6826727f45df82e9064e21bc2ac862909ea01fc31284db085903ae19382c90e3a20dc4ff8a0513fa00d45b28bbf15362a9c8cf812d153e1b3c3c980b70a0a13fc2508c4507de05e491b80eb1c26154a096cf0319b2183c6614127882e347a07bc0f71ce10496039811e813f0cf404f41219bee11ca000c0010805015e0008056822b00041bd411380021ac2088c001032d043e00086988217000422641098002061a081c00126f90406000924081ff00049c040f98002454207bc0011b2903ce0008b0281db00040b140e580022a3a06dc00114ed03560008a4081a7000456540d180022bc2066c001162103160008ab88187000433840bf80022bea055c00114b9025e1ad80ab07460d441a68249012d01d646a8f83052625dc03a40bd80022bec6e68ae881570cf41ad823281430cf401c80a10ada0f22039c07315a5028605c8039253a3eec1e18243221a00c41a883b1079101fe33b807e813f02e401c8ca680e7000405e809f01422bc40398836813f028405e80ab14d2009c2d580bf013e2bb205fc60d106e27fc5f684dd15ad02f644a80ab814202ac000883713fe2fb41bd8f0a815700945348add106e27fc01a86bd184a2fb404889fd177e28145b280a1004e46745688dff03ce19f46fb80aa81730ecc3cb85ee815727f45df8cd910de13d4315833d15aa2a0454b8039015502be33981f6815727f45df832709ea18942e68ca681430094050802714d21a742d5809f15ad028644a808a813f1af441b89ff17da358c612877d1a7e0bec608885907fe068c08d89870181025e8868e8681231e2442c82670dcd022e00088a71675021e3c186351a5901fe50389bd13fa2efc4ff8bed1b9a18ac3b484e680e3) (ReplayFast.packedGroup 6 0x28ac5398c27106e2f1c207840d0cf628144fe8a071b1a23844f68b65177e23e44648977015a04d400c81ab0d460cb405d401b95ba07cc00a803315a20bc441c89ff17da111c6ff805b192a20e44fe8bbf140a27b43df8bc700361524206801e806700540198a69009e2b443378073105e1834007883913fe2fb401a8ad71bba2a5c56a80db05d2018e0828c60809f29a400a853915a200cc534860d002a18ac41c89ff17da216c1e580eb105e201c9048c34806729a456e80330e82016c5688015064e00de33788370f7e2f1c4ff8a0513fa309c5f689ed16ca2efc33e867b192a37fc2a4807518c500ce00a853903e62b7402d8ad1001e20e44fe8bbf1f2e27fc5f68c95088e0c9c6ff801b907227f45df9045140a2d944f687bf1a4e152433e80ad1696318c4ba82930355005601280150166003c00d8033004e219c3068a69009e2bb45428a5326aa20dc04380cf059e2cfc12c89ff140a27f401d873713da23045b2893f11b200a4199896312f2050c4b084130e2a00dc6ec8fb50966130c3fd404f802a006c059802714d2016c306862b10ce00cc023c8371a5a2fc40438a0513fa281c3c283d907a227b45b2893f137a23640148b4b12c625e416f85711502293c16781d9167e0f6c0d584131bb23da2013c033001e2b740138a6d1e2a2bb45428a5326aa309c41b8bc7059e033c0a38a0513fa103401d8b65177e1c5425b8ff5010e07fa013c033001e009c7b88a6114e629146138ea1178e076433e867b13fe2814503840d11c22c9c5f689ed16ca26f44bb89250a9206ac5a585790c82454a013c027006620dc3df8bc713fe28144fe8a07184e2fb44f68b65177e26f433e867b1bfe32542a480751f49009e019800f1516296441b82cf03b22cfc4ff8a0513fa281c067803b081e10345f68b65177e26f425b8d53164e15ec5a5401b802a006c0138423105e0ddc02b82e923be0a146cc81eb117e2c8a013c01514d223dc099401b802a3a9c5688add14d220e44ff8bed1bfe02cc00a805b192a20e44fe8bbf208a281c4de8a0516ca27b43df8d270a9219f45278fa500523b4c0eb89790af206aa00ac02515a2011c1cb802714d2183400d823500e61b6c0f980b30c56016c41c89ff140a281c5f6897f137a1eec6e688bd10b637742b88783005222e446a897113122404466801500c62af4027848d1555018e41c89ff12ce2f342ca8d2105fa16cc8368b2509f1016e0078ad680a318ac87886750b86354c8c98b4a808f03cc5344027801e03b200fcb4b116215ac3fd401b871a003c00d88670c1a29a44178423035a03cc02b82e9065e3a146cc8de5117e010436a88870a1219cc3af8769003e009c55e82bd0f3a329c06e82a10c62157442b401f8daa0fbc07b401b94d22b4401280eb072e007c00d800f15ba0c9c0f980b3008e20d44fe846b00c62efc3dc8f3d1f2e014414b8abd0c7613d2023c4bd009e2af441a80470c76003c4ff8bcd17da2b5c42d83890606476a00fc00f00f1006e0078add00361554012401b824a003c56e832703e61b3c0128133072e20e400f805b00c61ee478a805100362af2031c9fd177e3e5c50289ed10d62b5c55580ad15a1016e24480a31e290146367841705d2247412180510f3a0ecc250834d0a5214f2028c609194d007e0078133107227f45df8f97140e26f45028b6513fe2fb41cb86cf064e12f439180d7157a455c568863b00362b5c27a87b9192a02641498b4b12ea3d040d5401ba3aa18ec3b48bf100ca0142007c895114e047c534800f06ca28d404f800f11ee08d43f780f50036016c00f80f305d2105c55e8ad1004a31cc31d8bcd17da237c06980a110b608bc18185b50b762b545558e23102a165c24081170e96018c6fd405b801e0d4c11a88f7013e006c07a819301e61e4c367871d0592105c2a98e13014e05b437180d9041a1c0a00dc00f046a23dc04f80f500e2006c00fc0cd15e62b3408882bd160a011c36288e313e228544c9885b060616d200dc025001e23dc11a805b0bf6079404f825500e2093c0e7801b097a03d438e82c906a61fbc00f82e9082e2af415d80fb01a626e451080ff13be179a07dc3c1234e4a7407d829b077502865f68f8e803f007c4e68a2115a2467c54b87511bea23844bb8ad5157a1b146118cd908be4082038cadd004a23dc07a88f70e3a1fbc0758397157a028431880d3144201c456840a1814202da07fc3b50c56139a07ac13b01e70094075c0eb1069027e0078235004e2b7441a89ff004a027c56992dd1daa0c0204fc83513fe00d441a8327152e027c0518ad081df2fb471c828281bf18ac560400f912a003a06dc655023e00945348a35157a18c467c40d3979a11e484340b5906e34b45f88a0513fa0f545b28bbf0ea21f4a050c49d09264a74653812701ea4fac1dd400f914e003a03fc7930d9e3f6c05b4077826629a2007c00f023d01c68cf83270142165433b80df10de15644db83b718c5003e03f800f024a1b6c3f78071159a0334579810b14f2297c7ef88390d1227fc5028a071a5a2fc45e688c116ca26f413583cb05fa04b4582854113e643dc1a28b4b1e0e3c244968f1e80e32b44007807f0e8202d40928839140a27f45b28bbf00ee03fc06d80ab233e03cc41c89fd177e467c49f8a0516ca23043f787390d9e1e4c0a884cf01ca00e416781d9167e)) (q (ReplayFast.packedGroup 6 0x20dc067cad113fe2fb408a40cd80de003a060c0f9120e2a52045c00f0116017a05aca9d150e365c561409793fe2fb400a407d912a0012039c09120a5005e00787930d9e163c3af8f3710520d0c0dd82910e061c6c9f84005804a2b740028017152e20dc46d8ad680bb003c250802f0d9e1e74050821500f9013e1b8802d00e5001654b8097000a1a7441b804f13f900160078097002e2a5c02e836d000a02d4016802b07e60de418881851ab62c4c4558837068627f45df80bb81760d440aa40bb88da428a05bc00f06a216b205ac00f00ba2a5c00b8097000a083c2898371106e27fc50289fd17da27b405680738d9e01cc1a680b52036462a05ac03d06fa45ec10940ad977e2b5c55e90a307d233246f980a39d9e00048b04005801e1a742d582d3067a0d6c002820f106e144c25089ff0baa2fb42d380a10ed2215c42c83d30181028600787130bfe1c1a04bc01701d9023e56b815b02f62baa03fc00f09420cf41d985d50b4e173c622829109c218446a74017802e229c41c8043983a00dc5684017952e20dc4fe807f002e1a740274005801e0d6c19e817307e6023c09885d5012a0012018c00f0f621c4c27f88250da6169c14385d50dee2e5a00bc00f00fe04ac41b89fd177e017454b914d0f721f2400b8ad50d9e1e4c2c7875f0ec23cdc1a6882906860cf414882410085005e007807f025601740658a970e36017c00b86cf0f261c0c0cd8d5903760d0c018407f914e003c1b6805d01962a5c04280770042064c03f84f7012e1e4c04e8d5b013e00ac1f99265030a0d44455409f801e01cc107409d801e001c007820f0f620db41708073069a1d7c1488fe91c2614dc0aa881f1b3101fe007805d010a032c03b8a9700fe025e55e8ad10c7602d456a40778e36022c0c8801d09c6003c045801d0e360db45c9820f26c207a4368849309de482c03b87008117003c1b6871b05c203f42324085801e0db4170833d1d161ec410784a1076617540d385a71ab102061e988d121da0c342244031801e1b3c3c98237016e2574381849304be00c40dd88ab07724e9a039c02f0d9e406c1a6926480874fc42f584a2802f20dc4fe8bbf0ea224fc4ff8bed002e38e46fa919f164e23f4490804300e613345444031801e1ec45c980310186070c11b91c50e1220948f785de80ef20340a54037806600da03ac00f07020704024808f203610fa039c9fd127e27fc4a78bed1d8a291c09e82d7080e47d41d58fc5010101c6007806b810a061202ec05d0049013e0278a8080cb003c2ec836080bb2b4c02e8adc808b1df4608804510b1017654b883713fe30944fe8bbf0d7a2fb40488a0516ca03bc0458ad080b7100492f886f0ce616f2027c40705ae2efc49f8e5920762f2402740558066422428d9086809f05140ff4047801e06f40d98fe3097500ee5f689cb01de294c2668a84806f18ac27840358076003c5f682e106da00dc96e8ed51cbe00d442c8afd15d22bd41ea83d30d2a18fc0904037801e0b8401b403b801e0b845538a490a562a7c01bcfcf1c9a353ca124035801e2fb46128461160a2bac04880ee80670bd4007402987c2381a007c00f023d009e246896912e236341548028803f37e482340159b9a215c3188ac0801f00945348015006a007c11a80eb004e0d9447b805b002a003c51a8c7305d20c9c5f687bb192a2f340ad8ad5106a1b3c24187bf072e1a7450289fd13da2d945df886b10da3f9c3408c631f06055c159876911a215944d6806b157a04142d78828801f003c08140278c1a2b7400f823501d6016c1938015106a1efc4fe803317c1007e534801f002a01dc34e805b00e61b6c1cb8027006b225c56e4027906e27fc5f687bb010e32544fe8bbf140a2d9446089ed12ce24d40ad87bf178e269443581471696234446c88d512be2c9c47d8981122645b40ab81db0526009c2cd8711035e205c3638307061613e402a401f8c1a2b7402d883713fa2efc03b8397002a1a740ad87bf178e21ac2008673006a007c55e403393fa2efc3df886b02b627fc5f683970d3a00dc0198abc806f27f45df87bf10d619cc2008035867a025c56a401f978e1efc6138147106e27fc5f68c9513fa2efc5028b6513da02648ab8033081a07fc263801e806700cc64a809922ae2d2a019c14712be26bc2a78410804f1efc5e38c270d0210448c281d700ba3ed42618714803f1efc8b6801e8033176428c4015804a0054007803305e200640138a6d15da2a145299355146e20dc1678259019e2cfc4ff8a0513fa00ec5f68b65127e0ccc04e809b12c2341c6e286c7116623543c188570a3e401a013ca69002a00cc00c80270c1a18ac433805b05e2011a013c05b05e22b740138741133200dc3df8d27178e27fc50282cf0cfa19ec2068bed13da00ec5938c950a922d2a00cc01500660bc403986db001e07cc00c860d14d200d45768a85146e20dc04382cf13fe28144fe873700762fb449a8b65127e325446c88d51696244c02781af082a22ca027c1dd1b8a0ccc04e87c2806b0064534860d03e6005401982f100e61b6c315805b107227fc5028a0717da24d44b3803516ca26f46ff8c951b9a37742b8878311b200a445c88d51696244c4c4890115020b7c1678dc50e6e166c0d784f920da0c2a00dc7cd080a038a00cc1f3002a00cc178800f15ba006c7b88a6d14c2) (ReplayFast.packedGroup 6 0x38e43a88df51b1a354c4a3857b06d23e9416b84071f89010e0218834800f2b745688007106a00d660e8036800f2b7400780530fde00041a980350db6021441a89ff17da001c0308d5b152e016c56a82a700b201c61b38a4e80b7003c1a182e10f261b3c04f8d5107e6388418f80b71155001e0078053006a021403b88350326008436d87ef00020d4c0598373000e02741078513152e2b4402cc9ff13fa2efc5f68e391bea016433d893900e901664fe8bbf068221ac31d8d7e806b014c000883513fe28144fe8bed16ca2efc01a8061152e01c41b383a714a900d65688053106a27fc5028b6513fa2efc01a8c1d00020d4c54b805900b600b40178797069a020440e8e770b46384c7ac80a7050102060078797005e0b846cc8e130be23b7401f808080b7003c1708b9300b60d441ac80810d2209ec9ad4081801e497c17582531a4a379202dc00f1726016c40f892f015e055202dc00f05c23664709805b1046043202dc00f172602bc0aa805b04660c941a48433046100d60078bed067a00d418c8811103a0f2c5c98ff710b21da42d1811280a72b4456e800f01960b2400083530102025454b883500b202a4016802f0f2e0d34029881d06724992029c00f05c209bc02987d91db902a6007801b05c22e4c061835106b202a492f892f08a60a7458c87db03c5014e2e580530153003c170826f0b9602a4129405993fa2efc4ff8bed233e0162061c00f172627f45df8c1d015e055449780cc815f00cc31280c3024602bc26c40cd801e016c1e4920917c9025600782e104e619841d9809502a6069c2fb83f0812b003c1708661076609cc164849b0baa033418d822503ca02546a740cd801e09cc17086610766126c2ea85b9012b0e2c0aa4081806607cc193800101660da44a3894b106a24244ff89fd140e2fb45df89bd152e37d471c8167185a1d446c6407d94a60d74542407590ae020442d4063906a1a144ff8a0513fa2d945df8063150a0d7c51b406397da38e46fa807106be018c54340719bea2fb471c8a3900c7467c299406194a60d9c51b4059a5ba38e472f8859021642cc31f83d31bea23447678448802727fc5f68bcd002642241e580708097003c2ea85d10dfa12640cc402788024c82011ca93152a1bec54e401f8c62037a009cacd00262a5200dc00f068606cc02c401391b62b1a002caf715422b1c5458ab50c6216540b04001800a225c012802300fa00143068001106e27fc4fe8bcd17da004c00d8aed153628dc5578ac1199218c42ca851518da11ec364875c803701f441b89ff17da00143068013002a281c4de89fd127e2f3406986db0c562ee4035826b01b638e404a8571010e2d2c030800f00fa000441b89ff17da00143068bcd002600545dc826b01b638e450380d30db618ac4fe806b012a021c5a583cb0ed226f449f8a0513da4b5c0e091c700ce03641668d051a4215e42e1801f14fd004e568800f0b56008c000807d106e281c4de89fd127e28144bf89ed13fe2fb406986db000a18343158dcd17721da41e5826b019a006c2b88783009604a4009833b020e018c54b40139b9a1e0c6ee862b153e4bf452b8ab31dce39bc71c82d70026007c1ed80270991012e00792d703820e042ba85b8803701f40698001000a183441b89ff17da37343b48bb9079603341358023140e26f44fe893f140a2d9436d8aa1156a2a2c51e8e3905ae006c57f90ed00ea1484292804b14b10336007900515ce061409481bb09fe353a000c00f01a6008c03e80050c1a000441c89ff140a281c5e68bed12ce2d944de8015019a2bb454d8a371582332415c87830eda165428a9089210e260446a83cb00ce0c540c2917509f903360078bed179a12f436d860d0c562ee41e5826b0732036c71c806b012a3b8c3c18973169623544b6857105be06ac68b85950b6631a424586c7177902565e68ac7151616542d982d713e61352035c06b0c190006568807d01a620dc4ff80050002003c002860d0c5601f45f68dcd17721da41358211107227f4503893f137a2a5c71c8ad70f0615c4031cb4b00c32a0496c82a48003003c30682e1105e20e44ff8bed1b9a018c0004045801e0454576804515d1008e011802480a3003c24f808d0bc207ec2eb83ef042a3c0404a402381a60144059807d000a18340308129106e27fc50289fd140e2f345f68b65127e26f406680150ed2029406e80870f0a036c01193e915821b3c318859501cd008e3158e390ae2008c2bc84e50d5a19e475b402394fa292c16b8b4b004503764758ac681b72a8454a809900a90296007860d002a1da41c18ff105c220bc0528c42819b003c03e8061106e27fc5f6805102520e0c06980050c1a2b440078ff11b9a2ee43b483cb09fe0132060c00f07063fc41f782e1105e03f44144061801e0e0c06980050c1a017c41c89ff179a2fb40308ad100d7003c5dc83cb00d62af2030c27f001d014600780cd106e27fc5f683870166001430680d3038209b41f680150ed21c1c23b8051105e108c6219361035a125c6f24051800a183441b89ff179a030402890bb1581014600780050c1a01f441b89ff03822fb400a876901b2281c4de89fd127e28144f6862b177238e41e583d3238e4b5c16680671a422b1c53f806107b6007c02840d994fa2aa422182d70b2a123a069c07d01a5035e3d68aec81a7))) (q (q (ReplayFast.packedGroup 6 0x1e5c2d14003801e000417183df0706000c8d6806d047a0c7c01688bb000e183444a8beb083a002c228816d05ce114a003c025001e0e0c00082e307be000c18f8067047a46b4017831d016201b445d93a3000e003400b8175084e20d44ff89fd179a2efc8438acd025e003c016800107be0b8c18e901b221217c483987b91add005e00380ec801b003c1c1800105c60f7c001831f00da22ec8d6834301da05d41b8837f0272389447f8040800f003c00093a301661fbc01d800f000600041ef82e3047a022c1c191ad063e01b4017831d01620d0c414812b001e01b41a1838305c60f7c18f823d235a00bc18e80b11176125c1c58475024e003425c40038002000c00b8007001e0e0c1ef860d17d610742288ff705ce0c94229808902da119a00bc00f00024e8c0378abd002e02fc06280070c1a225c00e4017801e00049d18abd000602cc003860d112e00041cb8835006203744ff87830f0a004e5e68bed00a9001e03c8003804a003c0008895274602cc00188a70025000e00780330002005c44a87ef27460f7c059839700be109c41a89ff183a30945f68003199600e40898e5f1daa001c81f4017804a003c00088a7112a4e8c03780b3002720d44ff8c1d17da30943f78001072e004c002800391d6000c56640138066397c189930f0886046c85986bf012233048294007a61e0ffc08d8072800b003c00083df00722cd43ab8add08020d0c7528673029100060008005000e01c451a4007804a001c44b800f0002001400b801300c2017c03280070c1a18c454b80b300fa006402e883509ca15e40188ca5057e281c33c878507aa26f403440198c1a1fbc4754013802e004c0028007112e008400c883513fe04a45f680a48033004c01a849d001e001c44b8021002600d43068017003e0e940e780fd016600041a980dd006220d4652876913fe28141e5870705222f345f68b65009a1e9c035887c802f003c0098005000e00041a9808d1fd237b400783ef00a2023462183a501fa00d40608de50942012c296847503d600fc25c4013800e225c00388950055001600780070c1a00041a980130032001401b80170b2a18c401181c1106a31b44ff847717da33cc6f5885680470004002801327c2001c30680370032005c3188d65112a19a2002c025001e001c00c800500020d4c0e083ed0c1a20d44ff8bed004611dc3838769033e215a011c65521722af2002c005004900762ca842101a10016007806f004200640098007112e001c30680050046007c41a801d006204246b289ff140a281c39c87830f0a035c5438ab117da259c05a8b65137a038477186c70ae2180a018c0971069006600780130002006413680628033004c0188019150100c601080750057033c41a4021912a001a00cc05b00010056007903f231a3372009c00f000e00041a982e11886004c00c8c510029007600f83208033003c0038013112a00041a982e11d16198400a836f00a6225c0a94015804a001c44a8897106a27fc6128bed0089004e019800700020c9c0f9860d01660da44a48895112e004c41a89ff17da2a5c01280dd003e0054664885b0f060f545a54013801e225c136883513fe30945f680450049001e0078013003a000400c807f00ee01641a980491ab6001c0108e89008600c441a89ff140a27f45f689ed177e33246f9809911b600ac02783e90146428a03fca4d06ce28ca015c00f0686083c5c9802b06f2061458980bb115501de0008a2f06ce2922032ca4b06ba29f2030c33714990176545835d14b1004e00c80131bda0002009c025009200d402c801d002500d600782e1041e00ac9ad4021947a0d9c52c401d801e00640008353004200c400e80431d120b847458077041e00d4030883513fe28144fe8bed13da2efc00780070cb61284289800106a604a402e8ff1152e0fa485183ef15ae102c20485d51992169c080903f22c20f544944061801e196c2ec8585048e01940788e6b0376181c5734035801e01dc00083530032008474482e11d16083c25080430062018403f8835006a0cf41d981a680ff20d400780770002001c00c8021006201841a98e8905c23a2c1078043006a2a5c03f901b011d01de00c8001004200c40038043240e0d9c0b74021800e0064000835300ee0084076800f02ea34d203bc00f011a17841658b93093604142e9401980322b7400381f080eb0bb40074019804a003c00c8049200a2e4c02c80138a26001c41a89ff140a27f40098bed13da013c56e80ad152d00660078049200a2e4c1f983cb0fe6016400380190b4e12840508769207e0092031ca8100b70d7c51a4059800e03b2029c00f0fe609cc2d384a1023a0282024c00700f100de072835f01a9000e00180371581010e055836701a9001e0038024807723ac55e4007914e001a018ca5f06ce290a00bca7f06be28ca003c001000e016c54880430fde001c02d803b0db60004744883513fe2fb403e8a07137a2a440598a9713fa2efc6fa8e390ea2467c6a9857b229a1ee409583530062005c02c4031801e0cf4046804903860534007804b0b420fcc018403b80022a44744883513fa2efc49f8a0516ca27fc54b805306ba00ec543405b801e001c0f980cb00b62b74029c83500a62b4202dc00100c628bc1af8a7a80a700cc4fe8bbf233e281c4de89ff129e2fb400080b3152e) (ReplayFast.packedGroup 5 0x1a54311401380020074001817700b500360078001003a1fbc002801100720034665812a802320dc4ff8bed179a00041cb86310b2a42244758d2d120e1454292803e801f00140008035106e003c56e89fd177e28145b28001072e02e2007cabd000a001e0008035000e002e0008013003a000c029802b082e332c1189209068d001e0958016800b0094003800b000620d44ff8bed001e0004002860d003e0e5c00e804f083a00546de80291d1201845898513112e2b5c0f78d2d10b2012431b82670065003e44a8004800f4b7400580030002001402b8e89106e27fc5f68859140a23043068d2d0c6e18d41cb80070066295454381d92385001600080050016000c00a8e89107628145b28011000f20ec4ff8c2517da3b5496e8001072e34b481f809107fe046c019400580f2001c002800f1579001e001800b00020054744801f0256393400c8e13000e34b43b48181009a00dc03084410051001e00080150256001c3158e7c80330074028841b0b7d001e000801f1c9a0074001833d0072001c0a4806302bd005600e81271fee014a005c00b002a0004001801f003a00640278093004100560058abd00363b5496e8001072e20d481f89ff184a2fb446f8e5f0c8a190c00a401b80162af441a89fd177e003c00d8078801f20d44ff8bed0c62003c42b401b8002000c00c801d003600e40a480230ce6009a00ac0330122097457e8af51da24562009c41904920172007c5950c6200041cb8835194a31b44ff826b0a4a004a005c0190002007c016800b1daa0054569400b8002007c025801d0032017c0208069092a01640ce800f007600b436a8e4d0a0611d4023812b0c1a013c005803d097203a4024c83513fe30945f68b9d0179011e000801f003200ec02c801d0006105c6659209218608242298db30d6e011a016c1ef0e7600b2020c04900c100b656b92dd000201043b48003003e007400c805f00960164030800f00d601a403284950a0617c423a812b170a332c4538db3005901be29d8adc801f16a4007406d8b32003a035c5b1001d01a62dc800e80cf020c007406580f6003a031c5f5001d0186191800e80bf0324007405d88a2003a02dc185001d016608c800e80a72b9c007405183a6003a027cbeb001d01366a7800e809719840074049843a003a022c437001d010e5a1800e806700cc829404184b6003a01fc033251500ee745800e806f27e40074035971e003a017cc5d001d00b662d800e80570db40074023966a003a010c31f001d007e171800e803b0f7c00740198702003a00bc00f05c61b3c09f8b430105003600780070686357a003c00f0072092c3ab86d72226)) (q (ReplayFast.packedGroup 3 0x406c3d78044801f2254003c0070049002e0018001006a004c7444007800e001400083530006007401a802f1d12105c66581270016482491480c6801b00445634007801a005456e8001000a003c00f812b18c20064006883715ae021c4ff8bed179a0e5c01a8007002e42248a0826b00a900661a18043006a04fa00bc83713fa2efc5638a7f1bc226945e3916d081e23845268a7f000628cc41b89fd127e28145b28d1717f6371438a86c71166026c2b9400f801a003c00ac06f15ad003e0028001006a002a006cadd106e00140008035001e00342d5801313fa2efc5028b6513fe00041cb814115aa33643628cc31e06) (ReplayFast.packedGroup 2 0x23e009400280030016001c44b883713fe2fb45e680070c1a003c006808700020e5c018878500aa2af2001c003000a000401a8007001e004402b8e890011004620e801d003e1b3c6de8067002221cc03640118d9e007c00e8dbd00ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438119 : (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) p2438119).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h43 h44 h51 h52 h58 h59 h61 h64 h96 h107 h115 h122 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u128 Z2890 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z973 u52 52),Z3860,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1534,(R Z2300 u61 61)⟩,⟨⟨Z451,Z3255,Z451,Z451⟩,⟨Z1105,(R (R Z4067 u43 43) u107 107),Z1105,Z1105⟩,Z1704,Z2398⟩,⟨⟨(R Z628 u69 69),Z3446,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1280,Z4159,Z1280,Z1280⟩,Z1883,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z804 1),Z3661,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1412 96),Z2043,Z2766⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u121 Z2938 121),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z996,Z3882,Z996,Z996⟩,(R u96 Z1566 96),(R Z2327 u125 125)⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R u128 Z3307 128),(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,⟨(R u71 Z1150 71),Z4086,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1736,Z2439⟩,⟨⟨(R u70 Z667 70),Z3519,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1319 u122 122),(R u6 Z1921 6),Z2688⟩,⟨⟨Z849,Z3735,Z849,Z849⟩,Z1439,(R u121 Z2096 121),Z2787⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u128 Z3084 128),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1037,Z4030,Z1037,Z1037⟩,(R u128 (R u96 Z1620 96) 128),Z2345⟩,⟨⟨Z556,Z3335,Z556,Z556⟩,⟨Z1196,Z4115,Z1196,Z1196⟩,Z1803,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z701 7),Z3574,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1366,(R u7 Z1962 7),Z2713⟩,⟨⟨Z886,Z3775,Z886,Z886⟩,(R Z1476 u125 125),Z2148,(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u128 Z3199 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1069 6),Z4048,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1655 1),Z2369⟩,⟨⟨Z590,Z3385,Z590,Z590⟩,⟨(R u121 Z1246 121),Z4136,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1842,Z2551⟩,⟨⟨Z743,Z3610,Z743,Z743⟩,Z1389,(R u71 Z2000 71),(R Z2748 u125 125)⟩,⟨⟨(R Z919 u3 3),Z3816,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u96 Z1509 96),Z2264,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u128 Z2899 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z978,Z3864,Z978,Z978⟩,Z1549,Z2304⟩,⟨⟨Z459,(R u128 Z3291 128),Z459,Z459⟩,⟨(R u7 Z1118 7),Z4072,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1715 u2 2),Z2411⟩,⟨⟨(R u6 Z635 6),Z3473,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1292 u58 58),Z4163,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1890,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3670,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1416,Z2051,Z2771⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1001,Z4015,Z1001,Z1001⟩,Z1571,Z2331⟩,⟨⟨Z512,(R u128 Z3311 128),Z512,Z512⟩,⟨(R u71 Z1156 71),Z4102,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1744 u66 66),(R Z2459 u64 64)⟩,⟨⟨(R u70 Z674 70),Z3525,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1327,(R u70 Z1935 70),Z2692⟩,⟨⟨Z860,Z3746,Z860,Z860⟩,(R Z1453 u61 61),(R u121 Z2109 121),Z2792⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u128 Z3095 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1045,Z4034,Z1045,Z1045⟩,(R u128 (R u96 Z1626 96) 128),Z2356⟩,⟨⟨Z563,Z3351,Z563,Z563⟩,⟨(R u96 Z1207 96),Z4120,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R (R Z1824 u44 44) u52 52),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 Z714 71),Z3582,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1370,(R u7 Z1971 7),(R Z2725 u61 61)⟩,⟨⟨(R Z895 u66 66),Z3783,(R Z895 u66 66),(R Z895 u66 66)⟩,(R Z1480 u125 125),Z2156,(R u51 Z2817 51)⟩⟩,⟨⟨⟨Z424,Z3231,Z424,Z424⟩,⟨(R u6 Z1076 6),(R (R Z4053 u43 43) u107 107),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1675 65),Z2376⟩,⟨⟨(R Z602 u5 5),Z3412,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1255 121),Z4140,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1848,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u96 Z768 96),Z3632,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1396 u32 32),Z2005,Z2753⟩,⟨⟨Z935,Z3827,Z935,Z935⟩,Z1513,(R Z2270 u107 107),(R Z2855 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u128 Z2903 128),Z141,Z141⟩,⟨Z982,Z3874,Z982,Z982⟩,(R Z1555 u32 32),Z2311⟩,⟨⟨(R Z468 u66 66),(R u128 (R u96 Z3297 96) 128),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1126 7),Z4076,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1721,Z2424⟩,⟨⟨(R u6 Z644 6),Z3491,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1298,Z4167,Z1298,Z1298⟩,(R Z1901 u69 69),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u65 Z830 65),Z3703,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1420 96),(R Z2063 u72 72),Z2779⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z3050 u107 107) u115 115),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1009,Z4020,Z1009,Z1009⟩,Z1576,Z2335⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3320,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,⟨Z1176,Z4106,Z1176,Z1176⟩,(R u51 Z1752 51),(R u128 Z2467 128)⟩,⟨⟨Z682,Z3551,Z682,Z682⟩,(R Z1345 u59 59),(R u70 Z1944 70),(R Z2696 u115 115)⟩,⟨⟨Z872,Z3754,Z872,Z872⟩,Z1457,Z2126,Z2801⟩⟩,⟨⟨⟨(R u1 Z386 1),(R Z3102 u122 122),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1054 u69 69),Z4039,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u128 (R u96 Z1633 96) 128),Z2360⟩,⟨⟨Z574,Z3372,Z574,Z574⟩,⟨(R u57 Z1223 57),(R (R Z4124 u43 43) u107 107),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1830,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z723 71),Z3593,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1374,(R u7 Z1977 7),Z2732⟩,⟨⟨Z900,Z3789,Z900,Z900⟩,Z1488,(R Z2166 u122 122),Z2821⟩⟩,⟨⟨⟨Z431,(R (R Z3236 u59 59) u64 64),Z431,Z431⟩,⟨(R u70 Z1091 70),Z4058,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1682 65),Z2381⟩,⟨⟨Z612,Z3424,Z612,Z612⟩,⟨(R u121 Z1261 121),Z4145,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1852,Z2571⟩,⟨⟨(R u96 Z777 96),Z3641,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1404,Z2019,Z2757⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z3833,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,(R u96 Z1518 96),(R Z2274 u107 107),Z2862⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u57 Z2928 57),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z987,Z3878,Z987,Z987⟩,(R u96 Z1562 96),Z2320⟩,⟨⟨Z474,(R u128 (R u96 Z3303 96) 128),Z474,Z474⟩,⟨(R u71 Z1139 71),Z4081,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1727,(R Z2433 u107 107)⟩,⟨⟨(R u6 Z651 6),Z3509,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1307,(R u6 Z1914 6),Z2684⟩,⟨⟨(R u65 Z837 65),Z3712,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1429,(R u57 Z2074 57),Z2783⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1027 u5 5),Z4025,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u96 Z1614 96),Z2340⟩,⟨⟨(R Z551 u44 44),Z3327,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1190,Z4111,Z1190,Z1190⟩,(R (R (R Z1797 u67 67) u107 107) u115 115),Z2483⟩,⟨⟨(R u7 Z694 7),Z3568,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1356,(R u70 Z1950 70),Z2700⟩,⟨⟨Z878,Z3759,Z878,Z878⟩,Z1465,(R Z2142 u58 58),Z2806⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1060 6),Z4044,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),Z2365⟩,⟨⟨Z578,Z3378,Z578,Z578⟩,⟨(R u57 Z1231 57),(R (R Z4129 u43 43) u107 107),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1837,(R Z2537 u115 115)⟩,⟨⟨(R u71 Z730 71),Z3602,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1379,(R u71 Z1993 71),Z2739⟩,⟨⟨(R u51 Z907 51),Z3806,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1500,Z2260,Z2835⟩⟩,⟨⟨⟨Z440,(R u128 Z3245 128),Z440,Z440⟩,⟨(R u70 Z1099 70),Z4062,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1694,Z2386⟩,⟨⟨Z619,Z3437,Z619,Z619⟩,⟨Z1272,Z4150,Z1272,Z1272⟩,(R Z1875 u5 5),Z2579⟩,⟨⟨Z792,Z3651,Z792,Z792⟩,(R u96 Z1408 96),Z2028,Z2761⟩,⟨⟨Z956,Z3840,Z956,Z956⟩,(R u96 Z1523 96),Z2281,(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2891,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z975 u52 52),Z3861,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1545,(R Z2301 u61 61)⟩,⟨⟨Z453,Z3256,Z453,Z453⟩,⟨Z1110,Z4068,Z1110,Z1110⟩,Z1705,(R Z2404 u43 43)⟩,⟨⟨(R Z631 u69 69),Z3469,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1281,Z4160,Z1281,Z1281⟩,Z1884,(R Z2589 u122 122)⟩,⟨⟨(R u1 Z806 1),Z3663,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1413 96),Z2045,Z2767⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2942 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,Z3883,Z998,Z998⟩,(R u96 Z1567 96),(R Z2328 u125 125)⟩,⟨⟨Z501,(R u128 (R u96 Z3308 96) 128),Z501,Z501⟩,⟨(R u71 Z1152 71),Z4087,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1741 u66 66),Z2444⟩,⟨⟨(R u70 Z668 70),Z3521,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1320 u122 122),(R u6 Z1923 6),Z2689⟩,⟨⟨Z854,Z3737,Z854,Z854⟩,(R Z1450 u61 61),(R u121 Z2098 121),Z2788⟩⟩,⟨⟨⟨Z368,Z3086,Z368,Z368⟩,⟨Z1039,Z4031,Z1039,Z1039⟩,(R u96 Z1621 96),Z2346⟩,⟨⟨Z557,Z3337,Z557,Z557⟩,⟨(R u96 Z1200 96),Z4116,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1806,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z703 7),Z3575,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1367,(R u7 Z1965 7),(R Z2721 u61 61)⟩,⟨⟨Z889,Z3776,Z889,Z889⟩,(R Z1477 u125 125),Z2150,(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u128 Z3200 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1071 6),Z4049,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1656 1),Z2371⟩,⟨⟨Z596,Z3386,Z596,Z596⟩,⟨(R u121 Z1249 121),Z4137,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1845,Z2560⟩,⟨⟨Z746,Z3611,Z746,Z746⟩,Z1390,(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨Z925,Z3817,Z925,Z925⟩,(R u96 Z1510 96),Z2265,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u128 Z2900 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z3866,Z979,Z979⟩,Z1550,Z2306⟩,⟨⟨Z460,(R u128 Z3292 128),Z460,Z460⟩,⟨(R u7 Z1120 7),Z4073,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1716 u2 2),Z2412⟩,⟨⟨(R u6 Z638 6),Z3479,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1293 u58 58),Z4164,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1892,(R u51 Z2607 51)⟩,⟨⟨(R u65 Z824 65),Z3689,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1417,(R Z2059 u72 72),Z2776⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z3026 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z4016,Z1002,Z1002⟩,Z1572,Z2332⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3317,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨Z1158,(R (R Z4103 u43 43) u107 107),Z1158,Z1158⟩,(R Z1745 u66 66),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3545,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1333,(R u70 Z1938 70),Z2693⟩,⟨⟨Z863,Z3749,Z863,Z863⟩,(R Z1454 u61 61),Z2117,Z2796⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u128 Z3096 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1048,Z4036,Z1048,Z1048⟩,(R u128 (R u96 Z1628 96) 128),Z2357⟩,⟨⟨Z564,Z3352,Z564,Z564⟩,⟨(R Z1212 u72 72),Z4121,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z717 71),Z3586,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1371,(R u7 Z1973 7),(R Z2726 u61 61)⟩,⟨⟨(R Z896 u66 66),Z3784,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1481,Z2158,(R u51 Z2818 51)⟩⟩,⟨⟨⟨Z425,(R (R (R Z3232 u59 59) u61 61) u64 64),Z425,Z425⟩,⟨(R u6 Z1077 6),Z4054,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1676 65),Z2377⟩,⟨⟨Z607,Z3413,Z607,Z607⟩,⟨(R u121 Z1257 121),Z4142,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1849,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z769,Z3633,Z769,Z769⟩,(R Z1400 u32 32),Z2011,Z2754⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z3828,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1514,(R Z2271 u107 107),(R Z2857 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z161,Z2908,Z161,Z161⟩,⟨Z984,Z3875,Z984,Z984⟩,(R Z1558 u32 32),Z2313⟩,⟨⟨(R Z469 u66 66),(R u128 Z3298 128),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1127 7),Z4078,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1722,(R Z2429 u107 107)⟩,⟨⟨(R u6 Z647 6),Z3495,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1301,Z1905,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u65 Z832 65),Z3707,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1421,Z2064,Z2780⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3052,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z4021,Z1019,Z1019⟩,Z1578,Z2336⟩,⟨⟨Z527,Z3321,Z527,Z527⟩,⟨(R (R Z1184 u8 8) u32 32),Z4108,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,(R (R Z1768 u3 3) u43 43),Z2468⟩,⟨⟨Z686,Z3563,Z686,Z686⟩,(R Z1346 u59 59),(R u70 Z1946 70),(R Z2697 u115 115)⟩,⟨⟨Z873,Z3756,Z873,Z873⟩,Z1459,(R (R Z2138 u44 44) u58 58),Z2802⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3158,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1055 u69 69),Z4040,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u96 Z1634 96),Z2361⟩,⟨⟨Z575,Z3373,Z575,Z575⟩,⟨(R u57 Z1225 57),(R (R Z4125 u43 43) u107 107),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1831,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z726 71),Z3596,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1375,(R u7 Z1978 7),Z2733⟩,⟨⟨(R u51 Z902 51),Z3801,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1490,(R Z2167 u122 122),(R u51 Z2823 51)⟩⟩,⟨⟨⟨Z433,(R u128 Z3242 128),Z433,Z433⟩,⟨(R u70 Z1093 70),Z4059,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1685 65),Z2382⟩,⟨⟨Z613,Z3425,Z613,Z613⟩,⟨Z1263,Z4146,Z1263,Z1263⟩,Z1858,Z2573⟩,⟨⟨(R u96 Z781 96),Z3642,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1405,Z2022,Z2758⟩,⟨⟨Z951,Z3835,Z951,Z951⟩,(R u96 Z1519 96),Z2276,Z2875⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z187,Z187⟩,⟨Z990,Z3879,Z990,Z990⟩,(R u96 Z1563 96),(R Z2323 u125 125)⟩,⟨⟨Z477,(R u128 Z3304 128),Z477,Z477⟩,⟨(R u71 Z1144 71),Z4082,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1730,(R Z2434 u107 107)⟩,⟨⟨(R u6 Z653 6),Z3512,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1312,(R u6 Z1915 6),Z2685⟩,⟨⟨Z840,Z3713,Z840,Z840⟩,Z1430,(R u57 Z2081 57),Z2784⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4027,Z1032,Z1032⟩,(R u96 Z1616 96),Z2341⟩,⟨⟨(R Z552 u44 44),Z3328,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u96 Z1191 96),Z4112,(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R (R (R Z1798 u67 67) u107 107) u115 115),Z2488⟩,⟨⟨(R u7 Z695 7),Z3569,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1357,(R u70 Z1951 70),Z2704⟩,⟨⟨Z880,Z3760,Z880,Z880⟩,Z1466,(R (R Z2143 u44 44) u58 58),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z4045,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),Z2366⟩,⟨⟨Z579,Z3380,Z579,Z579⟩,⟨(R u57 Z1232 57),(R (R Z4130 u43 43) u107 107),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1839,Z2541⟩,⟨⟨(R u71 Z732 71),Z3603,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1383,(R u71 Z1994 71),Z2742⟩,⟨⟨(R u51 Z911 51),Z3810,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1502 u32 32),Z2261,Z2836⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u128 Z3246 128),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1100 70),Z4063,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1695,Z2390⟩,⟨⟨Z622,Z3441,Z622,Z622⟩,⟨Z1274,Z4151,Z1274,Z1274⟩,Z1879,Z2580⟩,⟨⟨(R u1 Z795 1),Z3653,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1409,(R Z2033 u8 8),Z2762⟩,⟨⟨Z962,Z3854,Z962,Z962⟩,Z1525,Z2283,(R (R Z2884 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2892,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z976 u52 52),Z3862,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1546,(R Z2302 u61 61)⟩,⟨⟨Z454,Z3257,Z454,Z454⟩,⟨(R u7 Z1113 7),Z4069,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1707,(R Z2408 u43 43)⟩,⟨⟨(R Z632 u69 69),Z3470,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1286,Z4161,Z1286,Z1286⟩,Z1886,(R Z2591 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3665,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1414 96),Z2048,Z2768⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z2943 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z999,Z3884,Z999,Z999⟩,(R u96 Z1569 96),Z2329⟩,⟨⟨Z503,(R u128 (R u96 Z3309 96) 128),Z503,Z503⟩,⟨(R u71 Z1153 71),Z4088,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1742 u66 66),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u70 Z670 70),Z3522,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1321 u122 122),(R u6 Z1924 6),Z2690⟩,⟨⟨Z856,Z3739,Z856,Z856⟩,(R Z1451 u61 61),(R u121 Z2100 121),Z2790⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3087,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z4032,Z1041,Z1041⟩,(R u128 (R u96 Z1622 96) 128),Z2348⟩,⟨⟨Z560,Z3339,Z560,Z560⟩,⟨Z1202,Z4118,Z1202,Z1202⟩,Z1812,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 Z704 7),Z3577,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1368,(R u7 Z1967 7),(R Z2722 u61 61)⟩,⟨⟨(R Z892 u66 66),Z3778,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1478 u125 125),Z2152,Z2814⟩⟩,⟨⟨⟨Z417,(R (R Z3209 u122 122) u125 125),Z417,Z417⟩,⟨(R u6 Z1073 6),Z4051,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨Z599,Z3388,Z599,Z599⟩,⟨(R u121 Z1251 121),Z4138,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1846,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z752,Z3613,Z752,Z752⟩,Z1391,(R u71 Z2003 71),(R Z2751 u125 125)⟩,⟨⟨Z926,Z3823,Z926,Z926⟩,(R u96 Z1511 96),Z2267,(R Z2853 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2901,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,Z3868,Z980,Z980⟩,Z1552,Z2307⟩,⟨⟨Z463,(R u128 (R u96 Z3294 96) 128),Z463,Z463⟩,⟨(R u7 Z1122 7),Z4074,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1718 u2 2),Z2416⟩,⟨⟨(R u6 Z641 6),Z3488,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1294 u58 58),Z4165,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1895,(R u51 Z2610 51)⟩,⟨⟨(R u65 Z826 65),Z3690,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1418 96),(R Z2061 u72 72),Z2777⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z3029 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z4017,Z1003,Z1003⟩,Z1573,Z2333⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3318,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,⟨Z1163,Z4104,Z1163,Z1163⟩,Z1746,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u70 Z677 70),Z3546,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1339,(R u70 Z1940 70),(R Z2694 u115 115)⟩,⟨⟨(R Z866 u2 2),Z3750,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1455,Z2122,Z2797⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u128 Z3097 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z4037,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u128 (R u96 Z1629 96) 128),Z2358⟩,⟨⟨Z566,Z3353,Z566,Z566⟩,⟨Z1216,Z4122,Z1216,Z1216⟩,Z1827,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z720 71),Z3589,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1372,(R u7 Z1974 7),Z2729⟩,⟨⟨(R Z897 u66 66),Z3786,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1486,Z2161,(R u51 Z2819 51)⟩⟩,⟨⟨⟨Z427,(R (R (R Z3233 u59 59) u61 61) u64 64),Z427,Z427⟩,⟨(R u70 Z1086 70),Z4055,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1679 65),Z2378⟩,⟨⟨Z609,Z3415,Z609,Z609⟩,⟨(R u121 Z1258 121),Z4143,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1850,Z2568⟩,⟨⟨(R u96 Z771 96),Z3635,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1402 96),Z2016,Z2755⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z3829,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1516,(R Z2272 u107 107),(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u57 Z2926 57),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z985,Z3876,Z985,Z985⟩,(R Z1559 u32 32),Z2315⟩,⟨⟨(R Z472 u66 66),(R u128 (R u96 Z3299 96) 128),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1129 7),Z4079,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1724,(R Z2430 u107 107)⟩,⟨⟨(R u6 Z648 6),Z3501,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1303,(R u6 Z1909 6),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u65 Z834 65),Z3708,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1425,(R u57 Z2070 57),Z2781⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,(R (R Z4022 u43 43) u107 107),Z1022,Z1022⟩,Z1579,Z2337⟩,⟨⟨Z532,Z3323,Z532,Z532⟩,⟨(R (R Z1187 u8 8) u32 32),Z4109,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,Z1773,(R u128 Z2475 128)⟩,⟨⟨(R u7 Z688 7),Z3564,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1354,(R u70 Z1947 70),(R Z2698 u115 115)⟩,⟨⟨Z875,Z3757,Z875,Z875⟩,Z1460,(R (R Z2140 u44 44) u58 58),Z2803⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3178,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1056 u69 69),Z4041,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1640,Z2362⟩,⟨⟨Z576,Z3375,Z576,Z576⟩,⟨(R u57 Z1226 57),(R (R Z4127 u43 43) u107 107),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1833,(R u121 Z2531 121)⟩,⟨⟨(R u71 Z727 71),Z3598,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1377,(R u71 Z1988 71),Z2736⟩,⟨⟨Z903,Z3803,Z903,Z903⟩,Z1491,(R Z2168 u122 122),(R u51 Z2824 51)⟩⟩,⟨⟨⟨Z434,(R u128 Z3243 128),Z434,Z434⟩,⟨(R u70 Z1095 70),Z4060,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1687,Z2384⟩,⟨⟨Z616,Z3427,Z616,Z616⟩,⟨Z1269,Z4148,Z1269,Z1269⟩,Z1860,Z2574⟩,⟨⟨(R u96 Z784 96),Z3644,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1406 96),Z2023,Z2759⟩,⟨⟨Z952,Z3837,Z952,Z952⟩,(R u96 Z1520 96),Z2278,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u121 Z2936 121),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z992,Z3880,Z992,Z992⟩,(R u96 Z1564 96),(R Z2325 u125 125)⟩,⟨⟨Z480,(R u128 (R u96 Z3305 96) 128),Z480,Z480⟩,⟨(R u71 Z1146 71),Z4083,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1731,Z2435⟩,⟨⟨(R u70 Z661 70),Z3515,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1317 u122 122),(R u6 Z1918 6),Z2686⟩,⟨⟨Z845,Z3715,Z845,Z845⟩,Z1431,(R u57 Z2083 57),Z2785⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4028,Z1034,Z1034⟩,(R u128 (R u96 Z1617 96) 128),Z2342⟩,⟨⟨(R Z553 u44 44),Z3331,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1193,(R (R Z4113 u43 43) u107 107),Z1193,Z1193⟩,Z1799,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 Z697 7),Z3570,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1358,Z1952,Z2706⟩,⟨⟨Z882,Z3762,Z882,Z882⟩,Z1468,Z2145,Z2808⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R Z3184 u58 58) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1065 6),Z4046,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1650 1),Z2367⟩,⟨⟨Z580,Z3382,Z580,Z580⟩,⟨(R u57 Z1234 57),(R (R Z4131 u43 43) u107 107),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1840,Z2547⟩,⟨⟨Z735,Z3606,Z735,Z735⟩,Z1384,(R u71 Z1997 71),Z2745⟩,⟨⟨(R u51 Z913 51),Z3811,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1505 u32 32),Z2262,Z2840⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u128 Z3247 128),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1102 70),Z4065,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1698,Z2392⟩,⟨⟨Z625,Z3443,Z625,Z625⟩,⟨Z1275,Z4152,Z1275,Z1275⟩,Z1880,Z2583⟩,⟨⟨(R u1 Z798 1),Z3654,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1410,(R Z2034 u8 8),Z2764⟩,⟨⟨Z965,Z3858,Z965,Z965⟩,Z1526,(R Z2297 u61 61),(R (R Z2885 u52 52) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u128 Z2896 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z977 u52 52),Z3863,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1547,Z2303⟩,⟨⟨Z457,(R Z3263 u125 125),Z457,Z457⟩,⟨(R u7 Z1116 7),Z4070,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1710,Z2410⟩,⟨⟨Z633,Z3472,Z633,Z633⟩,⟨(R Z1291 u58 58),Z4162,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,(R Z2592 u122 122)⟩,⟨⟨Z814,Z3668,Z814,Z814⟩,Z1415,Z2049,Z2770⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z2944 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1000,Z3885,Z1000,Z1000⟩,(R u96 Z1570 96),Z2330⟩,⟨⟨Z506,(R u128 (R u96 Z3310 96) 128),Z506,Z506⟩,⟨(R u71 Z1155 71),Z4089,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1743 u66 66),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3524,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1322,(R u6 Z1925 6),Z2691⟩,⟨⟨Z858,Z3742,Z858,Z858⟩,(R Z1452 u61 61),(R u121 Z2107 121),Z2791⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3088,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,Z4033,Z1043,Z1043⟩,(R u128 (R u96 Z1623 96) 128),Z2351⟩,⟨⟨Z562,Z3341,Z562,Z562⟩,⟨(R u96 Z1204 96),Z4119,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R (R Z1820 u44 44) u52 52),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u7 Z706 7),Z3581,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1369,(R u7 Z1968 7),(R Z2724 u61 61)⟩,⟨⟨(R Z894 u66 66),Z3780,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1479 u125 125),Z2154,Z2815⟩⟩,⟨⟨⟨Z421,Z3211,Z421,Z421⟩,⟨(R u6 Z1074 6),Z4052,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨(R Z601 u5 5),Z3390,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 Z1252 121),Z4139,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1847,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3620,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1395,(R u71 Z2004 71),(R Z2752 u125 125)⟩,⟨⟨Z929,Z3826,Z929,Z929⟩,Z1512,Z2269,(R Z2854 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u128 Z2902 128),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z981,Z3873,Z981,Z981⟩,Z1553,Z2309⟩,⟨⟨Z466,(R u128 Z3296 128),Z466,Z466⟩,⟨(R u7 Z1124 7),Z4075,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1720,Z2422⟩,⟨⟨(R u6 Z642 6),Z3489,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1295 u58 58),Z4166,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1900 u69 69),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u65 Z828 65),Z3696,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1419 96),(R Z2062 u72 72),Z2778⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 Z3038 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z4018,Z1004,Z1004⟩,Z1575,Z2334⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3319,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,⟨Z1170,Z4105,Z1170,Z1170⟩,(R u51 Z1749 51),(R u128 Z2464 128)⟩,⟨⟨(R u70 Z679 70),Z3550,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1344 u59 59),(R u70 Z1941 70),(R Z2695 u115 115)⟩,⟨⟨(R Z868 u2 2),Z3752,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1456,Z2124,Z2800⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3098,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1053 u69 69),(R (R Z4038 u43 43) u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u128 (R u96 Z1632 96) 128),Z2359⟩,⟨⟨Z569,Z3359,Z569,Z569⟩,⟨(R u57 Z1220 57),(R (R Z4123 u43 43) u107 107),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1828,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z721 71),Z3591,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1373,(R u7 Z1976 7),Z2730⟩,⟨⟨Z898,Z3787,Z898,Z898⟩,Z1487,(R Z2164 u122 122),Z2820⟩⟩,⟨⟨⟨Z428,(R (R (R Z3234 u59 59) u61 61) u64 64),Z428,Z428⟩,⟨(R u70 Z1089 70),Z4056,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1681 65),Z2379⟩,⟨⟨Z610,Z3417,Z610,Z610⟩,⟨(R u121 Z1260 121),Z4144,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1851,Z2570⟩,⟨⟨(R u96 Z775 96),Z3639,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1403,Z2017,Z2756⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z3830,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1517,(R Z2273 u107 107),Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z2927 57),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z986,Z3877,Z986,Z986⟩,(R u96 Z1561 96),Z2317⟩,⟨⟨(R Z473 u66 66),(R u128 (R u96 Z3300 96) 128),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1130 7),(R (R Z4080 u43 43) u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1725,(R Z2431 u107 107)⟩,⟨⟨(R u6 Z650 6),Z3505,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1306,(R u6 Z1912 6),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u65 Z835 65),Z3710,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1428,(R u57 Z2072 57),Z2782⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z4024,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1586,Z2339⟩,⟨⟨(R Z550 u44 44),Z3325,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R (R Z1189 u8 8) u32 32),Z4110,(R (R Z1189 u8 8) u32 32),(R (R Z1189 u8 8) u32 32)⟩,(R (R (R Z1796 u67 67) u107 107) u115 115),(R u128 Z2480 128)⟩,⟨⟨(R u7 Z691 7),Z3566,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1355,(R u70 Z1949 70),Z2699⟩,⟨⟨Z876,Z3758,Z876,Z876⟩,Z1462,(R (R Z2141 u44 44) u58 58),Z2805⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1057,Z4043,Z1057,Z1057⟩,(R u1 Z1644 1),Z2363⟩,⟨⟨Z577,Z3376,Z577,Z577⟩,⟨(R u57 Z1229 57),(R (R Z4128 u43 43) u107 107),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1836,(R u121 Z2532 121)⟩,⟨⟨(R u71 Z729 71),Z3601,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1378,(R u71 Z1991 71),Z2738⟩,⟨⟨(R u51 Z905 51),Z3805,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1499,(R Z2169 u122 122),Z2834⟩⟩,⟨⟨⟨Z437,(R u128 Z3244 128),Z437,Z437⟩,⟨(R u70 Z1097 70),Z4061,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,Z2385⟩,⟨⟨Z618,Z3434,Z618,Z618⟩,⟨Z1270,Z4149,Z1270,Z1270⟩,(R Z1874 u5 5),Z2577⟩,⟨⟨(R Z787 u72 72),Z3645,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u96 Z1407 96),Z2025,Z2760⟩,⟨⟨Z953,Z3839,Z953,Z953⟩,(R u96 Z1522 96),Z2280,(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u121 Z2937 121),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z993,Z3881,Z993,Z993⟩,(R u96 Z1565 96),(R Z2326 u125 125)⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u128 (R u96 Z3306 96) 128),(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u71 Z1148 71),Z4085,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1733,Z2437⟩,⟨⟨(R u70 Z664 70),Z3517,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1318 u122 122),(R u6 Z1920 6),Z2687⟩,⟨⟨Z847,Z3733,Z847,Z847⟩,Z1433,(R Z2086 u43 43),Z2786⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u128 Z3083 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z4029,Z1035,Z1035⟩,(R u96 Z1618 96),Z2343⟩,⟨⟨Z554,Z3333,Z554,Z554⟩,⟨(R u96 Z1194 96),Z4114,(R u96 Z1194 96),(R u96 Z1194 96)⟩,Z1800,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z700 7),Z3572,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1365,Z1958,Z2707⟩,⟨⟨Z884,Z3763,Z884,Z884⟩,Z1471,Z2147,(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u128 Z3198 128),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1067 6),Z4047,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1653 1),Z2368⟩,⟨⟨Z583,Z3384,Z583,Z583⟩,⟨(R u57 Z1235 57),Z4132,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1841,Z2548⟩,⟨⟨Z739,Z3608,Z739,Z739⟩,Z1385,(R u71 Z1999 71),(R Z2747 u125 125)⟩,⟨⟨(R u51 Z916 51),Z3813,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u96 Z1508 96),Z2263,Z2841⟩⟩,⟨⟨⟨Z450,Z3254,Z450,Z450⟩,⟨(R u70 Z1103 70),Z4066,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1701,Z2396⟩,⟨⟨(R Z627 u69 69),Z3445,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1277,Z4158,Z1277,Z1277⟩,Z1881,Z2586⟩,⟨⟨(R u1 Z802 1),Z3656,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1411,Z2038,Z2765⟩,⟨⟨Z972,Z3859,Z972,Z972⟩,Z1532,(R Z2299 u61 61),(R u128 Z2887 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438119 ok2438119)
