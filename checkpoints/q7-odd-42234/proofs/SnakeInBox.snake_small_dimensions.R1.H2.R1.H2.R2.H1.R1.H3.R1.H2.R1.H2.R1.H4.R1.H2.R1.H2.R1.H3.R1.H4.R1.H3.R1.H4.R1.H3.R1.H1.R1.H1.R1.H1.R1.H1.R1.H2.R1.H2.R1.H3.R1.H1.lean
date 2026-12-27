import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419314385) (lf 286739) (lf 286739)) (node (lf 10920724719606218145828) (lf 3342701) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 12819325087) (lf 136903762026697)) (node (node (lf 10182981059645553156114) (lf 1153060608667254972) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12685025453) (lf 128654135607336) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 69825364418591)) (node (node (lf 87421711769747) (lf 3227925) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834773) (lf 1966192) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173263995074) (lf 132506789388489)) (node (node (lf 1297054836638056472) (lf 3457347) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 33539064487963) (lf 5839151171) (lf 139104127639757))) (node (node (node (lf 368669) (lf 1859795) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 3506547) (lf 128105521160357) (lf 128105521160357)) (lf 1597507) (lf 12765570287955625000986)) (node (node (lf 1237015) (lf 140204310388927) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 139650057355316) (lf 7449600047) (lf 7449600047)) (lf 44535120437257) (lf 827491)) (node (node (lf 2214830107) (lf 3178785) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 138555109113976) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480331) (lf 61030211084331)) (node (node (lf 12013838499) (lf 3342667) (lf 12013838499) (lf 12013838499)) (lf 105015911276715) (lf 51132995625029) (lf 7584211051))) (node (node (node (lf 1204243) (lf 141303956300009) (lf 1204243) (lf 1204243)) (node (lf 96218878664867) (lf 3473789) (lf 96218878664867) (lf 96218878664867)) (lf 14161633475) (lf 999920078253801626)) (node (node (lf 1253401) (lf 3162371) (lf 1253401) (lf 1253401)) (node (lf 3288703017) (lf 125357748158536) (lf 3288703017) (lf 3288703017)) (lf 119310502109321) (lf 59930162520133)) (node (node (lf 14832378013) (lf 3457321) (lf 14832378013) (lf 14832378013)) (lf 1107989974287270054) (lf 6375989319) (lf 1071986469458690250)) (node (node (lf 10773132750418941878306) (lf 3490135) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723570860085) (lf 121510330671253) (lf 110621361578709332567638062))) (node (node (node (lf 12013723795) (lf 2072701) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 119856968712216) (lf 3288703019) (lf 3288703019)) (lf 125907571876035) (lf 139103053766861)) (node (node (lf 6789122479188201341064) (lf 3178761) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187603) (lf 1753174) (lf 3557187603) (lf 3557187603)) (lf 12175256455500821782594) (lf 128108474179749)) (node (node (lf 86441664369572614550798358) (lf 3506485) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12416622761) (lf 1513254010252525640) (lf 62129722662989)) (node (node (lf 1026919682631073957) (lf 3424613) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139100905971869) (lf 122610110881943) (lf 1657386792662171728)))) (node (node (node (node (lf 1335443) (lf 9445818464107210014896) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 3285391) (lf 97318121824421) (lf 97318121824421)) (lf 17114325167) (lf 1117012018962530504)) (node (node (lf 99516339626131) (lf 210015244632126) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 139649252048936) (lf 15906349229) (lf 15906349229)) (lf 5839118407) (lf 140202699612375)) (node (node (lf 120407060603027) (lf 3277079) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363446580124630417428) (lf 128658162139236) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 128108474212521)) (node (node (lf 1335331) (lf 3227973) (lf 1335331) (lf 1335331)) (lf 94902964506261946789871642) (lf 102157552558725185994768402) (lf 132507057823917))) (node (node (node (lf 1417373) (lf 17114800375) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 3408249) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 122610379350227)) (node (node (lf 1252047977422446610) (lf 1153061708850118846) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12819243183) (lf 119859250413626) (lf 12819243183) (lf 12819243183)) (lf 1477224663142137864) (lf 876643)) (node (node (lf 4093911069) (lf 3178789) (lf 4093911069) (lf 4093911069)) (lf 12819308695) (lf 14832738501) (lf 13355938164705535475754)) (node (node (lf 15235080355) (lf 3227987) (lf 15235080355) (lf 15235080355)) (lf 855787295844221098) (lf 1531274456545771588) (lf 8523751535))) (node (node (node (lf 5570207763) (lf 136905775456441) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 3383707) (lf 129204227498147) (lf 129204227498147)) (lf 46734143692867) (lf 51133398294605)) (node (node (lf 10330428896601853558792) (lf 3227907) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11216124826914795126824) (lf 138551887888456) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 128107668906121) (lf 1603340847750594628)) (node (node (lf 8117414157133615939732) (lf 3244331) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1107989973884518550) (lf 14027448519) (lf 1071985919098699946)) (node (node (lf 125905424130211) (lf 3440987) (lf 125905424130211) (lf 125905424130211)) (lf 4094074909) (lf 972894631594852500) (lf 140203907735759))) (node (node (node (lf 7748434236364146507923) (lf 208915598639164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 131951596797976) (lf 3288703013) (lf 3288703013)) (lf 117111747322053) (lf 1135028616763703500)) (node (node (lf 7969822190145161576584) (lf 3244301) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1482931) (lf 136353804124246) (lf 1482931) (lf 1482931)) (lf 120410416455883) (lf 1044961022799544484)) (node (node (lf 14966595743) (lf 3440955) (lf 14966595743) (lf 14966595743)) (lf 16711622825) (lf 132505178595529) (lf 68726792429645)) (node (node (lf 3154436131) (lf 3408231) (lf 3154436131) (lf 3154436131)) (lf 1135011022429847708) (lf 9076798002144061571270) (lf 1657386792661942320)))) (node (node (node (node (lf 1122313) (lf 9445818463007429755056) (lf 1122313) (lf 1122313)) (node (lf 101716705222823) (lf 3408241) (lf 101716705222823) (lf 101716705222823)) (lf 4228358177) (lf 1117012018828214424)) (node (node (lf 117108525703317) (lf 1720444884026638398) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 117659824472116) (lf 3288719399) (lf 3288719399)) (lf 118211393167559) (lf 140202699579599)) (node (node (lf 120409073901723) (lf 3522841) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996995733) (lf 139653278580836) (lf 103915996995733) (lf 103915996995733)) (lf 6241787981) (lf 136904835670185)) (node (node (lf 6644080675) (lf 3227975) (lf 6644080675) (lf 6644080675)) (lf 11584825526706189451290) (lf 14295916691) (lf 139104127590573))) (node (node (node (lf 385055) (lf 2089207) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 3506553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 97322144410151951708749891) (lf 121510733439131)) (node (node (lf 10671562903) (lf 141304359002361) (lf 10671562903) (lf 10671562903)) (node (lf 16040452267) (lf 131953878499386) (lf 16040452267) (lf 16040452267)) (lf 119311039013063) (lf 7181459491)) (node (node (lf 6241624093) (lf 3162407) (lf 6241624093) (lf 6241624093)) (lf 16577405079) (lf 1695823) (lf 131407546245323)) (node (node (lf 1351717) (lf 3424597) (lf 1351717) (lf 1351717)) (lf 855786745484361882) (lf 1531274456545656852) (lf 69826572574767))) (node (node (node (lf 3422773267) (lf 141303956054201) (lf 3422773267) (lf 3422773267)) (node (lf 129205167055019) (lf 3506559) (lf 129205167055019) (lf 129205167055019)) (lf 55530505183301) (lf 68725718605853)) (node (node (lf 101715094462613) (lf 3326211) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030833321) (lf 1736788) (lf 132503030833321) (lf 132503030833321)) (lf 8560262138234951729288) (lf 1603340847750348836)) (node (node (lf 4228128799) (lf 3522863) (lf 4228128799) (lf 4228128799)) (lf 8120639541) (lf 14966972619) (lf 62129722712141)) (node (node (lf 99517413531813) (lf 3277149) (lf 99517413531813) (lf 99517413531813)) (lf 68723570810925) (lf 52232641470535) (lf 1144046262788374734))) (node (node (node (lf 46731190509587) (lf 141304224653533) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315234853) (lf 98967321215016) (lf 7315234853) (lf 7315234853)) (lf 954875284611965122) (lf 1135028616360984732)) (node (node (lf 50029859676187) (lf 3162383) (lf 50029859676187) (lf 50029859676187)) (node (lf 1532083) (lf 125358956118106) (lf 1532083) (lf 1532083)) (lf 129207314784459) (lf 6644359207)) (node (node (lf 12819095703) (lf 3350935) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 131955422773448) (lf 110016824868412175078228012)) (node (node (lf 11745435815) (lf 3539303) (lf 11745435815) (lf 11745435815)) (lf 4228341791) (lf 9076798002144061472918) (lf 132507192107185)))) (node (node (node (node (lf 110512261243017) (lf 203416228479026) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 3359091) (lf 128104447402121) (lf 128104447402121)) (lf 1441185969646010400) (lf 51133398278219)) (node (node (lf 954848893111279762) (lf 141304358887647) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 4228243499) (lf 128654940913716) (lf 4228243499) (lf 4228243499)) (lf 117661570236615) (lf 1144036915530088606)) (node (node (lf 981886983952629915) (lf 3277083) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 846777897163571364) (lf 139653681234026) (lf 846777897163571364) (lf 846777897163571364)) (lf 7315628109) (lf 1117020815994978472)) (node (node (lf 6644129827) (lf 3490121) (lf 6644129827) (lf 6644129827)) (lf 105016045559963) (lf 14698569923) (lf 9298240007368015970476))) (node (node (node (lf 1433759) (lf 25233924152) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 3375485) (lf 58827831894059) (lf 58827831894059)) (lf 15235326147) (lf 122610245001371)) (node (node (lf 118208171532435) (lf 141304291885304) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 116561655005256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128106595147913) (lf 15772442819)) (node (node (lf 12684861595) (lf 3326247) (lf 12684861595) (lf 12684861595)) (lf 16577454247) (lf 7449747535) (lf 131407411962059)) (node (node (lf 29140078370853) (lf 3359063) (lf 29140078370853) (lf 29140078370853)) (lf 4094124061) (lf 117112149942421) (lf 69826438324303))) (node (node (node (lf 10403094675) (lf 1153058410315055288) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 102264782405656) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 11953940561512800755778) (lf 12839492372788972978204)) (node (node (lf 119309428007063) (lf 3482023) (lf 119309428007063) (lf 119309428007063)) (node (lf 131953275011240) (lf 136353669906516) (lf 131953275011240) (lf 131953275011240)) (lf 50033081294923) (lf 130307497681093)) (node (node (lf 6375596059) (lf 3375413) (lf 6375596059) (lf 6375596059)) (lf 3825541145) (lf 16040845519) (lf 59930565189677)) (node (node (lf 810742502202319010) (lf 3342687) (lf 810742502202319010) (lf 810742502202319010)) (lf 139100906021045) (lf 1540282755446259734) (lf 1144045712696787118))) (node (node (node (lf 46732801155093) (lf 140754468831452) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 117659019165736) (lf 11611234469) (lf 11611234469)) (lf 1026937276964864197) (lf 52232909938719)) (node (node (lf 50031738740763) (lf 3293455) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550824083) (lf 138553095848026) (lf 12550824083) (lf 12550824083)) (lf 129207314768067) (lf 196819158614054)) (node (node (lf 1318945) (lf 3473729) (lf 1318945) (lf 1318945)) (lf 34638710399027) (lf 6107603027) (lf 132507057873069)) (node (node (lf 26940786663461) (lf 3457387) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705583) (lf 119311441764505) (lf 141303419363505))))) (node (node (node (node (node (lf 548883) (lf 141303419314353) (lf 548883) (lf 548883)) (node (lf 10920724715757726105608) (lf 3162479) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 17114325179) (lf 119311307448473)) (node (node (lf 86321931657363) (lf 2089087) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 131952670539816) (lf 15906250925) (lf 15906250925)) (lf 5302198343) (lf 12913148743045081579550)) (node (node (lf 102815008792731) (lf 3277077) (lf 102815008792731) (lf 102815008792731)) (node (lf 29140480991253) (lf 2031736) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173398212802) (lf 132506789388457)) (node (node (lf 10805821596) (lf 3490115) (lf 10805821596) (lf 10805821596)) (lf 34638576115755) (lf 5839151123) (lf 139104127639725))) (node (node (node (lf 630813) (lf 1859763) (lf 630813) (lf 630813)) (node (lf 128104447385737) (lf 3539315) (lf 128104447385737) (lf 128104447385737)) (lf 4765294659) (lf 12765570287955624935450)) (node (node (lf 47830433718291) (lf 140204310257855) (lf 47830433718291) (lf 47830433718291)) (node (lf 91277957943850287122169894) (lf 109963645616186) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1477224663142154308) (lf 7181475939)) (node (node (lf 1946378261) (lf 3244321) (lf 1946378261) (lf 1946378261)) (node (lf 12416606375) (lf 139654620758136) (lf 12416606375) (lf 12416606375)) (lf 14027432133) (lf 59930565173323)) (node (node (lf 15235063971) (lf 3178833) (lf 15235063971) (lf 15235063971)) (lf 105015911276699) (lf 51132995624981) (lf 69826572574827))) (node (node (node (lf 1543675923) (lf 141303956299993) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 3506557) (lf 102816082665643) (lf 102816082665643)) (lf 15235375299) (lf 990912328639266970)) (node (node (lf 18143619768329) (lf 3187075) (lf 18143619768329) (lf 18143619768329)) (node (lf 62125695672361) (lf 128656283091016) (lf 62125695672361) (lf 62125695672361)) (lf 128106595131529) (lf 59930162520101)) (node (node (lf 12684861589) (lf 3506473) (lf 12684861589) (lf 12684861589)) (lf 1107989974287270038) (lf 7449731143) (lf 1071986469458690218)) (node (node (lf 10773348923201055662114) (lf 3539287) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723570860077) (lf 990910679573217476) (lf 140203907735787))) (node (node (node (lf 14161207443) (lf 68726792364093) (lf 14161207443) (lf 14161207443)) (node (lf 3020251173) (lf 1245208) (lf 3020251173) (lf 3020251173)) (lf 117111747289283) (lf 139103053766813)) (node (node (lf 7969714099905612644488) (lf 3227913) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (lf 12175328513094859710530) (lf 130307497435301)) (node (node (lf 10805829787) (lf 3522869) (lf 10805829787) (lf 10805829787)) (lf 12416622745) (lf 1513271052884099148) (lf 62129722662957)) (node (node (lf 1368103) (lf 3457381) (lf 1368103) (lf 1368103)) (lf 851282596235411612) (lf 119311441649815) (lf 1657386792662171696)))) (node (node (node (node (lf 1597587) (lf 8892402629997261095088) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 3309935) (lf 101716168335525) (lf 101716168335525)) (lf 17114325151) (lf 977398781112287384)) (node (node (lf 117108525670547) (lf 210015244501054) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 102266661453876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027664488512367419458) (lf 122610245099679)) (node (node (lf 120409073885339) (lf 3408153) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464594523139899412) (lf 131956697071716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 136905372803273)) (node (node (lf 2617548835) (lf 3342661) (lf 2617548835) (lf 2617548835)) (lf 11584834534455804051498) (lf 14430150867) (lf 139104396091597))) (node (node (node (lf 1679517) (lf 16712130775) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 3424633) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 122610379350219)) (node (node (lf 87421443301523) (lf 1153061708849987774) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 1523770) (lf 16040468655) (lf 16040468655)) (lf 114912455614661) (lf 811075)) (node (node (lf 6241394717) (lf 3195173) (lf 6241394717) (lf 6241394717)) (lf 16577454265) (lf 15906480325) (lf 13355938164705535279146)) (node (node (lf 12013887651) (lf 3342675) (lf 12013887651) (lf 12013887651)) (lf 855787295844221082) (lf 1531274456545771540) (lf 7584211023))) (node (node (node (lf 1812127763) (lf 136905775325369) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 3408255) (lf 129205167038635) (lf 129205167038635)) (lf 55530236715075) (lf 68725718605909)) (node (node (lf 10330428900450345598984) (lf 3252619) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97318524526761) (lf 139651399532616) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443769540) (lf 1603340847750594596)) (node (node (lf 1302559) (lf 3309867) (lf 1302559) (lf 1302559)) (lf 1515577) (lf 14966989007) (lf 1941613)) (node (node (lf 99517413499043) (lf 3490139) (lf 99517413499043) (lf 99517413499043)) (lf 8389107765) (lf 990909030104334484) (lf 140203907735727))) (node (node (node (lf 1220629) (lf 1711436585126035516) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 136349643374616) (lf 4094042157) (lf 4094042157)) (lf 125907840344261) (lf 995415378645057692)) (node (node (lf 7969822190145161560200) (lf 3260685) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550840499) (lf 138552827412566) (lf 12550840499) (lf 12550840499)) (lf 129206509478091) (lf 1062975421309026468)) (node (node (lf 10671579287) (lf 3522875) (lf 10671579287) (lf 10671579287)) (lf 16711622809) (lf 132505178579145) (lf 68726792429613)) (node (node (lf 1324083581899038754) (lf 3424615) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1135011022027194524) (lf 8191327264458147414166) (lf 1657386792527724592)))) (node (node (node (node (lf 40134926082057) (lf 811091) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289447) (lf 3441009) (lf 128104984289447) (lf 128104984289447)) (lf 4228259873) (lf 1794139)) (node (node (lf 117110136316053) (lf 141304358953199) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 119858847760436) (lf 4228259887) (lf 4228259887)) (lf 118211393151171) (lf 140202699579551)) (node (node (lf 120409073868947) (lf 3162395) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447589) (lf 131957099724906) (lf 103916265447589) (lf 103916265447589)) (lf 7315529805) (lf 1117024664621449416)) (node (node (lf 2886000675) (lf 3408201) (lf 2886000675) (lf 2886000675)) (lf 11584834533905444192282) (lf 14698602707) (lf 9298240007368016167116))) (node (node (node (lf 647199) (lf 2023639) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 3539321) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 121510733373595)) (node (node (lf 118208171548823) (lf 141304359002353) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 136351925076026) (lf 12819226791) (lf 12819226791)) (lf 128107132035271) (lf 15772459235)) (node (node (lf 85837127663781805736280084) (lf 3211559) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819259543) (lf 5436465227) (lf 130307900334283)) (node (node (lf 29139809902627) (lf 3473749) (lf 29139809902627) (lf 29139809902627)) (lf 1548349) (lf 119311307530437) (lf 8523735147))) (node (node (node (lf 5570256915) (lf 136904835801273) (lf 5570256915) (lf 5570256915)) (node (lf 129205167022243) (lf 3539327) (lf 129205167022243) (lf 129205167022243)) (lf 55531042054213) (lf 68725718556749)) (node (node (lf 119307280507029) (lf 3350935) (lf 119307280507029) (lf 119307280507029)) (node (lf 97318457409704) (lf 125358553464916) (lf 97318457409704) (lf 97318457409704)) (lf 8560262142083443769480) (lf 130307766132963)) (node (node (lf 6375612447) (lf 3309873) (lf 6375612447) (lf 6375612447)) (lf 31339638497305) (lf 16040714443) (lf 62129722712109)) (node (node (lf 125905692598437) (lf 3342685) (lf 125905692598437) (lf 125905692598437)) (lf 68723570810909) (lf 1540282755446358086) (lf 1144046262788374702))) (node (node (node (lf 46732801122323) (lf 141304224653501) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 102265856147496) (lf 7315365933) (lf 7315365933)) (lf 1026932878649893058) (lf 1826911)) (node (node (lf 32437539397651) (lf 3211535) (lf 32437539397651) (lf 32437539397651)) (node (lf 1466531) (lf 128657491050586) (lf 1466531) (lf 1466531)) (lf 120410416439491) (lf 7449665575)) (node (node (lf 14966579351) (lf 3375425) (lf 14966579351) (lf 14966579351)) (lf 136901614182553) (lf 131955422757064) (lf 132507057873125)) (node (node (lf 11745419427) (lf 3359083) (lf 11745419427) (lf 11745419427)) (lf 8523341883) (lf 9076798001593970114710) (lf 141303419363561)))) (node (node (node (node (lf 11275534473) (lf 2023651) (lf 11275534473) (lf 11275534473)) (node (lf 101716705222821) (lf 3391859) (lf 101716705222821) (lf 101716705222821)) (lf 1441185969645944864) (lf 51133398278171)) (node (node (lf 954862087250813074) (lf 141304358887615) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449468971) (lf 131953475846196) (lf 7449468971) (lf 7449468971)) (lf 117661570228418) (lf 1144036915530023070)) (node (node (lf 981886983818403986) (lf 3490077) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 846777897163571348) (lf 136355548954736) (lf 846777897163571348) (lf 846777897163571348)) (lf 14027432139) (lf 1117024664621220008)) (node (node (lf 87650737709102135901454371) (lf 3162443) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399648939) (lf 14698569875) (lf 9298226494919463764140))) (node (node (node (lf 1695903) (lf 25233924152) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 3391869) (lf 58827831861283) (lf 58827831861283)) (lf 13624729795) (lf 120410684874907)) (node (node (lf 14429642899) (lf 141304291885296) (lf 14429642899) (lf 14429642899)) (node (lf 1450033) (lf 117661166649416) (lf 1450033) (lf 1450033)) (lf 119311039013061) (lf 15772442787)) (node (node (lf 14832345243) (lf 3375401) (lf 14832345243) (lf 14832345243)) (lf 16577454231) (lf 5302214727) (lf 131407411962027)) (node (node (lf 55528357437477) (lf 3408215) (lf 55528357437477) (lf 55528357437477)) (lf 8389107771) (lf 121510599237829) (lf 69826438324271))) (node (node (node (lf 12013707411) (lf 1121531562716496056) (lf 12013707411) (lf 12013707411)) (node (lf 1053944578930204834) (lf 109961363914776) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11953940565911115702338) (lf 121510733455565)) (node (node (lf 101715094446217) (lf 3514795) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466419) (lf 138552693194836) (lf 1466419) (lf 1466419)) (lf 58829979623499) (lf 125909316706469)) (node (node (lf 4228112407) (lf 3391797) (lf 4228112407) (lf 4228112407)) (lf 8120639529) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 1026915284316102818) (lf 3514795) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 139100906021037) (lf 12617996332616565440534) (lf 1974385))) (node (node (node (lf 46732801187861) (lf 140754468831420) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 119858042454056) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 69825364451407)) (node (node (lf 50031738707987) (lf 3326223) (lf 50031738707987) (lf 50031738707987)) (node (lf 1482805) (lf 139652607492186) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 196819963920422)) (node (node (lf 2214846493) (lf 3522881) (lf 2214846493) (lf 2214846493)) (lf 34638710399019) (lf 5704933443) (lf 139104127639781)) (node (node (lf 22542605918217) (lf 3178861) (lf 22542605918217) (lf 22542605918217)) (lf 69823216705567) (lf 136903762043081) (lf 141303419347177))))) (node (node (node (node (node (lf 548899) (lf 132506789224625) (lf 548899) (lf 548899)) (node (lf 10920724719606218145800) (lf 3211631) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 140200551866543) (lf 136903762026649)) (node (node (lf 99516071190675) (lf 69826438225983) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 136350717116456) (lf 12684992677) (lf 12684992677)) (lf 5839069255) (lf 12913288357382577569822)) (node (node (lf 120407194837147) (lf 3211543) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782372) (lf 2064508) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 136904835899593)) (node (node (lf 10805821592) (lf 3178821) (lf 10805821592) (lf 10805821592)) (lf 34638576115739) (lf 6107586627) (lf 139104396091621))) (node (node (node (lf 630829) (lf 1728691) (lf 630829) (lf 630829)) (node (lf 101716705222793) (lf 3252619) (lf 101716705222793) (lf 101716705222793)) (lf 5033730115) (lf 12765561280206010400794)) (node (node (lf 47830836387863) (lf 140203773386943) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702699) (lf 116560715481146) (lf 11879702699) (lf 11879702699)) (lf 1477220814650114056) (lf 6778806339)) (node (node (lf 6241361947) (lf 3277089) (lf 6241361947) (lf 6241361947)) (node (lf 12416606359) (lf 139654889193596) (lf 12416606359) (lf 12416606359)) (lf 14832771277) (lf 59930565173291)) (node (node (lf 11476983971) (lf 3211601) (lf 11476983971) (lf 11476983971)) (lf 105015911211163) (lf 46734814781461) (lf 62129856929871))) (node (node (node (lf 1812111379) (lf 141303956299961) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 3539325) (lf 129204361732267) (lf 129204361732267)) (lf 8338874188302428700867) (lf 999919527894007962)) (node (node (lf 18143619751945) (lf 3195139) (lf 18143619751945) (lf 18143619751945)) (node (lf 7583703085) (lf 131954818023496) (lf 7583703085) (lf 7583703085)) (lf 128107668971721) (lf 55531981545509)) (node (node (lf 14832345237) (lf 3162411) (lf 14832345237) (lf 14832345237)) (lf 1107986675349635222) (lf 7449862223) (lf 1071986469458493610)) (node (node (lf 95119098552483) (lf 3359067) (lf 95119098552483) (lf 95119098552483)) (lf 68723570860061) (lf 8117540287063797563540) (lf 132507192090831))) (node (node (node (lf 12013756563) (lf 208915598770268) (lf 12013756563) (lf 12013756563)) (node (lf 4094009387) (lf 125354526933016) (lf 4094009387) (lf 4094009387)) (lf 125907840311491) (lf 139103053717709)) (node (node (lf 7969822190145161576596) (lf 3178765) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959840787) (lf 128657222615126) (lf 3959840787) (lf 3959840787)) (lf 12175328519692063703115) (lf 1062977070778040516)) (node (node (lf 10805829783) (lf 3359035) (lf 10805829783) (lf 10805829783)) (lf 16711622837) (lf 114912858317001) (lf 68727060930637)) (node (node (lf 2751782947) (lf 3506533) (lf 2751782947) (lf 2751782947)) (lf 1135011022429913260) (lf 122609976631447) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597603) (lf 9445818464107209818288) (lf 1597603) (lf 1597603)) (node (lf 92919941079177) (lf 3342703) (lf 92919941079177) (lf 92919941079177)) (lf 1144019321196232862) (lf 1117012018962530456)) (node (node (lf 117110136283283) (lf 1720444884026638398) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 109963242962996) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 140202699612367)) (node (node (lf 102815008776339) (lf 3424537) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363464596172608667668) (lf 136354743648356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 136905372803241)) (node (node (lf 2885984291) (lf 3162439) (lf 2885984291) (lf 2885984291)) (lf 11584834534455804051482) (lf 14698586323) (lf 139104396091565))) (node (node (node (lf 1679533) (lf 2040055) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 3449251) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 122610379350171)) (node (node (lf 10268893331) (lf 1153061708313116862) (lf 10268893331) (lf 10268893331)) (node (lf 11745452199) (lf 125356808634426) (lf 11745452199) (lf 11745452199)) (lf 119310502125765) (lf 811043)) (node (node (lf 4093878293) (lf 3227941) (lf 4093878293) (lf 4093878293)) (lf 12416508055) (lf 15906611405) (lf 13355929156955920744490)) (node (node (lf 15235113123) (lf 3375445) (lf 15235113123) (lf 15235113123)) (lf 855787295844155546) (lf 1531270608053633044) (lf 7584210991))) (node (node (node (lf 3422740499) (lf 141303956185305) (lf 3422740499) (lf 3422740499)) (node (lf 102816082649251) (lf 3441023) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 51133398294557)) (node (node (lf 10330428900450345582600) (lf 3260675) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030849709) (lf 117661971955796) (lf 132503030849709) (lf 132503030849709)) (lf 7969930299079227113608) (lf 1603336999258325028)) (node (node (lf 2214846491) (lf 3326251) (lf 2214846491) (lf 2214846491)) (lf 3825639465) (lf 16040730831) (lf 62129722712165)) (node (node (lf 125905692565667) (lf 3178845) (lf 125905692565667) (lf 125905692565667)) (lf 8389107757) (lf 990910679573102740) (lf 140203773485263))) (node (node (node (lf 29138736029715) (lf 1711436585126035516) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315267629) (lf 138548666662936) (lf 7315267629) (lf 7315267629)) (lf 125908377215173) (lf 1135028616763703452)) (node (node (lf 1269787) (lf 3293453) (lf 1269787) (lf 1269787)) (node (lf 12148170915) (lf 139652339056726) (lf 12148170915) (lf 12148170915)) (lf 120410282221763) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 3277119) (lf 12819095707) (lf 12819095707)) (lf 101716973658265) (lf 114912791199944) (lf 110016382146554406048989228)) (node (node (lf 96218610196643) (lf 3457383) (lf 96218610196643) (lf 96218610196643)) (lf 1564735) (lf 9076798002144061571222) (lf 141303419363565)))) (node (node (node (node (lf 145140366901257) (lf 811059) (lf 145140366901257) (lf 145140366901257)) (node (lf 101716168335497) (lf 3457393) (lf 101716168335497) (lf 101716168335497)) (lf 4094042145) (lf 52233044189259)) (node (node (lf 117110136348821) (lf 141304358953183) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 1474612) (lf 7449485359) (lf 7449485359)) (lf 113263121064130) (lf 1144036915530088654)) (node (node (lf 837756402579759250) (lf 3195163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 136355146301546) (lf 103916265447573) (lf 103916265447573)) (lf 6241755205) (lf 1117024664621449384)) (node (node (lf 3422871587) (lf 3424585) (lf 3422871587) (lf 3422871587)) (lf 105016045559987) (lf 14430134467) (lf 9298240007368016167084))) (node (node (node (lf 647215) (lf 2039929) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 3187075) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 122610245066955)) (node (node (lf 14429659287) (lf 141304358969585) (lf 14429659287) (lf 14429659287)) (node (lf 16040452263) (lf 138550948364346) (lf 16040452263) (lf 16040452263)) (lf 114912455614601) (lf 15369789635)) (node (node (lf 10805813403) (lf 3227943) (lf 10805813403) (lf 10805813403)) (lf 12013854871) (lf 5436465223) (lf 130307900334251)) (node (node (lf 55528088969251) (lf 3490133) (lf 55528088969251) (lf 55528088969251)) (lf 4094124085) (lf 121510330785989) (lf 7449960527))) (node (node (node (lf 82814444134824463330082835) (lf 1153058410315186392) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 837765199746654370) (lf 92369177608216) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042086981) (lf 68725718556701)) (node (node (lf 101715094462601) (lf 3416479) (lf 101715094462601) (lf 101715094462601)) (node (lf 131953275027628) (lf 128657088397396) (lf 131953275027628) (lf 131953275027628)) (lf 8560262142083443753096) (lf 128108474425541)) (node (node (lf 2080595991) (lf 3195187) (lf 2080595991) (lf 2080595991)) (lf 66524279119913) (lf 14966972615) (lf 68726792478821)) (node (node (lf 125906229469349) (lf 3211615) (lf 125906229469349) (lf 125906229469349)) (lf 103916399665325) (lf 1540282755446358038) (lf 1080995317913600174))) (node (node (node (lf 29139004497941) (lf 141304224522429) (lf 29139004497941) (lf 29139004497941)) (node (lf 90673421238059478307651620) (lf 109962437656616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1026937276696404162) (lf 52232909938767)) (node (node (lf 50031738724379) (lf 3244303) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466515) (lf 131956025983066) (lf 1466515) (lf 1466515)) (lf 129206509461699) (lf 196819964149830)) (node (node (lf 14966841503) (lf 3408193) (lf 14966841503) (lf 14966841503)) (lf 1116994424494424216) (lf 1728595) (lf 139104396091627)) (node (node (lf 95668787273890) (lf 3391851) (lf 95668787273890) (lf 95668787273890)) (lf 8523341871) (lf 119311441764553) (lf 132507192074417)))) (node (node (node (node (lf 13423018121) (lf 2023635) (lf 13423018121) (lf 13423018121)) (node (lf 97318121808009) (lf 3424627) (lf 97318121808009) (lf 97318121808009)) (lf 1441185969377509408) (lf 52232909905947)) (node (node (lf 954862087519248530) (lf 141304358756543) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228243495) (lf 136351522422836) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 1144036915261587614)) (node (node (lf 981886983952621714) (lf 3408159) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 828761849185206420) (lf 138554572243056) (lf 828761849185206420) (lf 828761849185206420)) (lf 13758980293) (lf 1925227)) (node (node (lf 11208532131) (lf 3195211) (lf 11208532131) (lf 11208532131)) (lf 103916399648923) (lf 8043744303020015894674) (lf 9298240007367613317292))) (node (node (node (lf 1695919) (lf 25233924152) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 3416479) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161600707) (lf 999920078253867210)) (node (node (lf 14429708439) (lf 141304291852528) (lf 14429708439) (lf 14429708439)) (node (lf 3288719401) (lf 119860189937736) (lf 3288719401) (lf 3288719401)) (lf 128107132035269) (lf 1053967672365564066)) (node (node (lf 10805813397) (lf 3408169) (lf 10805813397) (lf 10805813397)) (lf 16577257623) (lf 6375989323) (lf 131407411765419)) (node (node (lf 55528894308389) (lf 3424599) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504365) (lf 121510599237781) (lf 8523735119))) (node (node (node (lf 14161191059) (lf 9445854497302006923448) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064422562) (lf 116558433779736) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 112713432342723) (lf 139103053766869)) (node (node (lf 119307280490633) (lf 3547567) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857203) (lf 139652204838996) (lf 3959857203) (lf 3959857203)) (lf 58829979639883) (lf 130307766132933)) (node (node (lf 6375596055) (lf 3424565) (lf 6375596055) (lf 6375596055)) (lf 8120639513) (lf 1712209) (lf 68726792478765)) (node (node (lf 1026919682362613922) (lf 3375461) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 139100906021021) (lf 119311441748119) (lf 62129856946257))) (node (node (node (lf 10182836931263069331474) (lf 140754468700348) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 15906218155) (lf 1376296) (lf 15906218155) (lf 15906218155)) (lf 47833655337027) (lf 69825364451359)) (node (node (lf 10404224882845128286226) (lf 3522835) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638579237) (lf 1867876) (lf 31339638579237) (lf 31339638579237)) (lf 1053955576194228418) (lf 1612349146315407398)) (node (node (lf 2214846489) (lf 3547567) (lf 2214846489) (lf 2214846489)) (lf 34638710399003) (lf 5704933395) (lf 130307900350669)) (node (node (lf 31339370061863) (lf 3195245) (lf 31339370061863) (lf 31339370061863)) (lf 11732696719070832476190) (lf 119311441666201) (lf 141303419347153))))) (node (node (node (node (node (lf 141841429446674) (lf 9445818464107210014928) (lf 141841429446674) (lf 141841429446674)) (node (lf 10920724719606218129416) (lf 3244399) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 140200551866527) (lf 136903761928345)) (node (node (lf 117108257235091) (lf 210015244632158) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 138549740404776) (lf 15906218149) (lf 15906218149)) (lf 5839052867) (lf 122610245099727)) (node (node (lf 102814874558611) (lf 3227927) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782356) (lf 2080894) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 136904835899561)) (node (node (lf 10805805208) (lf 3195205) (lf 10805805208) (lf 10805805208)) (lf 34638576050203) (lf 6107586579) (lf 132507057823949))) (node (node (node (lf 147339658756124) (lf 135255098540210) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521225897) (lf 3375481) (lf 128105521225897) (lf 128105521225897)) (lf 5570601027) (lf 12765570287405265141786)) (node (node (lf 1252017190694215698) (lf 1153061708850118878) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 11879702695) (lf 117660227125306) (lf 11879702695) (lf 11879702695)) (lf 1477224663142154248) (lf 6778806307)) (node (node (lf 2214830101) (lf 3457315) (lf 2214830101) (lf 2214830101)) (lf 12819308711) (lf 15906513101) (lf 13355938164705535475786)) (node (node (lf 12013854883) (lf 3342673) (lf 12013854883) (lf 12013854883)) (lf 102816351084699) (lf 51132995510293) (lf 62129856929839))) (node (node (node (lf 3422724115) (lf 136905775456473) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 3359103) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 1810525)) (node (node (lf 10330428900450345598996) (lf 3219847) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7583703081) (lf 136352864600136) (lf 7583703081) (lf 7583703081)) (lf 119311039013001) (lf 59930162274341)) (node (node (lf 14832607389) (lf 3195179) (lf 14832607389) (lf 14832607389)) (lf 1107989974287171734) (lf 14027448523) (lf 1062978719843958954)) (node (node (lf 99517145063587) (lf 3391835) (lf 99517145063587) (lf 99517145063587)) (lf 4094074925) (lf 990910679573217428) (lf 132507192090799))) (node (node (node (lf 14161240211) (lf 208915598770236) (lf 14161240211) (lf 14161240211)) (node (lf 7315234859) (lf 128653061865496) (lf 7315234859) (lf 7315234859)) (lf 125908377182403) (lf 139103053717661)) (node (node (lf 7969822186296669536392) (lf 3195149) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11289668610479358230546) (lf 131955757547606) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 113813212455107) (lf 1062977070778040484)) (node (node (lf 12819112095) (lf 3391803) (lf 12819112095) (lf 12819112095)) (lf 12416524441) (lf 132505178595533) (lf 68727060930605)) (node (node (lf 3154452519) (lf 3359079) (lf 3154452519) (lf 3154452519)) (lf 1135011022429913244) (lf 122609976533143) (lf 13577312605488510795824)))) (node (node (node (node (lf 13020446866) (lf 9445818464106941382832) (lf 13020446866) (lf 13020446866)) (node (lf 128104447402149) (lf 3375473) (lf 128104447402149) (lf 128104447402149)) (lf 4228358193) (lf 1117012018962432152)) (node (node (lf 99516339658901) (lf 1720444884026638398) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 116560312827956) (lf 3288719403) (lf 3288719403)) (lf 118210990497987) (lf 140202699612319)) (node (node (lf 120407194820755) (lf 3490073) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973740197) (lf 138553766936676) (lf 101716973740197) (lf 101716973740197)) (lf 5436448837) (lf 132506789159081)) (node (node (lf 3422855203) (lf 3211591) (lf 3422855203) (lf 3422855203)) (lf 11584834534455803985946) (lf 14295916739) (lf 139104127590605))) (node (node (node (lf 13691617436) (lf 17114783959) (lf 13691617436) (lf 13691617436)) (node (lf 8560118005452542083208) (lf 3473785) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644359235) (lf 121510733439179)) (node (node (lf 118207768879251) (lf 1148553160883421374) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 128655343566906) (lf 12819226795) (lf 12819226795)) (lf 128106595147973) (lf 7181459523)) (node (node (lf 6241361941) (lf 3309861) (lf 6241361941) (lf 6241361941)) (lf 16577405095) (lf 8707854109071898132676) (lf 13355938164155175485482)) (node (node (lf 8338730055520019054755) (lf 3391829) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 846779546229620890) (lf 12544200348022960848916) (lf 69826572574799))) (node (node (node (lf 5570224147) (lf 141303956185273) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 3473791) (lf 129204361715875) (lf 129204361715875)) (lf 46734412161093) (lf 68725718605901)) (node (node (lf 84122774184073) (lf 3293443) (lf 84122774184073) (lf 84122774184073)) (node (lf 132503030849705) (lf 119860995244116) (lf 132503030849705) (lf 132503030849705)) (lf 8560226109437932765320) (lf 13134568224772871192612)) (node (node (lf 2214846487) (lf 3457325) (lf 2214846487) (lf 2214846487)) (lf 3825639449) (lf 13893198023) (lf 68727060930667)) (node (node (lf 125906229436579) (lf 3195229) (lf 125906229436579) (lf 125906229436579)) (lf 8389107741) (lf 1761367) (lf 140203773485231))) (node (node (node (lf 46730922074131) (lf 1711436585126035516) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 139648178307096) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 1135028616763637916)) (node (node (lf 32437673631771) (lf 3326221) (lf 32437673631771) (lf 32437673631771)) (node (lf 12148170899) (lf 1785946) (lf 12148170899) (lf 12148170899)) (lf 129206375243971) (lf 7449894983)) (node (node (lf 14966579355) (lf 3309887) (lf 14966579355) (lf 14966579355)) (lf 136901614280873) (lf 131955422773452) (lf 110016824881924623630434348)) (node (node (lf 11342766243) (lf 3506535) (lf 11342766243) (lf 11342766243)) (lf 4228341807) (lf 9076770979996205891734) (lf 132507192107217)))) (node (node (node (node (lf 145140367032329) (lf 679987) (lf 145140367032329) (lf 145140367032329)) (node (lf 128105521160359) (lf 3482023) (lf 128105521160359) (lf 128105521160359)) (lf 1441185969646010416) (lf 52233044189211)) (node (node (lf 810733705035423890) (lf 141304358953151) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 3154468903) (lf 125356405981236) (lf 3154468903) (lf 3154468903)) (lf 117661167575234) (lf 1004422578034032798)) (node (node (lf 981871590655615122) (lf 3244315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103915996881045) (lf 138554169589866) (lf 103915996881045) (lf 103915996881045)) (lf 7315497029) (lf 1080992018976014504)) (node (node (lf 3422904355) (lf 3457353) (lf 3422904355) (lf 3422904355)) (lf 105016045559979) (lf 14430134419) (lf 8855504637150434525356))) (node (node (node (lf 148439304618014) (lf 3080313) (lf 148439304618014) (lf 148439304618014)) (node (lf 58827831877675) (lf 3219847) (lf 58827831877675) (lf 58827831877675)) (lf 14161584323) (lf 122610245066907)) (node (node (lf 10671546515) (lf 141304224751857) (lf 10671546515) (lf 10671546515)) (node (lf 16040583343) (lf 139650460008506) (lf 16040583343) (lf 16040583343)) (lf 128107668906183) (lf 15369789603)) (node (node (lf 10537361557) (lf 3309863) (lf 10537361557) (lf 10537361557)) (lf 12819161239) (lf 6376005711) (lf 130307900137643)) (node (node (lf 55528894275619) (lf 3539285) (lf 55528894275619) (lf 55528894275619)) (lf 4094124077) (lf 121510330785941) (lf 7449960495))) (node (node (node (lf 10134659219) (lf 1153058410315186360) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 98966247473176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11953868503918762827842) (lf 12839352759550854397980)) (node (node (lf 119307280507017) (lf 3449251) (lf 119307280507017) (lf 119307280507017)) (node (lf 131953275027624) (lf 131955623329876) (lf 131953275027624) (lf 131953275027624)) (lf 1663051) (lf 128108474425509)) (node (node (lf 4228112411) (lf 3227955) (lf 4228112411) (lf 4228112411)) (lf 66524279119897) (lf 16040714439) (lf 59930565189709)) (node (node (lf 125906229502117) (lf 3318163) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665309) (lf 1540278906820018198) (lf 1144046262788145326))) (node (node (node (lf 46731190542357) (lf 139104127525053) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 116559507521576) (lf 11879686315) (lf 11879686315)) (lf 1026937276964839618) (lf 69825364451415)) (node (node (lf 50029859659795) (lf 3260687) (lf 50029859659795) (lf 50029859659795)) (node (lf 12550824099) (lf 136354072559706) (lf 12550824099) (lf 12550824099)) (lf 129207314800843) (lf 196819964149798)) (node (node (lf 8191210140627843104918) (lf 3440961) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1531963) (lf 5839167571) (lf 132507057873101)) (node (node (lf 1384489) (lf 3441003) (lf 1384489) (lf 1384489)) (lf 8523341855) (lf 136903762043093) (lf 141303419363537)))) (node (node (node (node (lf 13423149193) (lf 2023603) (lf 13423149193) (lf 13423149193)) (node (lf 128104984289445) (lf 3473779) (lf 128104984289445) (lf 128104984289445)) (lf 1441184869865881632) (lf 12765570287955625001034)) (node (node (lf 954862087519273109) (lf 140204310388959) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 7449468967) (lf 138550545711156) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 1859683)) (node (node (lf 1286173) (lf 3490079) (lf 1286173) (lf 1286173)) (node (lf 846776247694688404) (lf 139654083887216) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738507) (lf 61030211084363)) (node (node (lf 11476967587) (lf 3244363) (lf 11476967587) (lf 11476967587)) (lf 103916399583387) (lf 1744981) (lf 1957999))) (node (node (node (lf 13825851550) (lf 25233924152) (lf 13825851550) (lf 13825851550)) (node (lf 10994736874783114616866) (lf 3441021) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235342531) (lf 999920078253867162)) (node (node (lf 963857191877664914) (lf 141304157634800) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 7583703087) (lf 1638472) (lf 7583703087) (lf 7583703087)) (lf 128107668906181) (lf 1876069)) (node (node (lf 12684894365) (lf 3424553) (lf 12684894365) (lf 12684894365)) (lf 855785096216887446) (lf 7449731147) (lf 129207851638955)) (node (node (lf 55528894341157) (lf 3473751) (lf 55528894341157) (lf 55528894341157)) (lf 33539064504349) (lf 119311307415701) (lf 8523735087))) (node (node (node (lf 10403111059) (lf 1153058409375531192) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 117657945423896) (lf 1417261) (lf 1417261)) (lf 117111478853827) (lf 121510733455517)) (node (node (lf 119309428007061) (lf 3383707) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 119861129461846) (lf 3557187619) (lf 3557187619)) (lf 58829979607107) (lf 130307766132901)) (node (node (lf 6375858207) (lf 3473717) (lf 6375858207) (lf 6375858207)) (lf 66524279021593) (lf 62127843418185) (lf 68727060930661)) (node (node (lf 1026919682631049378) (lf 3391845) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 139100905971885) (lf 135804653084887) (lf 62129856946225))) (node (node (node (lf 10182981046451145187346) (lf 139104060407996) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11879686309) (lf 125355600674856) (lf 11879686309) (lf 11879686309)) (lf 4899528771) (lf 69825364418639)) (node (node (lf 10404368998033204142098) (lf 3178773) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834789) (lf 1917034) (lf 33538661834789) (lf 33538661834789)) (lf 1053962173398221003) (lf 136905372803301)) (node (node (lf 2214830105) (lf 3391811) (lf 2214830105) (lf 2214830105)) (lf 33539064487979) (lf 6107619411) (lf 130307900350637)) (node (node (lf 26940786647049) (lf 3309933) (lf 26940786647049) (lf 26940786647049)) (lf 12819325103) (lf 136903762043033) (lf 141303419347121))))))
set_option maxRecDepth 524288 in
private def p2441063 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x354e1ab883a9aa30b844614d4f8aee01e46a6cc210d912d7622384ce9187230c5ae49b991be26e46a5c4850ba535263aa88649a8f20dc03c8d459462308c2d54d43879621a26a0c079060d34fe351875508a634f63648d3b966e278269cc74f1a6f2194685cd0b147534d622986c913c616a2627c593189d34ce11b823b0c42187c07a80fb1a63137c26d8b569a5f3054365488d87e622324cdca3513350f9e21a851d08ed0f961f3802907c934b60ce832d063934ae2c6863e9a5321f443d8667191d349e29385230dc934965d184fa9a4714a42384d21957e347e2fd8ae09a3b14a423b4d1b8026033268cc5930c8a18f42f9805f0cc60452258c5ed096217ca5b5c66316d5345e41085c8987317e461c4d1588c21ba2689c351107534465cb88369a1f07bc1a24d0d904a0d0a4d7c5ad135e342e46a8d09945220da683cc81106d265e50b89969a0b0744681c2e906393406517883699ff1d2c3724cfd983628a267dc285005d33e61b8885899ef0dc442b499993321bd267ac1e3068933ce4328cf1981628e2677c5ff10b530c63d48c3099db1f0c5d74ceb947a24f2674cbe90ba5339e51689bc99cb2df42e94ce3949226e2670c82d10ad337e163820699bb2f544ee4cdb83c61bea66cc81b03aa1c0c3734cd78d52335624286f499a71acc4134cd183aa1c0c35987730dcd325629b8c94999f276447dc03711a623ea666c3c10719332e41187429993044c3224cc7902e16b2662c36510b5330e21984949983044c1d84cbf8f0e00ba49fca2d127d32f660589dc99771ef44434cb982ea0acc2064cb798422f4265ac46d0dc9323e3c58c8e99672cd44ae4cb185e20eaa4ccc99913dd32be59a89b0995b1ea4655c6a10de932a635086f8994f1a84652c7a90ded328e1788403075532864448c9f969e291a64ec2b3007d2dbe5b78a4699370d9442c4c9992b625d264bc8db146220ea64ac539110d256e51e895a9927309c4434c91947a277a647c78d005d3236518890f93b6243a645c82b179132265f38888990f1c2c42a4c858f661bf2641c4690b85320646b8a2a922728d44894c7f945628b44bb4c7d8f52222263dc8d7145620e263cc711183131de17583aa98eb00dc07f88f3122b28dc48a4c738ebe2f3a638cc6312b131be27c864298db1ea44434c6b907631a6606888a98cf174c2a1888698cb1ebc4434c6391be291c4454c6187b20eaa62fc2f1068531761e5830c98b7291c46f8a0f0fc531663548c57945e2e4437b4c5588de00ba629c5770b59314641682e906ca0d0a4a0c3bb10d1236646c8940989f1a1c626c4f70c89312e23185c298931e440174c47907a21a4622ca29188728f451d4c4191aa28ec4344c3f9816256261ec5f710b530ee2fb8858974b2e945234c398b1617ba61bc5fb10a930d646a89e897e72fcc1014c3397b60c12618c8df148e2222617c4f90c89258e46e8962985b1f2c01f4c2b935e2354614ca291075309e606883a984b0ba41b083449847236c4da4c218b5a278e4f18a171365307e4da8c1d93b6258260dca3d135d30661b7885a982f1b3460acb8112bd304e3de888898231ea4607c83f111230365138c0b9492291a604c83f180f1bd4602cbd5144d300e5158a2d1425300634485f297ff120c37a4bfd8d421b325fdc997142e28ba5fcca2512692fde1c5896591be25925fac8df144e20f25f9c94111b228bc41e4bf19462266625288db13312fbe3bd887a97db180442a4beb8912174c2a286f497d326f45f3ca2d14992646512899097cb1aa440c4be38afe19d45f0c4890ba52f7e23d86f497bb162c2fa85ee97b720f45cacb9512b52f66174882d06ca0d125ebc2dd07820c125eaca4913cd2f4e294802e97a3114c3664bcf8d421b2a5e6c1470cde147c2968746979715e440c4ba38a3e2e8a5e4c58b0bee17b25e3c28f04792f164cd8a3513092f0e37486e70a561e240174bc18dd21b9c2958470977f155c5d84bbd84a61d225ddc6a30e9a1ca25dcc1b1063d2ede35187550e4d2ed6351875516861c9c5d9ca3913e729244f94bb1856e00fa5d7c829116a229a5d6c6a30e5d2eae290827d005d2ea60f181ae974f09341d84ba5949224ea5d1c52110f12e86412839d0c7d2e7e12183ac973b101c202803e97371adc4134b998f9222cc4534b9793be2e5651e8a289727298c03c8a949723285c4f64b8f80d616aa5c6c1b10dd52e2e41784070d2622ba5c4c14707552e1e1d581750c7d2e16089863e97071b245c0c8d913c52dfe5318607157d2df65b789b896f721ec449882696f30eac40f88a896ef1a3c5bac68d007d2dce40d874096e323544d785aa96df237c4d64b6d8dd61b9438381d896ab001c0df8b5496d719840174b6987ba2d225b3c7430e920a245b2c521005d2d8e41488b111552d8647988c7804e231c4734b5f8f421bda5aec8c1000d2d6e35c84f90e8d2d6603d8b57800e2d5601388c1146a23925a9c0370ac22d2e5a588f096a326e45a7c8df144e20da5a6c99b169728d44d14b498f061e040174b4789ee1a3431e4b458ebe2d0e1e58866968320e45814b3f88a62afa59ec48d09e6111259dc007006e231451b88f2967323cc01b4b3790ca2cd646b8a3e9667206441c8a191492289a598c439086a1d02597c36701d12cb605a85ee9657024c2e44b2983aa1ba2593c137005d) (ReplayFast.packedGroup 6 0x3c464158f109e0b3c1437a4f138e0e215a70ec75f1e05279e70e89e69e231c446fb4f0f8e22216a786ccd315a93c2e27a84449e131aa456a4f078afe2b3a782c8130bad3c0e3f18f0190ce3bfe6218a109dfb11ac3724efb87620ea409c8b66997f1dec3a147958f1232fa3c9c793005a1e52702c0671c09263651a898c9df31b2c36886a508ad3bde70f86f693d728b44f586f69deb00ac01487969de7163432e887d1a563bc631e8289179304e45d1802e868f05c40ba8bc8867f0d1c40f833e9ddf121441b8dd90bb13bb6340888a9dd7205471c8888991332244f54ee994fa2c045838aab058e0fcc20b4ee7819229f40098abe9bab0bc441383a9075e10046ea4ee588022efa771c2b104ad3b863338665005d3b7e29a85d29dbb00ac01683e29db705d42064ed99072301437c4ed7863a0c6476ac14301313b4e1dd8aae9da3149c2b64d358d4234d26dec70d1b793b3e50d88189d9b0724373499980262662765c7cb1d93102c01f4eab9d563b1e3e5840511513b163868ec386d2215a760c8b510563b0475e8b991d4d3b063e58ebf881222a275ec6931d771a4401f4eb98af23732643c82b0bf6321a75bc6ff0dd93ad609c802e9d670a041f14eb1881200fa757c34d1d412f2e2c585f70b8d2e0e2298b8317953ab620188a89d5700fc5ce869311553a860de8ea11c053aa60b885f29d4f00fc349840b11553a9631f8641088213f2751c1390c8530d62428819186a1bd2478ca3511e12e0e5c18a1e9d4330541824e9f886a13f274ec6f519ba1b2274dc143191d37a640c8de90ba53a6645f88a6940728d45014e97806e029c47b8a091211277e51e89de9d2b0b741824e938b52278c3664e9183622f3a747c7630d953a164588e849d1b20a445a88549d171d2c4324e8983c61be2743c2c70fd5236e4a0807911b6290a742c829114d3a0e31788269d030bc41a44e7f8ebe114c73ec8651cf732bc2d449b1945a26c24f0ca2d13c12436516890c9c7338e45274e798e7e19124caca2d1329301e41b86a1180d39de005805f1b5939d639f83b09ce70bd408a4e718d421d7c6aa4e6f85e2209a736c79f0e8539ae1f688889cd32e444df4bf597ea279a733cc0d110d25e650a897897cf20644438be7143939964458e65149934de3af8d369ccb28b44f58cac9cc72cdc4a04e6187da0d0272fc2eb19a5397636b88269cb7111c67e4e5983421baa72bc333104d395616387e89ca7293c3f48a15942e285267ec83719fa16a2728c82f0bd1393e3808cb4983b162c2f449b5936a30741834e4d87e62222479c82f114d239e01b88f3146e0b1447380269c9712146554e498e9a36ba723c7a9090a391667488868b3b0024006859c91eb23d401b4e439062229a720c831115538fe6038836937b28b44de8d4a9c7b121471dc5d3137e38e650b89ed0de938de3c28daa9c6b0ba44134e338e9e2192718c00b022636b2717c831115d38b6418882697672ecc3944e2b88be1c4a714c82509f22d6c1d386449c4f1d7c3644e25905e17b2711c34d060d33ae6758a3a9c430f0443448d591aa28ec6a14c3b905630ea515c8390ebe28aa70fcbd51471291e5238e1d9492283a70dccf110d1386667888869c2f28ac41c4e158ce6384e3d48dfe9c230dac07449df93be2f3a707c7a10d521bd25dec6bb1779383607686209c170bc41d44dc788f6371a703c06b1c0d3826046831e987302d461c4e07888e1722702cdeb104d380e0de8bce9c0317fc67c4dff993e221a6fecc9f1b89235e4f588d71bf729344434df98e961b226fbc5fb10b537d603c8308986b30d450d4df38dee37c65268def945a27aa6a2cd45107937b605a80e894330ed41c648df91be286440c4deb8012002c35e4de9937628f450d4de78aee121422985d316fa16a26f2c4030761378e1f6888a9bc30ecc43448db91b626d46dd4ce599ca36ea6efc1bd17f9377616382049bb70d7c41e4c9b905a326a6eccce3144d375e6158dba9bab019c08b4dd38baa325e64b89c09ba3038c19480ea9b9f0b1c3f14dcd88a616a26e5c5770b5137260d188269b8f1e7c37a4dc58f46221a6e1c79f114d37061b483449b7f34445e84dbd86de215a6ddc5770b5536e668886ca9b6f20fc5cb86ca9b6b15dc5994db39076289c46f8a471b631ecc4434daf8d461b2a6d6c4fd0c8936ae459887a980320bc6004da9916621e26d3cbdb061936961ae883c9b4735542298c209b431af44134d9f94a625ee20c88dd91ba25ea6cec4851b371ecc37a4d99966a35ea6cbc1f90fc52cd659a89e09b030d946c04d95890a1be26c9c7b30ded36463cf86f69b1f11443644d8d8b02230a6c5c6730c7936263a5864710fd361e174831e9b0b1d2c43f4d8380d6340a6c0c2e9063135fe351875708aa1b226bec4850bad35ee3aa88669af320a44134d77916e21e26bac8b110f135ce3518d718e9a1b226b7c17f00ea031a5b0c0071266231651b88c4929b2d8401b48d3929a138446989a09adb09bc134841e926b01bc06448cb806e23d4465893503d535ae39787290a1a13826b4c075060d314e03c8c529acf1bdc5a7cb4f13cd359641985f29ac7078c37b4d6186a20b741da83049abf06c43a58bce91cb23940134d5d87960d446234d5b876635666858868966f311441d4a2b966e28aa6abc57700f216aa6aac4530d91)) (q (ReplayFast.packedGroup 6 0x1dec24286eb08da2b2a821cfe920862a1464f8fc4a08b180c26550439fd23f145268c81208340b4581503f8b1e119c222503d86aa221c409883b144e338c37785d2a07725f4684501fa03e2bf281cc6a9161140de3d98b089fdb3fb481650358d962ce43ab88c6a0670fec818c3f9129940be4118342a05b0d5441c502b93b62e54689501f9fd2407a814c82d2031409e4168605203140960508342a04703ec5ab4905918a24140535021920223a280fcb0714fa31c454a500185ba400453e501d91be289c689501b88b2001c4c55009885e16ac2d48073093e143c804501986d6216280bc2dd20031a84800501585ba25f2809c829115540464ab89f31a661ca2807cff501f940361b58856a0171d644ce500988b2261435688c2a00f0bcc0fa500592fa292a801c74b10f1400640c896313b53ffe22a85a89ff70b747fd4ffd9192267a7fdc83b1fee28a27fccff110713fde350897c98e30fcc63889da9feb245459c4ff38afe17527f8c35b06a229c27f7c83b1fdb289c7f5cc0b1f89276e1da89da9fd32c1c577867715c13f9e12287449fcb152c2aa84d29fc7003c21f85ee9fc30eec20b4fdf84a63bea7eec4bb097e202a7edc35f0026081a7ecc795005e3f5e23786ea9fab0ac415a81ae9fa7094c7af87429fa33d7c3a04fcf807a15447e6c749135609527e5c5550aa211127e4c54b0ae13f1e2aa849a9b271aa46c94fc587e6222a7ddcfbb1f872c643aa8b109f832c6458f8fbf8f421c9a7dec16f02293eee58c8fb716213ee635087550d913ede35186c89f373e6c589875516153e663598a1d1f313ed62ac869b1f6700e43eb4fb18ab21f5c7d7c0390d393eb635d869985da209a34ac69900761a527d5c7f30ff61d027d4c58f1f4f1ae44134fa582e602fa7d1c45f09993e863d08afe9f3f0bb441381a306313e7618d832105da076a7cdc74f0ebe2c227ccc58d0d66119c27c85cb0e8226ac321877d164d3e5e00681ab09f61d227cac6b91f271aec0074ecf9d9e2aaa7c8cf8f0cde170a7c7c5c9028a170a7c6c2ef0b22209a50ec65b14393e0605d83429d9f219c1e08a94949309dc3a14a3d886a118c5114a1780120bbc50b4a379c4221943af8a96946b0f043af8a1f145b32cc4334a2580560452511c74113561e72510c6eb1353067c4d44a1f837a2f5a50ec62b0cbe26ac0174a17811a282618e831b050a076a4fec58d09f213c431584730b85276e16e834d037a0c124ebc2f3139f0bd400749cb8d66163423389c789f211124e2c60113831c1442d49ab8e8209f43a449a984f207624cec1bb179d25c61528f80804f25c4013400792e2001a49cc971127100de4eb8036919f275c46748eb941223aa468ca0911a1233650488cc9237289448d48f7944a23da464ca25119124b6512892c920f28944834901944a2402471ca2511c50b9e51b82e6930728dc4fe4981946e273a4bfca371339251e51b8946925728dc4954945946a2512498ca351261247e516891e92fb28f476748fd947a23f24b5ca3d138d259e51e896692af29244e242a392fa0a8a02ac97d00a925564be896a922325f448848f993b623e20b0c9db02c104ce4ed813292a3276c4e5494f93b62702218ca17086109d650b82748337285c0cd481994462062493ca211031247e50e8818923b287c40c45899356162248dc9a90b1110c64c0843091fb25fc21848f9930610c2173c95505cd23de4ab82e6854725441514275929e09d20cdc9270335058648f816091df24740b04133923604ca02ac8fd00a900de47c803691d723dc01b402791de009a474c8e9004d23464758026800f234400348cf919e001a466c8cd000d2326464800697071a8c5c14e9d8d423a72702c0651c0939de2cd8e769c63166c7184f8b8d423b627b2c6b31ec935be1a78d6e9a5b0bcc6964f898f42335a642c6a919093cd61b98f3498c30bac6304f878e0a3c8279cc2791e710d1e4158346978f09845e34e9f8a3a3a7a7c2c70710b53e0e0e381d104ad230635086ab0d5a001c0e188c1146a24a27c0c27705a93dfe0a386711efb00b41f54f7b89ee18f27bcc3ed19412f965238888943728f450d8be49eef13dc3a04f758ab2152c4074f73901215344084f71893e1f827b7c4f70ab527e650b89f8947728ec41d4f6d803203aa7b5c7370c852576516895c93eb28f44fa4f69905222a27b3c46b0dd93d963be87410a3a1b9251dca3b14513d8e0b783aa9ec315fc5664f5f8eee1de40174f5d969221ea7adc24b07513d66097886891e323c401b4f5784fa095a782c4851e093d563cf867311593d4e13883049ea304bc18348ed804e275c4764f4f8cee3d362bf85d29e97204c3644f498e961baa7a3c74f10cd3d1662189ba9e8711ec2f44f019e021f827a0cdc51e7f33c47194f3d8d422b4a462c8c5000d332e66583a8931328944c44987946e261a79dc059026e027279cc19f03bd069e0d381a507513cde41186b30d6e095c1d44f358032181c07449ed83c620dc5178a1713da329a799ccf110cd3cc61d98a3b947a28ec4334f2f8c0e216a796c27907513cae15683b090bb20ac38885fb10b92d2e5a580369e53094c1d445eb903a17aa793c673110d3c9617583a89e47111c3664f21905637da78fc82b10b53c7623086e49e37123c2f44f198d1222ba78bc2bb03c608a278ac593104d) (ReplayFast.packedGroup 6 0x22245268a53123e237434f90491dd143ce84f90ef0dce1dec3c290f19f422c02877c6b321a71ecc57f500d905a40324b0c34d076a0fcc16e895912c2256c4b28c0b184625d41c6838b1112222c20c841702b20a6c2a28121058223c459c88fb1242239448a89d9030203fc34180790b0636ec28a85ac92f729f41a68b03184e29f45838b0307e60d341da90a115fa0ddc444888b168225ec519878511ba3ba24bdc545076a20ec8698a3302a625ea876cb010f462bfa875c57b0afa2312874c4470dd1439e35986e6a1cb069412a50e38b2620ac2ff907e9cb7191c72d50e18aee2bb286fc9b51b75437664f888aa1b703b431f50d988a616a44098bd0a1af0a5414f8200a1a7184c86950d585360e4a869c83b1452256c85a896705ba21ec43c83b30c8e0e341c58ef321a315f40398d44a19f32044b450cd906641fa865c2dd076a3a82864ca4d1f89431e22986d0a18b114c2d850c383c6364a61bc82b186d43062fd84d4a17f20b41b586ff10ad42f650a89b2a1771aec1248742a17315dc2ea50b78aee247a85ac2dd077e42ce03d8306a163004c10250af8e52143439750ad8d661dfc37550a7802612a2851c6a30eae1ca2846c1bd0d42380c3df908ca06b1a8c3dd9034a14306f45ed8e94a0fb06f4368505b9fe231ea821d09516393bce14d8c749de321f443c8ef10c7d381e32e887d10f20a242c68ef31c0e1dec3c7802f0272050c32185cb1ff7154474f4ea3a14a0e32703c65d10fa21e4144858d1de6381c0a1802f1746190c02c8fbc9c0f0a242c6865d0b8e172c300852b08e600bc21a8ea295f72a547038b0514fa2bec581835517b62b4453e8aef18e22bf41aa8b0705ba3fec33d867d20860c1c1d98bef20f9410e577867d0cf62b4453e8c7115fa0d542bc82dd00e631ec5268839145225f48188aff20b61e7c44483f90d561ab459d50318cfa19ec83d86b1118a428459c4ffb95a22bbc53e8c7115fa0d542bc8b0705ba410c5688aef14fa3fec84d8355160e01ec2bc883b1452289c60d896b181616a4310861f1116221c07c85090a7e40c27fdca7d21360d5458383770c8e192432688c7205a289c5198ffb1816237433d867d21462ce457f90a187f240063dd88889ff72c1c1bb8a271466302c46e888b110e428c1fd83f915fe1ee459c4c7186aa15e47fd4afb9c0e2b44577857914fa2c1458382dd15f60ddc8508c7120022bf480c8a6300f2429c4ac896112b6237c61189750b56191c85190ab8d522bfa853c57905ba0c1c1d98bef15fe429c2d589ad21531aa446f50a785ba0c1c1df867d0cf6192430b82dd06120c1c0dc83b3118e2fbc59c8aff07f208e43dd8393111242964aa8a52a14721f443c83b30eea3ba2850c82b06960d4c42c85ff14c531c658282dd18e22bf480c8a6300f23f14526895d2085427e37f909d8f522c02821c30707662fbc8214c7198e229f280cc82b2031426e1aa83bd85ba0ef284cc309212f204c2d286cca12b1ea472649f1922227c282fc57b0afa230a80cc5ff2031381e57d905f160a29f45778afd152a381c8158b029c0f0b7453e8b0706ee17dc41588590696381c57f83f313b60ed4638895912b625946058975071a0e2c4448ee90c3a08d43cf877511be1a7c3a14e07869617dc16e8a7d037a162c3518e0714962c1c849c3f321231ecc444508f8b0e2322635c3f306b631aa846c6cd21172ce428b88c6a1131dbc0138a00965b20cc59650878bee20ac42a5085949636c2841c70b163d41be3d08dce9c0f32444ad86cd1c0e0c2282fd05f20de2c1c5828a7d15de2c0c54a905d06aa19ec33e907da0fa2bfa840c58b0bf241fe05a85eca0fb20e4514819b145d41ee35790798b0a25f20cdcb9105ba1aa44be85870b0a41dc37b87b711ea232411d81b3033541de0f381e5167541be8378b06a0eb0ed418350738bf2170a838c1b11ac141be82f8b0514fa2c0c54a905d06aa36ce6d98afea0db1ba4372828703b141ae693856ca0d30b1c20b5067816a0d0a1dec3bd20cb06e4182505f95f62c142fb882b10aa1bfc82f8673183a11ec5838b0120ba1ea457f86a90dea418e5c88a4f1c9941763bd905d20c33b8443c505f952a2c1c2fb882b10aa1bfc42c8fc514a623741a58377076a3ba282ec7910d6621ec142827b0dd61d0c3a384670aa63492828c99b11c9407e1d9888095f7407c57d8b05160e41447f4905d15d229e47f68a90a0bb3fa48288a9505ba417c2bf905d1605417e5678af70aee417641b8a29144e25f46718c0b0ba61bbc443505b8d661dec3a0887920b321ec5d19054a0a32c1c5708fe920a22a5416e90571fd241642bf9042a0b30b745678af30aee2f9a82bc6b30ef621e443d86e50a5241560a3866aa0a31c1437f9051159e2af457a85771c8d414e5f48886a0a31c1437f857f1602412e7238abe95f7407c57d904b1609413e46e8a52a0972c1c8258a94a09b1aa471e504b9fd20ddc16e8a7d15de2b842bf83f3076a0d344458a4d14a6257448f88dd1d2a1a7c77481b120931e14823c6ff0dcd410e5f38afea07b0b1c1a68416921324240534be78d521ecc5f34afba03e3fa457d8af9153e2c845758a87164a15fc16e8355107628a4513897d181640f257dca951fd20b748218b2315122bb457d83550afe20ec5148a2712b625f4671869f0ba635840d886a91632))) (q (q (ReplayFast.packedGroup 6 0x24940c0496187e60ef4444834d07823884433864b0e9625844ed8bd715fa06c437f9134877b0d341e082dd149a292c529895d1886259c46e90b51c420e3420c864b0ca6053488141ff869a0fcc1e082dd0b3e0ef4339917d18ea184c7f4882b0bee3074892847b1c4228fc522895d132a23744ed830717ae105c57e806b03fe1724223846d094a2afa1dec59f069a0fcc1e082dd11162934525895d18860c1c5eb83bd17ee01ac0d98613227144464bd819b1dd222ea87fc3c105ba0d4c8c0895912c62594522838d1c42056432590fe83330664888512585ba191c30b8bcb071a01ac892518992ba0c1a8a6c60713813ba653e82dd06ee22dc58083f3076a0d34774897712ea25cc4ae896718160ef474a838d0716222c60988890366056414d8b390f4645328c3c6e70dd61c142385185996638828c1c70b10b546061a98d40a2ff32cc183517d8b1616347f44e398f7a120c71c8cbaa2f711b42e451798b02174a8bbc2c30ece1f8a8bac57f12f945ce2ff8f1ea2e315dc2e9516f816e0d0a708c0b50bfe38428b6c74122d721c431e503d876a40f28b4c5490add459e7de8642a2cb18048865163979640c46955151a2a218f20cdc97b0336218445c50418ee61b920cdc19b149a32048208a7ca2c31bac846c9a90e8d40b634f86f698e3166c61cc2f5104d0df64198c3883370df45828a7d16063f14339819b14c631c48408fe898e329f416e8673160a40b4514896718e136162af87510fc1066e3398d8515de19f433d8b0306aa20e45148a2f0336423457f515f85e6457635d8826a11b0d5441c8a2912b635a484d896719220b741f9888918221e7c8468b0115fa1e148778743076a08d41c54d8581822c0c2c6865d0c7a18fc81885c70b96111c21a8d53145228bc64889971b0a2bf42368abf0c1e004c252847b106617cc05d915b801e42861798b9a9b0b0d54850907d076636128acc6210a16189a8abc7b3162d455600984a4a2a740c4321515182de190a492c8eb1249450605080c8a1fb135c3a050d583e60d02818c13700b2025a638c65d1a5603b41f98a18877f0b741df437d960a2c0c7e28ad114fa0b748a88aef0cf619f46388afd228243f4816837d1452192430b8967118e44ec59c90d51111343641980b51a1a43321bec57914fa0d5416e902d21a228a460d895b12d625f42d4869f2062111c57f877b0dd606c44d48e950e8e1d0c26b879f0c4a0df4444515194fa0d545688613228240b4514895b12ce0fcc4448c13076a3bce16e8307071a0e2c03981591de53d463bd887e877f0efc7a8514f8a32231a8a6c947047d452e21d854f092945260d98308a28f0d5c6a980791452256c83a51458ef61baa6b4c2dd077e35a28a1c593219945061aa883b172a42d287ec35521f944fe5178b910df525ee4bd8a94a27b0f0c4338267071544ee1fd83f9167144de0458148a203146c2b650fb83761dac5e74feb9452310c4a0497b960e25ec53e4a1f9fd628e24bdc34d14fa43ec16e897b07822bbc1f98a1f12b2258c4b28c0b148a0e3444586171c41287e1f9913722022b4416e83c11d2a0ef41838a1f036601ac57e91391472302c444888b213e421c7f4513995de0b741e083771d9e388428c86470ca223a45e58fe915c2222c2bf8a4d1496247c4b3838d01f61aac464510195de0b741e0864b1c4228fc51c895d18160c1c445807922023fa289bcaef16062cdc1e082dd1c4220e45148a2712ce302c1c68617111544d687786e6a267162c2e45131828203aa897c0b510660d0a896ccf1111544ae82884e2a1f743ec583404b82aa012c07f5129905a209a893c15b02a2032a87dd0fb0c2625ec53e83f3069a31d616e83c117ee28fc51c895d12ca302c183838d1112222c6098123008a1efc0ac8c7497ef0b741e08e2110ce14645fb9123024a04bc1c69125860e25744b451238cae23444e8512197b60c1a5fbc2dd17ed029e2ec85d3009e029a88fc75f179e447659a8866a237010c2c185d4a2331acc37551178f662c5288ac5f70c0a297a889c6a9123d4446392823ea21f11b4376508190664202886c46d0b85442e74a83bd221306cc5ab51078b06012c2ea510588ce170a881c2dd077a0c1c4688045123203fa87ecbdb213543ee583897b07e629f487e90fb069a0b741e0910311162934525895d19ce310c4b383071c420e3403c85a302aa298c2ea901915c1440e16e83c102b21a041c68ae112d2257418380792203406453150fb94fa184c880834d05ba0f043df90fb1111440653e8613069a0b741e090ff182643ee5268a4b12ba310c4b390b5077a38841c6865321f6244c47250ff85ba0f0447588f1123243fc71088670ca619544728bf7877a099c5fb8958a1ff0b7451f8a3912ba259487d838ca1fb29f416e83c116060d548508afd168228a45138c4312ce302c433838b11121d2c39082350f3e43bc3a18afea1f70b7485a830700e603fa87cc57d00e616aa87bcb911239319e33f8c66a1eb150c2e94ce98cfe33a465d497b92f62a524dec9bd149943ce03b80cca0ff1ea454d504990fa21ec3c88b6a9fdb20cc2fe907e95f71a9c35288c492f72bec1bb8b07160a29f44bd8ad10b1a19747038ef1160619cc7f6497b960e29f416e861306ee0fcc1da834d12f625844ed83071d2a2bf403c81b114c64064570857721e6) (ReplayFast.packedGroup 6 0x70a974c5410de9235646a8974a5cf0ab43a152e584a210141d8512d8c9619dc8968d4291231efc44852e38796105a970c257075d44260dc9108a1670f2485944818cfe12042e952df9116304c34152dd918a47f296dc3cb172926d603c89b51aad400e80186c8a5b30c1c4ae8a3f1a854b5e40d8854a5ab43ac59c52d38f7223c2968cc950ac100564c288e1002a01e422b52cf8ed241f4966c51510c94b2e02280fca5930ab412b519b87a2466a963c55f129937666ec85d6a58b1974961c58d0b954b06445862107da03b41d552bf8ca6219295ecef322454aee29f92b9884a138295bc81d114d4ad62f985f509294ace347863ca5631a7c4be4c5798ae20e2957c673115d4ab61ab8b94a55710740948416a553143c2888dcaa54f4a9420c812b024e36ea952c131025a36ea951c5fd0bd94a863cf888ea53f0e6c12a4e458cfe391294ec3bb10cd4a6e1e08a3aa533342c4335297837e0f1c182529584a21d0a949c57f16651b066218865183625f436085a8a5230d540de86a31b6d4a3e0de8db6a51b05d40b783aca51719cc85c5289a0be24a40e0528786d6216a942c6a50d4e230a8e0c1bd08a62f44184881323814a0e2ff928186e6216293fc2c7040149f61e5927b858e49e63d48f02945b28b41835277837a0b1c90f8977082d49d61a783b5248549ce07580e724e305940c1526f8eea1d027fbcd4b1fee26ea8b4c4d122d21352936c6f9014a41da935c16d0c8949a687c81bf036e01ec933c455089a2d5a932c8df1471498e3548e3aa4c31544321525f82d2060a6d7c1bf1b5d49763bf877d005d496e1b8925981260c6a3cdc02b00521e6a92bc5d724ab39a437c52538e161352928c43d0a92126a927c48709122cea926c3df07c200ba5e9c87b10f20f7c1f08bd299f721ec43c86e7028e33ea925c3db07ba3b84017852b10f14926703865d10fa21e41ed83dd0a5600ba91ec3b107520a1491e52478216190a922ca3f10cd490e2bb8079136a16b2920c433093548fe51f89e10d9148f609c83eaa47704ec1d75239903e0eac1d8827b07d548de1d5827b076148d651f8b44a4671f846018838a4630a5c0c9823ca45f31dc1d782af1ead48b60ea86e6a4570f2c1a681bd243d479634f882123ca1b22914c6a30f461b24913cdcf244b3244508491d8d4624748e1518d8ac246344d25223879e05fc20f522190ce21941e783cd0a2246ba90fc9e112ba4876365921b902a0c1290cc365105a2f641a08057080202fa90bc403075148562848456a4272474364521183aa483e3bf877d06320c74906c143005d482e35382df123d2d560db8b54a413102c05f520783c639828ffc3d11ee31dac4334d978d4e0b7c4be440f8ebe1a843d48d9711123dc437a89e91bde310c5098867081e1f8a7b8c7a91b2e22248ff88870d421d7c7b88a13142227846218bcf0d92219443392058a2a04c41379202a4030d941a04f718f52365c44385411ee222248ff815f0d421d7c3f088f1134648043648b81148221942888560a403150428785609b2f1ea4350875f149a292c52789e11bde310c50a8bcf0d92329c6cb886510ce09bc0c58515026223b44978b4303813dc63d486a10ebe48044438a4d149e278450a8f710d91480690087a90d421d7c5098a11141e27846218c0b179e1b244328867111209bc228813123fe480e46391fca4031ea4350875f0fc21f8c2af849f0d9227745c08c0b14822224432886723fe47f4098826b118d47fe3d4875f053a0a4c65389e793ce1f8a60fc3c10c960c1c60f85aaa3fb15048fdc15f167147e62c0847d0bad47de03682e1060d47d62e385c9028e31528f9c01909a12d7e3548b5e9f9b208c7e651f188d20ef28f7c67b197547a62bf91e8a3db17bc2aa8cc2a3d7155c66151e98cee352a8f3c67f1975479622385c2a3c71e1443c51e18cf6221a885d07b2215477e50d8c28a3bb15e431051db80ae025a8ecc06b2241416e82d8a3e972b01e46a98b95060d475e0c68263047d39163d784811c8947560c881c2a3a702846e9c5771ba531f65258c7ca3a325a4526838b0e4222228e7ca3912ae187a8e6c9551489472e6118926a3930afc20b4d41869e3502618c34d07e646946188972a38f0a241f14ccf895e10cc2394683999e1a0a8e2cdef19ce46828e1c1bd1c91470660f85aca37f121455c51bd934615828ddcd73197a371248ecb81123946e61fc91b78f622222624c78f189146d62298d72a367113c25151b18f4622228d7c561004e269a8d6c6270c3e03ec07a864916ad46ae1aa8c28a3531bbc4be51a78c9216a284acc0b212946961da9068a347276c57851a1890a467e37a88130ba5435617990d4a33b0f0c8cdc76710cd365e653875f1b2e2f3a102c295053e08128ccc27110cd465e3ae8866a207440c54a51958d5a079437b51938b86464621a918f8a3a11ca8c6c987118e3be60dd8ef8a31718fc89cd0310b9544d64eb8826a24b111c5fe51118dfe22ea68bc6010e0a11b468b86e8a207066c58350ff890a128a854c5771a953ba616e90a898eb15e42d44bf7846a03b41c8497b8d5e23224b0c47d22f1249623683bd8b1617d42e141ff8b1a19742e3419b85ba25ec0cd8a7d1dd22c141e0911107e60d340ff8ad1077a222c60988890f7e43fc4b08a3f147229144ae896511ba42d41c6841902b2)) (q (ReplayFast.packedGroup 6 0x526e1298742a9330ecc94c4c018b263002922c3cb245649127a5cc1b19223d2aa4bc1ef06810b261b288568527106420f82930591524e0049492a92b24c40f55493833a3b5a7a5cf4b0b5152461e68866a91f1a9c0c586ca96c32d840f5548d8d461d346dc548b8f7e222414e93309ee30f0c7b854898ed22532a43c1b1290b20dc4ef8a28a6ff4dfc41b54838b9a171c2c784729d1337bc74454818016025aa3fcdf1111d51f670d8888a8f721441a1547988aa33f2a3bc26d04e6107a135c26b059151d605d8068a8e70fdc445547185d24802a37c59328a151b63aa86a31af61b2ca35c3b303620c62a34c19d03b5519e3b188e4a8cb322437b5463949e2222a30ca4d19ce42e25f2c7a317ca373aa2fc82b104d517651f8b42a8b708cc118819d03bd516621d8494a8af1dd443c4b8d8e962e32a2ac12b083147168e28a4ca8a7330c2f75451906639baa27c1131a5528f62338a3ca89b222ca25c15b0ba951261e794478caa21a2a22c653089e16a2a21c0ed18ed239e15f88e6a8831d9c16287e2a00f0d0c803833e98bf100c62f543f8aee33f2a1ec6e50dd6088438d543b86b620f2a1cc6c108b150de0d283b0a86b16644135433a7561062a18c3cd0ece28eaa17c079061950b605286810ba950ae3b3886704d61f8a87ac54521e9319e6718c0b18cd2e162cd8b84a853073c18f542787ea1efc4444cdf80260d6466f5425949a292c4d88c430b52219467fc44719fd508e03c94219a8632be65792f4a83f192c63a541d8b2620cc41353f5a7ea28a2a0dc3cd082d506629b85450fc1505e27c863ca82b1a846aa5413858e107aa08c437104d503e3eb8742a81b1aa4394540b8f523282663c31d00ae3b5a5cac357172a01e46635409887e1252a03c43f093550161368416a8070d2410b8342a80320dc5cb86cca7ff05f420c4feb9fd620da9fec113075d4fee3aa86caa7f30b741e083069eb3256c62183d31eb20c3271ec57f1c794fde043860e9a7b1d7c69e4e7d8e9e39f29facc4327e7192c43253f18aee38f29f7c3b306194fb621c8476a7d7044c32153e9887211ca9f3cc9113754f9621c9388a7c715fc802932ca2930b7c8a453e1981631929efc74b10154f7604985c6a7b71b3440a8308a7b324dc0f553d78efa11943a0855708893b164168ec49e4b0f6479253d58e9a1c9a8c7cb31231d4d5e9ab8344a7a7002c04c53d184a61d1a9e4c31d0632050c9e453cf85d60c649e6c3d507ae00ba9e5c2ed0d6e0c7418c86e70dd2050c29593c9851200ba9e3c8af10361d0a8dbc293236d4f1643288690eca0f1447253c3903e0eac1d8814704f600ba936cbd519c6467c2e985d90f7a204c2c0858324d9467e5ea8ce3233d4f061b7837100354efe30593bd8036133a9dcc58b27714eee35b86eaa77317dc2e1508f8a5a051c01745858b0a423a9dbc2eb24b114fe4b5861f23ba222c29f8157008a048c15088eb11ea2ce448c88c915f603f4171897ca76b0f6c43d500f8c4e187c0ab8125201d4ece43e887907ba323a9d8cb4907c221f29d7c5cb0dc60c7a9d6c9e112ba486c3664d8f8ed2363a9d5c88918264c7c14a8b38a753009c500876ca74f1b0c90d53a590722e5c6b953a3811a025408b52618b1a498469553a180c63e929cfc825103a0d041a2939d82e202fa928c4d524a213429cdc05d01354e660a18096a72f1e8454c539591563e941a45393897e348a9c8c31d00ba3b5a8bcc42322f14e3e4188faca71b051c09d83aca4d349a46dd538b969e3e229c4c52b08e54e1e3d0904ca70b19dc44353838d4640ea9c0c603012d4dfe5148c9125fd4df628e84faa53f09ec94f537b85020b529bcc13902294dde13c8254a6eb114c67e53738cee399a9b8c78d10f54dbe09d8116a3f714dc8fd536d86360c7c1b781daa6d71a041fb888ea6d30f2c4374b5588aa11345aa5367853a4b729b1cbeb090e139447c535d8d424d7c9ae90d726c54d962eb85410ba94d765e7899d26b94d8e83b8b39040209b446350d783ce435c37b5361814a17540a980c6a6bf06ec9aec1b516ad4d6e33b8c6ca6b306dc16f8308a6af4c5c1a14c2180f230829aac0bd068546168c28bd6a6a722cc454535182d602fa8e0c6771b8930862298c2123814d3e1e381bf06194d362eb81e3269702841a453498c8e350a9a3c0a50cf242e29a2c48508a645529a1ca151b9d4cde0099336a68319444344f2b9e5607d299fc67d11154cf605e8348a5cf07d415a92e6a67315fc99c51c1837a470440a8bd0a677112c35286cc99eb028467a53398cee175264acc950ac54cde23f84a4a007191c80153359bde329a999c76922454cc635086f6a65f0fdc4a6532d8cee222a995c8b311554ca635593278d5a2322992c63d264715643a053218f9a1a34457531f82a2054c445531d85520b5298dc8af0fe622aa98cc8dd136d4c5e15981f49e631a7c37b83a91e6227a298ac7a126214c4e15a81f4a6230b1c1e58f02a61f105c433930d988625d2985c2e112f94c260b981f506914c1e1a08349016a0dd2982cd0714254c0614e9300a60706540c58304a6030a4420b51458d66451297fc6a10d914bf629a8562a5f70f6418f52f98c9621a297bc82f104d4bd62bc864b0b5541961e39064a5e710141d452f184d2105a977c7c3117d44ce2fc9132a5db09441d852eb925a) (q (ReplayFast.packedGroup 6 0x21dc2f85635811e0c6a2f8c31b011e323a2f5c5eb0be158ce3258624ac63200c3fd828aac5b58b431f562f8b1a34acb16c63d021658ae278802ea29f0f2c4bb8a3f149a4b8c20c8b431a8609b49d5812b229d529641087491356439267cccf7294a33e264cc41719320c12b14c36b06d2006ab13c82b0bee30727adc3db1eb5589638886012c470da442d562186c20ba49e4561f86ba299ab0ed39f2c3707bc00756099a525824b0b56198c021c2c746561790f621e4332924cac2b06bc18c961384f60962b08c0b102ed583e0e486e891af1ecc46b8d92ac1b071c18c560b90fa21e4b04c78b2499581e0e786eaac0b501446393aaac07293452589f5123e58061bf8728abff006c26655fd9a163d1a127c24f007d57ee13e887aabf31a5c4574bdb86a22f6c6b055f7904a072c1ef831eabeb1aa480e55f383de1c6a7ebd5f307be0f847eb55f3904a0c7caf485b7189221faaf8c3af02da045aaf7c3ff007d57b68488ae4abd719cc6d855e9904a025418f55e78faa22baaf2c8210dd611bc2da95e390fe57861ee95df87b600baaeec87d10f20f746244cbf904232faaedc4db12993f5e410802f18923f5aaecc03b1f65575e45995cf1a5257561ed8ee0aba70ec40b58348aba3162c57055cf91664ecaae6c7a115cd572e3518d7b0eaa2ecaa02c27328094bc613792f0ab93045c017816d07b6571e12383a8981b303472655c5915222ac15895c38ab200faae0c3a52ad956fe3e295bd8f8e00faaddc7c5007d56e6043949eab6f0ebc1d4936f82da4dbaadac1bf179e09cc1824ded86ce37b2ad9c7750e8956c632f865b005d56be412858f0b220c74ad6c1c7001d56ae049813f0282496441285c6a03b0b7480e559186c6024cac840ef91d203bc47a53fb8d464feaad4c3b10272045aad3c36720cd56961a791f6ab471ad435b800eab43493443d959f850e0c7aacec68f007d566e46288c705be4192accc8a927ae0d22acbc1d5245a1ba429593c8ab2b206c40e9564ab27309c9965591a4b20c74ac7c2852b1b051c1f4558b85120a1c190558996921d0aac3c599005e2dac276863cab0b0f741ed8399005e2dac2788640ab07154cac0c5930c8a300431e957f8276543aabec40507520ac44574f6382ea3d8aabdc6a1280155e64478df1266155de3d4947f194d55d632d8642aae71d1c3a082b104a955be3a0956f0e8955c63e18fd10e8a22a4ab7c6bb2adb0abc12a556b8cc2198cab4d24d1eb94ec69d88878aacf051418d556588da443437286e91f1e14b4ab1c287005d39a673485d881e7153c21d84fa80e3003427a825680ab231c462807101e60152ab0c0bb0691557e00580beaa1f05aca87555d83620a2aaadc74f153155560ba9554aab3042c1d75557892217a29f2c70f27c955560b6863eaaa70eec97c555188163ac2aa7c6a90e4d5536918894511c94b2e312861f02b24b2aaa5c08b00d155263e488a6aa8f30149985545846a0a2aaa1c2cd101955060f19330aa7f28fc4d88dcaaa7b05c40344225844a006a7b6c3731ed954ee2a39100aa7302ac0075537881e2a5aa9ad103151554ce02880fcaa6308d4394552f8bf6452aa96ce4d19e24a7270cce191a9154ae14283a8832f065c11f5529890a549e3d98e9caa4b1ecc54c552388663472a90c4532a3f121474e551d8a3e13f2a8dd26510c9546655681bd14e5545e322863d02760452a8ac0290ce1544e558875f1559544603c94beaa1f017c08a54eb915653ac453550d8d4234f29cbd3971535542e568864b15dd54262bd81b716b1541ea8286450c7a04ec2928670aa0b151c28d856eaa070f9c322863d027614a433850f7a1ee383aa80c1f1068153fe0c18185027a006407354fd82860faaa7dc369076206940fa54f9846a1d22a7bc9db19324692a79c40929e553d634887cd114d53ce3e788a8a9e30adc3ea54ef89a2134c2918476a9db0aa411854eb82e22efaa74c44709a13abe5718ae714f20f2c3af8eaea7cb006411853d7856a00fa914c0bd0bd9402640990089fc707dc9eb4f818e9a48a260fc579183d066e17d819a89cf1ae42734daf8eb236ba3e9c81b1fc51f4617a8f808cdb1f4401e87d28cd319a4015866ca35b15e48d65277869a49da9ebc8832205307e16e8c1e8337220c0cd44e789ce4f5a96dc35d25b548661789218a51f0d549474a3d887228f27cbc8231f2d4f5635193d4a1970d348655065869a41927e7c5591f9d366e3548d9a9fc720847f14f8190663e029e8c6bb27a148562129214a42f0bc490b419984ce066281fc6b5207d439615690e48db31b649f2529f83564a7a9bbc19f26ed539e268854909a928d61a68a34a6a3017c9a84911922226daa72c82d29c70dac8a654e188da172aa6fc0bb26ad537600481cf1dad536e4c18b38a9b310dc2c58470a9af0bdc41354d5905e534e2c58826a9a3306c6e554cf80da0c22982d3050fc153360098359040d532e22084faa99320c417884030681531e1748833016a0d8c1a254c58012025aa61c2e91dae331c0049356a98320bc78a54bf878228b2a5ec1ef045152ee04994b986da0c72a5bc361063152d61e08866a9671814a58c373295552be1788cd2a95b1bfca55c82d10b552a66218b42a94f15dc73f54a58c0e1c5aa51c19f03b552861ec887e97bf2f7c266549f8c06171aa4ec06b0641) (ReplayFast.packedGroup 6 0x519681c82f700120fb489481af03c651948f2d1e516495c1e34687c92d955c06321863d07321a342ac9700ae0b2c8ca008b10ae072c8c5448b11037a5002b80c03d2dfb21fcb7cc2d32d9322e440651e596462a245888fc3251e2a82894c319063e0d8c04c4d4f85ee47946a7858d2d921adc89456c985ee47946a7858d24c20e6443f810b074a100c22396f90ce61a1c2a893d12dfa1c4423496c9005d5bf6b7e8b04adff0dbcb0656fda0723e6ca938b0718da29344f08def0d922c245718f8915815bee1b78318aa4f3e6c58f8b1316162b9cb759526adf30bdc8f28d4f0b1a49841cc810b074a003431e84e908e600bc38896c9aa6e5b22b7bc40f15f95b2601e94a985ae0a2a6a7d1e5080600346a786b70e0a11c4b64851d0d0e4f4493b857529515bd66c986fb1586121457254a98ce61c14a54526395ce2c7c58996eb0f66498ab79cb1f11ae2c4aa54c3ed15c252a444596f1949a339cb77c5d3090a2afab75c485158952a65658b1f270e2c6293bc2f72251353e8f2840305ee00341f6844708ee0f9c23a802b005a148c9e884bf098612bc388866d2d9a19cc6a7882129522c14a50887f03c20ecc1cb81af03c649dcb7595772ddb235c58456eb96262c2c3d99578a4ef11d458f8a891622420c93b8aa0a95319cc43094a8a0731a8481c4d4f8d0e4f4417b8643074a0e646a79537834644a26a7c67305ee0024b75869f10fe54dc04c831f29522a7c58e8aeb162e2c3c56d8a6d0e9a353aa9bc8bb205152a658088bb2952326ca9b8aa0add70bdc19cc1af0672209aa54d4a91602292cb6fcc6d160d479617b91e50d6e1b84b6f926108da0e94b74d5f3035d5b7e20183ed2dbe15449e896d6adbf479420183ed2d9212bc25e96cd09ee5b5e5808b03106e289c6058b071f422222b66d3d10cda156ab64d6c70806003423896cf0a3a4f4433656c78d6e51ba8f2d6d724c20e941cc96df0c7200342748473021600bc25f84f710fe0bdc22387152d9a071414582bb04265b1c0d791e52d922a7a8f2c8371f3628a464891e515f95b9e41985e8adbf5b5c930839910fe042c1d2858d0806111c9e8863d0ce61c4c234802f2db20fb43398f9b2dbe1c540e2828b0576089c9e796c7106e5b865148a271922302c6368fbaadbf2c7c5898b0b0d46222c65e86c8adaf100c006844708ee0f9c23a802b005a4f4426196df10425b8431b96d72dcb22f443c56d785ee00f438a8b0103de0b54b7283af033e08a41a596d6adcb0fac1cb82f7038e5b8e0f781aeadc3100c1f3800d27a219b4b6556dfa7a218f432183a5073221fc33996d90e2a2c04b7081b115fa1a84a0096deadc32c0401e81ef1f360bdc0d7869f05aa08a41a58afd0d922e04517883f2dbf103c59156dd86320c7c1b68098adb71a8ca0056d9963a2c9458b91bb161d5b5e57e8aff274a2c0ab6acae315ce35cc57256d3ada613a4af156d38c820e6443f56d195222a7454d8a9927162a32b34cff1107228cc46e9668ad9f0034238851d0a46125c2ad54a99f3652a2b66c1c72d9a498423483a502164f3c017822705155b360e382f707ce540c3208821074a0c6410b81aead9718f42c6847708ea148c257855aad932c7458b8b0f06a24e92b63ca9d162a2c3458d8b2107961e8470e56c587ba00bab61c4bb0a4611c2b60c51122455afe0858143075d5af62968740ad7700bc2788fd0ad730bac3a187771ebe55669e69558ad6f05c40b583b0ad6b197c5e556b381d63e1400f4bf597ea4cc2b58c1e303de2a24aa3d54728755abe17c83b0a82f1664a0b56ad904217bc2f6855528115aae0f395098f6e1bda87bc6a921ed16c62298c91183635fc5e890f90b6254242d4537187be4dc297dc2eb25f5420e3a58b1107ce11dc3a085231632134c3a69082ad5316349308e9f0c8547668ec85caad4f19742c6904910f21dec6248139028649843218e9f0b955a964068807054a09dc38182d2966f0d4459b56a3807200ec3ea56a18e06565ab4fc2e511bd5a76411831cad3757442fc93dcad3317e4b4a80930b8e14a4770924d2d2f0744190496f92de0ff2b4ac0932265408e07a9022a0d30d6c834569382720462b48c8b32c115a3e0568374ad1b1d3c988568b81620dd2b44d1c30e9a489ab43c16f05e20ec47b1827b04ad5a16179800ead070ec41568348a6a71f2c9a956818872170ab3fc3c11e8d555e2fa9556acfb254c149567b83e20d22b3cc5c91f1e025ab3bcebd2ceb07c419f56738b96034c2e15671835a3d5a75dd6610d263aeab22c03f09265912b37c40b016e0d22b36c40b01620cfab35c07914593aee75d9660a67b102c99e566987961062b33c367003e038a8a0d14106915996154880cacc715640ba8bb0a1e705fc87956618176165c2f9565f925a23a2b2ec4f92ae554c6a9883a8acb70eec3a79659858e3c0ab2bc8bf115558de32390daa5fb1f2cb1b44a9894a4bf42545655807e10249eb88aeaca708c4117827f05a959463e688aeac9f0ba41b09500ac9b3b5cb25c0990052076a646c35f002620fc64680c897e70d7c0098bf2ac93073c18e564783ae4f2437556459d7a16542f95643880622bab20c2cf101558fe17782ed001d58f62bb8de8ac771d143a081ad04a94b4e3dd92d2a3674aa48d9504d8f6641326ecc5771bb220dab1ccec7115258de3e4803e8be3))))) (q (q (q (ReplayFast.packedGroup 6 0x5e6631e97978b32003a5cbcb971f715d1eba38fbb1116293464088392e055e564208826944b31a451283e72e8610341f3803f2f271a34bc8d7810c7958f6242963caf1f0fb42238d4eaf1b4de443f4a2598d22892bc5c1b104515e2602c96fc944b5e042048039007a0f9c3218a250c7a1a7425f83e70c86459c41985ef00be0cccbc3c00f2f0b10e4413578394824a727cdd039160620dc5148c911f355e062cc977f8b36003abbed039160e222c52689e11f3735c47cd95369ae32c3c58b8d7116395dee7cd8866aef317bc34e5777807200f4bae85e10d393f0e5928fc31f765dd659a929caee7103c58d5771ad9e5dbe64f97529f773eec592576d997a40e47f891e5107228a45138c9112b6302c44490372e225dae55a8a9f13b62a1a512c47508f2002c5125769897a148c23c57678a462032ba7c02b005a0fa28b3c4af086611d2634d74f18d2459cbaf95eeaecb0f2c54b5763909e21047cf5759879628eaba7cc6922ce5d7c01f82af193a5d6435b86e12e9d5d8641b8a29144e259c605888b156e3334550575f82ea05b4695575d865222ec42c574b9f365d2c587575b90ce2ab41e08a96aeb35d6435d974caeb300e48b3858d001a0024b5481152dfa00acba2d73508e5459e634800d22ce5d1435b86e1173a5d6401f811102ea190474f84f104a611c43a187010fad5d6617b82b32eaf09340d75755880e00faba2d16718d20f9cba281752bdd5d2e58b874d16395d0643f83990c855b1e59296c72e815d1632081112bdd5d06a1d8a88a2cf0034004974110421b5423b83e70056459c31e574198d25d14ba586e10e121c1438097411d3e5d3401f81752e9a00fc0b6863f103a2094aa887d70e8606940b883ed068a22f41a58879160e5d4c5268a531902237441f8b1b150a2acc59082c71fc15d4e84e8888aea32acc55292ad14b15d3615b82af0e855d06ba0974d02ea00fc64e82af2e9f0bcc0d7574d8c82041401f8c9d055e06bc412863cae9731a4006847707ce5d0c0158009022a1904aa886430b261a72ba4c3bb1e8d32f665e8b22ae8f27745c08c0b145e222c41c8b22ae8b003423a84710d6e1b84015851d2e835d04ba1c17502da1902ba0c009007e327408a82af0c8620940d7573fae6e5cf68818ab7155a103c55856fd826e0452634c03b18d200f4b7e840cae771c1cb9cd10315555cde8818ab4ae5f302c8484d9595da365456556fdadfa1634634803b00121a3431e926109d2045409b972f2e6b12fc2e35731961e5cc458e573385ba3332b98cd73162d5cbe2c6800d08e65ca635b82f31c595c4e5488a991f122a32b7ecc69007a00ec00696fd0d6e1b84b8984e909ee154c2a8918708e21c24380972908195b9e2c996e6ae5b2a1458a8b21058e1e843a78f02ae530fb4b8f887f249a0bccb0981af03c65ca2b95c0e701d204f404e572996025ca47fc8b02ae5328bc5198b9111ba2d7c54c8a81207a2abab93c6a90ded5c965748aa715ca57d4548572395ae15dc573572195ae2a6c6298a68ae3f20c474c571d8b263942b89cc69007a00ecb89840cae37235c56a5719954e15dc5525717897e12bc2f45715906e2c52b89d6fd0dc21adc634803d0076003400483ed0d1a367431e80ed022a20940158029026e04e443f918708e20c7c25784bd0e12156c3cf87cd04b206bc0f18b0516063fe45148967145e2e4437b88150d523b4c1c68aaeadfb31a401e803b001a002423b83e7005604546ce840caa6f1b2457e4d9d8d1a19026a7c6732e1131a617b8c6924c216341d28d4f0d6e1b8419c4d4f98d216346a782f7001a111cb7e870b08e600b428e85232e0e54dc6ce52778d9a5c3a6cec58d0c7a1a1c2ac867327a249841cc887f05ee49dc40d81a91b394f9e4f08def2e225c3a6ced0390e1a1c2c01e83ed05a620344278345063202849f3888b149a27846f7970f2e222b245758d9d162d5c4681c970aae1f2c245718ac12e1b12146cd570b8d9a3ee454c81bd15014f9e5658b2515da12147dd93e70bb15bf66349261073221fc1f6844708065bf4339855127a25c26b6790dd19795c0e58a8b0d1f722c82b7ecd4f18d249841cc840302161634006863d09d213dc2a9854708e61c3c017844710fe0fb445c880d04fe5b3c65e96fd2e0332f47f88ff91452289c6408c9118165c048488b16ae03222481b8fb9229e2a62b7ed3cf06965bd441f4cbd962a2c345909091197a3ee2b7aca272da7302c8488afead9f2c8c59288372d8f2e5c7dd5465a06e2222a31d0392e1240dca00911698d3353c0068c690e161bfc23a4c699a9e0bdc00683ed28ca1adc38086e10e0611c4016851d0a464f44b7e94630ce61564b6394a110fe0e5c0d781e3160e31a47fc96d2ad8f00f4b7c54639a9e5194b7e800d0e0211c428e93d10dc21adc17b83ed2d8e1904b6783a50f3e518c0d7566996462c94b348aa0a8c7078c583946317225bd2b7ec7010d1a1f24b6396cea8cb353c01e800d088e11dc1f38475005a148c9e8870f2e022084b8394650ab25bf40f094a12df15bf62ac803d2dfa19cc81c82f707da0e5c0d781e32df25284b658c69106e5b4e46b8b14ad975c0c5505465801a353c1f39707088e11dc015802d0a4611d4387970110424f4481c83ed2da61904b6583a507321e7ca3281b12e0a5c264448a4d13c2320436688371619) (ReplayFast.packedGroup 6 0x10340ba803d0d3a20cca0e83330bdd6086569981fa87e2c32c0ec9e51702308c517981b906e2b646e58ae8b01b0f9c68e800b18d216643225465a0725192c02cadb15d650fc590546590ca28fc51c89e118163eec3649464aebf1a34aa8518f9922310c4328d7098d304ec0b68114944b31a4512918f300a1b54ba6980d08ce5d7cc07d7eb301d6066419869cb0273d441ed83dd072e00bc28e8746b01b2894c0286d52e9a463c634981302ea5fa4c06981788c2003ac06d81302ea463c51298050daa5d34bec980cb02b4f3418f5805b00a5d7c8c79813302a5fa45128c69302e117c0075817a322598cc04581587fe463ac09d18f144a31a4c08d417301f2e1400758079142209ac02d18f144a31a41f3974327d66014c03980dab866022c05c70b0fad60263a0874510420e943215807856e2cc400758058c7a190441083a50e8d600e0aa894cafff13dc01f518f944a463c36a974d18d25ffc7e7cfcf300305d401f57ff944a463c36a974d18d2505cbfed7fb001e3dee2cd8f7b007d5fee0b697f1801e166c31f57c7afb25f1c238518fa31e31a451297f12ebe10346348a252fe25d7c8c7858d2ff32d1c01f57f78b1a18f431f91912f125cd28c7cc69144a5fc4baf858d007a0adcba68dfd1662463c40d800f097e12bc2e3978900ae34ac5ee84090d395fd65868b232ee75dcc59057f187ce5d0c6fe803f2f0218f47e7855927da00b4ab757c7805a55ca6fec2b71fce55ba512cc69144a37f4be384672f365aa2be3cc69144a37f436a97c70e0a5f649f597f0afe737c484857f185e220b4bcb882693cf0b1c3d0874f13cd5f1e6348a252f8e37f2bf7c8372fdb5cbc51357e7970a5efc31e57c788065e64be383ed07fe5f9c23097eb801e5fa601f855127d55f9e36a946f0ce65f96be697cfaf9e20dabf1c2f10b321194413832b279d4fae2cd93eaaf332e14bdf9798acff2acc58a8b21163659fc54e57e196322b2c58f938b15d9354e1778e0893332c545638a8515d229ac35487b3090a26625f8cb2315962a245508aed14de12146a9801317e15f76be68837145228bc5138c4312ce265c5c88c0b2fba5f7e84897d395862a0457297d314cd5f7655b8b19164a2b2c5508aed05ba0f0443386a9090a1bd4390838aaf8b5c8c2bb97c4ae8b2adcba28b24a09b15dc82657db95662c8c7f18a84afb3147421a8470afab2c945908b1d153e29b41ab8c10af6317b4bd896e6af231ea455857619452289c6218c0b11122adcba2cb19163e59fc5504dfdaf8e289436a8c692e8a103401e97811d3e5e446fe887f0c8604e408a82f5283a1a72a29cab3153a0b741c64dfdaf8e5d14206803d1d3e31a4bc082a9055e289437086d51bfa119c237800f2ec230e419586431a060424a295761811a022ca29c3e5051600ba6fed7910ce65f1cba2840d007a3a7c6349781144a1b841f68dfd105a20cc19586432f12340ca294dfdaf225f1cba2840d144a37f437f87072ec15f163a78ae4af872c645658b1f15da12142bb86a90f4238eabb0c2b32eee2f64b9c4dfdaf2219ccba283ed2faa37f4a29d7c321ba5f126fed7d52e8a5e443398c692f8e1034bc082a9056e00f4512978511722034bb09453162e2c945908dfd16395d8625f84af08c25ecc2f754538ce65f1c206803d1d3e5e0415482b30dc20fb4a2997d9016a0d1416d864301da5d8458157d9803a08a488197d7952a2acc1a897d6a8a70ca4a2983670e355f5ebe08a95107232048a754538c22514abeacc69144a1b54bc08e34afa712148aa57d185d2331c1a257cf944e302c4458b06af235f1cba2840d007a3a7c6349790af9b2c8c58a8ac715d242442428df11b355f2e557874f15615ea658c874f163d5d16ba297c72f515f2636a8e34af8f00ec74f974294330b7450c57c595b22acc58a8ae9153a0b742bb90058d52401484857c395ba2adc58c8aed15422c8c16e83510d5236d2be0d103156d451e16e9146ae8b289436a8c6910625e04413863f0c7a0194bdf4a25944a1634ba28c692d52044cbdf863d073221fc1d19786a8bf1634bc2945f2f1f22e44068712af0f100c2c6978f105a5e1ab84c3ed088e5c22bdfc435001d5d16512975f0b1a0fb4ba2887f2d5221e4bc4813903fe0454a8784bf109a01948c8863d0ce62274206803d05661a74419834506962c1c4458a4d19022d02a8cd51915155dc6bb88cbcaf7b2c3458a8b21158e54a657487552a515eee16e896519995ee6343803eae0729344f08c81106e5c0abd8c0bb2f5f124c0075745ae8a2894baf8c69081a5ebcbd8803d11761a7441997b50e261c5c2fb97b786d22162bdac833095e117c5ee97b38176003abd8ca252ebe5d1420682b705525ebc01e97850d3a203445c8bcb2f125aa2bd7ca250b1a00f474f863caf5b017c05f5291a2062abc5568ab5156629cc545875525215eaebc2880d109a22e2ba2ca252d5205b4ba297a98d1a3ac2bd3caaf155a2acc9d28ab0af470db418d5785897a148c2b65745944a5aa40b697890b1a18f428e84352e895d06401870f03ba0f941454a25944a0f9cbc28c692f461664ba057a595d21ecc9f856cb96222c6435196caaf470f9cbd0d77f0c865e6e089800eaf0b2894634979b05e220b4bd085992f095e8635e977f2f3f20b4737579d85a62032bcdc40307da111c6a783e7170a)) (q (ReplayFast.packedGroup 6 0x5c04370981508da1b54c3695b10cbe4e4c22388b9310e51bc00f83ed0802060c6e88bf12fbe092cc4457dfaf9a20dc5178a27132e302cbef5887807a5e14b325701944a14a423984bd30da5614ad8865d0b820ce422388b92cca621cb80588f85ee0772c46c8230d7660c2b80c3ed08025c04125988b807e56fc27b8744b1135ffc3a35701ae025b3ac43d5b1310b0bac9e6981504f2072cc41d79b075d620658a8ac716362ba45908e331c3e3e227b7c68d0f9a3dbac3fc7c30e855c76344971cb02b0bacc0a5585944a0ce468e8d230daa1b84384870130da5612c3ed74d049661ce3a1874709ee1f5ab6bd7d71641561668e852930e656142cd862f2dae61ee9e8800eab0b5b5cba6982905e2334c16b833b2b0a19c47bf810b028a0ebc034987984a6003ac3bcb6b07b661d645e9048b0ab350cc2a58738a520bacb8298630ce161c65b583db209161b62018338ab0b2dacac2824b05155f5e58a8a8516362a74bafc74f26290e561d083950515450e44b88269f9f1a24baf4339944a14a419c86d50dc2450cba68fcf2fae461cc34c58d30cb20b489a4fcf801a3f3cbe757d7b0d2450c19c86e1144a14a422393932fae163431498651a455f5e512986922860ce436a974d30da5f5c0ba8a1d0ab25ee434e586d944a61a48a183390daa5d34691870130da60a631587410ab21f5a9c9c5bb27255f5ec34914306721b543708a2530da170432e95b12e9a61c4beb870330521032bebc3ed22065f5c55a58719c6a0cac681586d8dc214a42238d232726619625787090e02191cb73984105d25c1445e9864b0d3450c19c86d5144a61b4c34586fa61a21a2c36c62b114a1d02c35cab31c422a72c34ca25228661a4be7c5992f9d61a68a183390daa5d34512982b0c5e1d04c33c7cd1d916196ab58670b0bb209c7d6985cb05f20c471a57cf801613e4c17575f9a464e4c257971ca2870ce436a8a25228618a4baf97cf105a615e71a973aaf9f5d7c8a1867307da5f3c581575faebe450abe5d8572f962192c31c8bd17a56186338985fac7e5c12c2ec2ef001d60de56d8dcb15d5450e512914300161664c1b585b8aee39f2c2ccad521222b72c2bce2130ab2a6c7198a98b03726c4640981ab0a32b645598b1515d22a742bb8dcb0d520b748e557dd947e28e46408c0b106e2224591576195b650fc5755705828a051c18f514386722894b8285bb0cba6144bee9143308a5cea8a1c65d0b76170423686e10c8e0fb438d984316065d848a1976f2fc15d86bb08b02b0870d8468157ddb0a22894b8283390dc21c0c37f97dc981f1ecc1aa8c0eafbb1974236801f0b76170432f858d07da111cc2196e72f9a6154bee982d03063742c2ac65d0c8e0ba4c29c31f076660d2c21c49500761524c215851ae0a0ce4c27c58d0daa60aab89d7131535613658b8ac915d63e2458e584b856e229a87fd0ff157d5c1619c86e10daa28942948d23230e1c04b8296d6b0835f6cc13d103301b2a94b8c8cfcafab06bc00756d787da5b5abbbcaa515ba066c5475761afaa20dc514976118864e5c4328e212f225ea2b82c529230e191c22388312e0a44d2615cc2b1b955c162ba8b0319fa2b42a2fc3631a050ce6a2f8a25067218ac6fe81752ebe103219cd45f144a14a466784472e1212fc26184bd301a16342e0865d2b62117cc1383392e095d76a008b0eae0b60a4b82977721761034416974d1bfa003cbae9840b05300ec01c98490fae42eab82d7052eef0adc20657058c8e0fb47b790bb2eee3274154974d1bfa003c34f88230c661c540348329045206c4b82976f30510ce6ad8865d0b1a1c2c3878338aaf7440c5568ab32a3255ea19cd8433092092417986bb0672072cb9c584982e205b400782f500d1609e512945f2e1212f42948ccf304d611e1e08e21239a0e2ac20c8230c6601a2c18c069001d609e20584092eee608e3e6803eaeef3dbc01f576d92822ab2b84c529308211e2a2fd8312eda05d4c1397092eda05d45129831304619742dd858d0a52333c343882b0bde00fcbbb976d0d0e05d45128529199e608c2c685bb2e1220ac2f7803f05520adcc18865d0e164fa4199945eae135db43399831144a608c32e9708b087103445c9665856e5992bb6d831144a608c32e85bb0c8e0fb4223976d30861c2c3889771308b22ec64d5771a2062abc5568ab50eaa5192bb6ca25304660c432e83ed088e5dc4c119843097a60c451284470cba56c42e0870f2d9e0fb445c976d05d25c0ac21ca250a52608cc20c58d232261042395703ae06203413f828105a20c7c94857038f3e5c0c4445841801660bac1fc5eb3077543c3225831aebe608c2c68a253062002cc1bc435305d60c6c11858d305a2894ad8865d0b76170432f8529088e11cc26184af2e3a1024c18983710521c2c388983ab07b381408a583b83060b5c6e889d7104e1af46f581a9035a068c05f828b17b20f92c1cd039305234248c7d74b231d60de3238831305660dcb8f85531bd660bac1bc7c90d7a229c0d681a310060a2c1d99835161a2acc58a8b210eaa5e0c5c08fb8b06b20dc5148c43306721a45825831b05a00fac17cc690c8960b601d816d1d3e1912c15c831226960a65868b211a7a2c6ac11ca250a520f9c8b38d1d27da11e40058599097e31a4c118644b04f1a74c12c03d0819608ebaf81750b32) (q (ReplayFast.packedGroup 6 0x2c42c64c4472af6025404698c7b16e00bac62c833314a209c05d8f92b18718f4c548642b18311dc1f3802b005a18f4321816f1f7a39cca8780092b7e55cc3a2881b21ca0d22ba0d6652e8214a46678473097a3dbc19c8d1d2b621f0c418931b0d1e18ac7f3803eb17f18fc5938059316f42ec00758b3af120c7aba0c9d706725994418931b0d1e1f0c45498b3097e1c3c5a388270d7662dcc5d84690b8e00bcbc48643317a1cfcba058bd811a003ac5dc3e7007e1d1432182ad313162de01584770b8e024404a808b06ea62d2c59c3392cca1f0c8c884730e821d14321802b005a206c41190e53133543c1a4570395d6352c56456658672111cb3297030aea2074412858d0b26166c68e847708ea5da41f3802b0e1e626443f8edd316e190458398b303c662e6412881d06920d041b193a0b16f543c1a481e3160e62ce5818837145e2e446c98afeb13300b401598b331325b3ac5ac341001e07cc01f58998ce640e4007929131320d0c1a081e31a5a5c6c035989f161a2c5459087551a9962ce3208115316300ec01c87d92df15c0eb81980b31225994c4ecb07313a2c0ac55d6a903fe62a60b79788b13b19ccc4e58a38e320d84c21820f067d31ee4438341149a0d2c63d56c7ad8e2c8ab81d7032cca0ce4c5184bf095e12f43878673088e62a4c5598993162275c948959127b96266c4c8cbcb16362bc4eb9291142e003c7d2833f033a0c742e080951f7a5aa2c57c6870d1620cc3e8803f315b4354007589986965d1eba38839144e302cc4c58ab888e5b3ac54cd1d08ee0f9c321802b005a543c0b798a5314f1a7401e85592df1629641985eeb14719cc223919108e611d4b67802b2aea3ef4a87816f00ca1c64c4a8687007e6286419967ab13f20dc4d78a290aee32445718aeb1f722b92c4ec837144e302cc4dc88b3133221cc4bc7b32eb96256bde88371452289c6488c0b110e40dc8ab98939f722bfa7ddcb1116322c947dd8b351a91624631e980707cd623e5568aaf2a321a8c366588987e62ab2c36cb911b255c0ec2d9503097a599445c84472d9e275c65e98070c8e5c0ac2dd19108e614a431e57038b8256c441b97031452310c19d982187e62ad2bc1d0c3068132f655983f319795d761f98aaeaccb0ce42239783103a16342c9931b1a3a11d46d4870f16ee5e0481c8825103a43540f983492cca4e845878b21150e0d8cbae581f837a2a7ac05c65d1a39601e31e97f72fc700ec74f57df93c232047dc9714af070ce4418931b0d1e1a34c1597738d7a06b401f81a90f9622a440182b8aebb2a7c0de975caccb2bfc57e8c7d8eaa3ee45c08a2f2f0620dc5594395912a381219dd76d10d23524769433986720e5421c833b144b1664bcf439586760ce451285290fea31f4b3286d50dc21c1c8c3858d2b620e54c3e566598fa2894294833b0fea0ce4667847708e61634ad884bd04965994c3e86bb2ee65e1e27b95ef880257babb9c745056e602c2ac8cc99992003ab32c405080e51967b7803e98fb2894294833b067231f436a86e1230e1634bcf5393af72589a1cac40510520b5c1ca882698fb2894294833b0fea0ce4323844708ee19742018c7ca5c31b245848fbf161531f681c974b07da31f26e8c2eb311d1fd637f870b08e50cee19c8a250a524e4c2cc843508665194c16833b0dc211849708b6b07b64124b90803f0fea15cc45e94631136156a3fad39306721664a32982d06761b8451292e116d60f6cb90803f0cc6119c2308439086610d4005864707da111c3818dab0fea007c0c186872fc61824be6809d1fe23744bef9664ae430abc154828aab872b6458a8b1b15d2616c5904805ae422b9a3fac5990c8a0e941cc828b100a1fd2970c33b144a14a419c939328ca119c00686710052042c0a38e2b87fe0bc497043a38c8a04ec338433b86724e4ca32833b1c560e8aa32c439086a16643a3974d16620e9432281752b850e8e512852908f212fc19d939308660ce43238447074651945b583db117a21eaa32d71d1a9f60746a78ad315ae35cc56a4d4fb03a5b54c10943f162a35cc58d43a386724e4c2cc982d144a5da419d8439086610d432383ed088e5d2c6a783a3207231f6a32918f163a31f459243a38b3219141d18405007e601c2ad55bb95a6607c5714d4f9a9e518e2028b7486774e4c21c84350672289419d95b12b0a289419d95b12726117c38c82d1088e0ce421a865d0b32100c006800b07da0bc4bc396cf0c8a518c1d283992ab90cee9c98439086a0ce451295bb16d60cecac2c24b0e8d0ceeadd8339144a2dac331852908f21c3c26184bf2ed24e4c21c8433086a111c1ed95850b320ffc005840105e2060c01f83ed10f6209c3f9832b0676156c074867301320c6cb6590dd160556ee9c985992b76540ab32cadd18562bb23fad631051659943fa97018ab600faaddc339272610d421997692b0a10e422381751a9e5d34add8b309a9f0fb46a75585880a101c01f868d0f92156a9c9c339144a14a432383ed2b0a1974ad8986d2726621cbb986d508da61f4a3798812ede5c02bb9ca252b0a61b42949393310e5dca713cb11163e389c59257738cba0fb4583976f2ee62c32c43c7030e1e11cab80cb19163e2c8c69c8b24a7274e4cac29701310d60b60ba982cb10f4e4c38a570188da1c6a9c9ca252b0a197429483390b82) (ReplayFast.packedGroup 6 0x2cbe1ca984f165d643e41898da965f0e5419c8b2f0b26166c412881d0aea1b8436a990f0d1a6444007803f1faa645e45f88a8b22b209440e81f30691644637087010e0611c4015868d0ce6003cba7803f225207cc1a480a13221644e5758eef159164465818ff9144e338c2ea8ae0b21f2074455931b117d6436b938b16b2172d7c57f5909904a3f54bc04b2f90622cba5becb7d217134de084800e965f0e545978b471a6e22fc5a383391152641e3e7803eb1b35f64831ce27007d34de36a87010f865d04be34b2f86720e5459788bf1a6e190c83180652d09418e36a8e2c9a6f3a7cc68868d11592cbe1ca86d50e025f642388643005639cc7164395a0c60e54410858d07ce2cbc01d803931b21d043eb8b2f1a6e0e54410858d07ce63643a3980b104a207419c868f320b5ac43205903acbe0702c72c9af025e33f2c6ccd3730160e54597881d20c65b9401c803b06721a3caf358d78fc60b1c53f58bb86c262d2597cd37301621e483188bd1a6e0e542c683e73016166c23b802b022a190443f881d20c60ce476e87152c9e2dda1cacd373016418c43c88bd1a6e602c1ca915107ce464425f81ff00763a7c278887f09864934831868f0c7e1c540b1816b165e40c2c48c3f32f215ffe41394032feb1aecbd54395872a34dcc05906306721c4c38a84bf095e5fd443f846903fe21e4bfb924d2f12050c45e83e324c2225444c827b2e82562441197ab28055fd6c05847707ce00ac016863d0c8639cc08a990300121a3401f95730f9e206cc5d43959a6e602cc4890630e2612fcc55847707ce00ac32183952dc95ed60f18df2872b04541ca88789a6f418c19c98d91a6e20842c6859b1a3a11dc1f3802b005a1d043a38e272ae6599401d881d0fae1a3cb2b5665822a093c2ac8640ab8b2b4cc6b8ada9c4f1d0415887469a6f63648318339088e599438984bf095e6394ae299031a6e00ec01c81730fae5ed40078e271036208ca014e27afea2c1433998290b8e023471357b588d219cc22386bb217660a401797f5160a171c04a8e27906e28a45138c911886302c7138fc51516544c5a14d37a0c6636438984bf095e6394ae299032f6a3ec434e803d09ee1d043a288230d764ddc12a827b1a6e1704c614d37afea2c142e3831f0c8e34dabdad06331b2599438998e52b8a12fc257990308d2130cbff85c72b6218acc4697b4afff1a1c01f9907320a00a4c8482cb048a1d0c15a98c5103e016c2f797ff012e03440e282289c4f2c443508e26b21302340e8803f001e0bb4c7ec24531fa003ac82c02f01166412c83c81b0d765ffac82c00f05e66312c81cd1d08ee0f9c015802d0c864544a878fbd001255cc40d85ef1f621a74c7ac745007a0952ae2d06331b21c4c19c98e5095e12f47b795c50d1e63d4c80d5b131ff18ac01f98fb8f9e3f9ac7ad06331b2599438984bf095e12f47b798e50d1e0ce4ae284690b8e63d4c7d802eb1fb07b40d758fb867200fc3e798f985960914c7bc1f1057163d6045803f0f9e63ceba0800eab8b1a3c68e847707ce00ac01686431f7a00fc00487cf2ae61d1440d88bf2b8963c65758adb153e314c53658e5a0c66364b3298e50e26540c23484bf1f66191c2e095b131de5fd469b8b04b1df0744c2158ed838a06bac5fc0390fae63027d9c63d09ee171cbfb8fb3317d34de41b8a29188663ac51b8d37155963ae5588e21153563a63e782450e85639e087800eb1cb418c19c98e39062595ac70d8dd007d637e55794b515315d6eba588371452324462197310d925d6ac6ec1f106820d241b397acb1b722bcc68863cb1b3418cc69574783a20c6265ed74719795b8618d8221063d5b66b6c8b03106e5b8458058d7881e2b5ac6ac40f1601634eba5844720722c0c41b8a29192254dac03d8072d5262a42e358d18aa63a7ac51c27b063d59968318714a613601cb5485c70d1e5e22831c3392cca418cc0597792612621c387802b0a3a616c32198c310fe3ef402f98a31db95de6410858d28ae0f9c7d55309acca1c6425784bf0672418cc058da928ae21fc3f9977908d207fc92698c3317e050c1f184f7217609ecac4881b10465ffc34e803926115de6c05847707ce00ac016863d0c8645443a0963b1f7a017c40d803d2ef1418eb32844720c62084412858d0b3611dc23a83e7005a1c3c3a087472ae61f0c0cf957b319f00acba79128b19b42941c558c9956e2c94550985d87820e42bffc5ef2f57015c00757418d76093c3a15063ae82599422390630a5234742e095b108e6621c25e97ab2ffe1e7cc6486330e721cf4abd985d319a207c00780b700d1633617681cb035e0cbc18e58c9b11a003c08786450ce605ccc6682ef00d1623635d82490e8d5ffebd588b9318242ec406800f04ee1d0c05b988caf5722e4adf880d04ee0b34bff8744a0c75d04b329063310e1c3c015802d0a3a11d4c2d8643318645447de80092b7e1d1412a85c7007a0b3cbd558c1820a043cc6356b182d6043c1a481a5001d5a3e1a483412d1e003a831d7412cca1c6425f8339318211a42e389d7318663243cf873d0e725ac433998cd011a418c00758cda2062acc55b98cb9fe2324a831c09520c600bab58c9d708d218fc5938059001e5ce4831c1cb035e078cb588ab3161a2c8c8319330ad63078c41b8a2f144e2e4460596b126622ab2b58ce4d2d62)))) (q (q (ReplayFast.packedGroup 6 0x610c41b8a29144e310c6059949156a410c59258618dc211b4384864730c23fc441c8a2918866524b9b58618a5261827f5cfeb3019613e55f8ae115fe29f454a86a932d154fe5978395309e54facb9c82f2e3a3c642ab8494b29321a4c2fc3bb07962a2ab8bd1a1309954fe29486470dc2111c3388fcf2a7e2c8456c8ae91b9626c451f985f30d554fe323980d106e5d845148c431c42617c54a53f9aa7e25028d0c86910ca3b4c3a7894115613a8e41882e91c6a166c8944b2f965e46841ca93f910f221fcb8b83b332e62acc58a8b230f66652423796a9249a03b454e82dd1d45652659186d52fb265f4ca45973965e4684cb94ea387e63a8c726597d8b26190c8a89945283965ee2ef8826a3430e5459793f910f2468438188bca7b3335437d80370d5a4f62c66c79f1c99468643c887f2e2e0ecc37086d506721c6c3f98fab0e86147427b97d9046a09ec926858d1fb2439409c81430c7e07fc33991a115662c8c54e83f305ba63347e251a19ff228bc5138b9119c6440c5518a73234217e42f08375067d468655b86730d3a2a9c0a58d4b2342258424288130b061ef4be4d0770df15c5e38088bca7f32cbc1ca97170e065ce41ca93f91066164cbe4597985d220cc83394c2b2ef00f40fa53f9965e0e54b8b870127f265cccbad949164565ce5839971906e65be5138c0b32db2bfccb5c7b32f8d65a61aa84851811659e1a080d1069165963d98c0519a9658e1f98aa2b2c304ac20f59578c82655c08a504db2be20dc58a8ac715b24134574595f944e6576605995ba1a6221acabc59b0c7965362f690a78aaa12525fdcbfb214d652e7a38b00b2871d3c3f1572d86960c82b8bd3f9165e0e5436a833932865c5c38d88330b265cb405d994aae5b275ca0157179066164c3849717315e0d2c339994d21da324cb968b1ab2872cbc9fc994332ad65666c98aaeb2af5f848769949106e289c60597c6b2ab2ac40cd8a9ab2a72abc0cd8a98b2a3017c007555baab62a6aca1cb2f32860e52b96d72d15660eec590594d956e2c8c5928a892f520eec1ad8a3ab2932acc1f997ccb2832c8c58c88370d5228bc5c88d94b27f0fcc559593d955e2a8cc9e8ab0ad6305ccb5857e1afc22c8ab58c16b0c8143868708adca7f30e5436a96b10b1a4c9459793f9327e5e14ade88b9328164fe1ca86d52d6216349928b2f27f21b844eb882710665e143818701117264fcca0d6a50e8564fe2c691510f3e1cf4c9f8d2b0ce66504be38a4d19ce37bc6408837158e4684574594196462a2441b835b3292289ac9fc10f001e06bc0f1913f2f8e293464098cf906e2c0abe3ce4d155544fe5918acb15da20dc242913ead630e549fc87030e022cbc37086d52fb211c4be38747001206acc679738a81f454440e96b1281e0d22992c4f7264962fe12797d4a81f05cc32053f9b27e503c59783950dc21b5419c871b2cca52dc2c6846f27f216fcc5f994d26466502ca7c83322694c8e27b9322b2831a7401f85f9030a6502ca6c03b0072275c0b4817302de1f5c0348149318d62feb32858d1a5618f427b914b317e65343078367007e07c419f805f001e0bcc7ea9740b29b20ccb30994bad0a209a9fcc58d0b8e01acc6184f72296652c695867327f26294c57832531894fe65818837144e302c9fc8ab51f8a2c929fcd3f931225dbc1f98351151562461a88aa0a7f320dc514895b144e65249fc98912edd4fe655b93f91541652ec5f9788b283389c31c8149005e0914165828aa96f0ba4a5b593fa81e2cbc1ca86e10e125ce4174831906966504c9f8b22b293324c5768acb090a467aca3c3bf22455996bec84712f8e1d043a38e2700560024b32803b0fad651609c8e72b1fb18fc03486730142221c2ea8aecafab1d0c9eb97d4a81f0f94174974f165e0e5437086d5328611c438d858d3086630c0a1808d09ee0fa413d98fd281d650e3848b0332832c1c41b8a27181664e4ba9835b07e629cac9fcb03327320fcc8eca2718165d4cc82c3f315555c969eb833e965f0e5436a8339165e21fc6d49725320a6474c9c593d9f122a9ac9dc63f0c861a3474f59399062209c17982f52f7e4de43215905ae4a0e5459788790daa2d1cc82868f112a2264c885937871664be0ab80feb20b5c941ca8b2f10fe21e436a863f0c7a04e428e802f04f656244499134b177335455f5725872a2cbc6d4887f06722074412858d0b26166cc82992f26f264c4339868d2e4a11c438d98bb1db95c962ba870908d64934c9b8ab3162a2a7435482dd12fa26ecb9259379ff2289c67197258aea64d405085d52e4964d601f9915001d64ce5558a952bea2bfac98c8af31a21902c97c81d072a1b8436a8339264264bc3a08635115d64bec84803eb20b0e54597858d0b36209440e8da90daa0ce4347991d001e22bcc8285930b1a21fc1d986d50672111c384846b249a64943a3863b16063fe47f88a3311ba64bc058817702f2504e53e9413160164be7fc992d945264ae60d992195a22b8454a8c5314c52cbe19c8b2f0d1e4accc909929903a595ac93c391071a0a6411f5905afb264143a359258e7a09243209923820a00bac90c831072a647e36a9134b23b1a3c01c803b1d3e18f440e95e6a5671a3c01d833926362074959863f0a3a3a7c3e198c0b23700fc08498e9005d64665c883cb2e256446ba089cf104d) (ReplayFast.packedGroup 6 0x51a40cf83a90626627cb6386cd13ba2e046058a2f333a18f433988870f662c54a1d8a80b33b20741a05999a9162532c4fd039161a2b4c53f8b11001e2b8c584989f206e062441b835b145e324c6da8b910d02011cb55924f1b35627e586989f15a5420e1ca83391a9a528436a86e121061bfc382984505d6111c4149973104e15d4cc99998b3370e7c12699311b3a5672ccccc5106ca4804050831d03c601ac5708ad10b5a26b45ea8ce30bae642cb75599798a20d94b5898b49c3f387c7a35995964a2c7c5448b192f52662e3d09658aeaf5d5c01f50838dc21b541ca83391a9a4faca5082eb21061c043818471005a1414291998d332666542c9863d0d0e662c3ec8fd5001d662e45c96a52df22034cc5800eb32b0bac17d83770c262c1c8268673160618f441b85752f0228a45178a27031227d45c88c0b15fe364c6cd90910f661aa40f1854102be0fd446f81af167208d44bf82e70e5e000c2705993a7d661eacc8c03f049a07cc0d7586db0da28bacc7c35b19256636959870108e2148c37086d5072a4fac19c9989104e18f444f868d112a003c40696a5007e662e15381aeb3132074bc0931b0d1a18dc5d3803eb30b1f0cb5d571b8e82389c3eb5083872a0ce46a693eb29423ecc38d86e105d611c401596dd076661ec58188371452310c57f994b16093ece37082eb08d64f3463b810b22513536175851d07ce4f3437083a918ee60540898b27048e5efa1cac339072a273c7e7971b301621e443f8841109a213c45b8d4d1dba11dc239858d03fe601c38898c302863ecc2a8802f315e3ec434e90bb13ae05cc9ab4d4d872a5c6c7e7980b10f2213443f924d0a3a35342c698c303fd3536b8d8fcf30160e5443f83e1249a14741ef8879116e213c4268841139e0ce423a916709861c445978c512402543c0f194690c82190ccbc831d0ce63ec4410857500d6529481c96f31a9a43b46f98c6c9a9b11d42238b1115ba420c6a6591fa206654ccaa8aad14e62a2c3d19688b1eb5ac405f571b872a5c6c2c68fcf139e63d438587f5232200ac0168529330617dc423863d0c8645447de869d0012381401e87c533093ebe01e8faeb1eb0e54b8d8fcf139e647c8c88473005600b429498f4b30f2c1c58296f72a4d63d62c699830bee211c31e864322a23ec47de869d001263d4702598584aa1d12cc1c58d3186171ac8fc3950e22273c7e7973f139e22ec1ca84bf1935636640f884930d20a1418d57c3af564d5ab8dcfcf139e0e5423a870b0e225cfc1ca8fcf08ea1c2c25f89cf30895996ba783189f9f0e5436a8fcf2cca163432e96a72f2a2134cc385c6accb3f3c1ca87050dfe1b8436a89cf0672111c8c38d232fb200ac016966510f221fc5978841109e0f8c78a9795063a15d40358c512402543c0f186410ce65f0c876971b110e29344d885acaf875f0c56e5869903e212418e55138b1a630cb548e9f208700ecbc44fcf872a1b54c3483950dc21b544e791870e0a5f6469186e100565d3cb9d8b2f1d460c7c2cd98c2939f273c1ca88b11c0e21e443d85291a3a2dac14286d5230d273e19c83951f9e410c4e7858d10524644239985b005614a4aba868f0d1a630c7de803f0b8e38143e7884d1151273e8218339072a3f3ccc1991f088e1c444e798d91569273e1ca871106723f3c8219983323e0f942c68829088e661432395b13312273c55695191562544c5458c73166a4da24e7c3e5329228fc4f0895d139e2c2c54189db1535273e4e7974b2e222c2453f9315152d273ec7d988d05ae07d40ee828b139e20a441383410e76213c45459898c5652a445781dd31a21ce40d08826b30b1c4425f858d300e171cc619985330f016cb4259859052209c39c86bb11525eac4279356b30720a445a931b330322a4347868d1859647e2c6991f232211cc38b802b0a525d3c1b78b2f31860c6ac8fc7110b1a20a4c8f85c132ff0ba41b28d03104e068c504591f897e163441498070b8e3eb4bd58c50a95318ac45798d10f9e1cf4a545043872a20a47e7858d323d3f3e1ca90431a3a11dc23a83e70e161c447e7594f837a618e2bb8e929f9f2aac7e79862946b29dc51a8a8eb0c7618c58058d9961e2a1c54f8c178d4206f460b89dab0c72c1457e8a7d146a2a527e7d74f00562cbc0168fcf1042630c18f81a326d93f3e555802d1052209c2cd8fcf03b6067c3a3984196022c1457e8a7d1f420eec1638e1cb05716a4568580d947e54feca48b04a0872aac1ca86e10daa461c01583390dfe1c1c3828d232fb22cbc41488270b363f3c04e85930aea148c5689043109a214c00788ab21aa2dda821c01f160229f424b97d91a46111c5828abf15c22a541dd848505ba0d3487b924315fe298c7b798d906d65ac40734fcf80565d3c751c31f06320dc404c4b2f904a190c8a88e72872b0e5436a8b2f2086197469187090e023a8c32e8647088e618cc208593329d3a8e1ca8b2f2086197437086d5088e3f3c581866316d61974323980d1d4660ac32385750b3618bc67e800f151e6234afa8ad49d470f7c7515043965e0e5437090430e02348c2e0953f1605287e50f8940aa7f191ca9f597d98866522a9fc8371452310c58299491bc2361a821d53f165e410c5918b1b0f522c84559864730c165a65599861928233c47265043aa7e2cbc32383950dc26184691871b0b82)) (q (ReplayFast.packedGroup 6 0x57ac54c8ae5162e2b0c242914f110a1beaaf5cff130da20e2ad6c395100a56b262cc395100a503c42483392bd65b9436a82f70dc2316438496b12d9a19cc7fd864322a2042c017846f2be65d5c343904d2fc15b3631e863f0a3a042c01756b185ee57cc6ba4c598daa0bdc370871b08d631643398ffb0c86042c017824707520ecccca90ed31965b5a62cc2f70c7e042c01782471aea0ea40f183b3332a43b45818aff18b220daaf5c395100a1b54a0795ad85ee38b2a07c805072a5f9c8b3cffb2f413f5617c800e9f3700bc796c3db10fd316e6e287a318b535d612381ae900b0e542c6859b1faa0f9cc3d8fd50b1a11dc4248f2d08ea130c25f802b07ce166c2c98825103a0ce44028879109e57ac04e818301d6498a402c58d1e5a20147ea8477005a212423a871103c21c2c015916707ce5da42cd8825072a0ce400783eb07560444a0748059e5a16347ea84750e221c2c26184bf08ee00b4015881d072a212419c8447313e35d481c81e10b1a166c04e8593104a2074410974b001e3e6c42783eb15fa060c1d483ab0d9203ac11a863713ba279445789f318461e7c57f8bbb10093f562c68f2d0b360e5438297d930f62084796858d0dc2461c01585930e0a5f642cd8825103a212419c8fd510f22134427809d2b5a57aeb588342ab5b060cb599263817e0d0a7eac8211e5a163437091870a4600b401585930e0a125cbec86ff072a212419c977f1faa164c4128575160e2c148768aff0d5256b408883ab0c820ec41d98673046a2ecc93155ada81e0ecc2ba8593160a2c1c876882510421aa4ad686730c6e498c1d882351765503e41288210756069c31b96cd2ead3f5637f86e1104a20744108f9b109e0fac0d394c897671d3c5d98f469f3722ac7b4868d1faa1f52796c59b0b1a20941ca884906723cb423b84752ed20f9c8b3802d1f3621e4cc68da92ef21c3c3f981e1001e57ac08883b1034a503aaf5d5eb160537ee0de834d0f664eb46fd55eb8b2620dc5138825103a15d4ccb855b0c6e0ec40d2934b2bd5665e4128821332166361ca858d1e5a0f9c2cd987b1f366634b72598f841e0ae2cc6c81d104a166c79683951f36003c38a887f0b1a0f9c4108339333666340d78221299166360f787149f37163479683e70b360e54c3d8f2d1f36163442484750e1e15d4223903915fa668cc0f971113ba237c57f8a9505fe3662c0fd81f150d3e6e2c68f2d07ce166c7cd8394b3132c845868a9d162a0f2c6cc497b92f623d2cbdc9f50e5164c61e58f469e5b166c00785930b1a212479697d9072a4f44c96870332622c1ccb2cb0315fe1eccc2759318b1a3cb4bec8825331964b65818aff15c22c049c58abea567209441092b2abd719cc6058ce30baa2b94af58aecb2532c0c7d9d92d106d3cb61ca846b2bc61b8436a8395067212bc25e87010b36003c4128fb3160e3cb49e88b032b5a20dc339995eab5b1904b66811133213cb6583882509ae18ec79683b11fbe08d458190ed106e28a457f89f521071aa43974fb3904a2074c9486350c6e4f441d5999b07613cb641298d10c76353612983b090930e5419c82eb1a9a212429485c12b624f347969814909335342c6839505d63ecc4249083097e16fc429884723220c7441393eb0346003a841cd4d0b1a171c04683951f662124175833921064644c2d95ad10561a1cccb55ad9f660e546a6858d10924f7419c85c72106464404695aca107023404a9082ab5b63d4628508385d665ea424c2eb0daa1b84237882710924f3a7d9c3951a9a3ecc25f85bf210646449f587192b5a610c38c50838dc211bcc0a4fb39a9a16342e3808d001e0e546a6858d067252849ee85c7012a023484199310a3a18f4234801d0e324544291996505d6071c7d997070d0e1564c7a99890632089cbc759898e320c54bc78213067d64c61759930a107659417586d50dc211bc7ec93cd2105659617599650e2665ee2349930b2cb0bac2379931a79a00bc841c3a9048e003a7d9c2eb038e00fc12681ed059e0ea418a82289a9b0e5419c8d4d0a52347469193cd18ee044c7d94d4d872a0bac19c8d4d210612fc23a86d532621b84304860b10a60c740698c50b263164ccbd863cb16328bc5c88d9ab14f2c845928aeb162e2b2441b86a932c94ace01f81ed2ead420e1ca83391a9a4faca508447210611dc23a802b25661c2c388800f27a2629c1d990392e962bf43648b8119222904508977b150e2c748378b16b14f0bac1d4819f1d45627e088868f32615b1e0f982b8aa8f310cbbd52b3a1060e54a50976908ea0ce46a693eb05d6111ccce870f001e4f4495995470b2618f48a886730d0e00fc12683a907665b1cbb98aff2fbe36666cc8fb8afbf2c8454387b3331d5dce5868a7f206e663aaa3d4a1088e4fac23b800f27a200b4015989f27a25284c5895471042629c31e5547a9424f44c5888b9088e2bf49f582eb2ee6551c8945773807e5d5c7ea82a71019551e1d993d1007a5be43cf85590c820e7c0d781e32ee62c84aa38a86aee75f7c57f52b3a1060ce41ca8d4d088e4faccce800f27a240e4bb482eb2e0e4acccc4863d334606c4cd0881b2ee5668e57e94011605668601f87cb05d65d5c153880d333f225441357dfafbe28fc6bd599da1060e54a5083391a9a4fac7cdc447001e4f447cd589fa0724fac17581b103b6) (q (ReplayFast.packedGroup 6 0x1c6401782cb101a35e4ae3c895073a209a9e3c46108ca00bc9e3992cab5b0a9c14553c784861b843e582cd101a0a2c44a839d31254c969e683a89ba337441d44ba19742013c21a8439100a19cc22396d9009e10d421c8805174219b42cc86430216454419c846108ce119438d986d005e00fc165824331ed2e8645c8ba0a2cf2b0c5a88dff95aa42a45724d798486663c1454ba1809e10d42cc864322a210e44028ba102160ce48b382eb1af2117401793cd0752090c13b9063007d35e617586730672111c38c9325007e0b3c6bc83a907664f3419e99950a4637fa8b3c04f086a16643219151087220145d0810b0ce60ce4223916708ba1c3c01796cb313e00340ee93c7007e090c166828aa78f418c13b8e0aa2cf013c21a85990c86454421c88051742042c33984470e325b3c8b383b3067a4c9401f9785059e37fe6ff880ca64b61b4831846305a200ba8b3c44717425b3c38c810b0ce610e419c9167005e118ca37904ca2cf0b44831803f0486382a831c54b0ab220326bcc24305625d9c0174ba182161664370846108ce1194017986d007e090c166828b073a6064c4948058b3245449929062809f013c402839510920ce4ad68d79170a18f4bf38ba117e2616c1f384bf0b8e5e7c9cc881b2e0d35e6ad693c7009e20141ca83391ff64fac321839d1af221e4420884f2f2a003c0d483409af30e54ad68805278e3fec321839d02164fac02788490672459cae38829312635e40d498bf1efa11dac5fc829317e12fc2e39967273162fe7be8472b1271b5441357eb905222d476355c7872a201402795ad278e0ecc33984472b8e2fc46b8d039332a43b44438a4d14962784621977b1ae1571e9e383951092201402795ad1ff6190c0858f7d0fe956b69e3804f100a0e5419c95ad2fce5b3417b95c6ab5b459c17b83a9035a5e7aa07c6bd2f3d4f1e4028395281e4f1c5c2863d0c7e58b45d08111050a13dc00786bb317d4f1ea0783950672643c9e383dd07b65fac01753c7a81e0ce41ca990f2f424f1c19c8395321e201442486391cea0f9c8c884bf0b8e3f540a19239104d4f1e19c8395321e013c40288490daa1c149e397d91faa18e41d88cd30496211c91c814323e9503e40283950672503cb16824b1c15503e19c83951e5256b4bd04bf18daa5e7a027c04f100a0e5419c8bf1321e6674c49940eb33b0ce41ca804f17e2643cbd0804f06720e545f895ad321f4f4431c8d4cb1275e8473ac8230c7239d2bf5c51d2f413ca617b8f28a3cb4f1c31c8d4d1faa0ec41258251005e050c00791e52fd15f56b8d95ad8c723f541d5540fa78e147431c8d4d278e18e417883b1281e092c0b9800f005e536e0a18068a81f4f1c31c83b104a25faa9e3c643073e1d1a6a6c2f71a9947960b980689f271a3c17c811325ca5fa25f8c04f100a0e5419c8b850c7a18fcb1684f704962fc41d48dfb85ee003a5f8c24b02222e145d082851f265f52197c7c3278d013ead687db17e2503c0c4832f207220141ca88490672111cc8786731ff6190c8a891e510c237ec0fb870f310e11d4282887f24960ecc1cf87f31006365401f85310d0e013c6318b152f9a0fd41fb88cb11ad318e81c8837145228bc5138c911722302c631970f28021b24138888705421ecc3b783f729b5013e5919891009d36560f682b8809f20e451988dd144e338c5178b91159619cc5768d951dde25846a59301009e2d826fdd1e5321e2fc4197884910fe19cc22383b32d9654a454e8b15150a37ec58655299ff228a4648903931965dcca9286cd037a1ecc54051e5900a0e54c878ffb22a256b45f8940f05ee0cbc19c844723ca1c3ccce83a9049a00fc34396cf314e624c58a8ac72a522c32c49c837145228bc6488b9131265c3acced5ad23ca621c0168849072a2014c878ffb2bd6190accdd70f332f1d5457f4dff8f3e37faccacb111632366459251e597e20cbc424990f0ce640e48f2998db2be633ac4fc3b32ee6627c58a8d991641643ead68bf1072a503c17b832f100a0ce4c2d863d2d9a12f4c68824707520f6c14096c8b13f3fe45148c9120725dccb8597d3b03e1b32b83c1a932cd399e8768e66ab5b0cbc5f896e531a535d60f78341044206ba62cd0ed110d2fc6a07832f100a0e5419c993b02222fc462c870f23225c1c01f87cb049a07b416782b898b32fc41ca8805281e0cbc42483390e3212f462c8da93276042c17b8b770f9609341d483eb059a0ae440681a9333d3166402833931b6206cad64bf1872a2014c9d8111281e0bdc19783390e2a1c4c25f84af2e3a643c34689999062638219ecb1516423664586432f900a0e5442484470daa1b84a07800905ee209c62c87030e02007cad68d7510fe0f6c1ee8fd92d9a5f64339864322a20e7c0d781e3313e1a1c304832f067a5cac5f88999106e28bc4cb88d72fa5627e17b99909aeb1b54370940f18b21c0cad68701072a201417b8849067235d47fd864322a2627c12383a9050266442a585592d91627e0858fd905ee61b4bab95eb034d61b633986872ef3413458355eb82160faa6bac2f703120ddc31e96cd09ae3a7c12f8d750a62078ca3797791fe26504af58839145e289c5c88ce311ae2b9456184851a96204c37c5779962a2c8cbe686a907ee0fd46c987b3006e27a44a589f5047a1cbaaf5cff1107228bc6408b913282) (ReplayFast.packedGroup 6 0x2dac63e98d3173e5b2c33995df2a862c1a5cfc3db173d31f6aa1804f1742198c5b596cb2f4a211c31685290c8e0ce463e5543809e2e845b5868d0d1e22ccbc2803f0f96550a63ec00b0ce6111c63e9039308255ec56c8ae930a22c34c31924d03625b261749128aaf720dc5138c0b31362bb4a1f8adc98fb19cc230984118f92e86b6597a5009e19cc3238447174255ec34496d8aaf72c0cbb08b01106e28a46218cbd9c662bfa5d0c04f0a525b2c3388147028a00a4bd28847001a18b433986470672111cb8a8689174211e47dd870f03b632c4abd972d19792e86b8a86872f0a5e9434498d3009e14a4b658671028e0514316867306721b843818ba10d120eb415282b12d915c5602785292d9619c40a397a5108e18b431486470ce65c5421c8447300a328cc1798512ef3342cca45715888e2c1cc02977915fa60747dc995f2e295de62309778b17f18b419c9840ad97211c233845f0e2662fc027865d108e119cbd284390c52191cb65990f327f20cc71a590f888e643ab65d7a5009e1974c5f884708ce56c421c86290c8e111cb65868d16ee5e143e582cd101a225441382e9321d64b641b99299452310c19d8b04b21f63dc54e8b2115660f0419e58f7906e54fe5148c432a7d5b2e22f84672d9562fe19c804f313b18b4ad8984185e248dac0cd22b147d5e964238439009e18ac2238b312646389c3cf98d3007e5e94c0c581b9f5621eac0cc68f0ce6191c583888730362932bd2c847009e18ac21c8e27264600fc347865d16b656c413c824b08be119c2e08b310f3e19cc323871930865e945908a9f164a0d4464957a5b29228fc51c8c81181620dc4438b22908f013c19c884707295e361918fd4908f14a431693c30c52211c23b989326130be46fd48478c5a56c41bcc3231faa48da191c2f7048e0ec209ac2f13125013e027800b0b3210d421c832306f204d431e437990fe21e432191512f2a0e749bc4135908e013c21a8439100a0c8c2cc800b06725e341bc813526121c44c208aaaae4b373c5435309b2763ef401586890d1e1a3441484792612181442688531f4a5c9445441358b3264ec0058fbd026a10d4c6186890872111c23084672d6b60bc5558b050e0e007c4148a9507825ad41b596b301c2213405088a90f3e5cf451f8ce71bde2bfcbd28ac51e0a2b9abd2c74f2efb4c4453e573db2962bfab5acb0515562a541e08aff329635c651f8b2f936264821bcd78d108e013c21a8439100a0c8c19c8379007a00e46b8869d2d6a2cbc25f8711308a5cfa597c82b08f200ac59798190e2d5ad637087072e760d94cbc4d71886a1664005846708be5ad21bcc673088e6274c6998bf160a51c43888b07207243b462c95271ae22aac57f977d14960de41bd89f517765e92a38d8bf160a003441681f528e25cf2c69c6870d1600fac5fc00d0e0e07d4b9d989f905a51c2c4ec433088e119c22f9987312b1a2c9c956b5888e190cc618fbd2d6a661ac47d8bb15c161b61758826b0330da4a804d779aee3edc54c4d779f6e41f45404847864635dc423580790526602423c04f086a10e4402978d06461c2c38686ff0ce61664006800b088e211c23c802b005a5d3c5978fbd03b664ec5838ea328ff626c8818a4d13c2623a423c339009e002c21a832308722014bc6870d0e161bfc339844728fe18142fb884d108e3e94cc08c5127cd51fe191804f0b3210d421c88052f1a1bfcc0353e798c651fc9f38a4d313551fe58b8ac915d660843d9947f19ad5e965608ad32c7a2b8abc6c04f06461664bb3c4392f3d0c8e02784350b320c8c31e5749a6f262cab83d8891f726082b81c37506852e5ebae8d93172228bc7fc993e8647013c21a859900162e5c191864322a25e32b6ccb072d9f399c58156cb888e5b3c3399894abbf626c5268c811ff220e47cdc34b32f131f663e8a27106e65d263ecc0b19c6626c5658aed21c2352a191cb97009e10e421a880506462c0c41b8b011452310c57f8aab2e922c12191cf9b0d1a013c2cc843522a200fc344800d087220145cb800b0c863ef4014825b026a0ce4223832315fa2c1463e8afe9f870b3cc7b43238f9610e4223846108ce1c0c304801f1062624c454880305720cd4c17832301d264a27cdc04f172e10d421c88053139318e7e18ab697432c1c581989b149a32046c38ff8972f013c21a85990c86042c5cb8ba122a20ce4631868d007e573c389871508ba00bc1ed82cb110222646bc4c63809e10d42cc864302162e5c5d08f9b08ba318c38955c7951e06f453b4e679cce20da9e3c87f08c6577a631c7db009e10d42cc864302162e5c5d094a110c210e440291510672111c7cd850508ba118c38c93c707660e74631803f0d3a2c0c339883303e2569c1a0834b106e28a460d8db315ba2a845ca8a6e9bff37fc5614c63a07219cc298868718c62c545918ac72f4a2b62631cc63160d4f1e43f8b969f37013c21a85990c86042c7cd8b96974311947cd4b97809e10d421c88050b32190c085915117421a34344803f2f0a4f1cc69804f0b3210d4321810b087220145d0868922a21a3401f978506722e5a6e8cdd12c612e5e9e386730872111c81c96cb334606c4ae3845d172e2c845758adb106e15dc5138ce32e052e5e57e8b03106e2e5c8b355c78f9600bc12182cd101a571c14556cba78e1f2c21c845f08c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16342dd865f0b8256c432e8135072a20a4809931b115e213c3cf8bf118c6273c00584350872117c32288270e2e03b4a87811505b600ec01c81630faa03945ad801d046a09ec13b8279064208a40f18b05238a4cc4cbe89e8a38b2a5c556976d239a6172631c135108e013c2948bf1199e589c1ca83391052404c42795b10b82197c2dd858d18c6130c22f9841022604440c180eb2f5a37ec1a14c63a7d25e7a1cac135108e013c2948bf1199e589c631865d0cbe16343238447238a0e5400584350872117c322811500765c6c81c8b052a4e34f457e51c5826a211c027852917e2333cb138c630cba56c42c68339088e4714336998727ce12f422f81130c660444007855b05ee091c01f83a903e60a0415c51c5ab6247141258b5a97e304d42c68bf0abbf19b47d8c4972e01318e09a8847009e14a437f870b0e1a4fa48c8865d0cbe16343238339088e1914aef979f2a1e318c6289771312e3ec2992d81505d609e499255df826a1bfc3859191009e14a438693e90fea1974ad885bb0c8e2cc4ac28fab0f3e326c7d8d7372f82652467897c6826b013c32e88470a52191c19c8447026a5ac4aef871308be0e54c1c95b11f62599ab5ac7c316615ac609a804f0cba56c42dd858d108e14a432383390daa11b42339973072a577cb338b0527ce620408988371452310c00782f7048e37841d456678cba56c4ac286332786595aaefc339026a211cad6c831263554de2428fbb8d521be209ac04f0cba191c19c8447026a3eec389845f072a4714c1c4fbb826a013cad8858d108e0ce436a86e108da119c1ca96b12f364f9a1bcd5850c660de209ac04f0b76211c29481351f76333cb73547184865c027ddc1350daa119ca378394826b013c32e81352b621704323844728e2117c38c95371f76629cbde8837145228bc6218b9133362192a9bc439086a2cc45ad95850f3e09e4c218b03106e28a45138c4318166524be38b24a8e3013c32e81352b62163442385290672111c1ca8849310e471481c93e70226003c17b824707520ecc19e8ff915fa28a464897112fa54f9e3228323246e0be4bdf51c5ab62092c8e28fb190461aecbcd9236826b013c32e858d0c8e0ce436a846d0e06119c1ca88491f624714c538135103e0ea41d98869147e37bc6408ff916462ba4563970d16294716ad887470c6661027d8c4672b6216342948247026a5e6c9e14ea18dfe1c2c23c4b7d84f61d1a423c847009e18b43158529067247145be882b0d121a1c3458ea11f621c1438893ed007e5c6c9f38f1505d255ea9f3d3e7173e2daa9f3c671028e32c27d8cea116fa1a24423882b009e18a429484790daa624c17898569d43013c31683392b623a8422f93e69d43013c32e884716fa1a248e2862b0a52191c2238ea1199e4fa4c4a8e271f61463e5418b1d16162ac454d8a69037a0d4c8c24fb1960e40e433995ac9d43013cad88847105618b431483393126119cbc6839496fb4714423804f0c5219cc29486470672111c7d888290d1a1a3c8c78b6b0cc61974458925f17a621ec45483b307b609ec3cf93d7139e2d6c0058439013a209c16d8b7d08f212fc3888859069651c45728ae715c629e4548874d1d4151c681c947128fe372c2bb91caa8ff29dc56a8ad32d122a3aa38ca8315ae2c2cca78a9a96fb1c145708aff16fa028419f88532cce2afc66b992b13d12df657f8b7d1cd22ae25becb7d1b9539a666b84851cd1463e7d8868f0d1a0ce48e2804f0c5a18ac2948647088e463c338814728e24fb401f8e2715fa40e4ba586c913ca2e046118a4119624684c1b5471809e14a419c88471f62463c3388141028a1a3c3468829238a18ac31484470daa1c14c49803f1c4e0bc4b5a518fa38a3ec4a3f804f2b621a3c34683390c5a18ac32384473082273c22f803f31f65d2c81c918f13d25c5c51f89e12a6d2fc62338bf107293ec68e28847009e18b4314852906723ec45b5865d2d963ebc21c947108f21c44c1498412af62f4c1749794aaf7647cbe05471809e3ec45b596cb087200347d791c5108e14a43708707305251c412e82d705164934b9c5471809e3ec4c5f8b6a9f634714423804f0a520ce4abd8faf1f6211dc9f684790ce2003438880293052095c9c694709f63013cad8957b238a19cc3238fb12bbe2c145838aff21da386457e56cb809e18b419c93e6abbf013c3158b310e8a092c1ca55ad98b2463c525557ba38a211c02786290a520ce438387051f5e51fc238976728e151fe027862d0672119cad893e786f20e528e2c847009e18ac31486730a52191c19c84470dfe1c2c3868ccf27d211e42e0865d27ce4714415868b2726389cbcf997f28fe3eea9f3c8b5300d471602788470dfe14a438584790cba56c42e0870d27d218a43398447238a5e7c9f398d932fd471602788470dfe14a438584792b62170438687f50c5219cc5988b5b0f3e092c13c91c530d265faaa1cb05143e2aaa8e2d7c122065f1c55191c5154d211ebd295430d12211c33996d8aa87013cb658647088e31f27cdc2ad2b5931f65818ad1174350fc5704847af4a550c19c804f0c5a2e845b5884718fa634c5cf96cb087219cc29484472af611e43878f9b164651fca94c2e928393e6e3398b072072111ca949773313629344f08c810d9a20e40d88f9aaaf72c0c5d087030dc25e9419c804f0c5a) (ReplayFast.packedGroup 6 0x13ca389965295352a4a9395bb8b86172c049860eaa4f56c40eb95a30dd554560ad88130b065f22a54c2eb0b1a00240898b85011a3f3c32d81d7302951c6380833927f316349f3d46f08ef1ad435b8477260f20ccb3095a2a4eb48dcad851c5850a56c27f5c7b31c753a86279800e908f13cc01f4479805a545219ccb0716061c0c3808feb20b6013c19c8b85108e568c7508e3486731c0c3808feb106e28a4621905b05d6629c027864710d20ecc19c8479238a1b5c0eb81cf1c6a18c47d951c5ae0a44a223cc64705d600242cd81130c8a3ecc28f84788673629c41b8a291886191c43483b3144e302c82d82eb1172206c40e83390dd6073c7e7813b0ce214948b383a907da0ffc444879f2df1459e77196a4a0b72c1c6bc8b03309e22143d991669fd71c042c98feb0c7a452c41985f30bd202d43084feb8b261c0c4198feb05d6209c35a86b70dae5c14338802d2f363f3a7f5c6471fd62c8c5928d5d15413fae419864711723fac1f684bf16422c5454e87b32fba350a25fcff11ff2289c6408c0b097d3fae1788f7f07560ea409d8671005a1494b5282b104ae069c9834fcf8c8a147c9e68fb398ee0ebc15782569eb3568c4138ea18dd616646e8c1cf001d35e6be68d0b1fe23fe45148a2f144e28cc6408c1b1722302c67188dd097e616458c8a8932822b2c5928aed15424384b3494490d522fac0f38b43288a352c0a988f1280a2392423cb851036207440f86eb0c7a18fc085884703ae073c5b1c02f09da003a423c1b1135212bc1d483ed2f9a3fc441c8d0b145228bc5138c81183623644cb8b911816338cc2c84bf16322a245658b2515da2a8487096690d522fac7ac90d71a962d0c24291b302a61d744a644bf91125494848914f162d12be14283ea88f34f3417581d7279e0c7c375834b00d61ad435b97ab1aca11e41f697cd107228a45138c1b181661646dd95ed15d911e6175834888ef452c6644395850a0eb219cc6471036207c37581d713520a141d483ed06722c5c5908b252fda3fe219cc3ed06725f346858ff918c6289c60590911a862a8219cc81b28dd04d66cd8b1481c7166401f81110c89013e4238339095e038c5b184af01c6211c09a804f0a520e5423c84770b321c4475083e70c8a198c00593ed067212fca87811500765c6c628957a897f04d40278529072a11dc2cc80e327da5e7a071c135072a0f9c027852908ee166442384af0c8a2dac331800b08f2130c25f93ed199e191c19c84471af25c746e8950f022a058cad687151a9e2cc45ad827b04f22dec16d94b7013a038c7d98ad9153a2ba45359275156537461ed95851b56353a6bcc135072a0f9c027852908ee166442384af0c8a198c0058479097e4fb46678647088e35e4c1f811500763744b8d8d4e9ba304d41ca83e7009e14a423b8599108e12bc322800b0cc635e408a8039199e11e425f983f16d64fb43238dd116b609ecc0d4dd188f21c3c23b800d088e40e412e981d1ba22f4c926963103621b34add4dd1b04e61426bcc135072a0f9c027852908ee166442384af0c8a2dacbb493ed199e0ce41ed95850222374438a866d0ab600fc1658d789ba304d41ca83e7009e14a423b8599108e12bc322811116d60f6c23c9769199e0ce4387887b0fe651c46e844af826a0e54027852908ee1664423950287470f2c54e4395908e0ce4257839516c6013c1ca813507463f3c4238599086612bc33184350c8a543c7cd85291d421c1c005811500720b5c006803b16d61b8436a8339088e5c6c12e828b0766493454a882d3126401c16d834b06d6440cbbb8aa7248629627cdc82b0be50e561d18fcf086a0e526b2cf9b03e931f609d864497e30ed41c844af809e04d43238447095e31f2512c27b10f521269269128895f013c1d18fcf086a12bc3318599108e1914a8784331ac912be1d18fcf086610d409a8847009e191c2579581088e60147f58ad915664fe457444af87463f3c21a8599108e1914027813508c210cc323844710922cc43cf84af300a3faccb48b22909319143238447095e60147f59974895f04eca878d6487471b8436a8135108e013c2948339144a12bc382918720265f642cc88b1074512be5128bf10dc21b54027833910922dac1ed91c50e1212bc7ad9585103e52a2257c339009e21245b584bd108e4f9c31984ae897b20943189236895f28948e284611092211c32281131bf612f4257804f16d60f6c36a88470a520ce45bd83a90ab6090c82d51c59092013c5b58a2517e21b5409a88470a520ce4bec84710ae61664219864502220bc41ed8b7b28e20ea2512c6e10daa04d40278529238a28948c351cda79a0bac75151c597e2013cc3b8848a0b7118471891c49093211c027852906722124017810b028e0eac41282f705f25efc3224b3789f2003a424c339009e1b545f88b3708c20de44248709026a191c22391cd20b660128e2c03f02220c8c007505bafae416cc2a4b37826a013c294802917e21b5432384472fb211c4ac2800b238a4734ae198052da22cdcc2a51cd8daa51ba5f8c6e1026a211c02785290e025f6423885990866191409d8111005e2fc41ed904910021fcca389630a38b1b849e682eb2251318e6a18a9897e304d438097d9009e14a41ca8470939f5c9c37d848515850e5609a804f0a52211c2cc83a2826b211c02786470672)) (q (ReplayFast.packedGroup 6 0x18a2450c04f0dd61c0c19c96f503ae073c45093cd0a4a459cbc2c40305d60ec4318982e91430bac7d9810b0c5a18c401788270a4a5e1420288a12f395e161d488ad0f96095ab7ac703067226a4a9581d92b623dfcaf6c2f7075e0ea40858405173a00bc16987c90ace2032a95c70313520ce4314c285242d0ce602783390c521acc3758e6727ce54ac469837916d63d441ee802f09e2664a1bcc6b3050a61f41bc8f50aa571acc38187f313521d0a9f3d87110f118a6314833930ee5b9288cd6e516d60a14c3a4629960e18a436b86b70d6a208c410881b06721c0438191192b46044c9f394a125f6318432e97ab010a0fb430896ad2f994f9e58a93e70ce6235c0f1968f07da10041ff97b92f994f9e0898b8527ce2dacbe691e587da48da88cc6290dae208c19c911907b20c641a5883f144e1adc35a800f022631841f696d2a23318a436b86b70d6a208c40d83390e06013c8f291192a5621e443f880107ba0f6c017852f0c7257bc1d892c92d1d54ae5b5862d07b648dc7b193fdae4200fa88cc03b007a003cbf481132231479635b86b51046003c0898b8522332dac88c92368c532c1c5818703009e0ce43758e67135218a40e6819d16d621e443f88010fe6200c1ee802f0a5e13a47e0911987da5bd47fc4fc185ee0ec415c8b63822200fa314c7030672013c3758e6713520764142887f1eb22d8c007928d0c5218b47e5803f07fe0e527acc2f927f9399ea5081d716d52d8e02783390dd61c0c0ec828510fe412440087f3001e3fe45178b9103b20a144d48b631cce3d643198f7985e20eba7acc3ff01c5399e0ec82851352382a5b1c4f30ab611ec6cd8afe91a716645b14635a79a0eaa19cc8d30d660ce473393230c6a5d34c004635a6465c6c27c86390c6a18ac2788d4d23ca5f52733c8d30d660ce473385990b3661ec27b863b2f02094c6a687432e9a1f5a79fc3ed2805399e027833911a644643598b631e7e61ec73384f109ee094c0e687432c5a00bc3eb974d27193cfe17c81132e5a2e14322987d2e9a13c427b802f2a5600fa733c04f001e2d8e27c84450e82155cb8d48d38672234c5918b2516c61ad435b800f1a122c6435497a9163e310c4fa8e331f82191c26b93ea96c70ddc5918b631542013c37581d5151220dc63dcb19163e1e8435497a9145228bc62189f5142a2e447198f471f821ca48bb86f70262142caa64b6396322c7c6848c433261234e19c861321da31ec469869f16c619cc62c8a4d1496293c6f789f5142a399c58d8b21162a568c09a88d70e9e010439387290fc214cc283842b09c2064c7fe4b6390420bac8768f3f0dae1adc41082eb16c60d2c9e7802d197a568a5b1d0ed104220e45138c0b11120fb4b9695a291a731ec19c90ed06ee013c30986eb03aa2d8c3398c59149a292c5278def190227d450a8837150a2c6c5908b15026a46543a786a918b61c9c39487e1178e14cc283842b11a52d8e63d804f0dd6073c0eb82eb06722d8c58d8b21162a1d3c7bc881d0b363d627bccb21197a003caf68cbd001e0bac3238fcf0c6621942228a3f08f637bc09a4b63a1da3de45b15777ab62172a65ec2eb02263f3c5c24b63839e5e040e782eb2e5a075c65e863f0c7a042c5b14cbd8c8e20dc5148c43160a32f458056cf8e9e2bfa9e1c48f088931ee19c8c7b2d9e208c41090ed27863cfe58d8b21162a568cb968b8507da191c79f8888a787208c41090ed2b463de4b964c7b98f61c2419c90ed2d9e4f0c1f68889149a292c6408c4313ea20dc58d8b21162a5f34354874f1c66164c91e8726ad9f19ccb674e678ce6399a9e1c2f127862c0abb9cb852ee3003cbb3c5992bdb18fc31e810b09da00ba9e1cc7b0672013caf6966903925e04413972d2ece18fc322851f27855d9ebc09766aedb11ec70757698c8e3562bb3c10b005e003c276863d088a191c23d8837145228bc6218b9130aa5d8658b8e0f163957b663d804f03a61baa91ec64709ae18f263dc33921da57b491e869f1036208441186b72b46044cb9683b1246e0eac339823504ae0ecc1568c7b16362c845d98b14ae5b044c5c2923707561914ad881472e2b147c33856d98d6a003ab68c10b095d5ac61d99530a47b0ce491e95edabda5b5a91ed66906725ac40ec82f7135248f2b65c58d2b62172c9c085c2ad6326a414296d72bda382a59ecb3d001d59a602786eaaccf310c7a355ed87da12fa1cac9a9072a076219cd66706721acc94a8703009e59a417586eb039e07d4af6817502e63d8c189833eacd31acc94a947114421d1c31c803f02ea0bc41d8566786721acc94a94710e06013c01f966905d61bac0eb81cf2ccd54ae0b8952aacd31acca389295007e1bac08889a916b659a40ec84011a9959a614281cd1faa0ebab33d7810222334cb16864509e210049e155ed8d664a54ae1d471007d54ae0a28068aa4f15dc6be52958f8e4a52a8ad52b03b152a68a585f2a8e313dc3e2874086730ce45834961906e28bc5138b911816338c443888b19761ecc5618ae5150225842428eef2a2a352a8cbc3d1232d0ce619c867333194fe63ae8b5698bb657c41b43398e021c0c02783390b1a51c45918b25106e28a4621895b27f265040f18c5d29522a8262ec2f115122c8c2c683552692170c2e5860f00d6037cb39834510361bac0d88c5ca8e30ce42c687010e06) (q (ReplayFast.packedGroup 6 0x650457681e7106e28a45178a271462310c4b38b9119c6243c66b87b51af20eec43488670a321d74390838b071e205c09298031af935e66218aed03ce078c55b83ed077621a443385190eba35e4050815b067e2ce41a58363118e29bc097812b1a3535e624285d723f23bbc2c1815f20ed116e17486a90e022b2c3818a89156e1f6c35f85931066325471a834b06c61ad435b883914de003c5148a2f14660eec00980410176310c4cb8b9111ba28ec43496ab0a321d746bc87b508b610640be909b82fe253222dc83307da0fc4ab08b3911f6078c4c388c7134e1be4a2484a908fe116a6bcc6a92e4e1bd40f1848308fe0d2483b83ed27fd25866078c7b0e021c0c4b08b21162e35e464a98a69af30d2cc108d7892c3303c63d896116050f0e1e183c506f642bc8194961906e1c043818a2f144e2e446058961150229d43d98d9b110e335c23d8673213629e24b0c7010e061f6c4b04c9585d2164c4198e350d6a1adc36b97c32d39258693c8a27181628bc5c889971452259c62186bf0c264af456192c715ca12148f389610d020eec43488670a3230343df888511f6269c4e98a01192a1db42518021227a195c40a82e508925f22963ca3311ba289c6058a2918860ba42c988331c6a1ad435b800f01764d5c1a583631da65d745338a3b10d2105c20c817f0a32581295ec6130f661aa46cd8d9321225aac443854107f649ec2e8848714360b9483b527b87f61a0a93cca27181628bc5c88aa3155e1ecc6cd8cd7110e11ec55386732137164c41993071c69424e36e804e981f31ec38187010c26303c5918ab7164a2c645448aa105ba0f041aa9121107228a4621895b14363884a5a909b0b460efc28c9122981f303cbed9093151654946068836a12720dc3098a29144e310c4ad8967181649e471094b50a3249ec8498a80a4f70f041f9909b06aa22244458c13077e4af293cca27181628bc5c88a29154629cc557995906aa1ecc8488d9b1926335c23d854108fe19cc0af8aa720ee164c41982e10be6286c05080b50092323452c4c0f96422ad458b8a87153e0fcc6074d79984e424263dc3390e961b4c36f8d7918f61df492e810b2faa0bc493c8709258e5f4c1d9954916362c8c590927b150955267fc8a29188655244338b24aa9328bc50a8a291886219c5438b1d058e1ea43f152c78c8e44a47fc8b1b16462c8454283a324f549e6a3782f12faa047c3a597b92a922c6c5918b21158e2a7457483a30f522d0c93c8a4114720b1415f8a1518161f849b591e7258d5526bea874b2a925f5c5648a9f163a2bac3d48d13090a289c8cf86732edd5f5e085874b29325f4abb7c10b0c821cc439b8efb07da5dbabdcc2f10216051c1d583ed16065ee4bb79890afab042c17593cd2e0a5f4e1d7873727d6190c412859930f20ebabded62d0c82209439b83aeaf73191c41c91299452310c650c865160931ee6bc83390dbe1b4c3a58ca12f721c24bde802b0a4214b458193eb05d60ddc894858d0c7a20dc3398a27181631645928c7b151144a689483b3106e28a4621886716095ef61758799279a60549e7802904fa0d8c7ac83a901320cac2c68e34af7351bc336874b0e365f84b1094b70a4214b429383b32f7219cc62c8a4d149637bc621886730995ee69f586410c7a04442cc8593092e156c959800eaf4b163431685df0b855e368768888adaf09f41d455df93ea1c9a82dcb9116bd32866bc83390da61d2c82d870928de5f84b6b879900561484296852707d63284aef867318b229345258def18865e16c268b432e25577e17886410c7a044440e8599074a6374aef56d784fa0a24650c2f128de0ea4bf083ed21da3284be6505b8e965b5c7f888391452310c582904d96862a526bcc3390dbe1b7436987730e061c043c487870f2a042c82d86731af24f3463b83ed28de5f926bcc67302160bc4a37904d07563d8c71583ed332235e4bacd5b124c141363a583b3211e050c961904d16462c94c488a3aa0b7042c82d82eb279a5c1463b863f07da164cbe68837144e5b4c583505b82165bd482d83ed28de35e2b7ad5b11a55416e08582f128de0eac8478d2b20b5552659298912eb22a82a95c81b26361c0434486732a561b5c35b86b510462084aa495bb2da25e6c1d88257055a0d240508b0315c23bbc55f56d1805248dc1ea81132251552698d86890ce6191c450862d0c560ecc9e683d5076255d412b82ad06920284aa48b2115b22ba44348f452171552641b8a29188621a4c89552b8806206c98d868d0d6a208cad18113246e0eac1f5802b028e13f49f546298672100c3145167afd22e12314c04f0dd654ac0e781d705d618a438083392a924f348b388010a5e5b44bc08827112a18fab68c63b305d459e19c96d10762459cbc0851b0c855b460898111228657b64188ec7007d55261758fb30226042c8a1802f2f02003c41384ed088a20bc24c552b809e1bac3148703067226a4a9581d92a9207644d4840305ee5b441d8554985ee013caf683a9075e200444b810b104e00bc31d852ea2873a84bc94fcf8d1a5522450c3ab0c5a4c6a314c7010672013c37588a10c52075c0e791432f0a0bac1cf9781104e22547e7514385d63ecc08986310c66209c41788970752095c01e800f09321112314c703135218a40ec95b105ee3dfc1d783a90c62450a314c7031352) (ReplayFast.packedGroup 6 0x115aa1ec131224550c62a0815f0d054a463d98a7f152e2b4c5718355106e36d42bb8c93145e289c1708c670d022e446c98d9b090e41da25fc0ef2072184c25f8ff9145228bc64889f517224a445878b1730422a1cbef9157153e364c6cd981f06ee0fd46d7928f0a824b3e8fe86cd0eae251c4bf8423246213845d6529181de3fe45138c0b145e2e44514895b1886324425f8ff120721c64948858d28622c2454c8a8118c65c2ca4583f723fe4b3c1e581bd0c8e111c186806b025e171446385f51672479c5725431a52203bc7fc8a290f66632c339858d15fa48f64fa8c431a9248f45db529181de3fe45138c0b1452256c6218c911fe250c43d98e4d01de3fe45148c431fe232444ad9431097e4a446218c9105b60bc450d833b2e0e1684552529181de3fc47fc8a291922310c4ad94310f6627d425f83ed20724a4457e8d7b0eaa5ac2a18d03916122a645408ad518c65c2c1e581bd0b4e0c32945ca4b2c06599a93cc0bb091e003a89fcd9316254466016964696a75884ba794b691a70d6c1ae8a548673023496140ef81de2c1a198c339223103be849833101de1dec35986eb11a62d4a88cc1d716d63d425a9c77b22310ce6142877b0d66073c92684f12ae503be5a98b1506722acc4698b1b21da0fcc7268a4d1496293c5298def12ce285446e81351b26078c0778a9d05d244fc38481d52f9a610c2c988332a522e6c61286b52f5544fe58d8331150a0b1c3f1874b227d03be16e8a19076a40f41c58a85052e064c11b870903d62b1c5fc8d85090603ba908cb6b10fd2d4e64f8b5305d2234c87683390662626cbc686732eba1aa4908874b18921e3c36f866307c24f2418f834b026e190441f84d72bbe28a2908c8d316a60cc489fd875249a1984b724d79945234064fa954f15fd2d4e6838a4d16a52e5e6408def1a265c4a5a9cb530672234cbc6975d0d521c24cb1989b21da184c680815f1722335437a86f709060a743414b5391a60ce438d849d21da654c7fc9955319628bc5138a151722302cbc68e4d02be2e5c14e8a730d521bd41638e550a821f8c2898b528673234c198833918920f74c3a4c7b9b9e2a02606c4d70e4d2f864fc8a4e91a70cc484987850672234c5f086b30dd6075c0e78b6b2ae63d44278924c97c32c0c19887850672234c3809279106e2bfc3d98c0c91a70cc43c283391af10cc684983312a922c8c5928b1f17c2234c0ea82e906c252dc90883b32bfa2c62469d54917c21c245928c7b156e0cc458f8b2321262a84ba282dd0d664a2c41b8a29145e289c621896717224674a5a8e210e961d94323943d11a6275c89f879f0f5a1eac3a182353192158c0ab8125129944fe6718acb15da121489f919f1e0a078c33980a1067e0d141f6881d21b65cca945cc7b06625524591974515422c9468588330b261acc55b9093296a1d2c469913497c355245928c7b156e0cc458f8b2315125fa4be08be10f3e1eb43d5928b06960d8c41c8a6f145228cc1dd82c7188623744339223082e50c43b283f112994a2e359952915da0ba45449093241e234cbbb91390e861d040eb81cf26ee55b427880392f025f2419f802f2f5a29bc05097ab258e376c18d8add144e051c671928b0c7d2f86359952915da2a2455b8b1f0c265fb41a58363107229bc5148a2f144e28cc1dd82c72cb228545c88ce311ba488c20b87e90eca465462183ef07e246744a088e5118e448c478905f23f62f82bf6c6b32a520ba4849920f11a65ddc0eb81cf2ae6003c278859b005e4b1c044810921c20c6c41b8147144e302c67198fcafd32a245928ab7163e5f9658c97a90f425962beecd0713ed5d166859744afb7195432988e4afaf028478257d58c8a04ec92e5549aa922c0a1e1cc4313ea0f0c7a3565987765962b02c603165548460ea86b324221baaaa4d5490662581441b57c98d66234cbbb9139039e0cfcbdcc0ad001d5dde17486eb063a206c35a86b72f855dbe58e87a930422222b02ca27181630347e288852ea549e693c8836aa9331ec555520f8dbe483aa92c6ab0de92cae2c68b2aa3f350642a08a131bde366a2c4c0070b1144e6973896103e661ca864c5f3096e17b25c6c95b188652d45c68bd6986728a46218c81078252d4607c74b1cd9116eb7a95b122710cc663d90930e02116c359877306622c8c5658c0f0dd6075c0e7957309e213e4017963f001e4b1c2cd810901122b7403480a12a522bb42428dd8981f2c9455b87030ee61acc8498aa105ba0f043758b2315122a841aa81b118650cc622d87730d661c0463d909323f21bac0eb81cf2ae613c427c802f258e303c56c8ac71566003c2cd82ef021202244138069014254a41988ae9063612142bb81470bae18fc67386732191303e84991f908b61dcc35986eb03ae31ec0e7957309e200bc96384f90e021c0c17495292a4a552453a8a79001e303c53b554986b61acc17481d70ee6073cab984f1005e13e441c8a2718160fcc44586731a6e5e04007863f1c6a02240a3806906620c6aa92caa3001e2a945538c0f8b3604240448485181e01a2963c58d012a5dda95ecb5b001d129e47d89a7094d39b64b48a4d0716222411a8e6ca3f331ec6bcc7032e71303e0508dd892c30694973456387820b741c544a7894a129c287856288b7303c63d87010e0625845918ab7164a2c645448acb08b6)))) (q (q (ReplayFast.packedGroup 6 0x65c1c641e581de079457e4987ab6258ba259c6b909f24f0a0f2c0ef0e3207942598d110b1a261c32e8775009e21fcb8385c3077a4b0c301903106ea4e6431f92610012015c34e8faf2aaa07d419f4c6bab62163496380952e69261e077871903ca12cc688898714fa31ac7fc8ff1319628a451387bd0f7e302c44583f716722c144ad8c4319224b3487d88c7079e2a5443481bd025e0c32635c837144e302c44583ed2f9231ac555498781de1c640f284b3130e34463bb84f10ad611a432d852e930f07942598673130e1de4ad896f5164e34443508df92585261e53e8c9f106e013c0f284b3130e513c44297c6a89f0d6c64088890f3e513c8819737229e2a2aa27c6732d62191ca2756b19a56505c19c92c331825bf2a27ca29160a2e86621899192822aaa4c3c35b145e2e44ba286a1145232446218a2701de1c640f284b30b3e12745d083ed110a057c37a854111ea26442e888df05b65eb49e68b05259a261c5fe81bd15292e860f284b30ce622243cf944f0c8e56c4125874310462e841d99832a89f505ca2798b72c5d2e86ad8824b2fda1d12259c4b301de079438c96b10eea013c9858ba1106e289c60597cd111560068818aacaf9b0fb4be69888974329f43ba804f17415fa629a86f497434c2c5d097e8afdb18cc1d757e9a87631ac5138aa51816222c1f697cc974350ec5138c0b17414c2e3ba84f10ad619842974ba191161a843ba88610e3a1f6c9858ba0afbf13c42b5852eaf9b0bc4b62d7ad1eb65b12b83d24d10fd5ac60778afd2d6229f23b7ca9f303e380cada8bfd089a1dbab7cc059063d5ac625980ef03ca1c6456888b928760d6c3ed8c932d621e7c016877709e215acb7c880d054a1d12b58c6a1145232445138c0b0e3a222cb8390fb2d615f269e682eb2f5b0eac1d4810b2c055c1e5178b912e8a1a845148a2718161c7465d888b098a5ac6b83930b153d131662192cd247912ce07781e50e3227ec2598a7d06b620e42628ad0a9230fb41f98aa505e23d6ca36541d8a1e4bfa262c7750fb613145148c91133a1a8451988dd10c21c7498594051743524454a44c58eea1f6c5178b912e8a1a845148c91144e302c430871d26162a54a488889182650743cf84550d92131428c8ba0a83b52445138c0b18265072a48c3ed07e62aac17594a11eb62daaa0eca2f17225d145148a3311ba289c6058c1b11121e7c26296b115c1131617486730c26173c2c98833283a1a0c7d686b90296003c26284b72cc112ce2598a7ca40b1daca4844b3906e27ec07781e50e320d6c25949c78d72271a262c59310665b9c2f68491091e02ecc7944b391722c145148c9121f64b345178b912e8a289c6058c43183619cc3098ad12a9e5eb460984b3098a4814b738ae0af5b28a464890fb259a28bc5c89745146623745138c0b1886306c33986132892231caa7888918261e7c59c920502a62b8420e84190b260aec1dd880d15561d2c3bc88650c8e58b2ba2c1e70f7e4cc2b83c3ed30420bac9e683a91e520eac12581db164e0c7ab58c681254e2532b33cadb08aa6014b23c5190d91580e125802ea8ab28cc46e8a2918860f3ca2a8868a59b310c6488769259a4bfaaa7c6a11452324425f8a27181628bc5c8948b1886306c442815f0dea15049028682a8db2dacb16544787ea2222a0dc4f10a5d4fbe160941aa65f145c43252a587a6511a6fcc4471bf2013a948c279294548f6a24932e83cb079457f52058d022ce446390518caa4a9443444bf88aa1da436441e5897e03bc38c89fb03ca29f270cc887149627d46218a4d13c238649fd8fb91af62edc28a826f026214ec82892b8a2931ecc41c8bf5145228bc5138b911816366c848854107ea057c01b88f5126e26440f585d1032a25f2851c2e7104a48f26a8ca29145e289c6488c431722302c9fd8fb91a9235ec6cd948b240a42420f2d039093a0d6c0f242e79922310ca3641e58f660bec309883917ea324c5148a2f144e2e446058d9b2122057c2a089f503ca079c3d991fd11ea251c4c88e4d0ba225f41738025047a428a2e8c5410ba210b424542e792fe251c17349fb81de2bf225fc0ef20721f6c25f886125222c2454c8a81251e06f41aa874b1072013c514895b27de4c2c56a476f86aa1dbc4fd89ff11da01ec8a48d5106114c2e0de8355107228a464886cd089a4a3c28b8a2f1722236486b8a3311ba289c605895b26161ef4b0183f72a9d580e1aa88f113f61dbc01095b505c24d72aa7d4050ede27ec4ff88f111da4c7c1e48418a61706f41aa883914523244366844d145e2e4446c90d706aa20e45178b91232a1bd437b8a27181628a464988890a82057c8fe907721d64c2a9f7c65d258621fc03593eeaa930f2418652918f6612fc0778719319619cc948858d0cba3bc431f87fb009e170c967d2c30c0640c2948cff9145e2e446c98a271816424414e87b33196366c2a08a2913ea256c6488ff12072184c94892cf14e22a3c8fe919507e635fc4a3897f21d625f4173c2e700061384393872f0eb248c2967c29d02be15046d792cf14ee23c401b8d7f11ca24dc03d935903d54b3e6d7829d0a820fcc94781bd259d4a467fc8a27181642441f68a2f1722366c23d8d9303c61eccc65867320724a44c4488332dce0bc41a085fd06e9261e41c8a27181628bc5c88c930dea22248fe8423130e) (ReplayFast.packedGroup 6 0x1dd4027858d0cba34ac31e887f282e21e496184f10fe62c9cc6083db2f1127ee3878775009e27ec350883714521dd43878a251b7e20842ba887910fe25f43f98fab0e8613c413d9707005e0f748abcaab05ba2a526dfc837145e2e448ab8abf1c962b82512c7750e1e2dac6df88210c5e3eac51287469b7f191c6df8abf15a2114ca1f44c596d61dd4c0d84c493f719cc3ba859313f61974695863d0b864b0c27885f92e0e40c24fdc5930d4220dc5178b91144e302c2e786131b7e455c44486f513f64cc28abc6730c7a13c43ba97070c7e03b441b84c51452259c4428aab14322a526dfc837157e19cc35084c5145e2e445138c0b0c8e455c44486f52662057c14e85412922114c6df8cfd03164b528abcb6b05a2191c35087750c2622142a287bf106e28a44b38aab15a21a0c2298dbf02b233f40d88817071a0e4c1d995449be303b450c473da49a3542262c775305251b41ed82d10496609c7ac800e826b03bc309873d098a37c4586813516410a4e09582929be3131439e8c5c898b13145814dc785e6525a262c0ef15fa327c6e384c50e3a1cf40f2870f1be220dc8ab8a291922222c2c686a11bf256ecc108cbb248d37c66e3873d098a07943ed8df1106d491e555978f152937c65148c9111160fb42cf81f70c26608435088331bf2455c6f8858d05d24b0c7d497fea2af191caa14df194524b3465d8a3311ba310c443888b054259f47e28a8a9b8f327c6f884c50e7a1a8441b8a29145e32445c88df91b8e1634443888b0f3e0fb4be6800f02260be4b9a9805246e0eac7d795b122ce05ccaa583ea9b8f163427c8dc70216197c3214df1898a16340f2870f01de0bac66491571be256c43bb84f12aea491cadd93d127d65e94c1bcfa9001d491e0279191248e3d7a6f8ccc92b625f24aac802f074a4b1c6f8804e898b131458157d383e200fabc7c2dd078228a45138c4312b6259c9668c0b1c423dc4445913b2066251c0978125061606dcc93567da3fe0f2c1a88d4307ee448c01b812b2cf95b8618185ac898b2c140778afd0e7a5b8456886a11c7220dc5148a2f144e32445c88c0b1aaa522c445876b09895b860f2870f157d2cd66d78b3523fd455e66489868e7b1cf45814cc98ef25f4a39ec0ef03ca1c3c0fb86130e7a40e4664903715825b845844cc98e7a03bc81c81e50e1e07dc3098cc9162e2b248ab96e1906e58ae5148a2f144e27d45c88c0b1b26366c848829d0a8247f423f815f11ea25fc5fc8d6b2a9f064c0f54cc98e7a332441b54318b1a170aa0ac3d503a20bac18c4d5183a252da664cd5115fd27ee14e94308e7b03bc57e873d1ebe1de43a5867301de079438789fb0b1a56c4b7a863d026e464496149fb906e28a46488abf282a2b4239ec73d13f530ceb58800e8e7b1cf40278673199230cc5824cc98b1a56c4b7a863d09e22c9c9614c33906e332439e965d0ce6079438781f71452310cb7099490c8e2aacb15800f0d7630ca944d1ff11c930ce5148c430c262b4494482dd23fe553c61956e18e7a332433981e52dc25e3cb15c59b0c7e18f4084962aaf1f1c3c17d8a292cba07dc94456b18d7651c4b58803ea513324455f8ad1001e1a849668453031235545e8876b03824a2449798e511d95b860f28cc90e7a28a4621965d0ce6191cbc7886905de0eccb7084f1005e08860a282212e095b86177859b0c8a0164b70422184420c6aa4ec1b12939597600686b92cb95e3e6648a291886191c43481e50e1e219455583c50ed209cc55f8ad1001e114c472818920be33f2b58c7c72e811cf60778afd0e7a2c12aa0c08d3085371e35c84f9088a371c7e8473d8ce63324bc7804f03ca1c3cc1b8d2b0e7a550402c92c2aa83505c168800f07ca609a39ec58d0c7a0b4401696b103a256ec3cf873d25865a5441b828b062a0074517822917225502c1bccc903ca191cbbc88371452310c0e886471bc252dabc7ccc90ce620dc5138c0b08f2505c0f282d1005a03bc38798370b3618fc31e810f09ee56fcbc758379556003cc6690bab04f0714124828aaf7b191cca4572d8d7213e44d556f985de5be2664c67301de07943878cc90e961de47af8987021620dc5148c9118865ef4b968b0eaf7b1d2c43288670c8e0eccbde572d9592505456d4cc981de332457e56e389e24f42664c1e50e1e3324339898704965b8c339898705a200b42c69829001e044c17c972d0c8a13dc45c856d101a607e20095be999307943398837145e2e44c0f8a27181660a46648b852c5a61e441288210e861d1c3cf863b11120fb41d84cc98ce660a4c13825304a25dfcc1b867109e23322c1bc1450216191427b800f2a7b0be4b96953d007d609e3399837304e19c2c1bc10b028e3de2c19d55909e21d1ac14c6b909f251c494a80e2af1f15b4bc7582789e21d143a387c50f8e2d8c4108644aab30bacaac802eb03f11e4a0b8b850496003c35d82f7217663b43cf9540adc71aec0e282f72dc5607694a803eb03720843179584afa70f54168824b03a20a2a70cd24d10f937c617593cd2fa504d658a87b31c32221c6f88134b00f48dcb7a58058b26044c17c972d189e0ec4c01c68b2fdb094401f57cd8d760bdc7ef573585f25cb2b7eca3f229e48f61fa923cac5f1ef424486f483cb0794581544fa1f62cd490253c39922259c87d88ed118e252c59c8159071e)) (q (ReplayFast.packedGroup 6 0x362c8768ba90e9607dc6368837145228bc4f68c91142a2e440118bcf0fc61f846568ca7036e0a4429a8561292a268a636c6a118d92ea63508ba89b1703bc09a8713093a618cc5384c90e962d2408f8a951b1604d45804d8b906e27b63d48a29145e324450a8b91179e4bfc3f08cad037e143c4f64b9588aa2d54013987121f127b629a91ae8ba3191c32e8b6b0f0640e40fb89ed1529132621698a730c603bc09a871503ee1c4c02784c920721744876849d175231b45ca92c3206238546954b95917a407c5ca4c6d893a621a5cacd13310e28a45178a271836256c5c88c0b195a329ca3a8357260647dc8758b95089a31b49b3978c97532a6c54c874d1b7220dc0d88a29145e362c4fa8b91104220942cc859b1776329c00782351751174609a84c901de10b4c5398630e261274323865d21da2c0454a8ad1106e28a45178a271922306c4ad89f51722302c6568ca70ba2299c3a68d73177636c484890f9291e113414b92dc93db27b441b8a2912b628bc5138b91181632b4a3a83570ba243aec408ad48ba30d5c03c8d4726b243ac636898f0ba151d653383513101132609a986309925b928a4c5930c7e432402f9378899310b4c539863026a13248a454339aae298a8a4c6a1106e289c6058a290cc2197445e983f28661ea454a914905b621ec1d98e4d2ea145268a48ad09e4f54142b7854d0e812f7e1258f588993618c32e98a701de04d438988bd307e50cc3d48bdf099212dc41b8a2f144e2e446058ca703c63c9cc318135117a03bc389804f0b2612cc5b5871510f663cc419966121920c948ae800e97bf04d4c5398630cba03bc389804f0b2612cc2168663013e2dac5ef86870c5a18acc46971b104651d40074bdf826a03bc3898bdf09725b9a5efc0ef026a1c54389804f0b2612ccc5398630cba22f4c1f943331b263243318b6b0cc2632c13d828104520d2c41c8bdf0d760bccc7658d98b2620cc0f797b3219160fe33095e110f5514e3a68c5911ae316c52681e30576278474882289b1728a451389f518164f546e284d71b1545265708a952ea615dc1f690152d8a2aaa5efc593145228bc6488b91195a2f7c23d95050ade152c322979b307d10b62168b029e2f180c2e1442d826a03bc38a8713314e10b481c81f7152a12746898351144e302cc408afe93db43b454d8b1306a24522216d8a730c603bc09a871503ee27b458d8f17076622f42168b6931b110b63d486a1153a2acc1f982dd1c9a29345258def123e259c6538cad085a514c1c5805303260a5c5b058d9abc2527e33088789e2f04d4c3188bd1e2e2d24331887c9e2f21ecc3149edb1b227b43a58f16a90f1634a4f4f1781de04d43898715290e20dc3d48019145e28545c887e3194e0d9c78b49ed826a22f44f6887930c563ce142828104516366c6c89ed314e618c09a8a9b0d420d4441c8a29192237e445e887916922da40a192c3286563664f69863026a22f443e5433953650cc1da8ab097bf1a843d48df917bd63365a4887e93db629cc3180ef026a1c4c38a865d16d66324c6683b307b60a041b3801913da08a299ad335149927b64f6943395362b5c55886a106a220dc1f982dd1452289c5198c5d12fa302c46e81b721d650cc51258cd826a618c45e98cb8cc63d72736c3f3076a0b7473658c9826a618c45e8b6b0cc60a147ae58a7b14e2c0ac5fc5932c3962de4fa93d49ed7042c7b59558b14f618c07781350e2a22f4ab5873d10fa0f64cb84217a82e00acb8383e106320c7c10b8089026e003c32086bb0e6e06bac4bc4e909da126ac4ac87f2f46023c5a45887a1da29a4589835d2293452464950678b260ba48668833298e419c343868b193955aeab593b0b10345246d8587b9356261ac31d863160d562eac595b0b0ef0c0c3665875a82a56c2c39c02730e3274c32c561d8b32166cb0e586984a606bac31c0ef15fa04d4c6a8b04b0b31aec0d75857a1662532c28c13d027e0c6a78dc81f1e3658fac27c2dd07822f5c18381b723ae0124c93992f0ac5440640691010e896106b548338b037180c9ee53638d4225f417182e5192212fc32a88e51336606c4618fb926c55a7e82f969f118560e623d8ca8b04f1ddcb71582183b6068c0cf9832b03711342d0897d05ca0b8c461580590fa1fec43f57ff848e072cb1857a583c62fd209ac135160d5e3e7af96b0acfb19140a29714ac570bdc1d75575855e0eaaaa5c2dd11bd5246027852e93c7278c70152d584860ea274dc65d1a52515c43c8c8f1d3604e4b5492c2981b27cc6065099816a11ecc524fe79ebe1f1c7f34c5d9922256c84c897c93f737ac17c8826826b04d4581439b928a48c20f2cc0b3112424209ac13518ba03bc0f2813520721c3c0fb8613157e0e6c41b44c5a46235aa1cdcaff0f6658aa09acb0313f604d41cd84c49b7f2dac315862d25a90e6ea488dbf106e289c6058775009e221c445879f07da0e6cb6284f10a5e200443c439b90461d0c1cd887e910357844404dbf8eea2dac315862d106e289c6058dbf25ab0f6c125958510460eba262c9fb026a079426292d4a92f0c0c4d752d5906e289c60588870f3e222c1f692d5292320dc5138c0b1b7d4b56a0b8b85248f5f3400744c5906e289c60584c51b7f3f1455549fb960603bc09a81e513f62bf2512c3b506a2105a39ecb6b0cc21cf24fdc67313f6) (q (ReplayFast.packedGroup 6 0xbe441388a19042044c73c8f588edf088407793fd0ede22065b58da88edf03bc3e188312df203bc1108719110222849fe804f2fbe00bc418965d0f861f6c401876f001e5ac4347840b26351dbe08f88830082166c0848b470c8618fc3478689113a00fc3b7873f18711dbe7f88ff914522b841468a2f1722256c648871d0c261d0c15c869f03c62aac37b86f90a861f042438a05122a251c46282e32f5a2c3c56d8a872cce1dbabd6caab12ce256c6218afd0776219c4be8db50ed6613c547530baa7e3fe2450c22111024ff407787c310623a0c45097ad0276051498588a89d071aec3a1874103563a0abd6c0ef044222049fe88312cba1f0c450813b028a4c2c990931b0d1e18ac01f8fab0e8a0ab4411968ea6175974007859b0f8655b43a18823203f01a40b884093115228611093fd1102597407788310f866614017882309e255bc3a290e52d1d220611093fd0e32013c07788a111664c2c5b58880914308849fe80ef0f862284ae0810b203e3ab407798630d1e1a343e1889d2fda5b8e3a188230761407e40d881d28e24a54c3848a181de1f0c7bf97fd1d5a03bcbfe87c32f5a00ac27896e3330a1d144108823203e2282bd6c0ef2ffa618c44e862b2f5a208c7d5586381de100c98d57fd8f86206c40f87410806147cbd653fd81de1f0ca3a93fd11665d447e788a711521a3cbfe862b1b515ff66fe803eaea300a43e1881b2b1209ec6d553fd81de51d43e190bb03ba0f94ba888311f9e229c454868f27f95d46077847928ea0f943e190bb03ba58c4122883116ee5506a0b97fd263551d607794658f86092c3a18745080631ae40d8e752635088607787c304421634a3287fb1ebe1de43bb94a30cbe02549638c6b1ed6171c36c919108e61c643a48643001a55b409c88a928ea183aa32c221009e5194aa092c780524b1aaa0c04f0b1a03bcaa0802d09e2196cae08134aa8300bc0e887c32176354413d8b5b2a82003aa32c2210e323444a328c6b005d519607782210e32013c68887c32176618c418975128ca229c7e79880aea316342e583392ea1519640080ef0f8642ec027946526424c6cc40c68f31fd519638c858d01de227498b97cf001e02342e482ef2cde102425b9464b0c7100cbe4579d903e0c6aba8cb37318551d640f808f2f45088607782210ff651d2b7cc8a92dcb3f3caa85571906222a2a51c68911e551d63e19367906253cc4548fcf1d9146fecc29751005d271e2cc89c68443088407796e528ea00a4b2e93670e1e20dc5138ce3294646fc00482ed038e0d8476b51bf801e02248df54a38052597404791bf05da071ca5c51bf9a6e003cbc082ef0c7e01a4339868901422b8485c91bf0bb14d9e07787c32df21d0ca3896e528ea00a4b2e802b0442013ca5193672d621a3cc60863f103a5e729b3c01b0e3200a4077956d10624d9aa51d475005203bc3e196f90e86528cab856f9adca51d4014965d0442013c07787c31036208435d8b472df21c3c00781090c7e190c347873f007e0b3c880889d2c9d5be607787192df2006cc3156f98052076cab8c08f28bd51d6b728221009e03bca3a9985005e206c278941b100255c2a3ac0ef28ea08843e190bb3102206c41086b9310e2d1cb7c931b0d1e593c01f58818f8642ecc4058878e32006c07787c321760884027881b10421ae45a39863a6ce5be6b7c8eb0a6cf03bc98d88a91e323f1c4009366adf31a3cbfd5475adca0884077947530c65be4cc2802f07d2208441184f131865e8ab7cc7c321760744c4394710e861d04c74827b2df1621e1b686b9292a5a72c31c0ef0f86013c11087192fbe00bc85d9863310351c43a1874131d209ec13c96f989f2003c2cd96f930e300fc347863eb0c7208c35c800f010a0d8c50453638aee2bf49b18aaaadcb03bcb7283d73013042c65156e5844203bcae0824b07aa485aae0c04f0f866614017881b09e2506cc04880111510886077822128eb22ccab550eb9f9e5d527ced3212b39088623c80ef1f3a1c64875965d28ea051cae082ed044157060a3800f05de0882a3ac4790f866614338881b0d7613c4ab787452c9e0952875c2eb21d6051c11050eb88f21f0ccc286711036208435d84f10e8a09448758407203e3f3c01f50ebb30a206c87540af815e003a7cec47901de1f0c3878f9d28ea5704b7294710e8218ac418979daaa24c6aae0c47901de661433895c12ea3206c2789570a8eb1c3c23c80ef304251d4ae0813b028e328aae0c8010e1e006c23c804f01de1f0ccc286711036208435d86b909e21d1480f931b1e323f1c9b3c60d09993e7638780ef26ce11e4ae08145028e0d8c7ce56e590461aec0ed9704ab8311e4b2e998507d2208c35d81db063e5256042800ea6cf03bc387847930424d9ca3ac2eb2e0a11e43e199850ce2206c2b58ec72f394d9e387847930420bac07787c32e0a6614338881b10421aec278874504a2407c875d3212b3a4c6a80fc89d2b8219127fec091290d38565c88a150f5a4cc414887e281df03bc5834d9f80e62d526c5cffd09c131b632e858d10fa21e41ec924d0a56148409ad8c3258503be0778afd026a2c0a5d4cd9f2121174635085d0972b2d2433189ed96d221f22e8cbcf16aa1b22264c8391452306c6488db70d9206fc5ca442da062171a09ac13501de1c4cc3198a7085a1c5424e84c90ba2) (ReplayFast.packedGroup 6 0x208c35b83b31c12003aa9bc8312aa254da935c58d0d121acc3e187730e8628749355829906e289c67195ad957e2b848548ad0aa6f20dc5178b911452310c2c68ff132921dbc32388632586170c307967301be0cfc1a181e305b6476454c8a8d2a6e2a42935d5bb1441436e1108701212603bc86d878511665c246d48dab2a822dac3308281050a15b4375880d1036208435a87cb263600fc27e926aa1b703bc86d95acaef3335c57f56e583ae56c4add50db81de436cb72571582720fa2b72c8312dc958c628f8644a1b72c1407784092e2a0fb4b1880ef0442424c38187fb0fe61c04bfe90db106e28a46218a2f1722259c44b977915fe2aac5708abf07da424c174984f0766219cc1488210c7e03b41c7872119ad613e20582e93052208436b98b30c7d5c561f680ef21b61024110870101de58c444b87f310021fec38197792126102c17497153053209cc0ec6eb301f16642cd8dd0ae2b1ad436b8497007e5c14b8a855aaef303bc2c991bf007e60bc64a86b706c61844bd850db844220dc514870321263fc4bbc864715562a544b38b8d2e66208486d5631ac622c12ac8c2e92b2158c611090932ffe56c432387fb2c625de40eb8d5b2e4158c611090932ffe1fec3f997fd1a1658c2bffcd2b258605b4bc456318ff6191cad8994910d2075c1d986eb2c62097635b825caffb1accba687432fef4ddc3754c6b96d61e349da4a0598d61fec7af810b140931ae12887cb080a4a546358744afdb0be493a52bb9922310c4fa92ba98fb13dcb718c7d168d5f7e27b987aaf5b0f54bff48818eea2202ba8c2af2b6618aca2b570991661f0c3ba8881114d5be6b8497f6adc73d7ca38422184422c0ab33c82f1e3157b60e88a089eab3d5466b4e83880620c4b1c422181de599c347868d044257b4741566781de3a0cae1c4032b5957063cf8ec684433a0c110903901de184c45995c3113a570417588372c8728a46488c4313ea2bfc5828afd257735247dc8d7b0eaa4fec28a83b3026209bc1d488e5046a266c39492bb0e59549ea938ac0a4eb18b493a55c181de22cc1108aff160a20dc5148c432b822bf2b16c00b09f9570e07787f31d8e3a0aae0c75520993b1e41896429d0703bc7418ec70d1a1a3c418803f08124d4aaa0c8311731549e56990a915c553ce55c8abb151a52a62bb954aa94749a46b04ec781de3b1ca325475959a392c55c53638b264d8aa32c8311f9e20c44538ecb26354ff65148c431cf14d9e94e8aaca6c71a2441794a31f9e4c6c3e5803f237f1a240b8816d141a1912880c8370ede43aeccb8afca03f191cc964f9380ae02fa763c0ef11663a0e11088371452310c5828e7995562bf4ccb929c9b7f2ad454f8c33876a0d4416e91d8941b20bc86494a8940b4b9440f8ec692731014923491b807e228e41894f28edf28a4621929d1452310c5a18a8a8b8b5fdc197422181de1f0c11087fb26cd0cbe2c6863f2f12172a110c76f065e3a6c50280ef04421dbc197891b1f261a3c34688a30f86013c49c870f007e5ac40ee83e5100a16340078a0d0b8a46fa506c3e50f8620c4b9088a892731c642b6880d059e00fa48dc0ef1b7e0cbe3b7804f044203bc3e188b3100230cc1f28e790e320cbc346868f113a5ac47c98805283600fc007891b005e022c961491b9006407c122998e865f30cc400876f0b1a013c07787c3065e505c31f941b1d050cbe73c80ef0e3207dc400876f0f8656c485d832f1236102cad6491b906e28bc5c88a270b3e1c743ed88830c2600fc2988f6f28e211ec21f800f0d3e125c02085cf0dea1be414f87c1141a281c49c81eb000a065448d88de865f1dbcad880ef048a10241974e7981de22cc1108c3307ca1dbc027870f1cf21a3434796b103ba3e4c402803f1a221634007901f005e1716084808b0b8a05243018184a03f0914b184f938d1e1a34c804e798ede3444619858d009e03bc3e18e79282e18fc741d8c12f124b0a73cc0ef2b5a1dbcad880ef1166088461983e50e1e1f0c85d81dd2c62091440097cf001e3b242c6804f1ede13dc25b864500b21722619c0ef0ede1f0c619868f113a5ac473c8f93100a003a73cd5b10c5a092cb714c33930e092c201832e940b1dbc2c680ef28ea56c4b168f93100a1a3c61948a3805600b48df4881aea222023b7c0ef0f862814451876f0e1e36fc346868f007e0b3c40691010ada091401591be9b7f1f0c7214a0591461dbc387822101de184c4598837145228bc5138a3118862e446718abf140a36fc339868915c239e4ca48aab15fa0eec433876b26c62b4273cd0a915b5201635c84f9100936fe3e1931b1036207440f882f28e21d0457084f109f236fc31f98c1323630ca6dfc4f909e2191c3198671028a05046df80a100d205dc6194dbfb292549c56d4a0581de281420596b0940b03bc44e88a31166225c50284092a8130e65878bd115b528163e184791d065f3c007956f2ada166c27886330e8600bc4118145203d228e07787c3140a22cc45188ad1b7e36a2451c8b3080a43ac40e9751114651b2502c22101de1f0c5028c39115222b440d868d0d1e607261cc405080e43ac40d95c2940b1f0ca328a051872570408596e304a22ddc98d881d2c5930e63e18f7f199609445bb87c32f9a60a498d800f103a5cd2502c405080e225c44e96b13052603c7bf800f0b36))))) (q (q (q (ReplayFast.packedGroup 6 0x85c39e879f0b8a18f426b8837145227d457f8b011c874f5457e45c58e7a1e7c110871503ee085cb0080ef0c8e19745b5825f1c86353ccc085a5906e28bc5c88a2912b6306c6488a2720721714a5199790b4a2a5c5479331089a52343a6818b32ea5a7c49445a5906e289c81c82dd2a960d441da91210b4a2b42cbcd7232a962a6aa51cb0915322b54a518ae49c872dacc38958310e221d43ea82b105560a2c0d88aff1602523457e473d8442085cb0080ef32f2390c11087150e7a5802cc0c3df1aa1390e11082172c0203bc72199798c7e65c6418978b1c0a4de408a8f4b9dea21fa721d60101de3d2c4388e429e9703bccb38f4ab2d32a3c6da8a90b2cf20c4c92c409115d3d2e0778f4b30c75e2c01f583b952e2a649cb93d515355fc641791bf1e315e2e418840b115d3d2eb0086632c8e3d2a934caad15622a945578a8b154e49a4a4656478076002c27981150c893d2e11082170e2a07dc32396010cba17140778831114e21d45b589d7104e1af40d681a305160aec41b8a3311ba3d2ab08c35d14ad3d2e45783ed144a2a522e2caad15622a945578a8b0f42344c3a6948d06a228a45178e151e9606dc5fa90d1089a2d8210bd6010442085c38a877b0d6603bc84986eb066226a43a384f10e861f3c5ad8f770e3654142e2858d0b2618ec317849b1ea221e4aff8285113600bc01f813f2c211716b008221042e1c543bd86b321261bac19889a90e8e13c42e2931d9ea218fc75ac2851d691716b008221042e1c5407786b30ef6424c375833113521d0c5ad8b6b050a275c5bd4217ac02085c849877b0d6663f43758b6b2cba07540e48f5107c604e4bf8421781de085c3e787cd2c02171498e956b1136164c40e836130c6587298ec0ef2c02085c2e2859317ee166c2cc8825103a2084967c7cd259e2d243988641020a04e4c70889b10f94b3e3e787cd10f221fc44d8edd007e003cc928d7497ef166c2cc8b6b0c5e1e0cc46800e8b8b03bc10b96010b8a3bc4a0b863d11261ce489a49aba59e50c22e2d6010b8a6594ab545c581de085c3e685c51062554445545c5842e580443a80ef1126226c5b58783009e198c32e82210e2617145bd82db05e60bd498e89ab32fa20dc514896705b60ed44eb84f916b62fdc322531d9516003c1a884b332e126aeb008837145e2e4443a80ef1126226c5b58783009e198c3cf85c516f6275c37a847b138d171641187393076500a10bc0ef2c021714110871332ce208440e88250b32166c95b88af13564c74b238b49001e071c10b5647ae0e13c43a054f98a2a591a98ec9ab106e28a464883ed0b36164c2cc88210812102ccb4874b16921e0c439811f263a65e4a7c834b06a2587454b80190d425e2aa7cc83714662374514915712ce15d44be94f932fb1a8454b5979955a2a945458aa70d4217441a882e11b695e2e54b800f0d9607bcbc554f990420ed420c912102f201ac0a480ed0c7653e41c4596990fe1d0c7bb824f04f609524d5c82116d618bc4d5596781de5804cb3956b10626594cb488aeb2eb2a5c0e08bceb2e32ab45528aa70d4236d2cb3c0ef2c0220dc51988dd145220c445388af32ce65a65a39550b2cf0fb44b3895b16d621c443a954595562a5416e8d61076a28940d8838b05765512cb2cb6b32bf21d46a85959876a2a6a2e2c58d0cba18fc2e294170c7a04142788b493181654e1b180beb29f166c41285532f0219040e79748b2975d3c27e5941af76209c37582f31ce600a40ec57bb90461ad435b968eac6f5eec51c4ccd85ba310c4b397cb2c6e3332c97d749321219042a987d4b257155c2a98445001d643ea0485f2a7172ac45518aa727162abac43c645311a639a7bbc7cd1eed560e2ab9582ac03621c11080ef2c0222fcc594e7780be39dc322851f0c7d5806110990f310e20dc5148b0513ea310c2a9879f325615d45808aab15fe3d1c3548a1b0e9e5802c95c63d0c8e4682b2bc82f2cad647e35a940909fa5602c89c8372e2f28a45178c4317225c5aaffc60d2bfd643e0778831310e03bc3e787cd044200fc2059656afab1acc41389d7282e11e4bea59018b1a5f543bf90ad31ff09e45ad4e8b83aa3a2abeac4f9282e5f54b2e58fd83a642b2c7dc8230dae0c62c79cb01157e2b847c48afeb1b35d04c8d800ea9831acc01e84f731961d243a0825503561df400685731ede530424b4fbf8d523efa745ce8b0dd5632e27b89aab1934974bfe425da15a1bac12e828ab0e320bcc3888aab16720c445598a7856e3b22c43c2212e3e03bac40c3b5224161ee27b8a22b0e30adc2c991bf177e560c01f5863807e02c41749402b09f2d9c13d83e8ae6b059c0b880e8adcb1d7c94e56bd89e25af26d6d0c92e3a543c2478dacaa5728a49f3cc4313ea219c76987270f424a74558526b905e555a704c02b0a5a655a502cadb15d6355c54f462991663a6a110cb03044203bc704926b0d1a1a3c50286291d052816502803e8c5303bc9f390930ff62274a958628a7cf1e149f3526ba4d63822ae1c407001e54de2cd9734a7cf22cc9f3526bab8603ba86dc6b328e13826110870101de436c346868f1c121e144598da91b562dac33082810ada30b6616880c9c1303bc86d82210e021a243398703212660a45828689106e28a4621926b0b1a1a3424c95372b764b1cb7286470c561e543758869207e) (ReplayFast.packedGroup 6 0x51c43a1800f2e8225845ec80b1273d363e109946519da1c34555910304261c2cbf8983b15561bfca32870d157e20b464d97bb0c1615d42cd859913bf0ba41b2871d14fa2b84568800f090a363c65481e317b2028406980b10bae0c74b5889bb03621d2c4ef4d8f890a33a41f983bb0d4227a44f78c91188625f44a78d8f28923bac6a587bf278560ee10986ff28ca33b438697390b2620acbdd56138b26584c2f657bb86ca5eeabf8c2130dfe2bf2bddcfad05d265fc41393570d725eaaa32cb0528ca5eec58350a399aa428c4f456018b1a322cb009626af772bfc10986ff15fa1d543d9952d15555ba641687b305d2428c4f48a4b1b2642440f183ed24015af657e8453160e2bfc3aa87b32a3e2b82a94cc1b2a52372ab0aceeb12f9495e92b85d703c626ec1a082db12f954a6a9485acac2717a4b00d14b234957fe56187b3159557ee56a87b315b9519610988b528c955fe2c6865d1de149a641788f324d222aaa4fc78f293d54a60979872a4d3560ca7851a58c7a55fc3224d9f85ba43da40cc2dd207a237440c4d75808615dc1dd8869147e26c451c82dd1aae237c35689049a9f07bcc7696132bf5288ea0b98e70c7d28365ea89728e7b01ec6cf462f9f7e1f8c2d2c9f3141d084e1098b0284bb208431796bd1445096640d8e98842f0afc3d68e1c84270884b0082170b4a424c109882104ba5a8cbc0837b16d60964ca781cf32121f5212cd60101de088410b85a52126084c410825d2f020dec5b5879f0b1a164c2cc8825103a20dc5178a27142a397401596dd0c8204e4824887f11361d2c36f990904b235d4a94437b8f220734375425d8426164c2c68825104258040778221042e169484992b704ba0dec39e871b141a312436f878f10e649a418f86411d4a023ca82854f2bfd28362cd859910423744375473d8b3616646a7437b96d621c40eb86ea84bb03bc109881d115e0fb495b858d0442580410b85930b4a424c41b8a2f144e28cc50a88dd04ba3fc41bd873d0e9612dc8a48dad20de469225bcab1155e1e8425b473d90fe0eccb0a914920d236b21bdc59b0b3220845b588710dd60734007425d842603bc1109601042e164c41b8a2f172228a44ad881d115e0fb441288210b4a424c384873d172e4e2cb898e5d01da358401580291d4a06c401e978104b25ba2109d60101de088410b85a504265a8c12e8ef10c7e18f444d88930aa64f5c1bd8a0d328a04e4c4c4a0d85d249a21bdc221042e084cb5180ef04ba18f42a993d72c0216947788893113618fc506871b212617143cf8ff9145228bc51389f5142a0decca0874b2a5312dc6d68dcf22935c8c5898ee9153512de5588dcf14e50dee31e84d71de2224cb51914910fe1d2c57f8fbf16010976b00866116d6088410b82132d4603bc2d2825d305e0ba40eb83df0d6a0c7cb6e97890c89097607788312c02088410b85a52126084cb5185c5141a1c6c330866316d61e4425b879f1fe23fe45148a271466256c4fa88dd04ba209c37582db1ce606c432284d7155636b4bdd97f12a520c141bd9082afe3358454c57bba34a3584a94c6a932d1469658991a5153136b654086a91b59097650680ef2c02088410b85a52126084cb5185c50e3619843318b6b0f2212dc7fc8a3311ba289c41886d71556097415b82b52f75097634f8dad0d6e0b5c0fa825d2f760ecc1f6906932f136b653b8a79295229c225bd093105e560c6d684b7260e54a43758ff9294706c4514895b1e7f2aac6bccd611529283607796010442085c2d2909304265a8c2e2879f1e7e3bc431f863d1136224c26b85530faa4f5c1558a0d31c220dcca2887f0e9635e2506c70901de18f48a5863f141a5c74a87861101b2035c09c82290dbe21fa79fc0ef0442580410b85a50e12424c10996a316d61984331879103a61bac40d88230d6a528cb6e86452f12610c79f56dd8aa613f279fc0ed2a1e3cfc5cb54a3ab06647a934c87f18921b7ca514e5d989221fc375828507c5084e93496011cba18fc07680ef0442085c2d282130c7a424c418978b32ce22bc2e2884707da275c5cd88270da621fc9bc805f007e4d5c274834b249a20fc5148a271466259c46e869f0da621fc1d9961532f20e3416e906914e15856558906914e549a60778e5d2c0218fc11082170b4a084c3849268a94704dc18f526981da20c4bc588af2f120fb45cb8f1983aa610a5cbc837172e28bc9c5896917222864b894e5d8442580410b80ef0b4a084c849873d16d61e4433188312f16659c453803f05ae21d4b23825d13ae397239ecb6b0f22424c38481d30dd6206c45388af10ea0fb4b90825d0576089cc7d8837172e28bc9c5897717222894b89421381de5fc4109863d0e7a2832109c0ef2fe220bc33182130e364324a8786450e7b20bc78c996701760ccc4238b9b001d084e479887510e219845b5882f1e32424c38481d30dd65c8441186b7323e4c1c12e97b1044e084c2f183448b8b197419745a584421c5410b960101de17142cd85930b1a20942ba88210b4a1cf4b5199332f02071cc97473d8aea20942c685930b3616942cc873d1a9f659c0078361104a20840e381ef2c291cf641b8a2913ea65c4555864109ae60ec41b8a272072552a2d2c1f70c8e2dac331825f0b4a07441ef96dc8b4b353c41b8a291836289c81c92690b4a552c9cb45c58442)) (q (ReplayFast.packedGroup 6 0x2c4c1a6928b109a170c2e4864700d645fcca4528b9052404c45383ed0f3e33344f48cd6a4272a6c9cb9212a26b163435999012269495e53c968d15c9484e5458a712cb62a622bec57d160944ee45387cd316515f642082130a861c1c2be8a7d0426210402a85430e0a1c1c6268bb1152a2c044149093156e484c427913b0f3e1f3c44d87cd200e00fc24c97d5016e271c9cf800f033a4eec3a59310a427084c414870706d644ec3e7889b0f9a401c058803ea277084c4148705115e5304aa85025acb229c2626c05504265cec2a1458185b6205477583ed204a495a2a1c8410a864a2c89d4543960a2bf4109884100aa484c2a186010e225cfc626875f0b0229cc545922b24691606109875f0d4220a438886010b1a4a7451f8a4113c228546fc85c90b02380c53e458194e2373c3cf9397115e102c2c09550989b2ac45418a9b037a16341a690cb189a46122a1cb050a862bf2626c6470e96013c2e14589836e16222a1d47110821c5c02a854315c11606bc48c4c8a872aac11fc75f0d4207dc94e8a3f148228e44f08def1c2a25946398a9505ba06dc0df891f0b02160c46488c5129224cc0f586f90dee2d7c2a1823f11ea0fc42b15471a2762104573884116161a8402a8a9b2dd62b14558821324261c5c0fb858d28e2392c4f48c91188637e4c7586471a56170c9618605206151c61e082dd0d4220a42c6879f114e22bc42683ed08165be42e185c90c8e01acca49847147e0a6c4ae8def123e0c2c37c85810b0606dc5b05213a276084c02a884124264a2e10988290b262ec486485fb017602f47288491091e53ac01f800f109e102486a4bb18b26084c4148bb0a427484c5828afd0e2228d45808aab0ebe1c4494e8a3f25163abe54882dd1d5d4a2e350927b8aee455c48f4a3595ae28d45525213960a2bf45688b0115561d7c350929d147e28e44f08e7129e546e641694170b2618f4413914b0d765984007513b90824466582986715f9430e58e87a91649428e8a58f9a940b28145364f1b8a5a1e72722cae715ae26d45344dfd9aca37f41a446998d6e1a6264ac9c72c8e12624e1d6a3115d1b5e87687a11631015602a858d042620b41b282e91386424c38392c70da64464ad8802f27720ce42e1860507d20c640e79357001e13b4c7a46d38dae1b4cbbb49c385d2084c1b2882d00aa163442089c31e36209c64a87931bd6013c9638d050d7a06a40d18bd92402340c2058093017d3416174882d104e591c2219551234a314264ac2e9105a16347d693c31f521c44c2d8ab7109a62f42e44ab7905a5fc480949c393861804c2249c393862c1455b85f730892ade81c836515fa2bfc9098b1f15962bb43d090a293870ba41b2882d0b1a3eb49e18fa90e22616c007825d8672023468295b080ab084c420825d21261c14383805513862b6c564857b156e2bacc268577090a27bc4a785d7014220a41b282e926ae073c9dd9665279115ee38383650af52ade10988292c26213493449c380aa084c12e870710820d942bd857d96022bfc3a79471155515ee17490930d66483cc17980f2eed0156109825d0e0e01541b28c9480ab6264109825d0e0a210402a8b1d15b62bac5648b25162e61342bb848513de253c2eb80a131e50156c4c821304ba1c1c38290931082184c02a8b1f156e5f9454443c381424d5a02ac2e9105a43b4b0a805515722a8c55d8ac30aee1aa43a7928b1112479c1f683c3240227a48614055ac2a43b41b2882d00aa270c5538acd14f22b943548e45149a292c527928b1bde27d450a857d0af6366c8ca8fbf1b0a2324241899f09c139164438889237247e493d49c386ca1214a968aaf2e321aa487b949d07da3baa02ad0ed05d21d2c3b3874f0eca5ddc5578a8115aa2b940e797c5090a39149ab80a10bae26fc4e18ce7172229348ca8cd511122054355805522755856876836515ce2c4cb918ac52dd6335c354949d13d20fb4b0a591fa9ba4d5ac6acb0716022bfcc7980a1157e635455558f397b231440f183ed2fe62d7ac6ac6a921da2b84c798e6913d22e4433f83c3149e4242c4cc213237e0972c0ec2ed29b95d8e3d4952ca37f1acc849882d06ca0ba471a920f30393c6e2c982131056210478d87111763584c426901324d223cc8df94f517613c6e2c982131056210438b85fb2192394478d91a50922123ca758827109e61ec35d994b2ec561eebd58a08b0cf6354583583b8b264f0c109552984fe0a0418f551f8aee114c725951f13d21d8c3b09528afe3229cbbac7cf30cd52764168c510142495a89cc2e9105a44e45ec920102e25d34206425d84ba2c12a32c2e906ca20a4aa88c51240262d40ce80b1298509765558afd04260974388884128c90976420825d2e962c04a38ca7d1f42596212ec841042609743888aab15fa51965688b010ebe2afcbba8e7084bb2aac57e821310825194583882927862084580875f14fa59643cf88af04ba102caa884f730f600accab4d838362360aa32c84131aa2bf2909c365081e5ba45894c0fa426247c6074841842651946768b07160a51941098ced1082163438686ff1556440c9e1c82d2f75363e2298cb705b6237c4ee89ad17a252742d64cb788a60c6c18c806b036232da4b0c19d001d2106109946519da1c2c6c78841109e21343fd87f32c261bfc3868aab22065eec410859b0b32) (q (ReplayFast.packedGroup 6 0x20b41644c2187ce132c21d854f0935303e1a98c20946b0fcc6074427884e2c124efc1b117a1109e213836515fa109c4ef882900aa216c8518ad115562c04350875f253a28fc4f08e7118e62afc69081b10c0e15dc48f82db1d6a0c6418e8ed72e9e02242cd86710c7d162632284790a3e5634ab38670884f428c2138a3521c62bf42c4834b15562c048ab8a9514c61d7ca884cef8bf658a426a4a358b1242dc57e458995a60da451a4427a312277c414805521461624b0985ff084e2bf45558b0122ae2a5453183bb0ebe0d3cb354589905237da213d1890b9e428c3098aa515a62a3c56b83bb0ebe1a845a282dd19de28fc52e89e112ba247c1a791f718e61b242138588a313428c57e8ad1216f2c048ab8ae1152a1a842bb92651689428e4ef88b51dd720a47e798b3175d33862c985fb007e05b40b890a30c89277e4ef8ce106ca0da4b9f4ce193be22ec02a8ce09b1f42dc5264cef9056015467749df93be2c145688aab160e0fcc1dd8365152a455c8818c0f06e6298a4efd471160a2b445558b0707760fcc4ef9665152a455c60790e314c5303e1a780792312453a4efcb0715fa1a845828aab15a22b842bb89df152a455c80a891f149628fcbe391e71f8a2d0ca2492050f7e1a04a4449dfa8e220b402a8c0f13be216a607c82d2df1277e5828afd15a22c1c57085770d4251c402a8607157e5af46c794172e9e277c31f863d027213dc1f48f5f0ada303c1408fad10862042607c00f05de0214af6831c93bf1a845828ad115c215dc3038abf1b1e114c2428aab07e60eec41088250b36303c0078eeb13be1e7c0e3984f02860c7275ad47506360c74ba78eb4accb0154415885b0bfe164cb3256f9ac6e5996174863f104e51d4b4e831b32fe0744b8a563785d2166c2cc939f12c23b5aaa1d6371c4151d602c813701312ec61b2885b0bf62ec2a38c4792b1a191c3098b0515fa2b445558b072a86264435083bb07e661842a28a3f14721efc4d8896528e2455c1b28d4ea8e30e3448f81590aee1a0a967c37310b5353e16d8817171e0c6a5d8c82b05d20c6c0a280990016598405d87d1092a2f64159803b081911d63509664842714b4292881080ab084c02a84750b1a381c32e884d0b8e34ac2e18137009e2d24a89447580aa084c23a8d4f0dfe2ec4945c8b1293e41248098e851de221e42cc877b18925b74a7881391b392ec61098d4f0e0a1bfc23a8bb100aa22c482483b31d221c1c84990131d0a1e7c414864716d621dc14290ad27761baca7897810d3e208c2a991a526ae0d2c1b58a9515a22aac57082dd0aee26d461a8a5a9a9f4a2c23a947104261c343888bb100aa22c474288291a9e3bc443c887d104220942cd85991dba0a2496787969a9f084c02a88b12026102c3868e85056e20a43308b6b28ea53c4b0a855318d2191441088251a9e5e02b32c4531999588657089b514c553cec4388210e8d51c623a805504263a1445894710e2e404c414840b20522efc00d94c129e2154c2a691390cc2585463486450b32602ca798853099939165418ab1153665641a682dd1c8953ce23a8055042622c480994711d0a4a2c38b9029298253c42a9913910521984b0a903930e21e7c58094f3155a29cc5459689155d53ce6348645273e078c2ba94f30dee27a480a8a970e9a2a62b0ace05283553ce63486450aea4e7c0f186f713d237bc50990151b9e29c2a60d775202551d615b98229a3b34742cc9646a8e3015410984751162404c4148b992aa1506e005859b2dba1912945c47500aa084c45890131d0a15f4ab594f10aa644e43309213249a52dc02a821308ea22c42be956b1d0a404ca7885532272484c4148cf9244b0d94a6151399162404c43c8ef52271484e3308b6b249a0a1c43d447580aa084c23a90c58e0e3134b9c4e91a092527c9264c4d8e0e424c41683650a86166c2cc800f05d2073ca6e96492eee023c6244475842631343888e91105a11d402a92130b26438cb09884d1de2191c57e8b070f522b445558abf152a298c03c8e4d16de4312909cafd042631343888e9100aa21843098b0724031ea456891cb957e547c57050298c0e40a2748c213189a1c345804ccda39616a2626c4752e71212653a90cb151911d61098c4d0e2201542be8849199a11d42b8c6d715fa2bfc5838aab1c9a29344f08def28ea46d455f4475999a313410980550e2255accb2941708ea2bf402a82130e222c1c55586a12ad66594174882d0afa1ea47268a4d13c237bc37b81e317b248040b8840d007a15c48bf874b0f023a44b10517fa8365c1a424c2e9042620b438880550b26584c78a884d2ad63bc46f586610cc62dac0e88848a2735d0ccab4c4d989a084c02a8ccd0afa1b5c5558b071c9a293c50a8aff14fa373c3a68afc97cb1d345f24e2396321d346e79225179d333610980550afa2c02626c21300aa60ecab5884f108355ac2be82e9278620842cd85992272003c3c08b4910e64f2418d819d011e4e7a2bec8b726e22dacb0545438e0e0d943698e3480ab2c141098543212615f44208c4d0e0a20a43838055226a484c6668ab114e65d7c5574ccd9762084c90983c122fe333453a8a791502387e70f8f88999b0f0416e82130b1a20a466683ed115621342e185c90c8e01acca48a3f12ba388a666cccd12ea40f28bfc3c105ba16345738a83158a) (ReplayFast.packedGroup 6 0x1d2c1798333066a275c12d884705720aec5838b0121da18bc4448a4b13ea49ee7df8afe8c5f18bcbae4f9b905617b4a978f9aa4f3363c2d88427177e015493c90aba1562aaa93cc82d06ca0ba4b1b885b0c7e18f471a94752a0a340c18d81d50db64934c4b93bea1572b845df924315a242ac1f9975324f62932921c589160d39164398f672499363e2d88d8f1c8a20ac2c9863f0c7a51d41b282e932fe340c78a81c71dd7110c35e4e459b1e16c4416836505d258dc31f863d104e51d422186bd03460c726c7c5b1084e2efc6c7882b0b2618fc31e8e051a3a00a4a8781150bda3e6c01d85fb28b1363e2c48427207216c45df957b160e43b441683692c3a18fc31e8e051a3a00a4a87811502da0d0c16d8aab160e363c5684d1d976221fc09c83e2976314843cb45b1884e347402a85b117620dc443a8b6b105a6594174885b06320c6c0e580d326ad2ec62d88d1d084e21c443a8b6b0cc22efc02a8bb103ae1b9c376882110461ad4b7d8319063e11c400d885128ea1914a828e9f0a9e134a5d8c5b11a3a109c43a858900aa39144158bb09c8b21d4331882d06ca0ba4b1b8827063637ac04c45b18b623474213887116d62efc2c480551dd639140e99738a27320b42fd85ed24f217a2775cb0721da2aac5838a9515a20b7488181d30dce1a7c6c745b1905a191c2138589177e218402a8613207216c4871836b10b6181c54a8b0716022b4455f91390aee3bac9008aaca27348045714eeb85ba33342298afc8b632efc2c4957b0b12109c57e882d16d6097c3238bbf00aa0da442d8eeb0bf62c1c55590ed20722b4454a82dd076a39345268a4b12ba350453385b114b53bae5558ad1160e43b454a90391d0b0b746c7ce4d1b1e2b82722c59310561b9c37686b51a4617ec2f685e90922338268ec58900aa20b46fb885706d25ce25dfc589084e22dc2be8ec52e7121de45b90490f0a3ad443c86b516d60a141408eb72d86204240cc8111ee615b22c4c42700aa20a4458885706ca109c4588ab7084e22c48098e8508162efc414805510ae58a41b4900d10aa3bac2c494f10c16153426784471a3a4124a4f928b076621dc3238cfb1c8a1a7c5708aab105222c442b834b20260fb45688a950aee0b74921881914a9347674285532272198c68e4eeb884e22c477554c1aa96256275ad49f0f0a33ea213ceb506ca109a670d66b2349162641588f324d2404ca7a87cf19c1109e75a85891056109c58294c110a2584aa60d4c10b12015441588550bfe3b2aa60c5892cca23cca609268accb5c6445a9664ae3301542c4882b10aa17fcb7c9715960a3b2e7658ad0adf320ac47990131f9e1f2c67044279d6a16242c9882b084e01542fd85ed0bd2124424791a52cd61acc1928826acd739dc74f84fd2b465442b32cb051d6a162487183692a6b2c1ca9a819b1d962a9275ac0550b123c7c2ff96650b260ba475a56658b12015478f85ff15a259945828ecb9d962aaab32cb050b1220ac02a8857116a2b4478f85ff2cd65994555566b884e16242c9882b2fa9544629086e49bc337846a754b183aa52da6c6c5831b194f2e3598e34a1d3073c9e54f6d8c0e3db26e8cdd11cf53ba603c89b112ba314c874830c9cf71acc3b986e50dce5f648464e6d86e6217a484cee912b1162658280551cda16244848d71917637da484caab00aa109c6b88e6d29621624416836510b6182c0608ad115c22c1c55f8aff0aee65b424287b31cf62934a96986105ca339c3ad875d0caa42a42eb88d10d022422a58c6b30ee61b9437397d903ae073cab94e6d8b1201545559103296235c42c48aab084e01541dd94dd01822b445709157152a2c1c55f85771cf61dcc35986e71cda06c44824e7b960e65b457f8a1b1495374635987730dca1b9cbec81d3039255ca2c4cd71084e015441496f91cf60d94174885b0c16374441086b32a221624bc4945f0636075cb8a4dd1b05e166c2cc8dd1178139ee5558055084e35c4b7c8ad107762b848ab8a95157e2c042bb848521ee2bfc35997191aea191ca0b8bc1036259ac482c4850aee2574673891f061642a42eb86ab0d5a01cc0ae89049aeb12142bb99491cf628fc22489b119ce36ec85485d702ba35d2b8cc079069e490c67f94beadf33a3445a900d0c155af60e78bc0acd728fc5a1874b0dca538ebec8e279c4e4ddc3a354ab86e6215a6b8c0551ae252ac6b8836505d258dc75aceb50b13162431f54ab8c0e0dc4a554d719ae22aaaa58c8bb105a3b0a6b8cd7100aa440ca6e86072961444e51f8a39181665b48709113163153765688ecb94c6455c51ac3bb152a28d45834e0986e245326b8caab1d9620a4213805529ba0eec56894e32cd620842cd85991c1235c44b0939f2c522adc428925108d61b8c7938f770936134a6b8c6e90dce111c3a58d7110cd382602a973d147e26c4c9084470dd21b9414387990a4214b47049743138559aebea966587765cf451f895d152a0eec16e95679a82298aa6ec82906ca0ba48a694dd1d6a58dcab395ed8d6660baac6d54b147143a60d890e89cf739ecca455678c7e191423c851f0ce256343cc81450636208c17797bf0dc9544601d96a3115e05b4c16863f0c8a11e428f879909fa522635a86e4a8e305240b38184a313209c0d086e6a16f0dcc8a64ecb916a404c5d787c91d95428e1b294aa9bef)))) (q (q (ReplayFast.packedGroup 6 0x15dc01f840911524f5c19f80a112fa26ec85c500396162b1422990a91bce400c4dd5365ad6627645688b051162530482483b315c215dc9b254c195c222c4414963d15fa15dca60973eae870dcc789563d86d252ac3058858a9571c447614c2d985a2aaa801cc912005460635987732e9930b6b5989d9185a0bec5828dada20635de45b8ec4985b5acc4ec8c2d10ee2c12616d6b313b220a456882dd0ce646045bf963d295619cc4ec82dd15a21a34347963d15fa22d46bb86610cc62dac2b68c8f1b560a046164d7785f621e4a2b8dad0e96277442484531aed58f6575963d159146063398b05116a20a416e83b515c246043058e8d10b21c341a597432a4e29944dd895b1a81460616e8829116a1c2c42b834b076a15dc96b974314fe2994a609180ae870ed416e973f12b236b432396209b5b0bec43c94570e96432c6d6573f876a0b746a089db14a94b5e45a8ec49d6b0a044064877916e1bfc43b92d71d69559e7629102a95722dc38694aa96ff1c2c3038e8c93b32aac5bf867315a2559c4ec8ae105ba15dc4be89bb2152539455f49d993b20b7446f8b0115fa28e45a2573b8a4e15bab88c03f05e65544c8a882696ff2aac33982dd16fe2b445708577123e2934889cfc5160d2dfe5bf868d0d1e444aab3c9d907764d9616e88df12b2559a889c8b512352dfe16e867305f64d948898ae11cf2440ca6e837315a22dfc4168f84a6cb19cc9b286ff1d1a2b445708b7f87760b742bb88df1bd225642428d4116fd4d9616e8e79147e247c84acad113b315dc570491587e62c8a025c6ad0d561aa43508577212a1d9c162919d147e290451c8ce7142a25949b285d70ba61f9cbb1804a8fcf151429b87e68097057434289d513b2245447d804b07de28629b2c6ef288142561da82dd2e22194cb9d9365212a2562b88c3b505ba15dc6a18a3f147226c4673896521f2232448b8949324e012c07f81590ba94d961da82dd0aee5cec46888e512b2257448c8945118625946718a3f324e012c88393652e215cee47288e9118624b4039830706160d340e1552389a6548c26a5711876a219c4a0851905ba5c440ac971987e22862b88c68513aa276446388fb07de44f2b7fc07b0b555b0e3b181bf179d5ace1f38b028a7f15e429f53c5a33a4f12b2ac0bd2ca9150e4168542ad33043cb4c56adb15e5b9ab55c77b302558de416997eab930024ae454df8b2658da36ac00929bd1b4e36a86d2acd71974b35566590665992b30c1752cc156e61b695b8ac6715e4b1946d78fb61b5aaabc2f52aad53d641794f4a7430bd49d0505dad4e4172779c5451de53cc64118f30a06b1ee481a569b8076653a7b5cf6b005d54f6089953cacab20c4b2a539590624e52a79cb5b29e55a667bb991aab93572408d56878d7e5c42accc8312b314f8633f93e099d3122467454df85ea537a4d5c65d13553ece1758fb2acdf00e4c6e566bb1564df2b32d7812f61598601c9686ac934534b5955a1805a5682917c2eb245d3f8e17d8fe298fb1a3463e4b3daf022cf2992c02d2649544e2e09512ac8b05d4bfd562585ee5d5ab0ec6a92d5556e62c59698ab031a24ac054bf85ba52fa82bd05d20ad3ff632f8ffca0cf0d8c8334fe780523f9a49cc7cf127112ce2cc84b2ab4f0b74c2e557baf9e505aa31c17528c5558617696fe9d7720bc75d5557906259baa97c82f2c89538e2c895b8a8b3206cb5654318b16555a99ec82f26794f062e7969aa77f20ccad353a1906655827e9c6bb1fa50dee35b837aa6fb1974a1852bd9042642295cc8332cc14a2e1769648a4f320b4b124071807a01c2921c509257148062f293a0a27710d49be508f8512423a0f4c8c711ca2ce40f488c2a1b71dec87350ab9062371c0f784092ca507a63d681e90ded3c9e3d693010ded33be3d58b38987f20c489d489187ea22425dfd5411062554499545898ee6436a2b8c045324d109e932994887cf01542138bbf0ae2162461f85b107ce55ac2c982e9278665948dc43e78b2620ac2fd85ed10b646949e0950507ce135261fcaab177e15c402a8589105633bcb0985ff24862c043d48ad1152a455c53183b51c9a30fc6a04cef8b2620ac2fd85ed10b64694a828f2707ce33ba793c82b0d660c9478a4589977e109c2b892430b12184c02a88610c5e2c04420d20115f918be359877b0dca538c37345898ae22efc21380550c5e55ac2d8858906e2181c610885b16d621d4438881f2f3a0c64042827903964af22c4c62f00aa109c2b885b12ad616241b282e92c6e2104cb2863f0c7a51d4278924d063518be2138571177e015431794e519c31acc3bd86e508d63c9c3bd86b30dca11ac67d86e708c220b463889612d0a209c9cf962906d221444d484d3197e155c920462fa4862efc5808afd15561ea43508ad11d0a2a522d8c6b30ef60cc43734571977e162402a862f0ae220ac2c985ff22e617b42f4961306e60dc4247849119c255ea2b8c62f0b62109c5df858900aa20b41b5885b0c0e42ac2b882e921d249e40ea9357015a003cad185991c6915c62b88b00a14b0fcc72690a51431363e2cd85991b1e072400752799b1e18f4bec86e90dda208c3c793c89b1f20842cc8bc09843181c42d881d0c7a5414610462f8b62109c2c48bbf0cda363c93c882b0b2618fc31e84d71f36543c02f80bd005204e4ad1887f1e2a) (ReplayFast.packedGroup 6 0x578200aca9515fa005457045078e2200641b986072a463082064c453037a27844d893ad21b2431c1d98d88802b362c5688577176a141c5aa8861106a012c3098b070f52547c0648a7d058e24743b08763002a284c52687e926d65d4c8f3856107ea2d2a00ac1bd069a1a844f0893f12ba247c9058bfd040e0b8422688c311ca0054aa440c990c2184c3d491cb2a3e1c440648a4d110e5d4c33983ed105a0bc49b2836910b60d0c30398bf26a20eac43a863e81931c440fb86a10aee24346f7891f241632b465382e1090e078c46188e1105a0da4913801710b602843038a6300f20d3c06456b38142078c913c82d05e237026c5cbb5160132663d4891d0ec61d84163834d0d42278449f8def0d9a435c656962f232a108c22b8985131623c4461802707ee0b841e48c98923b489c701450795fa2a545aa8835009622c4ade8b950e962ed430985068fcb37ac638450795a222c44308ae116023e8457f857723964d9453e82c7238624744ee8c9105be0b845ea89f31422383c7df87e50912121c2838d8aab8b1e8415f87e2ab7b60fc43c4b55952a2ed488c8b55160951762038f3a96ab2d5457e493992720be408992e49e7704446a693de96ab2ed479d8b010ebe2d54a2e53df80721a3c07195c296ab1d7c4f086a10d9231cc4d88ae10aee247c39e82e116aa19546dd52cf8c0e1c4496740e389f2038a79dc83500962b4c79d8ad692731f3c12889390d723db627c87489e371a3499084f70f9a2ef4bc097930c8a11e478d83a50e893cee3af86a1159a20a45a28a3f1bde48ac53b840306d253240f18ca90dee2d7c242879f15aa2ae476393210d1e4f7a6e6c68f29392ed641a804b176a31ae45b8c6b27652ed654a8b0515c25acc58395bd15a22bf401e803b106a012c1e5882d05e2373432391672eae571457f87b30eaa35ec5da9521147e135c55f89e11c0629f433983690c8e52ac3208f3b0216060c7b698beaeaf13dc3e29435177a003aaded6b3106a012cade869d1f5e05bc0b9817529f720b4178834329f60d22b9ec34306920da40fa55bd952a2c145708ad12d662c1c57e883500960f2c41682f12e7a2bfca1a8dcd0c8e2e1400782532bde0ec4be681112b795d46445888707da1e7cbe64dcd905a15dc6a18a3f1362355c531836b1e5e373455f573d85e21ecc3aa8d7b2b9628fc51c823513c2302c701888914fa0fb41d8811131c150d635c94349e5f1c2c797518386d6181c4169182ad6720d40259675905248b6bf588b51f9e567491655c587962bfc6d88cf11af552ae3238aff0c7a1ecc26b8bb4a93b00e4088863f0c8a147c7bf84790ce20ebc0a2953d28c213f40068256a8c313e4c3c522d916a5fac862d75520254106ae28adca0071c1c9164fa78fd21d842b0404b80962c0a76ac77b066259a42d84eb1ac9e0ba41a190d530f65e047d34e918d6641026d6c9b10b55012e6d686a90d42012c7488eb1152a3b5457e90c50b622bfa76ac6a111762bf46fb8705237e63545824eb1952a0f9c347868d0d3e20a41b282e9305e31c42cc8eb131693a46350869f07ce52ac7d78edb152a2bf437f836505d2627c874959703e936b655583e70ce6012c5688dad1d223ebc76d8ed515222bb4573989f1f8a1ea4bda4ed59d220f9c7d78edb0ce62a5462880a1160e51847e24e919b5a0f9c346868f293a3a444588829152200fc76a84092c9d3a463398829116221843098a952ad63a4476a9365157e400c7d0951f15f93b56748956b05d20d9467c94c329be484c413963710fa37ac76a549d87ce1a3c34688291b5a19cca4e8aeb153e00fc58e857706ca102486a964f313e3144bc081e3014217544df8b9116be58f458b549d9b5a0f9c347868d10522a541b2803f1602102486a989f2f02078ca4e8a3f1bde593c414990b2c7b4f2c9e1549d87764a74b9e875f27962bf26f0cc1b188637844be53df90521c449b2836910b6227401f860703e20cfc1a082f5017d36b61f394ab27be15f46d653df9f5e3b6c3398a9518a205cc01f854b0ab22c14628989f05d220b41b28ae10aee4f7c55f848529394f7e2bb80a10e16216c30385d5198e26ec0ce8c4303ea4a7410493dea95752ac1f354dd83ea0754663535383c6627a825d64f278530b64148c2c9cdb4f546bf84e08097012c5814dd186ce59d2670d75126a528d6588877b16312766084814891b71c3473648419a822992025d6b313b22aac570804b05f6236c88188130d521a843398613146a21846708f3510821c1c3178afe90832c444208b0a99c30bec8818b0715fa2c043838e47157e338457f4a3585f6440c56886a1117628d457e8707201935d68258b06946b205417d8b05146a298a46dc04b0d521a8417d88db10ee22dc762980091b70bec881870d11b63cd457e8dd115fd236e17d94dd1609012e347868d00961a7c35086a9105222c401f8afd15fe1dec3e7974d1151012ea558ad115562b8430988db160a1a8417d861316022bf4a728abf009619546ba48db960a2b845808a630096195446d54ab8d1e1a34a5554c1901e3b4440454ab905200fc616c40918594d9641694aa9d0b355c5374c2d916a1f2c45449d9955630b456889d91d093cd630380190e223f9434e817302d23cd2742cb0716021ea474249d9ad662b444ec86730d1a1a3c9b28ae110520b741b58b051162)) (q (ReplayFast.packedGroup 6 0x3f2c2cd81131eb2209c7d9922f04f221ec42283189f9720d40258015197a15ec7e5904aa36743b444750df85d63ecc1d7802d00524a448e6504b85d60d94416979f26ae1664c3d4fcb906a012c1ec82eb2df607445b58e7b1f665284295852102225e0431e8fcb001d32f641a804b002a437c65e82eb0d76094c8d996b90f8a00fc08883af304e4f3265ec0150af632f440d882120965eea905c48519c9412e65e801521be15ec35c8821103620d4025800f24160ffc825520ba37e56fc1b786b905d600fc8b384f724165becb4e908f2f561d141cb8c50a41746fc01f8113104213dc322854b2b7e1c341b786b905d6482c7ac831b0e6a5eac405820917b1482e8df803f022613dc322854b22ce56fc386908f3116202c1cb8209313d46fe20080b718a133962bb8ce4815702140558068a3671f1c12896b8a1bf15ec41a804b002a437c41491b31e3646fa8fbd3df007d46fe49c8ee8a36722c4ab550df8af620d4025801521be208435c86bb22322f7e1ec91b317be003a8d9cb6b29421e047b550df8af620d40258015197a4464129800905d60f647929561075e042c5a48ea330fa608265ec835009632f400a4fcb9f961a7265ec2eb105a31c4a1a800e8af7005465e857b21b31bfc45a8df6a18f1a3cae1502d8f0e3bf2733c02b00521e622bdc8350096005465e857b05d60d9420194c918a2399c35a86b72b465eac089932525920ec2733c015106a012c65e840318a202841b294c903c615ec41482eb19ee5e7c638902d0aea1664a6f896128ca43a4a72868d21263b1cbbb879f0e96273c4f78def129e284c2eb96eb090a373c53a4d8f8d660bac0e798688af71acc1b2857b21d240b265ec0151b1e32f4733509f8052075c5e14e7ba79a00bc0858fb2997b1bfc41a804b05d60d9441690e910b640b441086b51cf6182c84f81d503ae1b6c00d935726a2568c7d98cbd279a3f1c2b584cea13f4f3c3c3846b1d6d39ee37f836521d240b435a882d05d6427c0ea8e7b26ad427e37f836521d25254a2f502d905a5e7c63897969ccf363c41a804b002a18ec45d8365105a326c6fb8f130da61c14849854318e22c04583860b0b320d9457f800f31e6034c9454d8f906a012c00a863b05d619626c5c371184133de383836f2b2d308617593cd279e0c6c0eb808f005d28d63be95588cb31acc1b2882d279631c4a1a94df0cb21bfc874800e8cb320b445d91bf19ed18ee2c083d905d60d9462690e90632399c624810b245d1606359877b1cce10a6375804f0dcd005600a8ae086f345e416f901a802b005441a804b08521e7c1bc8581160e20a431d8b012fd622d45d78fcf2b3918ee3cf8fa10d660bc42018c71286a491a2c0c79f0f52427c3d990ef16022bfc3b985890dce4a543a08743007e09e408894612d76166c17c949d1ec605cca6d43798f3e21dc5aa8581163e43b4359877b06f116065aa88770f3e1afc3d087a90dae28d4359837986f21d043a197d90496094c5b643798ef61acc5aa870521b61b94230846b06f2578490844298852293451f8a1312ee2b4400a8a95106a012c2c08b0710522d545828b43205a362a2c0c83500964dac443888923ce19cc1f683f5167220b41788581160a54dc6a18b432892191c28c874b118e097c3ae976715fe003c66993d10c7635322c0d36b106a012c8f3888907ea23c44d18921167226041f6861310c221dc5808c2114fa0d346e782c70fd2144c968849d090a19642c083c70792231a2c0c41f0b025884a198815135a2f54c5d4581905a15dc060836b0302160403d90de8cb319641e4996098430bc4416870706d20d0c61090b7015a363cad1979e98430da424081f105e220b41a18dc7317e30849a88cd32b465abc832d23704ad36261b48f84890320b4178834088532a5456884291bde339c4ca895d136215dc00a8f05160e362453e834d232a431c24290a919aa12048d986fb0d0220540f3906530ad431e35f8abf29ca0d344ae89b114c664846ab851520361164170898b20ca42cc0134d899bde3c1467388350096362441a804b157e26c42bb86bf29ca308453199210d3e355c48f851505be0b8480d4f05890e54926c4c4851e0a5acc37d4429952a20d4025801516aa2c146c48835009600545688b55205a10a4bbe502d8e961d3c57f86b312723ddc774d45d007d10a64148def0e0e10a41b990b7157e121437d81e3299110a61e58def12ba26c435f8a6332420d3c6ab8ee91a8247dc21486530d3e0b7c66a901a8853121c21486f49cf702b4ad14dcd86d2532461081e32059362e9168b009b132a546c58d891bde2b4400a8b07160229f437f8877069a2c141e58dcd29ca39ecbbc8abe9b9b37bc673895d136215dc5318ce900f2355ca168ee9061a194c32a869f0372231c37b81e71671362e41a804b1052362c00a8dcd16021bfc45a900c9b9b20d4025801516aa20a44ae8ad11602298c58286ff2fd622d41a783cb1f9e3504774803f05b620846e64d89952a00543838def106a012c6c494e51b1e62ec34f979e9b132b446c480150e0e37bc673895d136215dc41a804b160221dc5828b0714c60f2ca16834f1aae47dc6a08ee90c8e205416f86b50d6e1bd437b924f001e078c1469167016e489a6c5d22d1535362696b8b0098435e7c1b498be976b1d9c7814b5591622d2e82488e1a93e) (q (ReplayFast.packedGroup 6 0x5419683e70d161a1c91285e12e724aee95d8bd8a44b18cc196801510565ce41b28c4d0e2e216a626c365189a3c7a7b6c82b20ce02d41b586d52e5518ce00a882b0c662cde2fd8b6c8c670da43198015065a0f9c34586870ce63db42ff85e1003a48943838b36984b309495dcc9d18a1489601f81f129da0cfa7b6c369065a18cc00a83e70ce620ac2c98f8520722c1c8768c59149a37bc37a847b0bde02d459bc01d160e2bf4580945315fd18ce00a8593105618cc2fd8b6d065a0f9c3438f6d0d661dec78a8c712e360bcc59b4b6d86d23c3a319c32d002a20ac2c9863316da3db6bdd973896db005419683e70d161a1c415836916da0abe2f097d3068a0cfc41182f305ea103415782b71eda003a5b6c369002a0cb431983e70ce620ac42d8afd160e2c042c987a90d42221c52689e11bde37e437a847b138e17bcc6283332d5918ce1f386871056164c9e586b30ef618bc78a971b21260bcc31586eb16da0a147a8432d865a18cc88c4c4f84ae0eb2319c2f1002a18cc2ff832d1176313c415859328de1ad435b800f022602ec0348f8126ae0d94a488f83828a027a7c0c3691e252176322951d0c7d18ce19688bb002a18cc88c463b86d22172319c82b10aa51bc38286b50d6e5ecca2c432d989e18ec00a8593105627ec19685fb160e43b42ff866d0c663e0c7c08afc9f070bc456b8f8328fe0fb41ec963728ea0eaa7c0cb0114fa2afc57f84531f0118ce415859328a20da4a808eeb31a618ca775c5e3087e586c913463390560da4a80859328a20bc42ff85fb003a17cc05e803f1dd613a422195e1001e07bc0d69653075e21343198ef09dd718f42ad86610ae5388e6f78caa865b527c31d8c4f0cda0054415859305e25144a6f92bb31a60ffc3e985e7065a2c4458f8a8916321b5cb448e23154206c4912432d802a634c34386730036164ca28832d1dd64f7c42795bd2e76133429593ecaa472a64589891d15011f4e3e9952183520d229efc4d1087253ba775c3ff0902078c46b8afe865b43b400a98d307fe1a1c339859328a20bc481c882b0e2e502442a885b0bde4f7c1968aff110e292c4fa951f10fe0f6c16c82b9035a3baaa8fc74b10e654c295dc59328a20bc4b73843f001e06a40d692bb092257bc7e083a905020b6295dc82b0b2617b417887172576215442d887506520ea2a6fc0150b265144627882b06d25404c6994df160d540617883ff2a01537eb73847b087e003c6e383ed15fe536ebf98d9aa93f3e5400a545d86e645cc3889084a7bf2dac316887504860eba824c87f0a5e578231dd45d27be1adc35a88230c76313c00a85ff0bf6003ca4886610cc62dac69195e1189241247ac884d04f21bb2a48c1130b262e149f586870bc213f4034802b013d51963318b6b1a4631240e986eca8bb4f7c35b86b5104618ec62780151056003c089945d0d0e1a2c01f94618226164c7ca80bb07fe01a41d58143013d51762c985e90bda39dc2a78644a7bf51bc00a53ad89da5782968c66316d631240e986e6a5930a140f052bb8b2617a48a5863ca5070aac1185247880200fa909c28907d5392641592829a1f02d46874c4f9c92005462791189f2b0bc4871836b225e1a1caf74c4fa8de2e544118f950226484c62783af30062282916c6b9001d2e565ca95bca42721d4af084f127d5484641582f128de0da4a1a86bb001e1f4408980bb0802313c86fcc9d068942162ff882b0b26438c05a946f0d0e50242f74e49802a1acca374cb78d4232da65ec3ed2af115ee27b97810c85005600a8ae08a0f0754b7d40158a0e20d40259675002a141c2be8cbd0af620d402582eb06ca2bf45838aff160a5ba41738673210934b641488b51b79141e2bd8cbd207220d4025801505d6184c72490df2e96141c6968ad315ae2b5456d8a770f42373c50884032575473653f8b0f33162c22696c507197a15ec41a804b002a392486f879310520bac1b28403299231448e68009001a06940ce81a91a5a519471683b1279e530c34684e90c62034c763885b0a9a52428e6c015106a012c724840318a202841b294c903c6141c65e81f5056a3b1c3398b010aee17544df905ba0b62bfa283ce491052005441a804b06de2b442838f318806371a283c015197a15ec2838e489dd70e7cbc086431dd6209a283c829106a012c17584032c9e141c12b82792da1141e41a804b06de53240f1840318a2437cba582eb07625adc4cc93510d1a5e0476395072f3e1e7c2838afd2a423cc456450df85d60f64458887b10fa3bd45b5921304fa3d647514e498af6392488c504b9dfe373a7e5d725163939267248015106a012c1ec8cbd0cda15ec1758365105a3e7c18c85750396067c0ce8b6b2ab23c941d78bd929421484af786370142149c2ad847b0bae26fc5c88fcb163e383c58c4fcba1da32ac57e4e498af6392488c4f35862e0eba724c57b197a3cd441a804b002a0bac7e58deb07b2437c0858ea325223c941f68f8303b60a1ca50864703622084b1b806b1c913e0e5698ad715ba2b545f28a769c932c046dd89ad13662e047c18b111c922c627c1cc0b2f193cd665e857b1f961af441a804b002a0f6481c82eb06de5bec18d81b103a22dac7d994a12ece51d43a586731f5e3cd47c18b071e4a43b41f6888f2da629344ee8ce70d96549a7e5c835009600541ec8cbd05d6) (ReplayFast.packedGroup 6 0x21f492493990b9539a64148cc11cd231c292bc58d32764b0a734c8291bd63e044148deb17da208c70388ab0d1219ccacc989f0142495c58b8ac91cd22baa92bd257158a2c4c7348ae6a4af2a5492b8aff1cd22afa5f6c70517d954965588a73155e2ad4b468a8aaa475934504551d8b3213e4a8b50c78c8a18f409d9646989f0444203868f007200ec86390650b320bac31f8ea508f2313aa88d8510305541e292856ea9db423c40554eb97464faaa6fc2ad1981535e01c800f05f2419270dce1b110d52ae94883aea93f26ec2e95065a0ca0ec2a4eca9b15ae5c8c5858a691506303c5624e8595ba3a14576549184961de43a14e31822638c45c24ea59efe3a947bec02b1ef951fe12383ae9c6358c471854618a3654f25f0c72717c22222a2ec03d00761664423863ca6c743b458352b38f0621fa908d21102163124372887f08d65782908c6411d4a1474a8851cd8aa6179c32281132b4664aa8dcc03f22830da4a8050df8a9e132a842c2f71f820ea41d882812bd5103e2078a6ca0cf484c1d44f9b85d64f34b6b87989f2b50345894f6d89da14ba79dc51b1eb237ea79ac039007a5e040e492b2923b2c3c58e8a9f123a2a1a711ce23147d3cce766981716793c6e4168b6c99830be46604ecba6f608ca6e6cf33111534fe1a48cdda6a20ec2643c2d304ee0a041d44c6b970a09341219770865b0bc4416979f184a1ad4089832d27d530e6359824b24ba1d1a196c4fd246e0cb2470c8e110f92d964508b650dc9103e534840f14c930962f396d92f3d2e2e98f841891431ba414386e490ef038c08895371a9a003a071c0390076038a1f3c3731f090cb601583ea802b00542c9882b01921a241f388770bf65c742f68491091e53ac45888b52a0e228401f84052cce54dc9eb800f05ee179ca81832c96ab5d2c8e68b0a865b17ec415832d16da532400d884f218121de00a882b01921a2443b88b526c65be442a48a180762e2c2038f3b2d4521de00a80c90d120f9c5aa88771056164c1788ec72f3e1e7c61288a1160a30e46358f1b0aa65d2c57e8a950c7a3dfca9183cb242e08d4ae54c6b8d12100c8098ec727ae5024a6488512e3930e601d949c984b0054064868907ce421400e8ec70f3e2d542019537202621dc41583691f3648446e39501017a00fcba591432cca11e442682d5046606c457e8bcf19ba37325aac689105622c459bc403115521de00a80c90d120f9c2c9882b0bce2d5434484032f3e54dcb6c47d38d6a38d232ccb1f0ebe2c422bec2b50e9111de2968798865b20ac05a836b21be44ba157c2cf03e208c2064c32d019215f400a847707ce1a2c343867310560d9415786590fa640e443b94c303624aec2f0885b0e162cdcc4d8b06966f293452589e1188639e461c8abe90ef17fc83347d385d20d9441586ff21d23c7c2f093568cb30054196847707ce1a1c34582af05d215f42c9865927850abe415870d1832178461240c988ee0f9c339832d002a21dc15780c9166e5cdc73c87d3160d2cde3868b3681930abc43b847707ce19cc1968015116e35dc64390192f822bf4c4d9103149a2a945458a59154629cc1ac80c8855f005423b83e7065a0abc23b9738855f1a2c343882b0e1a0da4157885a90ef005423b832d0dfe21dc59b973718d65394a9a4c6b88ee5cdc00a801f1d9617fc7b64b37a2fe5c523e9d95d1471179e35b94d68a3755d41d74477802a11dc2fd882b065a1c2c42d8c6b0b260bc4a3783652c5234fc59b93df13f61244247800f2bde06b41d487d31efe179c31e950309fa146c8604b3785e2164c35a86b7166d34fe17880151056164c8ae9435166f46e489c4477966e00544508476921b204440382ab05a522862c9882b05d6209c7ca83650daa530c0d1800f0d6a58dc94894751e6911de583949f11420cb4635801528de2b4459b8a9505e200544158a6314fa2afc57f835900f2004c23b86730d0e1a2c6d888d7007e29340f183ff121a450223bc59308ee34fa775c663191d22861968eeb002a20ac17894350b26457445091b98d0e1a2c01f9461001d228600a882b05e250d4a37859322ba46e47bf88a1001d3bae45b8b94966f00544158b371dd62c1a8b3d0eb10cd457617b915c9f3751fc1b482f11056164c91385f31f360d0c0f786450802327408997ae9dd7459c1968d77002a517400e882b06d25404178870d0b263b14a37921110b61a7c6f58eeb28fe17cc05e803f2922331c0d881d1038e39ec007802b09d2159cbb380990ab6191c18d879f0ff20ecc11881e329562b4c56a96e915b552aea558ef710d152ae5878ac9162e2f4466e8d92a9230054196921122ce164ca3f8d771a7f2b4457e8b05157e2a5457f94ab1a7d51fe41583692a02634a8b3c32d002a21dc415859305e20da4a3795010d6a1adc007811301761f4403484012bde459c343967ca8a7134c26885230add4fb61b891729a832aac5688a63152a0ed46a052258e2245fe1b99172989b1a845e786cd0e96111c8bf463395fa2c0455f91b515fd0cb66268633065a0f9c00a882b244a17fc2f091192e720ba41b2991ea44b313431988bb065a326cb9c4c4d8c6622ec00a882b1f024462319c32d002a20ac2c98633244a17ec9f6973905d20d94a618c4d1e2a1b54b1b81a32c954fb62fd882b0b2602d41b591731eda12e42f752258c66))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xcb4346868f113a18ac01f989d085a2cac2138b1d162e1e8448e442d90521f9412e86010b1a3414b3c4427ae96180442d92790b1a1e4c02785c30c8e0cec5208a15096e28fc6f789e121aa0a34ad885c920722cac0438b5503ba0f940078d651d5e10841a0882305b61114213847b0b061bd437c9397291e380c5b0432d80aa3b1cbcf94c903524c4a12ecb7511622c1412e8829065a1acc638858d22be2dd421688991f32003a216cb75105216343598c7122be22c42289263226909762c68829065a457c5ba88b108a209741a5836910a20d940ee83e5085a1a34347889913fa660c32395b10cb6287441186b927d2003c2e4803f00d6015c6fe874b152a52fc9b48aad303229ca216cb7511620d942c6882922be0da40ee88b510a20d2c4ca8451085a2124223985b2322002c7d48a3d282e1914a8e82db0f3e191c076918f13863096cbe8d3d152d270e12f871d079621a451f8a3913c225744b283052a322864ad383ef046a06348eb94f312921d2c496931125fe070a424c42d0b1a20a45ba88b108a20f9445a85c92cf240c463886450e721ccc39f88af0516102416b425d865a26542c6882922be2dd44588451116a270c42d825d0ce61a3444e88992b861264bdd8849232216ec51e8643001e4d4417a935690930f940ee89c7001e0bd49ab83410142015c96186472b6235943a58865147e2aac6738eaf0bb212144248ac084bb20a45ba88b50b1a22c41968451132a270c42d915f22aa0974bdd845b005a00a42b98c95092e3dbc00782f518e24d5c8d280b70e72649401f425d90522dd445a858d116211444ca89c310b645548af8c2505d20974c1b51558b1a616c2dd9416984b20a45ba88b50b1a22c4228899513860074855845b005a00a42b98c95092e3dbcaa8928313ae45bc00749c38e2e570c02a49958b1a20a45ba88b108a222d4302836b10b61c5c02a868d0d1e227444c89fd007e660c0f88f9d2b611146201893922ba4c848fb432d96ea22c4414858d08a20cb4850899505d20d94c1786b5001e0234681831b03ae1b6c96383e8932b1634414845121422dd41968c25116a45544ca884d10a2570c4e18c7120da498e233800e93872dd445a882908a230948aa832d132a2144ae1889d0b1a428434f88232b464d5c1a0935100ae078c92b86472f9628fc6f78aff13862b9cb7586f893871e844e74995952a0f2c2c68995079616347c2885b2126270c1a79209869a29528aacb75116a2a542c6882908a242841968c25003a01548aa885124f6116c93188a110464d5c8d284d715fe2c043a79208a4f720a45ba88b508a2309419691550b1a16ec31e84d716022a54b679208a4c7116c0e9823305061bb222dc58d08b548265a18a4113f249ea8aac055152a0f2c2c6885b132b0d2c1b489c3088e544c2e386472f9628fc4ca8aff22aa31a63a78c68a2ab2b9c56296eb14d245545414c69a62a29f24e1c5c30b92191c03597cb25b228fc16e8def32790cb65ba88b10b1a100c17889c3022654dc651868d24ea61041964c2596ea20a42c6860506d6216c84985c30b92021c4e180550d1a1a3c44e862b093200fc81f98ac938720a4612445196ea22d445888290b1a5d2c3c984510c0a2cac1b5885b152a1c5c02785c30b92191c0439369147e37bc4e180551d8e53243cf81e3139f273c57049c38d1a1a3c44e862b093200fc6e381f1001e0d04411844488a32dd445a88b1105216346828a9524120da4ae184511d8e100c17889fb2d46498a228c82916ea22c445a8d05152a48241b495c32e96270c26b8b43148227e493d845093872dd445a88290b1a18f4322865f1c0a31a44e1811488a30f2c5588a6905ba0d3c22855c38d1a1a3c44e803f03e20cfc1a082f51f494826ba58b551bd72d0c51f922b14f93416414858d05d20d944138deb241206a400784432b8607c421c92c716ee3414c3a863cab8707d415a931726ae3e94457520986ca0ba44148bd924120d021f3c60507cd562e2c6958a96ab5d945aa559d8c8e3522ac5c68d0f9a13dcbef86450d725e6a59ac183027a05042e34a2d8f423c02228d03914d22b9c5628b0b16262cd46cc8d7b145a114451f8075243e247c47281b71b1955e63599564aaeb10b4016858d2d465854a8b98d12cf110b62c696f52b6210b2941c8af00aa4a0c99085532ad719147029516a50700fc9eb92829f3b091416582b8965718142c693dd01260dc4ac5860506e22cac027885a9cd31634300916508da559432d94070ade132a63cc60118f12dd64148e6911462dd47ce88aa96eb20a4451840b16ea608c4534b7588162dd27e7d1911f9e1d12aacc9c70672003aaa1d29d26d22a2a7e7d1910db21d22734ce690d1a404c2018fcea5031814940541586de50527e7ce690d1a55fc4148fcf0b1a229c2a9863d0c8a03b432390130f3e0fb402a8df710ae0da4a928b052a862a52734ce6910523b24ace88aa9cd330b473455498db2013a734c8291d7e409c7345395a4924df2734c8290b1a4e5441380390f3e0adc9eb82ab056239a4a9888ab0d123e94178971118a20cfc00783e506960da4a9295492e961e4c48e81dd253a2a541dd828b147e52fc5aa95b113c201acb43844725855526233906d10a659e2a9ad39907594e5601c879f056e4f5c1588e69105222ac3448823272954c62c6865d18da) (ReplayFast.packedGroup 6 0x1c8662f83a70c52097434486730b1a440422395132d5203b491685c70c1e49ec92b8ae315822c245568485077620dc5148a271886259c671919f253a352c39088170721495e81c9256a4f740e45879257a802492e0d8945ea45b2c1457f922d15c62b0454b8aad090a0d44689929b1452289c4b3919f0e42569a880d5bb22022c12916c75524571dbc41b4f9b8b1a4b0c2e1860f0122021c3ca95a30dc92d86418834888972c344378485162a1aa45908a9d07462d0c19e8a3f089627846738def24564fec6a586f90316160c5b04e599f36495a62fc8310b1a317c7fd96a927d6396423385e7001d3966344868f0d1a163472c82eb104e2ddc21c86bd03521014c5a834906c63e9272cc10b074e097411086290d1e1a341788e83007e2264916856d1cb200ba916c4631efa47de50e800e9cb30b3472c4f9b8216050c733c51b16ed3966a60880b113a484cb6b4c5f8d1209742c692c30b86183cb3980df18bd35961688233050e202a50ec2f7007e09345ce83a8874f09743448a1d0c8e19741d399131605301668597ca874f287431695b10d1a0e9c5ce8322874f1a243468499074e2874315903f0d1e2d5401f4a1d906216341d38a1d180a09746b2909308ce5aa4733868f0d1a22fc72c4e679f7a003c73386b723113966032805f007e1024acc4d65906228742c683a72586630c3468d65001a1adc27e88270a4239626b2c3a725861a2412e858d0b86183c04380912ce62874c61800f16ee1ad45b2871b08123742602c25d1606097434483a7143a59ac3078d652d5211bc23396a7112a163460286992e0e003c0848c48980b097434483a7143a59ac3078d6508ce5a9c44a858d22b6097434483a7143a59ac3078d652d5211bcb53889511322274347868d0b1a0194084803f104e3124017869f10fe09ec14082b903c630147cd8afe980b2b9cb758a9b0df230146894f9b969e078c5af4d658b1a56ec9618091010e568c72e4a1d874e1a3c3468a1d1aca424c7fd846708de5aa49f5810b005e003c17b81cd007e09345ce86b70dce0ea47cd92129acb20c41d38a1d16ee16342f392c30d1209742e1860f010e037404880df0d1a12643478405001e568c22284ed16ca22fc017871b1152074c16593d7045128761d38fc90d1209742c696a7112a179c50e8ffb08ce5e8250ec58d2586170c3078091010e287400743a784ba35941d3868f0d12097491684472d5247dc924889510f221f463691c79dea471a8fbd03923ed492670293791e963ef2916c3a70d1209742c69163ab762c0c41b938b145e2e446199712874f09741d38d658c8e19746b243a790620974a3183a710462ddc8b1844708721af412683a9076648b4582833d106e4906aa38a28a45b518c1d3882316ee458c21c86bd049a0ea40d493e9005a5aa4344868f0d1a492c44c8fc113320b628b1c3a710460974a3186890b1a4b0c2e1860f2ce6037c1a143a784ba518c81c8689074e22648b1844723ee45be925887ca2c70974a3186890b1a56ec8b1974b160620dc5148a2f18862e44bc243a784ba40e434488a922de111c1d391f7ae962c0c41b8a29145e32445c896d50d922c2c5608f8916110e9e454916f2d52042c7fd93eb088e09742c688271bf64f1c1d38b7708c61d2c3cb82830572078c581918fa07220dc5148a2f19222e443648b0b16be2c228b7c25d117e458e344868d093209742c68827258a4df44fd860f1bf602445bb84450c7213b45cf802ea2ab043c42e51359fe244827ccd74b188627d4757977b1da62edc9b34eaf963a2c5c9ea8b0e9cd35d2cc678a2913ea2bfc39386a315f937f64ad8c4306765dac5874df9a53a2ab4539924515153596ba58b031a7f44a441b4d058e9a4c1264acc4312ce2d0c612ca1915692dd6046832c96ab1014bf6800e943b312443f93ad2091270e9fb85c2923b15b4405486f962a2c343aa8b20909356c432d862d04860b342b694ed075911460de8a9c885b2ab4a8c86ce884f213c02792490f250cb6175981507aa09e41d7425d905216345ba88b1116a097434490e30bee322c05d80bd065a49ac89c92792aa2595401f90a122be599cc4f82b120725d2c3cf957522c659e490b891d0c8e111c1d98b5510de28fc4f0970a865b097434496270bee1634b0084032f3e10fccb9425d96ea22d445888290b1a09743009279085a109c22897bb065a0d2c1b5884f2c5221242238995168e4c8427b864707da463c50e868d0c8a03b44e14a1d950e2c3c55a94f7153d270e61283cb10d228e44b2973315552656920945290930cb4b148b75109e0dac41488b504ba10b493c858d084e5eec8af81dd0c0259e442484d100163f1a196cb75116220a445a825d085a163493c84272f76457c228860110b60cb4347889d11322cd44ca89c308be013c007874b18e21a7c39999830c8e463c64a8447184a013c3a59369147e27846fc8afc93871724b3c82f500ae0d0a4cac99508be130c007808701d526562c685c30b922874043922c885b18044e0870508da58a4a738e68884f097493c860116ea22d4458858d2e96109c1b58365085a111c22f89952a26171c323918f138632565438b0f156a432c54f49c3a07234f45aa49959052100cbcf82f10d7a06b40d48d3e896f4d441a4442796ea22d445887932e96097493c86011052163442d804f0b86)) (q (ReplayFast.packedGroup 6 0x43fe19d842d0f863b1a856c1d72159433e35988a09fc31f3427b8bbd2b153cb6a0b863f092a05ac6004ed18b1a462a626d40919861b9261fcae11c962bf24e1c42d189a270c12e88bf187e0cea4e1c42d00aa0cec2c6865d2afe18fca0b863d138613c40828a2316926304449915e989b0cec21689871da2313479687cd1dd13cb612e833b085a261c76888bf080622b2768c65d0f063cb2626c25d085a0cec49c80550f9e00e4b8f89c38b1a19742e2941730b611bc98e90da901f205c1c6442d84ba10b4581476fa32211cc3a28523189910b6346868f106e00fc12e86890ce628a46218c910b1a0cec346868f085a18a44e184470ede433c40787c304423f8422590ff0e965ac400782ef011a171c768860ea1ff4a7497f95ed1559433e5648aeb007e12147778837014228bc41893cb05d210245c88b0f0692078c6544ed1906210240568720901f0cec12e842d0d1a1f0c1108fe10ede1ae427c880516ee1d2476882a5101e22541748fa88edf270c223833b085a18a4344859f08962c1430988370ede20dc51789971452256c6218ae115562a54ca490ff1ac20d4428883bf04e2448a4e1c33b0d1a10b43e1825d04423f8431486890d1e1634add853913853f8632f95b10cb618ac7af856d1c831d146b3c2771015270e41b8499138e16346df876f0e965ac44e1800e989b0a9440549c38b1a270c961442d84ba10b458149fd917e228a4e5c837174228a2216c25d085a0cec48dc68d0d1e22fc48d4539927200fa216c33b0b1a197421696a710f221f45a481390286190c8c892c4885b19747e4825d0d1219cc19d858d113a2254225842d2b7614e48c898c33306183c41b8a291922272c560924b1899272e5708eef01420ba4390c363068514e684985b0885b0cec22588951132227432e868d0d1219cc12e842d09e214e4307937d03fe27f43598f512126050c62f45398676097433986890d1a1a3c44e8899112a112c21684f109f2163429c91910d661decc884539a58a021c0488b49318d10b632e99830c1e2afc24c8ae10b1a457c41b8a2719c628bc5c889971452259c64880c10cba630c96284470c8603b42428eef1a96128c8cf80a11026205c2c185390df2078c14f8349067e3a5c4118065001e0d9c0ad87410e92272c3a58235072610b2225c93916ed0e9e5cb95b086770cec12e8b02867b163432e863d0c7e042c3908ec708063c94c68903125890cee720833d08960e9c02a8d670cba09747f0833b16093f8645f9268972f100c5cb4e69917e2cda720cd67067a112c02a83a70cba3904734833b9a160cea7cdc2d103a208ca19dd5b10c8e0cec434909f03ae1adc35a83b31d13354c0074e69874e19745824e418c8e5c5c41d95911bf70d745314d67874e1974225864731ed112e1d395b10896100c19e8b9785e23b1c91b87cb0f922d8a424cae51586392c584444b84ba0e9c32e88bf08060cf472043a7867a163431e863f22960e9c2258849105e17cc02f816b007e4bf48a18ec7065e42848c84849909209742c6833d0c7a2e5ca8991910b8e183c6b3982f0db6517a6b3c25d10922e5c2c6833d0c7a464474f85470a3a10d4c68844b0c52088431f80ed1062636c1f689d72e52209c8a186d90212202c01782bb05a23fc441d8a291466310c4b388dd184a652464a8fe11515325664a8863082d30966128a9e972f212419e97ff172d2eae61290cf1a252e5e12e844b0b1a56ec1108849245a0cf431f832f2586170c81880df207220c4b3688af03c61e7c6b341cd8d6e073437348498896163419e863f02224bf4763444b874e163419e863d229618fc12e844b105e17cc02f816b007e450c423855313ae5c7c7638b9b23221712225c58d067a18f412e884908966344b8f444b867a2e5c02a884904ba163431e84d7245a112cb8f4b97909209741d3858d067a18f431f8111007e154cb8f484984ba163419e863f01da18f44248055175648b4c6884350a3a20c445783ed13ae209c36c9707172d317e624802f10fe0a143734baba322458a424c33d074e163431f863d170a042c08888471bf61c8420183a92bc213a401f4721873e2eac43f444b8f3e39a21d3c3a70f96112c204966688970e9c12e82210c52163419e863d007a3a7c01c863f2b760cbc3e5803d080a042c63588af103e0ea490983eb1efa0b3448e43a784ba0e9c45f858d067a18f401e8e9f00720cbc2028e40874f00f42c6833d0c7a3a7c01c863f258a4df4197813700b210146358f25012e037c01c803d1d8e4f5ca64433d8d1a0cf432d856d2b62191c1d3862904ba1a2434782210e4200fc5638ae9162a2c843e582cd0896121435494c110162acc1dd889d0e9609f443582b91d1228fa390c3a704ba0884346833d0cb615b4ad8865f0c8e18a45bb87cb059a112c40587953259112e34687cb080a212219ecc5f074e18a4347868d0d1219cc12e858d04421c8401f8b2115660a341dd833d1f365aa4233846f0ada46243ca81092e52003a19ecae9158e112cadd844706791c861d3825d0442317c31486890b1a1c8491695132d52119c237868f0d1a00fc346856d23121d2c3ca86e30212003c92b813905da0c7a92bcb050ede20ec1a58ff103da0b3c11551898f96201c4058895059a00bc08495a32312003a916c58d2586170cc61860f0122021c880d5a316c9) (ReplayFast.packedGroup 6 0x31b419d80650b1a1974c0d833c844b31b4175833b2c0a39cc3c988472b62196c7338225167a044c5ba422585d60f547cc8247039600fc14593cf302a0b5c11285bd044e539a59ecc6d05d6211cad883d51f32399c12e8e7300ca0cecb02803f167a003c40d843f1d3215346a889aa9f33101496a48479ce61e4c12e806518da0cecb0282eb0b1a18f431f83392a0a04447cc802d07aa43fc423800f2dba13f412381cb1d32153c9e7828b103626ac886c21131d943fe63592f29f33163431f81110c7a5414961833b077a5814175825d164e13a4c4b89ab2ee62e7401f81ed038e31ac0d78eaf917e206c4554e7380ca31b419d9605067939a62c6883105e2100c41395372b452ede3518e331a7a29044fc88a5176d399e2038111246d31b6636865d00ca09744188e68994322fc4564c6d8b1a019431f810b0c7a2e1419d89c3178b6344763406584ba2c0c03286470cba2f1463688371452310c8d08b0498db18b4ad882eb07aa399a5e2c0650cba191c5e288371452310cbe58b04978b01945bcc4033139019619d806508da16345bc83392b4660ba5bcc065067611b4961858d221a180c818864309ae31b45bc8dbf1d5e30cc3a788370d5254aa5bcc06516ee31b412e88bf067611b4961858d221a180c8188405178a0ac44548b79028648e2636c58d00ca0cec23692c3221a180c81886430d121a3412e96a7113a226444a8c6d1ce613f435a88271d5e30cc5bb8ca103e21e8435481e31fe2315a619ca9918662aba757ca9b18662ac2739c78f21fd32862c6846d2586443430190310c86208c02d8e5d0b123e9401484fd001a096c19f82b906ea089c10d86e898db1a3c346803f06760194b53889d08da2f1415692c3112a31b417c8057069131b62c6806506764434301846d258640c49cc8ca2978b33046364999ae0e3bd43cb8e732311019612e806516052476204834880cb1a3c3468065007d229690a8bc52485019619d80651132247444f868f0d1a16344cc88a5088e117c2348ffb1942190c69fc6471a7e3422650ce05001e0bb441381a32e9228769e68a1c914b019419d8899123a5d2c41b8a29188622943238ca09acf0bac93a48a593321a2412e833b00ca226448e883714521a3cb0288a50f3e1a342c692c306723e946b398c309ae3e626b3c2eb1cb12666032833b113222943cf8999123a12742cf8613313a3aba4ccc06505620cec44c891d114a1e7c24e859f0c2626646608eae9333019481c833b11322474452879f0d1e1a34344849d0b3e184c8b1844708be5aa40078eaf05ee28741d98d67145226647fc4d67ae96324462186c92e62359c58499311615458e032833b113224743cf849d0b3e184c8b18eafa072090c41b975b145228bc28a8b910dea108c22b898513363abc29d92429d5f27d4621974b0e4e637c757516380ca0ac419d88a518db16342e192c30c0640c4a9a491d8cba31b443c887d123a0a243cb40658d1e1a3401f825d00ca197485d4d3fae9634fa85dc831217534fe6488c4310ca5cc2121d74b1a7d0196347868d007e1a3c346833b04ba019412182ef0672023423496a90212017c017916323135c1c926959e8487163419d806530361a3c346868904ba3e9412182e922c7102472c424380ca090c3478c6d112a458c92496a8a2c7163419d806518da225444e981b04861a247d292c331860ba41a4882703e63f1e221800e9f7b10ec7e3406586763ef4a7191632d520194344935104ba20c420483432cde0dd28b1c00b00121634961805b0d7a38b287fcedd10fd3ef6121868f21fe111cb548fbd26f23bd443f9143a0725d6a87fc33b0486163496189c33186050c77a84d710fe5d2c81c883714524f9c6df50bb8812645a4d5c7152779162601584691385090e347868d007e1a3c346840513560bac2c493cd143a0ea41218e7a8b130974344858d0676606c1758589080a1a3c346846906723e9472c4f658f422c2a72cc8bf2b31359e54c8a9b1e8e2a7a4d5c25d0b125d2c202833b117e22a440f89ab1ace396491c4d678226042c017824307520a0415c81e31386111c8c749c38b1a170c9c092c2935700ac01684692472044cb6545898b120cec2c695bd294221fc44a95e107b60f7423489fb2d9516262028689067616343c98ef50b12606c1758f2518c231b49a882ad112a0d222c4c4050d1e1a3419d8589123a13f4af093eb23ed24762c684690a4226ac32145898016117cb6589ab173d10b64ed8a8486770974581842d067609744e187c30442359c85d891d0d661dcc2c48e91213e3d94b5a98d92de942ee2c6803b245a197cad8865b1ebe42ec2b6880b04ee0a0413f8b5b1d1124766b389c321fe0cec3e1842d22c6197cad88f5f123a431e85d858d007a13dc863800f0e8a3f3404693773145359e19d89c30f86097411090ff231210b42c691430076462c457881b245a197cad8865b1ebe15b46b38742a45b505c31e863f09e204147af98c0a3170cec4e187c304ba088487f91890816450a8c4c6b30ee6162483586e70e86202c9bb82cf1351450e8a1833b138643fc2c688371452310c48e97bd168d24764e190ff04ba088419d842d22c6197cad88f5f007e0cec3e1842d123a22bc40d98e8a2c71634a0b985b065d24762c6957b0552616cbff865f0cb63d7c48e5143867610b44e197091609))) (q (q (ReplayFast.packedGroup 6 0x8b212cc405064508b620496c68157019419d845f001e1a2405582259f4a0856418840903e60bcc1a440ab80ca0cec22f800f1ff6180ccc180170f961a343148405049a07cc84240658d1e1a3401f868d002e0cec2c680650e02568cab286e9205a228430195b1258640c49cc864309fa00340ec868d2b62163496190310c8613f400680170156096c3e584091f8502ae8188ca280cb163419d801700ca18ac12e82210d1256c431480ab16060b3432387cb029a20c420480b903e23f0c7d28f39048209f4121822d001e202c41184b5088905367fc8dfd145102e61b38019055d02ae5bc806480d3090cb814065802e1a34314833b04ba16342e189c30b124b0c301802900d64e6409b864309fa00342218ca304b6019454e8ab3164221bc535834f297d01963e58dbf186620c4204882705b63f0c7f88ff91452310c6fe8df910c61d548908a96802f019419d858d042a11b423480170e720894177808d029a0e2402a85c504b212cc01d810f089618fc05580690b7602e44ca8a37003512ce01f8f7b0f9a431cad84259867608542368469002e08940328739029a171412e87cf04b212ca2e2c5c50f390536004858d0cba288c0a64739802e0cec10a846900ca0974346868f044a00fc3e7814d2175171614482871aa50536046833b0cba5c1c92694e3030a27645a44017829a005c112806504ba16342e287392e3d171612e814d002e171403244b3ad3263a4b7a4389927226620a6c017044a002419d821508d201942c6865d0c7e288c0848f7b16921f3cb4c881b3249005e032868d0d1e00fc12e89fd04ba2c0c1128b750d3e1a34347803f08120bd4418825d0d12019410a833b08da1974a718939051a002422f84470e3a12742c68837145228bc648895b172205347f883752d1e0d0c0f180a126a2190c399887f07661bdc5558afd0d9a005c54a81bd1ad2295200bc8371462243c7f88a2912ce32449bf86cd152a06f416e8a55002e2a0a0a6c33b042a11b403282250d1a1a3c01f87cf0d121974a718b750d3e228c20482f5106224e4146804108d2111c38e849d0b1a167c0fb824331c2570c0f880a10c860d2c7ce8733005e21fc08f83b315562bf441b8a2f172228c44878a2912ce256c648937f0d9a09c454a81b7029a4cc40f58933118e23143b08f0515cd053613882dd060e12cc580801784e21d843d588e511d2251447888e323ae005c0659127029a0e22259ca6900fe1d84810444bb2465bd2112c33b00ca085422f858d176d0856032833b04ba1634112844b2b62196c32e891b2c0a085400582ef011a17242fa84b300aa433c5168a3717561f348634bab8ade126c4d54a37811a63ba516d08f2b3d12ce2c689391fc254f210ac91b00ca0cec2c68215105e12cc7d6800e842b0cec48d960500ca0894225865b2b6209742c68a2d00aa2cf42b78a37099616f410a4a37a80e60ba10ad0cf138e133c4d5800f03a21aec1768249063a08540d74a2d8cba019449c8a2c92372eac03282250896163451b891b0e731f3401f810f0c8a1ce45bac83118e128de0328225089656c45ba8055219e112c2c6806516ea097432e864717561e7c51b847b138e2ede007883122bd28de51b8837161a2c84711986a946f28a45178c4317221bd43508b0b155a28dc5874bab84ba112c32e82252e3d2dd603282250896246c32e8998967b00ec27b9516945b01944cccfe11dd1246e032865d04ba17163e7971e88970894032858d282e112c19c938f001d112e423822584ba089448d8064865f1c24b074243881259ea112c68f0d1a1a24032833b04ba163432e937d258a180c22598c309f213c411292c716925c1a112c2250d6639740a18f50844b3ef4a8289ab1062457c02d88270e721ccc43f887902860f8c44e98f9007d016e02d800e80cb0cec12e858d00ca08941218999162a2c6c197844708da11a458690390b8a1d3459087a11a7a3ee432389dd181a18f24ccc33b065e11b40328225048611a42e284471a7e40e4ba5858d0c7a135c41b8a29192227d497045c5aa26163432e863f0c7a5f8c4cc432f84860894032825d0b1a171419788312e3e0ba44138a2d0fca5a8c32d951708865b72197d2c70b1a0154197881b16ca2284ad8863c865f01542c68699065e56c40eb88a10dda1ad48478e88865f163431f8793065d28b612e85c5044a019419797ff16e9171611280650b1a197431f85c510621e4a121c22506760974121844708da2cf458a8b1b161a1a8c3a68a2d247e59fa59ec225145a0cec121846d088e450a516c33b048611b411280650b1a197431f863d1d3e347401d8029022a20c4702424384ba2c0c032833b0486089c32d95b1044a015445086b70d6a003c12e865d0c8e5c7ca0d80ed1d5e0fb4602853397562a7a121c2250676127412e859f0c262cf4323865d2e96090c58a8b1b161a2a745908ab32cfe0f0452089f90f423efc5168533176d090e59e865d0c8e090a650c54f08762172636c8310fc92dd6b518ca0967b0194423c22706751e4eb51816d115d089e2c68f171da10896032833b18da089423692c7044e39a219ec1cf2775089e32e8c492941089663680650676089422f8469044e1e4c19e95b10b82621219ec33b08d24f3422f82eb04ba163431e97e72d9a43fc27e8553048e072c74c828b279e206c88682d6844f) (ReplayFast.packedGroup 6 0x28bc5c88a29080a15dc85c80a132161aa44be81e305b62d8225ac01715a10e9e41b8a27074e12d48a48ab0896b2a5457f8837144e40e456884b515c652a455644b5906e28a44ad8c91291a35cc2258aa70e7a0b741a89074889715dcc9943a7880a2c0457f8837144e338c5178b9120722b441d38ae321722d7c05081e310623a021d3cae1106e28a46488a2719c628bc5c889f5067715dc6b9844d1afe3e845f58e6d1a0a2d342b042cd95fe2bf454a91c314f9019600b86890ce60194c14804a84bb21f48e3887880cb1a3c34686890ce6005c2028065113e4f5c54a8ad116060d44178834923a62b82032c831080a0bbc00b86890d1a19cc45488bf06460194166800b02260be466093eb09fa64ec11a84d70a42209c4fd869f0dda09744d442cd880a0bbc1668e6e86472dac3168b9e85df209431b8ba72f010b3600b95a3160620dc5148c91048901962028065117e55c2032c065112a2384389406580ca0bdc389871b1e6a2e6a032c4051f92005c34486732f02019402795e30a5e3db426b8639001e5abc17c8235104e1a7c38d825d960620dc5148a2f144e27d45c88ce31bfe097412180a121725734397425d959a2b5c7c48ab8848b18cc568406995a236ec5704065880a22a4439980918921c4a00bc01700ca1f0c034978b00ca097419d80170442091416687c32b62197c7af803f0ad213dc72042cd8b1a019403480170f8648b4bfc824580d2005c03287c332cd08963a592fe80d31a3c346803f00ca005c112806511461a3c2c680690676606c0c2825d00ca24e400b8d110f8618a42cf8613113a22547d68245088e11b422f800f011a3e342e3869f059a047c19183b31d620d2c581883b145232446218aab05de2c144348afd280209c499942efa5fe4a7458742cd9ebe00bc1668fdc848b16347d689390d12172caac8fbd318501a6032801716ee01a4112d5b10c563f9a034c06500d2228a055c7ff054a1d0a034c68f0676005c032822508be0bbc0c2862901560f9412288950b1a01a41918bb680d3097419d801700ca1a3c112845f05de34443e1858d1ebe00bcb588fdd31d2003c2e3882300ae01a2177d4e31ffa5e3c00742459a221ffc16696b1005e003c7fe81850645089600b8065044a56c43158fe716ed08965bb822511460192112cb77113a005c31480ab07ca1a3c19d80651a221f0c11282ef1ebe00bcb58824531d20a2c3598fc303b90c8e084913685df0194055858d0b96630c04584f9176d08962c687ff059a5ac4402802f001e022c2e540ab8d1e1a3429c80658156019412e833b002e08842c682252b620c8c236845f0b820bbc41882e9305e28b4a9483a731a21f2435e91a52aa254821d3c831002e0cec2c69967115e202cc168569007d0c8e11295b10cbe02ac12e801704420c8c3ca825a86470e9c19d80ab2c0a0894ad8806504ba005c110858d106260bc19187cb0f9200fc20588ab0fee112c2c494068897132c26785bd31de006a191c831002e0ceccb388af081600fc3f2865f0b1a591c2b496052b62545c08a800f19420c8c0e584cf0b7a610c00d43a7844a56c403282ef972e005a112c0ab00ca0cec2c6863d0c7e08942368e9f00760bbca8988311c0a5efc9bc82e9305e068c18f42ef8b1a019431e8bc5044b1634055833b3036019431f863d04ba005c1108339258e0ef49a882250f961f245b197ff220220c4174982f0692110c0d486bc844b019417797ff1c5d02ae19d822508be11b403280170c5209742c683a7089663443e587c90c7a4694323803f01561714c16800f1062275c0f7834888970e9c19d822508da097400b86290896191c25a444b844a0e9c00b86290676117c236844704ba0194110858d0c7a18fc74f80ed007600f42b4926b08964d4441889d731b60fb42998b03106e28a451999291922237439c80290f360424405800f05760b4c0f783450696325454c8fb9152d1ce6236983c8a6714cc590444b867608941d39513290d0e9e1128065002e163417798d1074e18f2177c0651d8d0896177806504ba0cec00b82210b1a089432f95b108961e540e688a10dda1ad413f800f0b8a1f242b4880a8b8b455401f45898bea48a2225c44b044a191c12e80170c5212d6c9498ce89673284322444b80ca005c1d382248713095c90b43238ad2437a177c01700ca08b63e59966829b180c8f940ab829a02aa112c065108d02ae437822480cb0194055833b08da31b2112ca9d15662c348658a848157019400b833b044a1c0405582ef06720234ad88a2d04b502ae12e833b00ca089400b87010d1a1a3c01f800b001218a405586470cbe56c45aa87950dda074c9858b028157005c19d87010f96002c004858d01564b0c04598c30f2a13f4376802d0ad659040ec4069881201a2112cc6d00c902ae00580170c52044c9f582f9080a0eac7be84fc80cb1a3c346803f067602ac22f8065002e1f2c007822d0676117c00786890b1a606c11240ab81562dda12dc1d70dd902ae03292c7002e0cec05595a30f2a393a055c065067658143448fa504ba005c31480ab0c8e096c41882e908120d0c1a599291681096e2028d6681570194961833b2c0a1a247d2858d0156630cc1782151f8d02ae20282eb10620d0c1a48315055a0ea2032c68f0d1a00fc19d806508be005c3e5800f015608b6ad882cd0482)) (q (ReplayFast.packedGroup 6 0x1f2401f8c4f02221ccc00683b11d4a0f5c24d819f034a06b42448bc32992183481c834b06c220ec00d8a2f29de2e44c47473983aa1bb2399c111080e0eaa319c2690eb236e206acb0301aa0194418863317322c02319c06504422efc319472190622c0401f840b26551a3699587d486ff2e6476440d595c2005c06a861300ca0884346853115a22aac57f8fa10aee20dc3548a29145e28cc4be89f51722237417282e316be3c144628007126626846b5823906fe0e0c83481ea8d1b1f6c319c8310faa3b2445744bd8aa65a6c31e40d595c2005c110883108061f6c0328ec72d4618cc06a433b904e1a3432240d5802e20dc5178b911452306c3ed822100ca3b1c3ea854d0aae1e7c17884031062184c5688aff0676642c35481e3317653241a484bd06ea035406c84d321261332319c3d91e4a318408581130c665b240d2868f84f2095a25ec70909791a3608995a28c7307541b683188c6f0b143a987e2897b18e445785530c6e191c5b58dcb097a111c8e64637970a1904ad186368d131f8c3f092a911cd18e640e881b0e124b445c2863f0c6f3ccc0858c4889130ba4058872088971d4c16187e2845b2b4459f8afc8443005c00a8b0300ca18ac032822d04410b6632385aa851b1ccc8b54221960220dc57f803d0072019411082d90b261024cb393d72742545c74f950509ae1e7c02a882f051a005c5148a2f12b627d45c886a90dee1bd423d8c010bd202d430884cf003607dcb278aab27aa3efc3978753047607ac499892b038635e216cc2d915c10886032822d0442101416c80652cae2b82110c40500ca24e416c8039007a08844188ec705e222ac3cf93d705621224a648cc110ea0f741ed834b2b0e003c5708b0115fe164c41c863d0bce28a426b98b715f90b66032822d00ca18ac03282d9007a659ca7898e286770cec58043a79786074c01742d980ca088416c433b906e289c6718a2f172228a44fa8c9120722bf457f91b5067508863e58221074d0b6625a857705b2112c2e780170096019402a8aab106e28a4517895b172218dc2d890db20e22a5231bc5cf002e012c5808039007a64ccc8581e31062102417486330692166c73b444b80ca18ac00b85cf05b2012c41b8a27007200f4032844b156218dc8a4444b88962bfa31bc83132ce1f949eb84090c670ba41a099530691112e25a8577002e173c16c804b106e28bc5c88a2913ea2d7c0f185cf002e012c032993315fa52343a68fbf1062659c20482e9069206c426b92bd23490b66581863300ca0b64158879f096a2c042028cc12b463c9449c806515fe20dc5178a15172215dc5138ce3145200f43548beb19ae1aa47828a95317625f422582df05c229f40038dcf1caa269c3a8856085b32d2c2028939007a22bc40d881d103e38c4244887507ba21cc1ed8c6b2d9a561c375800f033a3f040e482d88c6712d449c8613207220dc5178b910c661e7c66a8aff106e289c6718a2f172228a44fa8c9120722c0419d8afc8c670194cb343a791660e9c95b82a910123bac778462b8f9e659a314c8ad115e206c40e916c891343fc7cc8b6a88971c249689210874f1f2c45988ac85df0edc46340658d1e1a3401f8017002a1a2457080170d12019449c804b106e005c339868900ca24e402582ef13fa12d455587db145228bc513844b18862e44671847b0912121c85c80a1042a18e410a8409106224e438e828d11062c144c8929d0c8e1d2c402800f05ea0d0c12183490696078c973869f0dee36d43e082e31192281a177c06505de220431442ef8d122b8403280170d1212d417786b31272012c41b8a2719c6208c20483a70ce61a34a03881b2172028412187151046206c41b8a2719c642e405083432b5a2aac31b83630c1a006c9ef43a78d1219cc1d342ef896a18ac03282ef002e19cc49c8689009618cc5708409002e24e431b46398aee20dc5138ce30082446c00789af088e271a31bc837144e338c85c80a114662374514895b051a2a548ab848906a20ed46a09121255a374488d9413029e3a5a319c44b106d18b63bd966921b518ae032893915550bbe20488310d120ba41778c71286a07cc00746298f9e22cc67042efb17260ba032c017002a1a245708689002e0bbc025867300ca2b4441b8a29144e112c67190b915fe121c62185770d5225f402685c595562c144c8929d05c6512432993f88b13289c57f86a90645019603287cb116614ce4188ebe86472a54aa58aaa85df2c0c3448ae100ca0c8c29982210c2616241778837080a0bac81c964285df0bbc347868d2b4640b484f8a1d1cf5162603285330d12088434785891ff220ec1a588311d0602e4ae14589802e19cc032832315a228a45138ce322e2310c2bb8aff152a2c142438b4314364a943ae875b05c214e616f8b568a672c0c00b86890ce660a2191c4050646573a225ca2719c60e9e8b88ae085df1f2c2028113198231dc15293cd0ad6202c847852127d5019600b801516061a245708aff1602019433984b50aee20dc5138ce30baa02845178b9116be078c41882e912390196581868900ca127400b86730c260e9c2258ad72e462b9c5898a9b1a261aa45138ce32a9642e455880a1080a0bbc202883105e214e2225c68915c214cc00b844b15a114ce2998afe8a73209cad194df069114ce3448ae10ce612d441b8a2719c6) (q (ReplayFast.packedGroup 6 0x2386296866a81df004407748d58af215dc56f489f8aca133a44bc1c703de08ba44ac35705c2533a440cc9127f606dc6d78c430d4635246bd94f905fe0f4c4be88e90b0a448a43bc58f0b22003a435c7050c025652423c09506e21814ad580ea8fff2014372803d05561ffc40348058dca3dcc40887ff897641aa3f6d2e7313d1f9633990cc8f130bac18d93cf012a558a3aac5f916591d461e582c711aa105a399c34f0796192c4da47219132226c0bb46c7903e00443a481ab1f9a55b401e80392bf11a3672885ef0d221a4c030800f007e1f3c7cb46858f9a1252314c6b324ba1bac0eb81cf2ae6147c01745e3b1fe59722c4c23d0e5914ce3bc8a49101113260eb86e6896b1d6c3ae88e888f320c459b433b8eca4afa146c7a1246508269108e86802f1f2c2994011802e00540084115a61a21aa087d7051d4503564b38a1880230044581406582222172008c011105e164c03280d5021e0a34ac196672e3e04541048c01260e395a110c7891015082603295830b26015401d882f0442005c248854f09261524a8b863d0c8a46944eb84791a4604243ca880b0dda0b4c10d820906890456146806500220354ac19667021e164cb8f868500aa0fb400b803b0442540c19d8c012b023aec05a83290a8e12d42678115203e18fa08ac01b01da5e249bc81150f36202c10e8321106e28a462189671cf2309219dd5832cce164cb8f8685007620bc2a7956a851b043c06a8011105e01942018ec71156091e3e488be821f019400880d5021e091c2c99729007620bc110828d1a323aec750428d80ca004406a810f048e0154ac188f30b265ca4b32882f002e12442a784930bc612d431e89d728ca21c469193570dda0d8ca518836848f20bc2c98ec705e2154c19d410f81aa004441780650b26088408794f5168e4c842c48b6b10ea21c41f6828d106e28a4519895b12ce2374aa2410f81aa00444178065173200ec2c9810f2ad6135c41b8a29160227d457f87a11c85043e032903901aa004441780170a62164c2e7861308063b1c455879f0aa6155c31e8c010bd22dac43a80b50c22485ca378837093a08d41238a290d7a27d42108aff1c7e122c4c7897f1ad50356008882f0442019401f80d5021e102c37e44b5905e005c3089612821f088401f840b00ca088400880d5096a01542c9882f002e599c455810f09921acc31786e51e2a11844eb44c98022599c3cf8221105e00fc05e8c0108f620dc5178b910992123c4eb8cdb0691132603282210022035425a96670f3e164c417803f017a300423d85ed002e20dc2648a2912ce22ac087940922963cb430886450e8e21d424480ed046a2dec16d8e3f17e265f22e2c0b3254513266038aac821f1cc48b540d580ca08840088593105e00fc06a84c92cce22ac02a87d50fda02f460085ed0b8a313424784ad10ba275c376810f12c20d222e2c01100ca088401f80bd180211ec26496670f3e40e471f44c98b2605c40b684b3180112d62c9946d0f06092c1ed8f5916b65d54794800e81ab00442c9822100ca005cbaa80d5007e0444627800d10b90356008882f0442019434696668023005c2e2804b0b8a03541108065002213243e684f70c524c84453957b117e275c34288210b3652947bb84b50e961ffc3fe8f6f092e1b1c41d8a2918862c1438fd29d15551b1e1a58ff127ca4e7a342c4f70f9a005c59e8b470c8a11e40848f5f2add12d627b87cd00761d2463e96e326ee166cb8284b48c5313dc40d881d31961d2459e800904a91326032822109920352306d19d2fb64f12264c83100223b2437e401181aa004426486b30ef63dda264c0d50b8a004400b8ad115c22aac41b8a2912b60194110828d2e1221843098b0115fa3cfc54a86a1037e0d4485a84c90ec21b1cc39943e851b1f3427b86291062229cabd89d700761834410828d168e19143a288752f124ddc18f460d89ee1f3401d98cb0e922dd45b59377096b5d246ce401195c2035403285c5002e088402a873300221acc3bd862f0dca11ac67d889b002e1acc76a805521b606c425a877b0c5e1b942358b7508c225842238831287e191c7a88c5f263a00fc082813f104a1d440bb834103925a2a25acaa517b62a3a008c2211d92005c06a8065044220dc5178b910b8a1ccc3cf84b51e0a15dc518890f144e338c02a883110c2220c309872115fa00fc8e586a12662052c37a8beb03c611ecaab871f001e275c0c4834906820284058834b21721834531868529de2754008893511891d465ba800e8e67019411098628e3f505c72d89c68b8b035411080650b8a20c4201932110ee00fa37ec8af25de22aa2e2c0d50442019437e45898b8a1f342c488a68dfb171420182f126423d6cb62803f16d613c408886408b8b207440f8b9528da225c7ad458989ee2ef4bc0979328da21c4274c24b0e8912f607f839081ab2c0c57080d5106d096e0428f1881ab12d42bb84e90e66019402a80d5145228bc513858918862e4467182e91cf21bf45d0864715fe2aac25e8a1b0d524a74172971f0b8a096c24384471e0a1c7c47e46fd988615dc418822100ca2bfc5558a1b0d5200fc172840b0b8a22bc243879f269a1bf2274c0d51609096e3a888212b4618fc31e810909d21e5412d802e8ea360bcc0786e88e6720c400b80d504420194763840305e21e7c45588bf0fe6) (ReplayFast.packedGroup 6 0x8d41f68c0d163e2c6454486d7281a16948374c0da1da22245258a4f13ea2854a068c7b1f2930061ec82eb142f0d9418d4845821e528411183d9108a31243c780950f124bec42886e30b992116422810f2942088c45b82eb07b230346128c4f142e00bc3cb809504a64db250bc223010a14ac293937d1802006c50b884f09a9313e11194a1116e313c3cb852b26fa300450b884f2145313e5a48781012a520a612c223116e25c404282eb07b22144426860106321e2400e819f25221e0412b82ad04613036111810f294222dc458808505d60f6479283af07da05b41b2831b0f124e8c3c085210a56163431e93b926fa19cc421882724321a7c0f18b0721da37cc8d94845821e52841ec802d06ca1e22087c223010a0bac1ec8871186656dc0878ee104f20d9418c410f821e067c13c800f184a0514606831b0d6a213c4228c4da8221b92612c00f013200bc18d936d0a52213ca44422387b221f461282231867197400a4c2587b221ec43e852d17b60bac0048c0d1eba00bc91780592b413036014814526d9088e1ec887b10fa14b45ed82eb2b6e09f4770802f021e05140cf936c810b0bac1ec8371276e0c6418d8015011e02146028279005e088c43d852d10f9088e4588b0705d60f641b8831b011e0c649db8015010a301413c802f105a067c00788b104463fa46068c252522450412b86b91692625427787410f3e30cc63b83ed111d30ce9b78489022d301617583d91809309641682eb07b20dc418d8085011e4edc00a83191842141c0e781d71892003ca5086b50a3e4d5c058811718ee38ac1f692a10e8130361b883d9276e005417583190636021411188b11fd220b45268ce7181a3824ad64c0d949e285452689e106e20f649db88b105d60c6418d8085044620b445b808f00d62c04606864729421d2c5a49363048a373c9678a7c981b29344d8806884474fb42ff837102ce531c05a822309722664c524c079b5a293250bc2eb07b20c6418d8a1725220254602d5f11e49300617583d906de5584ba3831b0f12023404a8781245e045c01c816d04ae3c925f8cfe528a52f6e17583d910f621f45f78c490f2204ecb8281cf1f6508669f685ff02ce531c05a8219097217aa5e7c6530eb621925e2c013094d2f0e65d87bd0a821bea5dec77b0d6645825dbc1b70b0a25f25d5c28305a92e9e2bf8677201e174c21584e297430d448a74b9f8c96311a5cbc6731c7523be444904f25c5035607c817d07e219e405280d511dd2e5699c867720a52df643589c496f71e146d44b798052092cac44b7790b2216c38688ba96eb3ce44b8822896c70ba4acb4b619dea238229fc53f110d2d6e1f6935296ab20ac700416786e20ba4708912f02ce54425a6c81f103a02549d74b4b8a520c7cb8285c10cd518d640f8634968f57442e34b41905a3622391d08f028e1ae43758529086a2df401746b18b1e119c2e586afa11e1baa023cc43183615e497c88650b5209cc096851711ca2344013890313162804391804700fa0c0435886af12f9011e001804728711c8e60d85790b52145c4b5845308921db4358807d008e01144be87232c651ac660d85a90a2e43e435888c2967f000c022963323ba2cf629e84e2966f19dc2bf8e4694931ecc3548e3c946f14a43374a23805219ba177c3b905dd287653e8a6306b23b9a4d3ca0900ae548a254c9a7095127f6568822d0b51244617588b727660f6443d8c8f2e0a04eca5548d5a1c200443aac75511aa2b323aac8d51e0d0d1e01e82d283d324440664163a46e53f41d5413f827e058c0c140758bee20acb118a1d116217dc2c58711109e01d405a90810eaa281c2aa8f8f26fa497c34d8e11068e086419f41df8c8e4ee205dc2f728fd01d650e87110bee01d49dc814132be3b8203aca1d109e01d417480bb1dc221d4ba340bb905617dc2c58a1d11621c1c388884f140e02ec05e81df0bd20ba45e5809503d2493419ad747005d07a62958463009e5284007869b1b8e00f476d41df999e10cc661800f0cca14ac01e8dc72942103203ac711140e1c1c05d80752c4e333c0158665012e2f2a03ac58b0bee1c1c38891911446281c05e8447143a213c45889fd105619cc7da869b007a14c40ef85c70cca3b84438847327d2097cbca8b310842514416d8b0700ea299453491bb14cd01d68769039066a626c5268a4f1bde28545558abf152a4294036807515de2c0457f80f91b0a07a219ad89b149a25745558a95069e41d20efc0bb003a025c015802908e64fa416a800d03be08a419a8826944707fc32e9152940f17dc2c5882b140d28762fb882b2f6d281e8f68c8a93fb1c3445b90868283162c41585c92cf2015c0058c8b214e17ba075c60501d6039c2e6814124e11d863b09466844b372c323822510f127ee05a972a93b305940c249d58b92162c92849c783620c324e1c1bd0ebe487a241c47f09062cea134cbcf0fc6523c13481f9320526d6b6f8b00933320942ca896106312656a858b04931f2274b3b44b98972007a49cc95b12fa365c18682e111860f2447246afa50a1abc3b646b19b2e0b7c3b686b112f924d68479616925711eca74491da4b6024c43a924d08d2173248dcd830b5923f620b8419057a426a2bed0e50af9238e0b98696913f00bc6248efc891b208c412844488bb117401f848d113d1a5e34b80110d39))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac65298b89ccf1e7c5b348e190fa238443d4deda9ea228c7534dbf9b7e37b272dc82b1caf22ec42b408f811e44c2717c00d0d6e5af2626ce2f07c231245e986ea815b02b4ad18c4d001d37e63828e091036207c264889f07c237e2723c59d0d31390e369982e9c8321e482a887a9c7b1adc0ec47ff8ffe09fc1694e3185a6202a717c87b10fa312436f97049c57023c1b1831a96972d2c43f4e2397b61dec9d88bef17a6051c31440898112003a264c791099138162ce85e69c0322c480988a92d4637fe2ac86969bfb20ac652986c9bf30dc4b1a4df38d661dcc8234ded8d661dec5f78879028e00bc1428723230d374635987471c4e26a4af083031ea136fe3c08879174614a45de489f8e0a227a6d6cf3b0a3606ac7ea46db8db6172a6cec6012af136260e486e90b662d026c1c6b30dca1b9c71389a91af344ec2a987429aeb3ca409c8d4c99731acc8ae8cd320da0be493140cb90b6216438588ba8103032c0668043010124e61a681bd0d4232444ad8e030d9a4d3c1848517089a205c49c421985d20dac89794c7197208626b3d1cf10c91eae3d597e90fc134fe17583ae9a67208468ec7430aa61d1a68cc8210b2a164c686c7430e92148427d4ccd802a2b445778579181d32962cb8595001d316e1e5942e980f0ffc9764bc78122051c2e34b6dabc222dc33293b285fb00ecc1240518d42113422a8def0af2329c3d48cad123e221c0ca8a4b12d627d48ee861f00a214ec4648949133e138c3a68c5b177634cc5e34269832a1a84324864d04d223a49338bf90d9a640c17f82fc84d35b0c3b18268936b0b841728a95010a2aaa17ec19532060bf479381ea860700543348085152a347400a86691a3222c445b864715a22bbc2bc89b50ce60c0c5318079180e2b4432380150cd2346445b88b11a3a2bbc2bc89b50ce60c0c531807916da329498c85aa96db20ac2e78abf1a422db2652cad10c8e00543348d19116e22c468e8aef0af226d4339830314c601e41a78b07160220ac43a8871010a127400e85ab135a26cc4db8bd51702258c1b49141199a3294223822d0e0e594c37281e30d66642a666c36905e2005434f88152f3e37d42ca85970362348c00795b70dd607bc5ba4ca586d22c046668d0d15fa1c1cb2981e31949343616f82e116022f4417f87a9195a3c9c444847f25b90c0e5838b0110560dcc91285ff157e3e1457e822d0f521a841818a4d11120fb468649b595a2005457785790cd234644588d1d105622dc3238d3f06e648942ff8abf1f0a2bf411686a1136a2934181c9e11362247c5e883030b5d34fe5688a6300f2005457785790cd234644588b0710ea191c17885ab135a302c4ab92c09a3b00543348d19116222dc04286471a3a2a545688fe915c2298c6ab89ad181626d268ec0150eaa19a468c88b1105a4b3c68e80150cd2346445b8b009a3b3fa46ba8ae09a3300543348d77002a19a46b38ad10c7620ac68c80850c8e2bbc54a857906d2354c68e8859135a26cc6058b81048a34fc20189b49acf2b4468c864715c24d946a98abf1bce2bf26a9c82d1f0134fe1788dc706861f442ee800f0d72514268ccad10ce611e4583801515de15e468c4d1d8b5616a403c822d2e86298a68cc0151fd218ec41586471d8a0bc41b48f8116022bf44fe89ad0f52302c5ea8889240e4cc2688c65f0029022e045800e9a0b0d9487481d501a620b41749357214602fc2ee8e34995f32bc9f940d3905a0ba41b29357007205c40fa989e80af43a41748d0326ae034c02b97ab198e568c23386e88a8717fc42985f7303a20ac17494c326ae1b842ee8542985f24fc163882b093a07dc00f816705d20d943698a63299a06c4a6994c28b3316646174ce184a658aa66dc7bf07f22222667c6ab20f133062c8858f001e2084197c46d065d05969a880bf02ca052265bc45f0995315637386e503ae3152650c82527211e76143879c992b05d47544c7d8b9a172c2c5860e820b04143214c7b8c962b72636cad90c962bda635ce6b0685313e52f8a7915762b346078ae2986b55bc4574c2586c644ba60cd32d17d24ce2606c019219a02d46f6816929fd04d6ad8813497bf1c2465a48458afe30d2420c6771fd51b5e43c86e50a5233ea2dbc8d511be2564283c2fb076a0c14283973f2b8d16968d18a7a8a0f210456942239dc216dcafb420f823a06140a440998a56170a042c3d905d60264042808d142d02161ec8085044622c404c810f0a0e1b5c02e8057001251d45ef80891692528417583af108a00bc28f8525105a209c34f873b0b4a173c1b28bd927860c641078c1915de2bf45688d210af232da600c45314b516967f486950eaa2b848df8bd92576078c2ad847b24aa174a283c10f0132002417583d90b4a300428d8bdf0d665e7c004850703ea018c5ec4c0187b20bac04c8059142d2f7e17583d9075e3ecc0148845805a09f433594a08daf043c04c800905d60f649b6802d005219ac8c445a58132088c17583d90b2202346a9831b03ae214477085c6821f02640058009002a16346198b8527d60ce45ef8ffa8133088c45b88b1010a0bac1ec810f2942211400a85a506ca0c6c04c94751dea0ebc63b873504a60fb4007979f0b2a48640f18fe9160e2c04abb8afc8b4b300408794a10ef60f641758507108a1d2c11188b711620214a3a83af18ee) (ReplayFast.packedGroup 6 0x4c240ff8d82888b1acc3bd86e521b618bcbec808521190aa6359877b0dca436c2338465086a18bc0428dd084c701d438382a90d6a098c25d877b21b61b9423284351ba1098e03a8ad100ea0054131857915dd098e13181550e0e45fc15486b509762bfc35485951602298c7d08a9500f20d3c2d684470dd21b940d8874b0c76257c5c889f90e4e135cbb6844484c7055403a870722fe005415486b509762bfc354859503ee1afc4d689b713e6258c5808a6315de3e8454a834f0c7606c4373874b189250343938263031a070c496811f09b623a231dca951bea51448ab44bb8e0e0dbc5b142a98552078c0aa882b1602354c1b481ef116232940078b0705ea1f443d48cd307da3224c8542a98e0e45fc415815506d23c4400e82312ca60aa486a93a1001d0dfe31d88b1160d086ea068ad483471374aed4155834622dc1bf8155193617dc5684155897622dc1bf9019105a068c3f781550e161c3410d89e30bee162c42c8b6b028117c68818a728977068c25d437f83460dfc25dc7f115a10dfe55581a315a2086c0aa870d0fde12ec1bf8aa1116e20b42f8878d0f9655043398d4b129e2bf43508a9505ba249a3c6c4850b6e102c3cf87c3265640e45cb45f182aa1c341bf91028a0f121492a8d4a8977068c3f781550e161c3410d88b715725824546437f916e58220fdc343068239bc7d241a3834620a40aa88b7002e0dfc0d188b70be207ec2838ec10b3e1fbc0aa870b0e1a086c339860b193612ec3c645f183f6141c0d18ec11052167c3f781550e161c3410d88b7122220143c68479080619cc454879f27e107ee0d188b703f620a442041fb8a0e068c76088290b3e1fbc0aa870d043622dc2f8880503f526e643d8edd1c8107ee0fd8aa0900b201410d88b70d3e40e4a2b87750f8641643a041fb802e12144dc879f114e19cc6f481fb152e0b7455649b9a7e219cc1bfc37f263517c60d1859f116e4dc4b0583711d8220a440281550e1a0ba400b85f105a63904292880d0f921f2cc538488908311e41b582f108060d0c0b996388a0f05543858abe834705543858abf100a2bbc2cf850702aa1c3410d88b713ca2104415836519360ba4a6186d52a46068c0ce8bd90bba209a420c9e50a0e26e43f7880502aa1c3445b89df1fd221024efc59f15da2a2453793450d4220b41b28993298632444ef49e5916e141c5aa89b90fde20147f48b0710832b8435084851bce210432393b115fd26e610d8afc8a0f086c57e88b70a0e40643f7880502aa1c344dc8a7b1526303c53049b982aa1c3453e87ef116e141c80c8a9508a6303c0de901717fa29644f293b31846191c75c45078fde20140aa870d043626e42838b0693732bc456f8a7b1526114c0de8bfd13ba3fa44dc450782aa1fbc402870b0e1a086c45b850727663fa43238afd08a616a44d689b319c62e0453a8de71bbe2a42283c1550fde1c3410d8aa10cee07ecc0044bb8b3e352c4dd895b03f62a5c5568a6505ba0d3c28341fb9a9626fc5c889971376324424284530d423fdc65484a517a207ec25d47ef82aa2014553821b0e1a1d544158575116e406455e87ef06ca0ba4a6186d51b92548a55ec805154e22dc3aa901916da05543858abd04362ebc3868b83102e204c1a981bd189e2f4460a8df4989f2a9c5684abd957a15e455c4baf95e215e45694b8394f615e453b4b6d94ba15e45304aa7905a2a9c2fb8575116e086c0aa870b204e326c0a087f110b22dae50383251a52209c76e93e896bb235c5724aa7900a2b842bf8aee94eb29d46a58a7895432b8c5538a91202e29e2546cac1151a2a8c80b8a7493c72b4c5528a77202e2a3a402c8b71d3600523f8c8b716da34a23f7ca930af22a3a3c6cc4f152112ee53982dd14e105566bb88b702aa20b442b84bb06961dd43a5821b15fa40e453e960b152a21f41d993b3037a2aac6978e9485932a0453a970d14f1055625d878d116e0b243f88155105222a41548ec505a5055645b8ec502a90b2645b882d10ae0da416445b7915205d445342c9905a0b2445b8857043612ec0aa8ec1100a278c5bf85b70f9700fc34b87cb175d16de3c68ee111061dd481c834b191e04ec5b5908f0c8e1d2c651840b265622a4339879f0fde2a8454b85b715592a86555801b11aa2a842db8a991526404471d89dd08f62d747db45b785ba16da550ca91219629e24f1c8b7105a0554760885510ae12ec3c68ee106d6182a402cf751731055641684bb0eea086c81c82c9116e21543c68ee116d6191c3a5900d100a17ec54a89e315fa1d5453e8fe91c0627745ea8ce312ae237cba282df05c22b842e985d5249e50b40aa862114c1278e5508a891622278c742481195fe2bbc55f8b8315a1201657e8a9514fa2afc6668a62816f02dc00742c9916e0b2236bc36f063512ee41688b710f221ec0a38855097600bc14088190c02005472044bb916e051c01686650a4a24341818dbd07c5086e45b86ff0f0a12ec36b881b10ae21e443d8147050200bc29485251d6e086c48646d78f0a1bfc45b86d689771e1437f88b7102220143c286ff116e204440d885510f221ec1098147103200bc25d82851d6d20166938cfa8fff20143ff86e69cef1c048164e73855a07d2737c00903e939b6356897d032a1be2600cc0114b939aec4f939d17b118b63bd86b3228a18b45a54e69b05e)) (q (ReplayFast.packedGroup 6 0xfa4f2c6b3146a60ca273c6b305d65e049918cd30efa49749e697c91ed60514195979c82276044bc084f70c8a04ec089802f09ce003a4f1c57718cd271e43f86ed0766271a046c1451dc2197404682791809168640988650b421b224efc3090b5a45e488449c39036208c1a281a926ad0b6616c8f50936f20542428579137627a48548be30bae335437c8679009a0a7c74b4979816a0dac00f86d502ce5caa4b1c58f0cca3b843c1988d049234cc27d49438126517a493d191147a4e243a044b99abe06ba073c58b105602d41b582f1165a039c25c9172916f03a41ed8b6920c103a643e86671eb9039e1a180e901ce5cd4048818290bf216c04b801122222162421c58d2b62170c2e396a908d22c9a420c09324e51e4630080ca8da3434c58344ed86de1634595860501264f7440f97a3238a0c7219ccae131762a5444089e8850f36c41438d9a8623025c008911885f322ec42f42878ce611ecb1341ff8bee2dda087d11d0da1025e00a81550022163432e8097021e4df496286053186135c17c887f0e9607fc6248791012a116c3398b0721da31646808a4a83ff19742c68097021e4b14c6182f910fe14849be860502aa0a1c81881ff12850a1e0aa810f012e197417c887f0b1a4b14c6185210f2e0a1c6c042f9821e4df4302865d0b1a025c96298c31c0e210c42693b902aa21cc0e686ed05f20ce4b83831109da209c00781a91cd50be632e858d318640c44a18edd03ff4984b1641cd82860a1418b83e2821f025c703865d2a265aa40ff8bcb0c0a2134428860110864d4400e810f08de0be4439924d02720f8c62f828505020734411823326ad0be632e96a908ce163443f8c490212456a087c0971c0e544c0ff88430c021974b54858d02aa46448a892490c79025e57f87ef1082043c32e858d02aa004449385f70c0a210c45b92c51da240c47d792610d3a555417c80972732250c01483ad0bce095a17cc65d00120be24a1c09727323d2a45bc9270c02244432e858d088e5aa408588b7232218f433991bb15f9249e32e810f0b1a170c0ff96a9021604448188183124e20b41b5979f10b603a42619548924f043c488865d0b1a170cb54810b116e2a543d189272d122bf2493c1ff021e19742c685c32d5240c4068882d2f3e216caa4871114f924460088b06916f11bc62495e285f31634008811305f22e149308faf0d3a55548324841986600549ca887d0c0a5784a7595308fab577477087912769017e178840308f222a42ac96a30faa5664158921707620f7402f8116900b1bfc74647ef82aa2c02154c2a9100a007c3f74805994a209441583731a1d1fbe2ff858b0b2e0dac4fd4445869a2d141e589c3147d0aa654a87ef088a162c2c985950aea20845318ad115de2afc58080790fe22c144028a7d058e303c57e81a126c60aa45e081b119be24f449f8c1b142616b467f87e28553111415448058b26162c3f78ad115de298c03c87f1160a0d3c00e8ca5104a15d4410826315fa08b42d689b3136e2e044b193db06d207bc0d88b75035d1fc6a8594208fdf162c2c98155132a2a545318ad115de508c582440f881e29ba31dd0f30c9a2dc448544bb8976482452b44bb869e0d6453844458aea32942cb85930b164e6c22284bb07da20ac31d81552aa2100c6f68691137223cc3a5879f0fde098c5808a9514fa2aac6e7897920791fbe5b0825c8c7715d465285970b26162c9cd8445097618ecaa8878d8d221f24479463b8b26162c4ca8575194a165c9cd8445097620acaa884031bda1a4454a88f30f3e60344d8895d0c76354c4fe44bb916212ec4588669132a226c4d8878d0806102c1f2811d030a052454a8ad10b5616a403c844718026324532478d952a100c57f88b516021e844ae88b1003a18ec1b490ab109a26c457f8b010f4225744ca863b168227f231dd52505ba350225dc995147e2a546a18b04849f32941278d18888b165c2ca84450d261a449009934888b20944159013115e22c445a844506824cf41b48b05097618a63e69906888b404c45a88b1105622bc65281ef088a1f3458284bb952a2bfc6348b00888b1654412882b092a4f5c05e947b0bd50c3e57e8aff0e9a2c02154c155034220844128ca50b16111413182a9061e1d2c4108825194a162c22281a104c6055425d86470b1615d45808a6315a23e8454a8a7d00f2373c85e85aa897720844128ca50b16111413195dd2e710c3e4108825194a162c1878445b03a073c4278c4c861f162c2ca85751042098c18788790c8e348c37581b102aa2c045318ad1157e2a5453e807919be16ac6118942861f068413181550553213c2c588250aea20ac5808a6315a22bfc7d08abf152a2c1c53e86a900f20d3c15483ed06860d0405081e31dce27c45af42a9858e0d3c4448a4d14a624fc48f88dd19be0bfc20b41a184c620ac0aa86b30ef606841548015061e36fc458884d0976111465285950b2e18a4bec9145135234cc3a184fb0fae00ac28f8039056e045c6a68e5c8c531654652877b177a4f44a6c8d231dba3d4225dc77b0d66452c5de91eb0e8111162f485ef02e63ed434d85510e810c3e15481a10d6620ac711884f303a329471a42a9905617dc2c58cd305524ee40a08f8f010a18a2154c467140e0184b4241a18ef6098c41590db055211142fb858b10b6334c18781a100b6) (q (ReplayFast.packedGroup 6 0x2a5455f83cb136e24121d6c755172616aa17cc8bb1aa50bd6089809b0e0e0424064877b0e961acc5a085fb132a45fc58282a92f3e219451f895d1056209c16d8d4083f74c2466941798bee2d02089c09b0e0e1dec3b9811307ce18141b9882905f1044e04d8d5302261accbcf882d0e0e04243bd87730e9622ecb94882705ea003c23386e903622a545828a6315563b3c1a78cb317ad044e04d87070d6616442c78d89001d03ae4438fc52f21026e3b9877b24ba026c416817901d60324084874b0d6622ec0899739160a3fa4178979f1f52164400797510b36292a0bcc0eb0ef6032404d810924ba1dcc3a586b302f22be486197372f3e3f2c5078c0b270a222457583ed1aea32920bcc0eb019204243b9874b02f22a6c549907f14e22a3c82593f282f303ac06487730e9605e4a7281fb086629a41d68af48867032492e811f0e961acc0cd84330f5253945a183cb262228fc51c8f031e0229ec52a89b11816192c03c85af23de222428783f711cd10ce2ba85792f3e2aa21d6c079195d07ee07587730e9607ea0bcc0eb0ee61d2c0bc81fb95ae49f453b41798ee603ac06481090e961acc0bc93f31472302c0cd8b010f5249f49c28a7314f20aa4bcf417995ea49f453d416580d64bd2075cb0701371dec06480eb0cd220a4084925d0d66026c0bc94e50e0a17ec0b2906d08c2003c17a88272736019c031935710a2228c0fa83492aae100c0c283ac82f3026c3bd80c901d619a4414810924ba1acc0bc8ded0bfe0aa4428979f0daa0f940fd417981d60424064877b0ee61d2c580899510522a545828a7d103e21941a6879f147e1d4467383ed255e56b204dc77b019203ac41481090ee61d2c04d836b160a2c044ca8aef152a29f4568886507961fc4163834d148a01ac46e964902f2107a04dc0eb01361dec064899502121d2c5708b05152a4da451f89b128662b420b2c59d2e51026e0758109019249743bd877302ca0aa465294e50e0a026c2018d748137165c04d801b0aea2654334874b07ca083c01d973b09aa111c5829543064b28fc4d8982a82cb20a46f6877b019203ac334810924ba1accbcf882722be0f9417a800f02ca41b4382884f12f207ee04d820f0072102c05e900682cb1b74219885b064a6292075d25d0d6603aca6a858b0bee0bcc0b240eb905204243bd87730e961acc0758605093220942c8858f0b66003c2be869d109a214c0fd88a711524e7c05f97110aa2100ca52469d801e0424064925d0efa1dec3a586b30dd212ec0d8819f0e6e2c122bec84b16091266075869d105204243bf86b32f3e209c8af82f5001e119c836884d0afa1f343988499207d15f636388a909ea5542075c82924ba1acc075882722be05967c782f524c503ae3b9877b10520424064925d0e961acc41285910b1e003c07586dd0b6a16e442d836b160a212c0b284031fbd05961f281650afa102c107457d904a22bc1a494a50aa244ea075c69d003e49742be809106d603aa2bec58f0b221dcc34e81090ef61d2c35989550dbe163c2c8800f104a20a425d8b051602212c0fd80bf042a27e41f6840313f6216419381af046a2a5455591570af927ee20184bb109e4e7c0f18a7d157e298c7678013147e24fc6ee49f9905222a4427900683f720a401c840b115222bc42781fa92ab003c3b98109019249743be877b0e961acc37484bb0362067c582873710971e7c40fcb012efa2a5239bc74909f600ec2a881851d8e0f9408e87370c8e05240358a95297e2aaa39bcb05152a4614555469da9ca1c14300846d003649446ce459b988641322bec563078225a44aa895d148a0c1c436806b0c8e1732084c2e9021115ee0e781ae826b3e34c1b41098d660424414882719ee1dfc3be8365241e4f2487480d326ae018c682800f1b16110409a84090afa39a209ac255007e1f343a441138bee162c84386dd1f1d0426174882d0ef61dcc1b2920f06ca395a064c77f24ba004408981090af60324688858d258e025409a86e30b8e207c425831c8af71dec58281130e962c0c273c8371452310c38f41358d66163409a8f8d0b350426008877b0ee6044c08484e70e9648aa273c57b16490426008877302261dfc3598109163603242c68135105a0514638800e8213042400a8b02821300443bd81130efe49743a595b1026a139c0088b07160a1ea40848a4b18863b3a084c58d110e19cc6958109028a003a2cdc699001d15ee41b8a2718165dba273cb2116465d8c55941358b1a13e42338134875b0f940a44145905a4282089c1130b360052089cb0313ca004427381130ce649743a589f9028a3734583414582160ecc67083ad0ce6042c008874b028a62442bd888b0c8e33ca1d6c10b07663384008874b075a05d44fd857b0d3a00fc2c98c6f1b590eb61d9874b075a0eac39b88250c8627ee3238e1693f3497408583ed13f20ecc65849f993ca27c63a592988b37044c92e810b0efe166a4f2c77b1609166e2c695b10c86498427c873726120ec41d796bf19a605d48fa85df0d2d051608582f1180e00fc7b18401028e0ec439b810527d65e5a089d25d0216044c6a68ce1028e5e1c3204113a4ba042c2cc93090efe1decc088113001e423c0a2859b28c1139e92e810b0efe1df49e689e519c21cdc27386450b325dfa273c77f24ba042c3be93cd19c20bac28d8f6309ce) (ReplayFast.packedGroup 6 0x23c496991e083f306e41a683770e3a350c51f8a39148a37bc605895711ba2d8462e922303f244fa62ec1a30c4a187c07e867b1fe9316e8188162989f1ac40eb91f50b920c6c233963e8d630c7435883208ae301fc0008570989b4cd49ad4a9788da1c1430084d509a2152454b4b4d8f5e19ec6494a1785d2285a358c8230d6258fa1bdcee107be0dea4c9c6b713250dee3338ee11892075c1bd831f104658fc5a5c4670dd50dee77081d70cce31242e0837a8db71f5417586db1dc2197443881d716960c7c1bdc6eb06f6264a36dc2eb146a5284624878f012a2d34c0a86db104d311641788f31152101475e4c3398d22bfa107cd43041e30cc3258af52ebe2bca619cad72ebe2b52612c137170518664fa86191f7d279e4f38f8898471eb46774c1580ce3682607c74f20dd1f767118dbe8947114c2428e4b09461f743644b5b9b9e291e523938485cf0ba417389e91496364c5ad9090957b1f2486245f1802617c20efcc9118861b24432844703bd17c64f48abc85931814416836b204e216c79788b50e1a007c4238a950c0a43ac5a18a3f1bde0b245848b112e1e366c154909885932d0c51f8def0c0a49142f88a8901ce0b22606c57f0cf202942ea45c5905e3af424c85c5007d21061b68840980f123c65b4c058a524fa214fc6f9053e1bd25c5c3f7171530061b1925897fb17dc1b5836502812fde2bc8de097db1d746d890912406366a5e8d373107d217600a858d10b92f3e2fb96229783192c0234baf8ed626625cbc68128992e168758b04908f024c302884724e52e0e5c1816b03052e0eca8816b00152e0640d902e96eb14a42394b7199761ef49744b6d831e07025b5c837188a4a925b0c67d28e50bfe3508c91188625f463982ff10cd2cce1e592f8965b01e43f84b2b998255920b8c36505d20d045ec81712abd2c9e0b880be964b3eb4c5e4af18c0a520256fc67f18c92af6b0e84a692f317fc4bc4aa98e0a32d2553d21b19a92a86bd98a06952f11b4b9d856f196a1bb40168e3c90d721ac5f64a8d8bee3c7a53dcdb1149a339c6f785d919ea321253acb631e3243a44c9c6b5317924d607489352761129e242857f132626ec2eb8be3014a129a539c36916ed2966302885a91fb06dc47e8d9694af53e4a3c45458a8a0a544784a55ac7e0c7a019c5790c42187c59f80fd0066138a51acfd7039e21da506d039166527ee32a80771a8927e60359830938320ec5148c430ca64cbc61549b7a8922f3c472923d25a622224ccd2cd333125ee3b183c7037e48724b1c3f71dd925863d89446808f306c02392f492ab0d5483e86cd2db6422413993a68bfb0d9c2fe8c0c920b0b84039830891fb204c40b8c5c8f4f17d4ab2472b8e561cb43d387a512f5040605b81013061212e7df861510c9207e4588f688fa321dc41341e983d216aa3d5c35911f91e4e85a8ef280bf004402f463b80ee18ea346c0110d191dfe4eb968e8edf1a843d5475182aa380239bc2fb22691cc63e3876e8dbf275cc6246dd869a1d4236ac16f0f251b1e8ab8d408d3b58fcc3d4699862203ba155c34f18b502ae15580aa8c570bcc687459b821a535a2bdc2ed0af5165e5fb89628b230ba4715450f994a44e224cc58b24d5096e714930882370bc4603411785d23092083c58f2209003e083800e82030404007410d821a003a041c083001d021e043800e80cf019c007406180c2003a02ec05d001d016602c800e80c7018c00740418082003a005c00b022d0026004811a8307002408b411d8012047205fc009017d027604e883303061a4c3488c9d0931060e04e88330306096c24cc7d12b4638d2191c35924fd096e2058c9c8307059cc0e82e9007a060c24892b904b63b5a0c1c03d02ce607417494dd0305096e0ea81f4841f29ec3258a768307059c00e803d303a0ba404e88330bda4d5c0ea83190c223c4c696884d1d95059e174809d1066309405a94c708161024a97869903ea096c007409d90662084412858b0b2e32942ca8499068a0d0c10a81ef12c2100caa88ebd013a32844cc90e901ca007c0b388330b3657cc5cc974e81cb12442fe85ea813b3294412883309320d140d283432aa2083c287840b0b2e100c0f7858b0aea164404e81830646038407285fd003d0c8e57f8b03097620ec3548323144d143e92e8d32841f209441984990686102c2cb801108060d1465282151d7a55442ca8961034a07bc0f1858b104200ac28783190b22166c24885eb0bfa4e6c10784bb0cd221845cc857d16022c0c41d905b145d166e5e084712be61bac3fd878c8a1f20944198499068a329410a8ebd0686554420183ed0b2e16544b081a503de078c2ba83b302860c741f28861173215f42878b030b233e1c154450f8a1e4e5c5388a9b15325c9c50690688a1f143c7f882dd0b22477c58945918a1e3fc441c8a2f14662e4446e8b5f207a2a022bec9e51a65143e5458a73156241a463f8d12893332942cb8825002202f424c840329920694ad481a689331264652858b016a607455580b50b16298c5689147152912662ee8ca50b1602d4c0e8b0310662704154422b839208a41158709003910ce2bc8649089e33f21d6c03d00721a5c31542f58d661d2c3b9877b0192042404d811305ea2b4417c8829132a1d543838b0510ca28fc62189b1075a030485b85a9088e1ba40d88ae115de)))) (q (q (ReplayFast.packedGroup 6 0x310c6a1896707e625ccb9985a5105a02922d2c6bf12b60b7469085a4814b2234052870d179d0296446870d05ba310c6a18b4312ce0fcc4b99733024a146489e88831fd22b847e28a4d19ce37bc6379279157e12148f486a1053e176471c8a61014a25324e9cc430782167c97c8b8692e722343ed8c431a86259c1f99733024a2d0c28c82dd227a256c1e08973060e23b44ff876d13a6168c80249d398862d0c44687db05ba259c1f9913d1a861464b99812511da27fc3b685630e4a009c4e98a059886350c4b383f32e6604945a1851905ba25f430d865692e722346218d4305f60d2c1a68a0512e629dc25d8a7f0c0a52b24b9cc431a862d0c4468a05069e0d2c3ed896707e65ccc09285190ac60b7489e83c110c21c34694882d14b225ca694c8ed14ba29945a089ff11ca44543b6823b23a21c946c6891e940b21842cf8973802a2652446cc431a86259c1f99733024a2d0c28c856305ba44f44ad83c1140a011447688e911ca24bc4a5890112262c045a2888d1d2a0d3c03f95530b4603fc018819912f922360c681c31a8604941f982fb06ee07dccaa9931207a475c4b980310f62302c07f861711192816183830b069a063458088ed168a2812690c6a11a1f186c4be4cf18d86475265bc651188d322617494c7262e44ba629c45f29021722619c36914ea0052601c35d14dd2fc6bc097991ff6190a5f6c825285232925eec83317b92e9643b85f52d2a0ef42e48f8f003662f4017848f1a1d2be641b8c030fd52a6e37288a10f312a4e04a8c488917122c29d85410c3d2a463538a7185c6237a502c92f038527b64f68878825323444748919119210949654105af02051c0a1810509f260c2066c129025a0332495ce4d174a337a44fc0870b91178e00686bb1999112e3ad8bec88530a1490643798b1a1acc21485e330c9083eba287bf07ea32220d9c7691a7612fa03ccc53113e0de45028c5329ca17ec25d801b0e0a127458390ed002a29c40d98a8715f22c7456d8a6d162e0b1c2bc8079089624ac6f7820f2ec25874326864908f623942698c5d0aba394a495cb1d150e0b1c5098a4d17e23f2a107c9b11bde16bc4959760836712ec6198a8314d2655456b8af5162607e403c85790c960f2c10786a925b228fc170895d03660aaa538ca9f14e22a6c5478a932ab62a649f98eff20dd2816a728c5306f22c1c69090ed002a281465b8a9b151e2a44549955b1532470467893f2940b2be458e8aeb162e470452689b1132a281265bcd2918662b5c65b8af49a5330cc5734d21802a314c2d8c70505ea1acc2d84af395e6192c56a4c538e0a0de46b84b6fa6ee00f489d489f8d661c1404d80150b631b9c37289a908d611846664379960e16c400a889f06f253944ea8f870bf61c1461b90ed003612745808aff15de29f45688b930af20b1c5b78a13149a41bc5f8c7e923de258462e851323792dbe35482f1136237bc37a847b17e217ac26984d128a60ca42ae8565088e1fa4af085af1422191c4fa951f10fd112e22583c70372284c4ae830c93bf29345278def142a5874225894c86f32c1c38285b1002a30dc87686bf093a1d547f494e509762dbc5778a7d15a2298c5708a9517264e145ca86490c9a293405189b112ba339c4ef837918a530de35990db0ef626a43728d790e8d2dbe5778ad114c62b8454a938516de355a4eac705186d227eb9c85b18e0a021444f85b1012d227e58380850e0a127444f881b10461adc851836526ae17ec05087551fd203ac5268ce70baa348244fc7050992227c1f08d810e0a37e40e789d5105a0ba4851836501a64d5c2fd955e93ab1c1426481cf113e0f844ea4d278d66436c3bd8e270dca44ec2358461007a4ddc66649d58112285a0b1c2f113aa1354818856902c6046c9234d198cce3b841ed82f104963ea465a8dd5075e34cc35d80590b91343e29284cc9a0b163c2e385c301222d249e34d01888e451267fc093189d33ee0358a1699eb021c2e34cbb905a5e7c1788fa910ee094c6668d33197533ce13d874499df05b40c14ccd8e861d1c2a984fa99773df465a4cb78796192c33b8e1a948f291c3f44cb5abde0ea2659c36f1f0921ae45d886a923b0ba448e4cb18e0a11b454680db226532be05280a3167532768b894d1137531fec5e831a980b162c2fb8bcb180a1722638c8b110a931be1b58a5898d364c457f4c6588f63d3a48dcc911836246c3664c5f9eca2c22423c371108d307e2c5814127723e3c0d88d812e9e19ba477cb1d0f422c5a173c36505cd20ae41682f1286a1634416979f22be6044bcd811b0c86498401f96451ce9150e17880b5225e4d5c4e182532bde0394b3185510e910d4e2fb8b871602317c3a78aff0ebe2bf43598a7d0bfe298c2fb8ad10bf6150c1548a9517265e7c1a98c1f1555150e2fb8ad10af22c0462f874f15fe1d7c57e86b30eca1d9c3a58b0711de17fc41582e906ca6074652979f155631949ab94c32f66075c2a186e5284a11948f78889005e047c8194c6596021ea45834c5f96022c1c3d488ef10ca290450a8b011b9e29f25c3c01515dd23be2fb80152a151eee3dd851b0c7e190c2a8803e8f7704445c343d187a2466490d41f9869a0af41fa87bb11dd06ce0d981b9069a0ddc0fc864f0ca2442447284df128a08f462e8a4b14a627d446e872f25a60fdc9ff4c5d96c2) (ReplayFast.packedGroup 6 0x192c56b49158d6a1df42778e26922322a4479974d1d7923fe00b8ebc8c5720cc1b3862a90531e1c7b347ff96ce094cc27472583aa2f4c37646c3a21e074c770461b90421adc35a889e8207094c125810d020613bc017460d807632d22ecc34906860d9c97345a58ca63ffa2d1c5f508da33047c74581904232940ce86e68ae30dec2e5846f08ce493452a45639326172a276c70903aa0c644118d152c7d13263849594897b003c017442f809230a21fcc3610e1229d21f2d4bb038e21da1e0c0bd140d0e4600f884682d3162c30290811c2205a459a4057905a0d9402b90a286ab117c2e14331a1b60cc4264877b0dca389c693851d2fb23b84b8343318b020cc2185c049235506660cc86510c9e23b20ccc86910ca0f3c3b488ec82af277451c86cb10ce06c41d996fa81ff20942e440ef86e6024c92c93dd09da17245e38a3680ff1c1c53a406d97f6376a024c107160e310ca5a83c110d2146402482710002259c16e83f30ac65ccc0c6812511da234447289ff13a201b44be905f140901b613886c30e4a1db2029d9510be5012616e80490002310c1e08869296a14644ad830b00a61afc09783e512b6358416e8967188644f408380a5122901264ad82dd07820c2c6218869025e52d428c8e9512ce168c024806d04ce44f41c881570c3603fc48989cd0cad01b602485a3025e1464468890300fd014e4ad82dd07820c2c6218869025e3a5402985a3009201b403fc34f00fd01b662183c110d252d428c810712ce0b7447f8903122623448ff8267227a2c441c883fb0c3603fa029c95b05ba0f041858c4310d204bca5a85191d2a02944be805306ae01b458692852511014e16e897d188652d4875871d12b60f041858869025e1464000810712ce014c58893a904ce44f41c880450d5a1aac46688cf1232240c4a5819925f201fa029cc43078221a409794b50a32259c16e91ff1b2e234447689191206252c2b899270c9612f2000c0a512ce256c62183c105ba52d44348f4723361464000859f00a619440778e95061623444768903129615c41ab8b0281df014c4b38c430782041c7a3919b10d252d428c865111da252c414861b125e0b7417d897d19e207dc88140538002167c62183c110d252d428c919b12b6014c0778355328d03be02983f9188652d43af83c110d2466c7a389670b49014e1bb82fb10c2310c05287db296a1d2c3af83c110d200042cf85192336256c16e8af72cfe2c3435980ef0dce06c4185812f2245000662180a50002041c56c860d128a244c9528b23085e0f0443494b512ce256c16e8fe300a60c2c2d18073097a25f40cc838c800310bc6218107296a1d7c8cd83c11e8e21a44b383f900022b747f185a580a60494ad38829031a4bac4a44053988652d43af83c110d214648cd8f4712ce0b7446888ed0b4a2464497894b12fa070c41480530bb100061fc8c43296a1d7c1e088690a32466c7a3896712b60b74952860d11da244c4a2892f105212f41838355038600042ecc18d326d12f662192a5078221a4a5a896705ba168c039897d01fe055c2ec43f998860f0443494b50a32466c7a3896712b60b7474a830b06ae04bc46888ed11d2240c4a585710b4601cc994897c83330fe41fd8199097917662b197330bb20662217cc43078202940838869296a14648cd8f4712ce256c16e861325f219446368add11a223b4474890312963f8c2178e9506160d5c2b8442f98860f044348651296a14644b382dd085e1ffa436caf525f22b5a414c3c105ba0e34ad3829923ad1ffe2d2897c894b2b5c3af8ad287cb286c9d4438b8d6661fa083c01115de00440528c43078221a4581810715fa21844ca83510782310c43486510b3e52d428c896712b60b745eb830704e223b4474894b120210bc4be869f0b4a06445c6844708da2afc41c8a2f132e0e2c2b8992700260f94811438b92ce41ec392838a885f186c2c2818d2b4d0f9621784a4820f00440838aee8717408c1c84107814a310c1e094b510d247fc28c8b030ca223a44ad83c105ba0d446b093a7176d02960528107188652d4875896707161d2c1e088690c8e0f943e5cb010b671d7c57e45a584e2597c67843e5905222d4b0c8ced0f8622a41f681750ac608d43a28fcf0aa24ee43e5438b8716310c43085a487170044052c0a5160d041e0528911014a2c1c0838c430782218417d838b296a21a47a3874b132a2bfc30286b3077e2e34372870709750efe23385b330c90e2e416810712b6310c1e082dd05f60ddc58086ff116a4b5c42b900d06962f5c0d88df30d8e2bbc53e8aff14c617dcad28d6915c215fc1c5874b10da193c885438ba5621ffa083c9730dfe2c0462183c1014a2c1c434864710c200444ca810713ae52d428c874b06ee0bec1f2882d12ce256c16e8f4723362bfc359986529aa21dc1d6818913a60d2c1b58307077e2e3403588ed08de252c6669927046a069412480ed071600bc1f6814913b20d224e9c8770d66275c00889d31a663334764846f0682067437549d3846a0694730838a92e70294583882d12b6310c1e0885b1d1a0d2c58094b517ae3d1c3a581b121ce2bfa446c48514f5176601880fe8b4b265471040a592ce310c16e83f31a865ccc4b989d3014a00543508d0f159d029616e8c431a862d0c4b383f313a65ccc0928519227a02943099122814b)) (q (ReplayFast.packedGroup 6 0x19cc23c8fe884b7015441686730e962c043a7875f15fe2bf435986e70dca096c359882d05ce19cc7f488a71c4e1f3489d42e786f2005212dc25b1fd222ac45384070f9a345212dc82d002a163412d8cd2852f20b46e14055905a19cc02a82970e161bfc17383399156229c20387c91a290b9e57e86a1105a19cc7f48b07002a167c2f88aff0da20b9c19c45f180ca16344c3915d2b7e1de4125972d04b61d14c41953b1d690a5e570882d10c219cc58082971fd2446400a886b0e0e163455f8a7d13ce2bfc669811304b50a5e339847880ab19cc02a8aab15c219cc0088aef0afe31e414b85f1152a455c58088df14722adc6344c798ce61aa46cc42978be22c04570801115de19e42bf83bb0ce631e45689553147e37bc48f82e505c62adc8788aff32162ecc37a8297249d31e6570867318f2366655b8afe98f30eec4168f470e9e1e8451f96591bde29f463c98ba8be3004457783bb15c219cc3ed8ced0e161c3437f8aff157e29f457e8d7b1b32310c11685f10592298a25cc8251042392c242879f19521d0c0f184b8987f30fc55f4e2b81e612542ab87408927124c78540bb8cca3b8432e95e12b9202ea30dc46d0c36393a714c6651dc2197412485e29c4320842e34e11a74a2c02703c70f0ad61352420c3672f720d12047c01906da023c42048ed91da254a13fc90711e908c60058058845f08bc13f823099370f34a3b8a3a940b22c464d8a051bed380681487172019375643d8ef511c11ffe35d87fe957b22d41bb8c2d157936fe3af82c7261d28f61d983d71cce3c0a48ec601105a0bc47d4858b0dbe457c248850f2f661a6c01c84011b7d1ebe3d78b3887231814813891d07210d4e1a99844940f4ee45e58a07124e28f4bfa4cb38b1617dc9dc8f8f0cdd0426416870706de07546598dd5003a0374a5c969d064258fc80186e905121194084879883931acc416870702261b9c37281c908ce4c243e84df9905a53942ff8b41003e05a44bc4df5ac5213426efc9a92a29376e359809b197537560ea870706de08bc11982a726f636026e8c26302aa1d4403c4dc9ab362ce255ec82d15565fac55e88a6985b100c6168e8302e636fe0b794fa9b5b33b46d64dbd8aa21a5a6d6c8a3105a229c52a9012964f41745934d9d8ee61c0c3a08547100d123624693089b1b00f401c869699634c4c3a24239847208dc0d146418ce619047f44a0f9426283c6f78c0b050d2956bba8cb085e70bcc52a4d8b86ca4a2a66eccdd18a1362643b882d0bee05145a08d830d6a119c71a81409b07275cbd993569af362f4069955e89a311b426884d50a92501c928956480ab01547f44d77905a0bac12987d099ff554444d889d0ab533ce302837119fd33c667884e299ab33ccab74cb1abb210324ffc8ed13fe1dc2424c74d1091036e2368b7d22ca1c1492885cd1982036a562cae719aa2b123a8c07502aa2a5c658801a828b05142338bfc8b6f20b43a888b102aa3454a7885b6828b162c5fe814515411b0e38486670d8535d638489250b461b0e62486c29ad321dc2e54d678f522d6a111c22310ed126634884989abf162cc9f4d578d6a5ee44e14d41807a1f247184a23805a288a69dc1c7308534be1748c009a530db4b4b44b7880612dc6514d27b17a171a67fc09319fe4a2c43b4d21ae424b5268ac82d0d2e00fcc259012996332c454b4d0f81260db4ad7981a9a1b20941f24cf192fe2ce2674c09306da07543584347921a20641a3856c896711bc25940db81b6006a627c58b01260d8c2fc8c4e94eb1c0c1b08a7499cb2084b038876997b0754384910e970f1acc71386ea839b0734375453b8e02443a285c239047632ba148c6030b99099635d874683fb60bc4188b8106920d840fa419383261aa43d491f9110e29345258def13ea1bd429d8fbe8327327c6e297dd0522502c0af88f517f22ce43d48fbf281a099451f8a411bde320450a8d9310721f8c0c981fd03d5099643388650262099428588c685231aa43d48291149e46c48db8299170e650a148c7a9142a2e443f182911b252fc6bcd8bf0993b1ad435b949497f73304a704b2385e22c8c01f482983aa0d8441493ce89671e1c37640e38b1a634c259962680cb2fec032858d01c613e435c91512b62092cac2828925192fee032800d022200e41788b23880241920bad0eb10c9019608880652dea4c242009236820b2c8c5fa8b1080cb0194984858d02ea05cc93a810522a101962c69309007601940ba927522a213f401581110762166c0d28f630b1a0444b5485cb02e605d45fd8315067d2fee2c681112d52170c2e5817302ea531406f833e97a72c846bd8b0c820b04441d5923709e23534082802e979f179c0fd859a978f1ad435b9882976f0d141a181e319792e3612998588eb71d743ad88e4970f65ec50847bb8b1a1eea59ad20528922392593d0570e0e1f72357c81b0a521aba57bcb0b02aa2c3a57ac6a127c52b3e67486770c96222c6d8889116c223ec4d08acf19ca45c464e89bb0a7f113429f4acf8d4219dc32584870366138c6b3861f0ed62544521923c94f72c349fd8b1494c34f4428f85e2823b05b408e4a55868a2c9c1a04a3797b2627c20580be940b180438b49d990ae21642fd871689971c3c26549d38e92154468649d1a1d6385a4b9d63f12e52736b1a802e92e7525418d492f95ea) (q (ReplayFast.packedGroup 6 0x65c7f4815714fa015445a8b01058e034c19c986f082d034e3598fe9105a19cc1f69651115e026c3e7803f305e627c069819d1c8e362c2dc93ba8243013c5778ae10cea19e40cb86bf05ea1c746f789b102ae29f402a8fe9116a2c04163888310c22a541e5834d0dba350c5208a39148a28544b288dd1b9e107c78287670eca1fa48ca812103ce3c9c1f786fb1556376c8048ad0824323d447888eb006e2324472896d12960b84090992707f9065e570804f1fd20bd4339882d02ae29f402a88b516022bf43af8aef06de21945208a151b9e1e7c45783ed058e1f9c52288dd1472259438e867906f206ec01083cf083604847638aab071e0e3414d8197094f251c59c437982ae29f402a804f1fd222d45808afd0ebe0dbc4328a41142a3a1c4f0941c8377013c577867900aa3fa445a8b0115fa1d7c0ab8a7d06de21945208a151d0e0b1c3f38dcf06f22b44a5385611346269447888c705360f340dd827486f3013c7f48673105a055c53e8055116a2c0457e875f06de21945208a151b9e1e7c45783ed1d0e0b1c3f38445152a27842cf8379231a36fc24e8359003e211c531436f82ae29f402780551fd222d45808afd088a2a5441686730c8e542c1b7879f115e0fb41bc8dbf06960d64531809314b2211c302871708b7130c2e64379809e0ce47f4436f809e055c53e80551fd222d45808445152a0b1c19c8e1c85eb01540278fe9116a2c0457f8055009e3fa445a90f102ae29f43a782f526222a5217ac15714fa013c57f874f058e01547f488b521e20ce47814157809e2bbc02a8fe9116a20b40ab8afd0e0e2b842bf8b0105ea2a541b781d506f22bfc354845b136237bc48f8f8905b62afc18e89c500d6542c034445b8e9e27dc51f884a85eb01540278fe9116a2bbc5708b010cea19e40ab8afd05ea25a451f8c691666466c6a18ad10c2e193c32881c911ca2aac47883ef2e650bd64d883cb05f601540278fe9116a2bbc5708b010afe055c57e8707105a0da45a082f521e22bfc63486a9176628e446f823505b6455c201921707620d0c1dfc13917050bd635982f50dca111c1df950b1b962b421bcc6b305ea1b9a0abc1f7009e2bbc02a8fe9116a1a840ab8b01152a1d7c5a283cb147e290410b89e1142a31cca0c81b715c237bc2bf8679123e232c170924f0df1055e02780551fd222d40ab81b10672447c580433987660eec50b8aab0806328c6128c5082af013c57780551fd222d43398ae10afe19e433a8b010ebe0bec35081f705d23604c2181570766050c46f8867042e28fc52088f513c228544968c7316da218412f94412b820fa2157c8c3125102960398b58809f013c55580a5055e2bfc0089103057b00542c6882d2c790abe0088b07009e2aac1f983bb105a005435487b3212229345258def188601246bd8a9515fa0d944e2988e814b00541b4805510c2004445d870d160e013c55583f3077620b4339858d296649e400e82af057a457c19c88230d661ae4c2d80a5152a3e6c96398bd07d24db2052c70d296600745558011160e0bec052845b14961de4168888904661e7c9bb8d652a761d1219cc82d22be2aac0088b070ce6209cc3282e90b3213e454a80ed1f9a1e7c85242bd8e1a00445838aff2122292c62180491af62a546198afc809f0044583805510c222ec4168673002a01942c682bd15fe0bc4bcf804f0fe631bc19c8379244e0da48dc81a90686154c1f686450c7a5b4cbcd864714721ad46a48afc86f319cc416805510c2004445d8015057a013c3f98c6f06721634bcf8a7d0036129c4e14339802a163403293512abe19142a9885c809f00542c6979f105a0154430801111760af4032833906f2213442787fb009e1bfc2e489c305923e4a1bcc05510c2004445d882d002a0af419c8a7d18de006c1bc84a790a20d9454a85f109a2129a2f8ca9514fa21ac57f4379905a0054637805510c2004445d8b07057a0ce42c6979f10b60de40d482f286f30bc42c6867306f234ac32296f50c8e147c2de9237065a0fb454a8d432da628e21bcc2f126a24d5a19cc0150b1a5e7c1788aff00ca0044583882d0ce61c341b494b324f246e400e833926a2489c1a181a907da0e641d2979b2da62f1ca2e8a392b3a2bf219cc58d0c8a5bd42a38d64857b16340328673130e56fc8ae877904965cb412dc7452f3613dc08d803e80ab20b4339805504b60af457f8ced1fd20ce4555801510aa18042f84339857a2bfc12d80550ce633b46fb956685cf20b419c42bd85ce29f438e8055105a37dc1bc88550c022a5415e886b90d6129a453c6b52f36601a435c011160e2afc2c6882d0ce62b848818aab05e2209c2f386b52f361214b7a91e529b5129e57e90eb24890af602a8df70ce63fa423c985f15560de4173825b014a20b442a8601157e29f48138a6300262b844f4897515de3fa46fb84bb0fb621ac1f68417057a129a435cabf1eaa2b821bcc0551bee19cc00a8fe92a1611e4ca48a3f12ba403436342e79d8a096e02a882d04b63b0c53e425b84b601546fb8b012ebe2a5212dcaff05ce20b4339825b160e22ac45387cf14a9096e1738aab04b64274a9640c981920de2173c055105a19cc1738011002a2c1c580858d10aa21ac57f898722ba60442dd90cf2ded21ae1738011002a20b442a8601157e2b8458088612232279c6a98a7c85cf) (ReplayFast.packedGroup 6 0x2bbca858579166628fc4d8895d0b5e0aac22381b1037a494c57e87fd0dd904b60968b07116a167c00a8aef15c20424385882d16fe215c531836505ce2a548ab8732825b0424385836f110604b43688ae10b3e0054a858aef212a008c5318a1f165a2aac54a82eb06ca06cc567932d2ea22bf41f686b30ee633dc3f641b3949a292c6738de10dde45c2096c59f002a04248c18a630b3e542c577802315c22cb470d9385152a0ecc52689b119f601a2084c59f02122a540968b93002a167c3f88aee825b04240968b01036622d485f859f021204b458081b304060044a858abf06a62bf2101c8b5105a17fc46d8978836703042cf882d10c22c1c0d985ff14e625e20d9c109025a2a542cf8ae10046425400a83cb0b3e2bbca8587f1225a2f0470d807307ee0fd44dd90f51d2e4ce2084c1b30b3e00545778109160243640d9859f002a2bbc0848b010dfe15e4a858abf160e11d453183650406306c621896b1bc2511497a85a910ca512443489410d5a01bc139812884070d94174859f002a2bbc2548a631c5e2afc416890b127a292c8f78b610dba29f49ab80a1143a004c037835904051b761b282e9105a33dc0ea90ef198e31aa101c365105a07dc02b8d830362108483b8202895320b43058cc488eb167c00a950b15de03049f686dd008e26ea0d9c2fb0b3e0054577950b021212a45838afd157e1a840d985790b3e08b44fe8d351d2611d44d689b10ed6063c6058a3f23de2d84a248b353206083c47844a9957e2bf41a98b010af2167c11688b51a5a29f45aa8a6313fa004c1ac8d35136618ec3b4876b132e009c254435395c2008c6f3412d952a0d4c57e8b45147e27840964353952a167c00a8aef06a62ccc51f8ce71bf21b7601195ac825b2afc7388afc8213192c2cf810915fa08b4a86410986a60dc43ed88610c962afc0848a7d0dba2b84011864b0af2352c90589bb1886378443486ad079a04b236ec37127da30bc51f886913220ecc17598fb0632073c6fe43538dba2c1c3258579157e1de473f835315f91b76309859f0dba2a543ce87e7965a298a3cec86111061f6c88c8df90d391b7643088830fb622ec36e8b550d391b763258579157e39fc57e83530d3904b62bc8c1b188625aca2285a910d238cc224812d11d22394464899b167d1a7655f8b3715c10d4e53188610fb60d4c53e86dd0e0e0da472d43538b3e005457781f7157e298c43087db165a2a5434e83528ef300442cf950b0ef2008c19c88691e8a56b236ec01115de15e42cf950b157e39fc57e88610fb61e7458181090db91e7657785790b3e542c73f8afd106e33f469c8a29088e2bfc6a38c430d663a2c54a477994c60044577859f0dbb2cb454a469d905a07dc53180112a160d9404e94c3299206c44c88ceb19bd19d63638a7d2686257a09ec13d030d08de4f988df0e4e1ca417184df09b608da11dc4df09b608ec11bc23716ad181e35089e91422292c5b89745110e19f44788dcf058e268c7d3453f9376339c60d8a4d1b9614fc2d545f1821a0eaa2cccb6111222ce2261c1ef171910d656d89951d71096e7af824b04b5106e0b8869c87fb20b43008f0e87831b6441340db8c02036a1bccf1926ad0dbe4168607250d0b9e61682e6863b004417493c306de360418e82f50286100ca648c5103ea2e0c6a6436fa7862084948834d313e226c3a487430a421e721a6c19d03e90bd641082e90022360418e81432e9e613c1f493c90f9a09eca65874685db100cbe6429b8b1617dc008882d0e965d2c14d87cd0f9e00fc75e83c12c4e4ee40a0914b2812288c7d6986d2ae50a6eba5874b0022281c14d858b0bee20b4294851f028217243a08fad0d7262f214dccb327d2249a0ddd77d2049065e5908b1516361aa43d08bb282af363445788ad105a22fa090c6b50b2a20bcc3641158d6a10d437240d385da50a204dc823114d008e02a804f1fd222d40ab8a7d1602008c51f809b15fa11143af81151529026e069804f15de026c4308ae10cea19e4a8586510c9e008c51f897702ae29f402a8fe9116a2c041638a9507960d34634919b1686105c35988e50e9623c41f78cbb1555034e0278023147e3fa406981158672219a069c15714fa013c04d8ae12a1633cc531835915de19d433c86510c9e008c4bb80551fd222d458082c70e9e1d9c4318aff11ca105c35988f107da0fbc55582e91aee337204dc04f1fd2008c51f8d43152a0ce4434402380aa013c7f488b51602055c53e882d0ce6034c3cf88af07da026c36e8a95067201540278fe9116a2c040ab8a7d15de19cc41680d30f3e22bc1f6809b0dba2a540cb8ae10cea19e43d688f11242308c4d882c7037604540118c4112ea1eac20d8a63024e33cc034411583760b1c46381210eca04520ddc2c700421d9c08a81208137013c7f482f5032e1acc0ab86730136034c3cf8743046a20b445783ed15de2b8433a867900aa22d458087ad11e224846118a7d058e542c30b864f0ca2231c1e6812112ea310c4b3919b071e2a546bb8aaa8243105c20d83590301034e570804f1fd2055c17a819701362bbc33a86790d6637bc53e8055116a2c0416380d32a16193c3288aa9157e121437d81e711e223941e68bb481a704845708197009e37bc673815714fa20b4069834b06b2298c1748e0919e62afc72397d726ad034e090804f05ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ba118c15505e22c1c30980851dea2ecc7f48bb5149a292c6f789f515fe08c4b8791bb088e2ea2118cbb31fd221cc0aa8ef521e20bc4583860520725c3c394951f237608d42008447075e17346778230976b184c7f48c59160d2ece2c593b928a24fa42319388971318045c485cc9753293c50a90f10fc60aec5268def13c22c1c00e8b9906d240e45c4970f0d96172c0d894bd10ed2e6652689e105992e364588478971320b4a6294810d7a1f425a3c9930ae10426084888686ab3b841aa493d927a2d1a2a9c7470e86154c65a4b7f86a24a5a5b9d291242d1b8e174834529264d5a2b8c5cb0ae211bc371970696db5f341758efb0ee625b43a0807118ed2d663b986b30e86393c3a0953b2d492d5e35d949a897b493c17084bc88471a841a895b50b6206fc1708885280223142118caa969707dc1ba978281530f246b795a501512d1601d990e968317cc0f19838866b0ba4926859106692cfe2ba92f70ea92cd62fa917a8ac720841bd846f0ac50de635b881b193a5ee41b183789667045caa880b50d220392596c12132a11b1640986c5135d2cae175883106c6100c2c88ca317060d0a42dc8e924ce240442d4acf92362a44226969e926f024cbd148cf90fe0ecc8ec47338d6a2d2a0e1c3511186233c49488e5126e070c1e48732956f3634cb34a59916e21c452c4aa990fe2966665824b1dc129564548ba316e510163e188b30eea36ac20288a92bc20f7440d8ba31fa129161388a2912b6289c85988e513fe1a840db905f11bd28f617088c8943b180c1aa40538d761ae439f85510a9e014c69f4a118c8e170c4ca4a07994a094c69949f7a42e3b1c1288ebc8177199c05d49e7969221ccaf449c78272060a4e2c7a9102a0b7c17089611367120c37a49a591ea0b94464498788aa4bfa4bbc15b02be42e23fdca27181628bc5c887fa92df61dc4d7496da79a11bc37581cf062e35a23fdc7a915be12149ec435590ee0d543fd45998e1216624b4c087317a0dd24b2c87706aa1fc24afd3031195255e1b18c6128ea4bea49ecd05010d160e1788cb5077f0efc1d844bd8b0625f2081d603199901c6128824b020600fc2758071097900060008c28925b1da4463492790ee312c3f8490b80d61bac22389ae91c7356c18c48db8d422dc44cc408f8c06023c68748ad8e1207543158b6291571c243598b2a914f0ea41d883dd170521ae17882b1056a046c1d483bf0691218e1df83a88f1b100c41882f10f9237fc471816f0f1921765138ce3145e285487a94191dbe48ca42dc5ad31ca01f242ac83b144e319c4e0894c90970bdcc3447ffa06210a41d742278ce63fa4ad8822687471d1c3a195d90aa64f5a197c6b7065d065e1d181968ff721dc2e185c708d2022c01747f190ee349a3f6c03712dd08de4be82e5046d0186a6a882f115e1d0c1d0858b0e861d04bfe81ab2296119c03085f28fcf1a84654829f11951f7e22a844d192224e4b6180a48fa71c34a59461b8c06186a3ced0632a8110162038405007e1f243ba87d3173215443ce87448fa71dd440d87430f3b0e5c43d478dacc250dc1a44779905e1e347554733907228cc46e8a2f172228a44ad830524360b7c79381eb0ded1bbe3ef8c2302a3105c0a8841e8dbb0f3ccb0468d86be42c2315cc9d2d3917fe0ea8d5b296d17f63e78ebc83b31adc41189a903b22f1c51145e38b9601ac4e344db89b6192430f45d18bfa18ac65245b1a80a4bc4a4245af802a20b4164860506d6217a284cc5b0b8e14242e4459983a6443a284c5290cde04ec5c444a990c20bec4168a7322050a1e4f48a4b050d096e17880650b1a20b48ae95bf10563ea4688825b2b6111d6237846708da162c008882d02261acc4138e2b0d19098613088e4870f094c7948f7d0bc50d4e5f48f4e86732f2c84091db19150be60be83f717510bd61e58a3f149a350c43382e70ca21d6a173cb6123de23c213ad49305e5085e33b86a117aa338c4ab926d2e8a58bca16861f090e33c2101c95723b904b63e98d8282131ef42cc4045808a048c07e40f1994a334a034c0f1021204b42cf806900f2218417c406980d22a5407881090b3e20b40088aef040642dc3f3420380d22a5408480f1025a2c0453e81b32ebe2bfa0d9c0110b6101a607881090e0a04b44308d710b3e042407883651f0e4254011882d0e0a331468f812d1c12298c35f8b01093a0044577950b06724be451f8a41147229144d8895711ba372c034861f0c421094284806b008a048c22c8d031e3226144c581b114fa244c01382c706b21d9c9f78275083e05441c380fc81e304b458081090b3e20b44308afd0ebe06cc3888a7d002a4464a8580f106ca0ce416388651c3a28fc3cf8fa113c25eec63988210362360417a83d7147a1ffc73994c881e3167c00a8aef15fa542c07841b3825a2bf42cf8861002a44645778579025a2c04350859f2a161d7c084882d01e20d94662836f1e42347c53188651a7a008c19c8a3f089a247c10b89e119ce31cc5f190b9031e32ba078c12d16021d7c0848a9501e248d42fd8a9513c2380c78d8a7c81e315e40968b010d421d7c0118b450796546c69e82ff147e28e410b82df05c211344f48a1113c2255c46485d10ede188407888f4825b167c00a8109025a17ec3858e8d10c220b45398a7d1e420d9454a836b1726298cb1488550b3e) (ReplayFast.packedGroup 6 0x26d44474303905a0054181845d87fe21aa181c05101ee0dbc00d809f0f3e20b400a8353010a07d418183ed0802100c772803f160e3fa42a6888f099e29342238b2e86070bc4416830306910d4e2ce915e86070054416886b00a203dc1b7801b013e05541789351114e35341d5873b060657844138063240210dc22e92512bb2214423c42a986a64cb207bc015013e014457780f70d760aa4458884f160e270c181843d81420fb45c642a981ee1ae435d882102aa06840288717010a0054178882d1c0227b47c182a932a213041d583dd08791306050801515de20b41f6840306522c1c42c8c191a3d10f64f680150cd62d24416805101ee208435d86b9010a06840aa8e011f060aa40508647013e1d5457782f1114e1cec52a8b071fd22bf45688ae10a7e1752154c9ed05e260c409d8b491eba19ac1cc839f17460d243a2886b03e903de0aa8051002a027c3aa8aef05e220b4413859d05524d5c42789ed0c8e10f41f6840107fe100c01f8b071fd25d4c5268a4b149e294c673896b142a18845708f4f090e03dc580443d85e20d2497381f5169209449c642a9802a027c2ce81550342014438b8063087a10dc154830306d6214cb14884f2abe13344f6803b2a0d0aa600a809f0b3a018c0d0815500a210041548e012abd0c0e028801505e2229c240825103e90aa600a8aef11622c1c04f8fe90b3a018c21081550342014438b849d0e3a1d5404282f107da10041ff9753007e29345258a4f14a62c04298896b142a1ea40f48a7d01ee188431391590c9a2b8457e84e316b6266c3b040f794fa1ea429883ed0e3a03b41518235072e03dc30f864715c221fc3a58b5a854734cc5b483ae81ef37bc53e82c7232a373c28684e3134225fc00380f71672079c15141e994ee2a3c5698acd037a32620d0c09f010a014400a82f1105a38145938c3719a61acc3bd884f25ce0d140318441086e2ef204fc08500a2005404f8df903d230dc38281a083d3017c04f8df9010a05540288015105a2c1c6e882a928a2179c34f86b52f66360ca2c88512bba191c5688aef160215e425d8a9514fa2afc5318b93002616ac0f489ad02fa302c5ea89c511bd027e042815500a20b5404f85fb010a05540288015105a0c0c260945122ba1ae428797b30dbe1244263803908020434a7d44c7807e1a6c45888a2898305544168a07194a094c5ab95ef14c221ac40887d686071e0c5b481e106062084652859504a6212c79495ef242e0cdc24885eb1f6a274a181cb6916920bc4a28915d0d721cd400783ae813f055402884c1013e1c5c18142d5a1e22e2204fc08505525144028882d12f2005417888d722ba1ae416a88512f6621ec72083dd1746027cc188399073e32c41a44303810a0aa4a288155002a0bc418184c710e2423c6ea88e10e6a48ea263c4c113da214446b44c182aa43c4028808517110c0ea28815500a20054178882d10ae21cc4e182d51dea2e0c1d7851b2ce10b568ae80ad8d72360a028c015105a0da48a084db02aa0214181881100a227b45cc884d015a098c788917f003a035cc66887f00522eaca2d40d787b64deca2d40ad89b621841818015102201444f68b99109a0bc441680ad01ae0b546698e0513ca1acc78e806285ab136c41680ad259e035c9a880a106060054408805113da2e64426808502aa45041b48aef05e22ea41f68dc71eb60eac16a945b2bc22da426084c70aca412401f84ef016d2ea65838b8d98322b8206bc4db105a0c0c408801500a227b45cc884d160e05541b482f11b820d0c0f183ed2ea629346f780d715fa329c580456590fe0f6caf0937b28b6159427584c12091035e43080d6815b136c1818811002a3fa402889ed17322134583808502aa20b48a0836905e2182c0568b8c81af279435996ab0dc902b643082f101ae594c0f783371eb60b54a2d89e501592e6626d8303102200540288b0702aa2bbc78d88d70d3a2c025c6c369105a0d0c1f69753136b293467395ac91af021441682a928a2457435c97b3329a1b7a408c8b113da017a26dcb05048b01a4568405195de2c1c04280510d7e098c7f4875502aa3164525896b149a339c4d8882d16022a5457f8ad10d3a2b8450d84db093a4b3c8b889b505be6484243901a80a30554878808506d207dc5778b0716022bf454a8aff15a21d340288fe90cfa3c44122822d157e20444ee8e9d136a0b7c6058961090501462bc8155160236c446b91bb17ce29345278a5300a226d44f08def142a23741344b8996022bf454a8aff2d1229f2578c82d001a163c3e884390b862bc42e547e1812e017c7f48155160e1f8462c8a4b13ea25ac52689e10d2a19b487882f1010a20b432388750cce199405d87d10d7a10fc2218b890a362c8c2ad85730c023c6c1668b0097132bbc076800b0c4218342bf823515ce2b945dd8ae28fc3025c178882d0fc23b8433380bb07b61f4443d86bd04fa0ebc306800a8fc3025c02f8fe902aa2c1c62c902705e2021443c916f0e963bd45c48ba90fdd017e0aa882d1162017a19cc647171a2c1c30983390fde3fa43d48887149a15766f78c3e867320b41788fa90b164ee48ae8aa084630554580861302aa0214118887f07ba157419c8bb48abb21fcaf0815521e22c1c0428a4d1496293c5cc8def13ea285403a8aff0fc23fa42ae90392e1e1c9c8dd84d7088e)) (q (ReplayFast.packedGroup 6 0x22dc042864710ea3b841258f5b075e0fb40769753149625ac310857f15c1021602880f3160a20b4178809f01b6044c2fb81dd1f52039c3e88877010a633443f808b0db2172a042c051022617dc0798b05013e036c073882d05e207747d48497116e21344288605003a1a5443b8b072bc202149ab80a126a202dcbd581a1023600fc2e5879f09d6148c2ad4085810a0554416914101ad0776028882d05e21f4404281550d7a1f8457883dd1e95044e06d80f3160a014441682f1013e1f4443b811300ea077435e87e12d010776028882d02260da442c80f3160a027c06d80e705e21f4458381dd0cca21c49f48d1883bb014441682f11f52450407387d10d3e21dc0aa85c70b86022cbd598cd0606489c1f6839703c65d4c7e78a4d0f3e27aa089c0f3160a027c06d80e700a221dc0428155160e0bc441681dd0e2e31bc0f48fa90226235c77085c70b8640c404597ab0236633418183ed072e5d4c7e78a4d0f3e15720f4c051105a0bc43e88877010a1af421c81410fc2170a073c051105a0bc43e88877010a055493c860103ba0d5401481130d7a2bc462980e70fc1044e1ed878304960a2c69082d681b703cc5828051010a036c3a88b7d0c021c146fa40db80a2027c06d8df91b11036e0798b0500a220b4178809f02aa21dc66990f1160e3fa40f4409f81e62c140aa805105e220b405d8113173645f42c580db0462094c2be809f197d08c6582815521e2055458381e998b229346f781e195fe2b8435498ba8227044c02882f101e62c1405d815515de2c1c41681e100ea49e41b48fe90d2a0d0417981e92bde409c5808a4d149637bc4b5823122be094c19c85751c1a0a8a118cb0502aa2c1c02890f104622124b8741e18226014417880f3160a02ec042815505aa0a1c96492b303c10a1e35d884a83d35d4462c411381e62c140aa8aef160e0144178882d03c606a40d281ef104e15d48be858b022607a4ba883a31496293c3a58b6912d628547948ce1066e0c9c076862709ae1d243cf8bb731ae2bda0f4cb0502aa2c1cb7696f3189a2d72089c0f300a20bc44168b050352209c2c58695034a067405d800d02aa577408980db2bca19b424b88730f1e32d42b985010ab5044e02882f1105a044c35987d104a60e8a07bc58b05e23ea48ae97b281e7218407b911901ee2c1c02880f303d201e681c90eb15fa01e457f41e9a1d6218441681e9149a292c6f78c430da230fc82683650f2107a60118b0702c71b4444340f381ee218402882f1105a3ea40f4828719761aec0798f7d02c611a48c8852315421a5424b82f907520eac1289951060720b4b9e42f988020ffc181416381e601440f48861050e32ec35d8821105a0bc47d4816305f2227c2e185090282149428f840107fe1a5424b830285f321840f4816301e63df4028828719761aec410882d05e23ea407b85f70c0a1a5424b801d068e172c8188c5b02360ebc200803f0e7e1cec17c434780a218142fb802d105a0bc47d485250a3e16f41a3983106a60da4429885112190d4e178882d26ae0d0c762870d28b60e943fc8744868f4d4405b811b060756fcb8040f380a207a4430828719761aec410882d05e23ea45838aef060603cc0b18f91068e181400e83530b9619bc09d8147306210f41d5435380a220b41788fa901165eac017935704960b4438687ff04650d1e0288f91105a0bc47d4836910a6214440c83470502288c12583af00b2172a0b1c051105a1e44300870b06d658a40b140f380a207a443082871976208441682f11f5203dc23987f50f2249e43008c6f2c52142420083ff2b7e00fc2b484d3101603cc27482d28607014441682f11f52218448e8aa119650a1e07b81e900a220b41788fa910c21d2c3bb8f5f209a28e46058287123a4e24659428780a220b41788fa9160e008cba8888b0fa2003c1f68735076107a607b886100a220b41b28791050e07a43bb93cd0f110a1e028882d05e23ea441086bb164a5eec60286d70d2a125c9e68287016e46e4adf84eb05f3159c2ad428785e231440fcc399306107a602882f1105a209c6bb8d332bde160c62840f790c20144178882d03d2044c3598cbb0fa203dc0e78df283d3218402881e91176354c5838aef16022bfc53e874f181e359c5078ae083d321845838aef00a220b437f8c6f03d21b4457f8abf03f217dc0118a4915c107e63548b0714c62afc430882d198a29cc25d8a9514fa0f2c0fc82f905ea25746f795a5232a26ca0f4c6ff08da2df4300962909a243042b58cb283bf2a546f58afc83432bbc5ca8ae081ef0144178882d022635dc3e883a30af5027e22e87d680f3077c143405189b6014400a8aef02aa021404f80f721e21fbc02f8b070d3a01e45c440f7802a027c042815500a22bbc0d080f706060d4c1b781e9103e2c1c580849d15fa2a545688a7d213a2e4c49c860683d30144042849d002a05541f68403160e3fa44458a4d149626c46f7909d160207a453e919515fa2a543ef992086a7055400a8aef06a60fb420184c1160e2b8415487a92dd50d4e0aa8051010a0054178881f160e3fa484e8aef15c220b45ca8887014229341a1834919ce0dac0f19527189a5272181c82d002a027c1a980f702aa0144178879f08ba07d418184c106921204453836b0e76182c4138c7100c65764aaf44c1802a0fb42018b071fd2) (q (ReplayFast.packedGroup 6 0x5164168c6f0c0a013c42380931286007c50b958f08b5044e034902715a1043e531815511622c0408989bb13d2043c41692812e864b3cad68c3f028319cc14b411391622b844168c911836043c9409743259e2b44116822515f9043e458815515c20044577857f009e2aac416902906d6409c7008abf0fba12148788aff03c2367c87b89ef152a0b6c4a78e470786175a079cae1090a0044577857f152a013c8ab8aab105a2c14034804921ee2b444ba89bb15fe176c05080f307ce2bf435092652dc903ce0278aab105a29f481e836b075a0fb48034055809e2aac0088aef15c229f455f9157152a15fc242901715fa015458080f30ce6008c58288b11b5a43dc57f40f3890a0044577857f009e2aac2e9938713762bfc0248b0511622c9a02ac01115de15fc0278aab02aa22d458280550092527a077c0791602027e00f80f302d203bc458809f152903ce0088079009e20b44bc84db116237b487880f30e9619d2079c04f1371027e0278aab160a17dc0a0844700f203cc23a809e81e7013c55590f12d9e06ea077c0791876421c0a2871681c70d9441688b1187621646fb89d90dc61774721407982aa2c1412280790dfe013c55585f7100a2a3406dc365220501e60aa8b0500d22b440aa80db01c630ec45a8b070b162c149e1807881c70d9406dca95009e2aac06d8c3b116a440a06dc04f15562ff4223809f94fa305c57e409b833e1a3a04cc3e501dd0216253823c80cb14b404c405f8e822cc42778f8f005d014627d913b0a3e172a027c82d05e2014402f80110b1a013c4158cd30cba096c88c404f80be025c5828065010a0d94875804f03bd019604f808506ca017c04b8b0505e20144416858d104e004458380650d6e1ad40a2979b01360fb41ff96d3007e2a5451c934924c1026e35a86b72f3641946c6809a813f0214b14836b06ca017c04b82f100a220b42c688270c02210c0148c53013e1adc8bd87052f36316c26883ff01c5027e028805f0c02210c014808506d60d942c6809f298a172407980db0e16109a079c05f012e2c14008808500a20dac04f82f1105a163441381ad03522c1c1d8834900f24d4206dc05f012e2c14008808500a20d941b58601108600a404f94c505e220b42c688271c42191c0ba8a39181658a458383ed2bde0ca47f285ed0046222a04fc08506ca0dac028860100be1634421802918a6503a042c05f012e014441680110f22013c178805f00a220b42c68827010a17dc61e8c3b2a924ee42e48f8f2b62027c06d843f281215546c1869921c65eb4a6240db80a2017c03293932c4e0ffcc4e409f8d6e355c6c4408580a2017c178882d0b1a209c02780850d6e1ad44e1885f2f56027c42b80db0b762fc206dc05f05e20144416858d104e1adc35a979b009e025c00885cb0cb6197cad8832d11761e5475b84af03b1027e35a86b713865eac0088097160a008c34f8b070b1a1bfc84990f118b2172c57f8a4d0c8e3d046f78ac4810b013c02f8097160a0bc4028882d0b1a209c03289c3010a0fb424081a90d7a557c63782c90d31021602f8097160a004457e802321d60bc4028882d0b1a209c34f8b072da637344ee8a3907661b2c36481750362111c3238d810b9659cc81887ba809f017c04b8b0500222c1c02882f1105a49e41b4808507da027c6378c3d10ae007402788bb2da628e406d86472b622b84a0a82d118c608cc6a481d3021e2b0206dc08507da014493c882d06d2017c04f8c3d00222c1c1788065237231bc00e80db2da627742c68827244e06a404b8b05009e14c434f86130b3e4984085979b07321ad457890eb296e06c407986cb15c6043e4468b0881e757fc5608ac317c2229436740db866e4d441179758813f1c1c3868698810b20b48a0836900be025c58282f100a2163441380651b8e0d0c832979b0d6a10fc18893930b5e4d4202fc2f1105a0214201809f06d24504798834300be41945c180b7805204e41c4405f80be2c140428abd105a100c178809f06d20d0c05080511e6221dc93c8fa9039203dcca897b9016e5eac01183b119460074314897107663da406d85cb0b8e111c426823303622c0457e875f021d036e1d98aef0c8e21a451f8ce7017f3fcc570405f810a017c028409f810a014404f805f916222dc02f409f817e027c042840305e220b451180db028e039cc4f8c5117063caa06dc40305e2485c651813b170639cc1a440bf813e021455e840300a20bc441680bb144602fc06d80e719461b5409d818281cf051c1f540db810a100c178989f01ae314205fcf290d76094c5e6409f810a100c1788811017e027c1768f291a9a094c31481392d6e31449098386813f0144042882d05e202fc7d48811080621dc3e8809f19a65eec62d85091796172c30083ad27d207d47be84b6817f02144088abd08060144178882d017e1f4406d80e72f6610e49dc40e790ee039cca89351087259ca073c3b1246e4194771815681b70214028882d05e21f4443b8811080631441a1836b18b614245e585cb10a210e423c88a90b3637fa05fc085157a100c178882d017e0d2410a81a729f604e436a8182817f02144088abd0806014417880d72992627c1b58c5b01b62f2c05f40dbad4605cc76340d7834a0efc0d3409f90ee181467a408581b6027c0798b0502aa2bbc583805105e2044c2fb8fe903ba) (ReplayFast.packedGroup 6 0x15203fc04f22262aaa02bc155160a01a45688099002a29f41ac895d009e2aac0258365152a2f5c0d889db15fa455c1dd830700d6345c0248a4b00460154889404b809e2aac416804b00fe2c1c02b8ae10192025c58040c980fe2c1c0278aab07e61f6cba98015019229f40278aab00fe2c1c1638afd00ae0fcc04c8359018220b45268a53127e257446e89db082e2a541d98a171b0206c410081e317b205c417997aa819301fc583805715c2013c55583f30132005453e83590d7e0324580909d2ea60b1c5268a4f14a637bc50a88dd1b9e1fa420b841d2556501428983bb02fa27fc354962f13bd032603f8b0700ae2b84025804f155620b404bc155160a01a40118ad11f8a1e44b784057802a29f404c80c91f0e2afc03f8b07009e2aac04b8b01213a30c4726892b152a29340d88c2f00ad03260278aab00fe2c1c1f98099002a29f41ac8afd041e025c580909d058e39345268a4f14a637bc50a88dd195a373c3f4841d25561d8429a817d11e1025e416815500f217ec065407f802a29f406480971876162c45a88b116022c1403f8afd088a01d49e18a9480ff032404b8c3b11622c1445a8b010b1620b461e801514fa3e1c0778abf185e01fc5098c0f15fd025e57080c90096005453e80990182025c5be8abf0026121402a90d91602038c0f18bd9146e02846bc85d70d6226fc0d888d919bd038e1ac8ddd12762f5467186f90df643d42eb86ad0d561eb4657409795c203240278aab0096026400a8a7d018220b457e86a1202e2a540718b050046025c0f180f303e6043c42c88b5063a01d2087c6010a0e2afa079c2e9105a28246bc9356812f20b404b40e3802a055450240c9809e2aac025801514fa0264060882d15a201a458288b110ae2164064860b0e0a2bf480b8a9505d21b8c13a89a6819300545688069160a055458088b1105a216404c80c10bf6038c04f409797b228dc20d404b9026026400a8a7d06b2013c555804b16020b1c04b8b0707e642747268a4d149e294c6f78a1511ba1bd437b8dcf0fd2105c20e81e70a6a144c177817d1671025e00a8a7d00962c042ba882d00222bbc2bf857915c22b4461e8c3b11622c1403a807f152a027c222870515f901fe4168c3d27861b4c6af40759602013c5558aff21e2596a025c155160a01a4568804b00222bbc45a857f18762b82025c155160a01a45688015009e2aac4168b0722061e441f98abf00f22b842bf848515de536c15e8afe802b07dc025807f06d2025c58380751e222b440348b0502aa2c040278aab15fa005484e86a115de39342bc8a4d149e294c4f089b11bde247c50a88dd13fa329c172826880eb20b403a81fe812f0044577807f009602640648075012e15e456840c980220da403f8afd00960264060804f155620b4582806907762b442fb8c3d07fa1c3414d8b010d42219c51f89e10d9231cc2238c1e812f013c555801115de220c57e80c102aa01d4458837f16022b4455f822d0d42025c6d18d3525fe2e4c03780770c8e27749d889f315fe43c4394823b1f7d025e0aa8b01116220b43a68ded15fd01fe0258263160a01a40bc8ad08097013c555882d009605543868b0500d2008c568836910ae01fc45a8a75160e2a547e28049149501fe57e804b02aa2c140348ad10046013c55583bb0e1a2b84416885707fa22d455f8b07090a0fcc6e68fc5143e0aa43b4876b149a292c8918ce712ce04944078d4a80972b8404c80c1009e20b4580836900960044577857f00fe2c144588d5326ca216457e8abf0c161a84242809722ae21140a08de8812f2b8455f848511620044577857f009e2aac58089352c2e43c457f85b703c21d2c29889e913de27d44a78bbb1f7e175c26f850a80ff0da4570804f155601a40118ad124f22afc6a589bb18860124b728a9500fe2bf2025c369105a012c88c88bb1e25012e0278aab160e0fccba98a4d1bde427441a80f315de012c04b80c924f230fa079c04f15562c1c1f99753149a37bc4ae836916022b8404c80c1166e2afc388927926ca1b1c60c80a117b2078c6538afd09da0754722409982262b8404c882d14c603cc9678abf02aa013c555810f090a2c1c1f9909d2ea6536c5268aff1bde30fc38383e70c5d044e079809902aa298c0278aab00ea3924131801515a222c457e8aef160e1a842bc909d1c9a293448f821922ad03ce04c80f31162298c80c810e81e703cc54a8a7d01320554580804f155603fe6188b0681e7026453180f311622d5408740f381e6298c04c80ff29ca2afc00a8aef14fa0554580804f15562c1c3d48e4d0d3a293461793ec81ff03cc568801515de15e40278aab013205545808a7d14c60dc4163882d19f22bf445886a1160e0fcc3d48e4d17ca083c1748219149a292c5288ae11fd237bc48f896b148e359c7328bb71e0a4654b1782e50a261d8c0509023235a493c895817b02c103ce04c8a630722298c53e809902aa2c040278aab152a30c458388b1204d02660798a63160a01a45688605009e2aac416837307ce1f4c5bb8afd16025b943af8a3f13c24bfc2238113012603fc04c411380d22b4441683e715fa013c555928106e608fc5709081016a263a079ca63160a01a45688605009e2aac416811306d631bc0a28a9502ae2afc00f8169004612a445a80f31601055e531882d0e16453458085b303bd)))) (q (q (ReplayFast.packedGroup 6 0x4405b8039017e0d2410a82ad07520ec460a8139001502fe05b803d00ce100c0088583055a0ac412694c91d8e0d2c05f97b3194a51442f08439012e28444e88b04817f02dc008803d0806160c158817a816f0054178840301b20eac1d980b7002202fc4188155035a209c079823501ae019c09b8b21161a21bc542812510ce1e7c51f8ec713c23af453d98b908a104de1788011080602dc05f80d7299203641d583b30696019c0a040d985e2004420180b7017e035ca64834b106205540d6882701e608d40cf80a100ce2bbc0b58b83027658940158137302a055c76386731d7a48042ce80d90b9a111c0b488392ba2289c6718ff282d30054cc44157802a019c3cf87c92e96055c0cb8b2082af40e441c8a2913ea1ca45408b09251e2a62079c15701e6328a0abc4031062371c1b392011d8e1e7c1a582f10022055411a8067076604940a0cb0521d628ea092c01516422c54ae58b0c81e7005420188311b8e0d9c90084791d8e0bc400880d702aa06b40cf816b048e589205fd06502ae218a05bc06708060bc44188011069202fc0f7906501e61b5460a80b7001503ce178840300ce20c41a18361069207bc0928211280603ccb308ebd0f1a05a434b41258f363d5c83340f390620bc4201834306c20d2c0338ec701e643ac8268a3f190220e404b40f381e62c3a05fc01510620bc4201834306960d240f18067002207d481c81a5034e04941d883b302de3b1c3cf80bf162a3bdc5e940bfa072315a033c40305e220c405f834900ce069c90b82ad03ea005405f82f1080620c41a48067034e485c1568f5704ae00b4014827702e2026c11a8ca306860d2c0f18b0506c2500c36a86ed0dce03bc0cb803f10421e7c2ac85570be60504236883b03666464517417185e2100c418834903ea500c1d388210d6a2f3c01f87c91d8e05a62a5880a80cf0bc42018831017e0d2403381a5055a0e7c8324067802a00441788403106205c41d886d5024a04e4005805900ce05e414487990a5611dc3a583b3017e0d0c1a58b050b96484c4338361148205a450a8b151636303c5424179802a02fc0b882f1080620c40bc940307620d2400886d5024a07d401e8e5882f305c41788403076204e41d98831017e0d0c1a5834903c62c14008817904860d840f7820b0daa0fac07786ed001600fc3cf85590aae111c03385f3034216640d9c01503662c545748b1b1c3e2b1a0d9c83b145e2e444e741a18022220c46a81a1107628a4621886910da3d1c57941a1802a2c5458d8c6d1cfa2b620bcc171017e0bc420183b110620d2400881a1024a65dc0bc41a190621b520bcc01505e2100c72c417185e2100c1d88139106202fc1a48b0500221e540b88179034207d475e800d033a049498d86ed007616042f985ed095a12520d0c0150ef22c1405f817102721e5441880ed07660bc420183430692004401e8039042a0ad4153800b194a3b1c2818673036606843808801312612540dd93cd0a5e191c6ac8b02837700540088aef06ea0df4a8588691ab228e41018ad88343202c3768523034215b425598a483670c4c6ef41a18a463f742b6417990620bc4201834902f207d415a817b9b1a3b1a0bcc83105e2100c1d8834900221adc0ce812502de4c6c3734171802a04e43ca883107660bc4201834306920044121836128060d9c0f7820b0dda0fac223817102f221dc2cc860f0a1105e600888832a162354192886882e320c475e8ca50bda3b1c2f984ad0f92330a05fc40305e2004405f83bf075102fe05f840305e200440ab82b11d8e3634bd985e50d6a51420b4c8391452310ca85886882c31ad421b86ea82af419412b8029170502fe20182f10022055412680be82ab5adc09240bf846a02fa0a2cca328ea034a0a0c011107628a40a08af31aba2a620a0c9f51886004457798550c9624bc3a7821a817f005405f8ec708f2050405e8247007d050658280bf1d8e0bc4008840301ae53241a58097107628a45138c4313ea338c570879f014200445778ff315fe050430a9082828321a471983b31602328c3e4816b007d02fe00a82f10022100c06b94c9069602843398ebd16060044577883b144e338c05f41258752271c1d84121802a22fa089c0b10bb1043e41882f1001a101c090982f091210dc37581d525ce532418984b681ff4c242f840f3802a1e7c590883106860d241a597a48107020cc1840ef802a645a071c8311d59036e12883ff1f85032e2d485ab00ee499a064d6950a5224dca5d95b9279a563a04fc60309a10266a9f80971076344cb084097802a2c0a03fc34306920d2c0f18ed880f3162ca28883305e201d4c18979b021a1a6c95a85ec80eb0bc40d495ef069101a61ec86da80af0dec43e40559cda1f9a027c01115dd012e390862880471ca411c8726802b012c1b280231602005453e804f15562a5407f801514fa0264011805715c201a40278aab00222bbc2bf80c1152a006c02a8a9703661b1c4848afe80d30044577857f009e2aac54a901715f9015e0278aab00ae2a5400a8a7d00462c046188b07013e01a4582844500ea06cc57e4069802a015c0118b0114fa013c5558a9518622c1c04f882d116237b44ea82d480af0d940254023809600540278aab02aa2c140348ad10046036cb0c80788047012c1b28155160a01a4568802300ae293403f9619002a) (ReplayFast.packedGroup 6 0x19443278afd0d4220dc81d8a29145e289c16d8c91188623645c88ce317c6015453e835b21f606644748a0b00620b844188135152901563e1803b00c202ac0288099012e108435c858f2d6a1d0426b80bf002210ec5828afd15de20dc51988dd144e338c5178b91145225ac4b38c4315c215fc350903b05b6193c328800d03ee01540648a6306ba035c3139107106204d40388a950ed614e206bcce300222b845778a63181a07dc5f180da80ab00445778ae119c62f8c2bf80d7157e19e4242805481931c3c0a640bf960a20dcc178a291886350c54a4099802a2c0c04c801115de00ec030805101561f0c3ed8837145228bc5138b9119c602fc5708be3152a2c140088aef0afe310c441871d0ca2193c57e80b723fe1a846cb8b5711d2239402088c91406011a05fc09900c22c146ae8a94813300ec030805101561f0c3ed963f0132025c05f809307ca24dca5d83b3036220dc5148c91306a191c2e5912515f902fe0088aef0f86018401d80ab00a21f6c04c809703ee220c05f8ae10afe2c1457e8a630d4220dc1ae903b145228bc5138a3312ce2e4467188dd17d6303406480db8ce6185c0088aef0afe20c476388af15560fb41dd8a9105ca0e3c20b87e7051e493a064d63f00222bbc7f980a110620d841a2834303de100c2058877317a60c4b49831a817f2c1438e8afd15c2298c35088370afe0d746ac8a29145e289c7318e17079e0f344b58b9119c62aac3b488e517d630345ab89131336280c02080fd008e138c3124099802a2c0c0088aef11061c7441b8a29145e289c6488c4311b22e44671809915c215fc5f18b050ca2193c57e8a7d0d420d6c87d903b033223a4505804700620b940208b571555011e24380471e0900c6464935d232a00c43e04099960a58fc6ac83b313962d5cc5e8b73063d016643b98bd0fe22dd42e440518132025c028806100760162056c0b7185101660088aef015a01645828afd06c234244ca8c4312821a845fb8aa4815b2c1405b8d08813301443e18ec701b63af202cc82f0b163eb4008836105d23ea4bd98b2530620d0c18d816d2d25014600a882f0156018401d87c300222bbc04c803d0072093cba080ad115e19cc05f825119961d0c3a283b310461ae426b84fb25ca00b47be80ed00b2076c028969d132a0d2c31189c912a23204521883910d22c8205fc015015a018401d80bf0192045c5318b03160a2aac1ae8e62819300540648a9d153e2a2c7f88e62819300540649949147e25746408ff9161a10b455940c9802a2c8455a8b0f20562a1a05fc061017e00545818b05155629f41858a94817f00540308011132a191c04c803d01561f0c01c9741049e20bc01d82e91f521fc459285f50b961c6439840ad8812026641787c31d7a22bc04c9551002a02ac01d87c30922153c2a487190e8a202c13b8d4081331f0c75e8ec701323af441787c3115e01840089551019217cc1948333017e2654a6a86bb0159032605587c31042329469987410492151c6a040bf816a025c0728aaa8133005441787c31d7a22bc47980ab00c200ec00888010e3202fc35d8b570e864ddc0d581a52aa250c44ca80c9016a0ca4a61809881cb234c7318b048193004441788af2aa250c44ca80e5068a2cfc04c834b15a2025c6a2806b30a502fe00a8719105e3af44578ca52192325401f855b09ea5eca05bcaab020e2a52055c01500c21d2c0558b0309ce2c12055cf5f0156208c35d86b90e6a003c6f240ab812e1d2c03087c3002220c417882ed0156342c03840ab80c22c12038c865209a04d44ca40618eea36ac459945700c21dd420287c30022051c1f1828104f61e74ac486b91a4a56ca030c775116610143e1937110f64ec49268a550a3e55ba02fc0c92781011e14f87c0807700ec20180150076011c05b87c30ee62d5c359874100e2018402f8e910dd61c04381801f072a31dc18993cd07ae0c5c28f927316da182202fc03b0f861dcc3598741002244ec2a88ec6808f20c400a87c30ee600ec5ab86b3292201840238e4f10ee183c02f81fa808f1f0c35987730e8200ec20280b716ae01c412880110cd2011c4578407072e0e8401f818519a613d4275805d0292040a023c03b080a00444ca888300c2235404b86b30f861dcc3a084d715de19cc30f8d07139100ee35987c30ee61d0400880b701e64ddc375913b007602fc38097d90a3a5ad402380ab012e018411a8aef2a82061441b8a291886259c41889d7115e624c1f688770b7216d45828249023a00bc06c814913220ecc30b838f155503ce03083ac817f1dcc35980be808f1acc3e187730e8202dc00880470e0202fe3738b6f1d21011e3e186b30ee61d04030953b0182025c05b87db2d4a22cc02380bf01b320dc5138ce301af00445778ae10afe5bba05fc23500222bbc58288371452310c4b389910c2e2aacad383ad152a4ddc4a1404780222bbc4ca8837160a2b440238a288157018435987c30ee61d0405b80110aa2363489d97f680c31f0c41780ab115e100c41787c3015622bc8c087730d661d0405b93770dce1bac38080612fb102ae3b987c30d6620bc48888b3012e1d0405b80110d263af434882510156093c89d80bf0e023a4205fd53b10161c0c41b8a29188602fc17d8a20817f02fc71a8a9e817f26444ca8d5f152902de3b9838a80cf019c20182f11062)) (q (ReplayFast.packedGroup 6 0x275c0c297c283eb11b4027858b0bea07d4b948f8f048a04dc13b8256848b17d41be848f048904ee4eb97b304023af42f94083ad2a119cb1f858b0bf25a549ee852906a65c1409d81cf010511461be90a72101090e1b190e9048511161e1832c887b0fb4705443b8e060cb40e482f705aa045427e96dd005e151c168822085df0a8c178883328a2179c177851b16460f0c98381c90922452a21cd5dd10f60b54af042998d6e3b32042c299010910d635a84670dc910b62c59072884f17e4a2880b528b1106e282841b215d10862c59450880f101c19643fda47a42421f5c2f707f90ec618e9830856b01a41ec831b063251d41f541f58b1617d423683bd067a3e3c1bd8ba5005a0d4a058c831009e100c0fa882710ee579405d819d033e21fc1a483b107ba02c40c141f590621ad435b97b906860d241b381f5056a2ada20dc2352bc20ea2205c8b3177e1e3407144098e6662f2096c8330259101e14d90310b96171c236846701b60c7435b9450880b135c0ed42ef863a0bbc35a882687fb0b5401743eb9a7e146c04d40398072026c30643e787b23c94630947506360c7c1b0929087cb2ce44bf86a3175a35ac2158d9a87870b2415b803e877f05bc08c43a783b662a419843a39ff63a7c821832c87433fec28e919131a20cb4b838fdd02723aca1cac60319050e2e8328d8d0659093e17883d9180109262c288e8834b162ca2898a52f6610e47d184cb0035068e4b5824909be187a00bcae115fa43ac0d18b052d222b443a58da91b562efc0a3925f1166191c3398017009e15fc41881a5106d09264b5897d23ba0b8c81141a586c60ba45148a271836338c6dd85d500d60284a2f834501c208341a641a3a1d637ec5318837146623745138ce3145e2e44514896b009e15fc3a58c0d160a2bfcb488bbf1b5236ac3ac8ad10ce6191c1d98dd70c3e0dfc03b81a2830f0e543a58a95030e0694187803d90621024b278039007a0ba402787cf2e82093c41386b92f66095c1a482ad1e4a1d1419a802b0a3e046443f83153061061e1ca8a95030e06960d2974a83fb29a456b83bb071506960908364830f1d2c004830e8097191c43a8d4e80133af441882e9009e0d94004858b1f52457c59297b3306207f42f9816d2aa2100c44d854f023200a461a400986ca20c4174804f04921f34314889b267a122405e834306c20d340fa8957001a1aec0d28747066a00ac0c380090095092675e883105d222bc7639551074220846998ca50e824ddc12484eb005e5c14b8343a1906222bcaa88ec705d2457c41386b92f6617cc71284910a9e032466a8c35048652546944395806243ac1c38b0487232b9c572874f15d50e2e1ae8b9e871320bcae8849903d217d48ae8b9d2bc20d543c18aa8870f22cc47f8bbe86ff1aa4980950886f31aa43da8bfe86eb192c7314237945208dc5134373879a231a1b8c6e50dd61c244d4436fa7ea20da1b5d539007d0da63f185130fd10acea6382b3022d043e359810e80ab205c02a42878f8a0a1a13fc83104fd098e51a826283271d3c0c942398d6a08e21b2c82f1bd90d660148c3886a7184c33743478c261a6a1a0c6130cd5002630980088307184c0c1400b8c26002a19cc6130b390cde30984fe866b184c27d41198c260462199c6130d290cc63218aee865b18fc5774325b1ce2bba18ed79b15dd0c4669b8aee861713cc57743038cb62bba17cc65f15dd0bde3318aee8217042c577411182222bba177c63115dd0b5e32e8aee85ab198457742c98d162bba15ec4f715dd0ade3438aee856313e457742a989e22bba153d78115dd0a8e2c98aee8537163457740338c9600ca14bc8330a850a3e2bc863a8517184c21a42878d66367213fc2f1096d09de2c78c5284eb0d444bd4083994a020a134c703074d098e1bd857080230044595425b86be346a12bc8331b0509364eb8840848f1c04414410193ae0402122c877113d090e1b18c88847f00b41964075903601d211dc363066908e6b1f837884630bdc261422f8d72124a112c6b30661086e2c587a684330bc465a42158b161712108c5f5180d082e1b0889684070d845b142019062090a05cc70f017107fe4188f3083f7162c59a41f386da22b20f4c66523e102ee17b80ba83bf165c43b41ddac3e04720edc63d15dd07661a88a948393191457740a7906e12145138ce3233e029c3de87bf04fd06ee5a78cd68367186c236860319823e3c3ca41ab953e0d4407941a78aae4f5c3ec82b7069106862f9854909621252057c6b50d6e5eca041c0af0105005600a8b4a832f005488b4185802a25a2082c015020905ee00a8c7c82f3005437e4171802a26aa0b4c0152b75055e00a967e82ab0054bd3414d802a1dfa0a4c0152fc1050600a8608826f00541ba4125802a22f208ec0151629041e00a8b1a8207005445c40f3802a2c82072c015158d036e00a860e81af005457440c9802a184205fc015153902ae00a8a6a8133005438d4071802a1c4a030c0151619014600a87148077005438c4031802a1c7401d806100a200c4581888311aa00444ca8aef160a2b4457e8ae1106e1a846ac943f207628a45178a2707760f3c1e6844d08aa25ac5c88ce311ca2fac489899b09c6015630f862502b254ca018c05100c200ec0088aef11061c743ed8099001a108435c858f012e02fc570857f160a) (q (ReplayFast.packedGroup 6 0x20fc174825f0446199c16b83c10b920c7c06d81b1039610dca28823f0072127a21bca3311ba289c6058a2919222bfc5838a6315fa29f455584b70d462d846dc83f31c9a145c60987ab077240d21e0c09700ca067c1bd883f144e302c21b84bb011b0234194c3c1160d023641985bd05d2088c33382d701760234c5e8319087e30742f796610652002c63b44bb80ca067c04b883f04465144255c4ab160d10de0328097050720fc5178b9103db1b4461f419f897663347a8887f012a07b40cf8283086e1ae417494d4833f12ec7a8887f126a025c03293c1107e28a45178c911722130c0b488772ba2279c0cf84b9957e12e457e44c389763d4443f874b012e1306223824c897707b443f809700ca5a44034883f145e2e443a5828d851a02ca24fc00b0d790a3657f8abf1602383c24f828c896f2bfcb6d8afc8957289c60583c195561b44726426395564d8c72641ed85d221f443f81ed1066162c1e084aa83db21fc131887d1a5e07b421b42639526098a258d32d15c103ce079989a886f036c21b44afa6fe2c42126d37f15f9015e02b824d024912ae2c581ed0b950a4659285ca807b024c1484009807a002215cc2e9106617d47d48b250dbe5ecc248807930620efc2f6428390fe63349c4809502f5073692683d9146a1e3c2378563039a172a014c2e903d21264a6a85f50f2e5544710896504fa0a0c01481a911320ae475e443782f6171c21b938885fb0aa41d342779f522c9418f424f89323e645ce8ebd2bcd01a61bd8a3504c62d1c034809518925c1c43f846f039909363c2837b146a5c1c1318b4710fe00ac01683171fb105ce41883432abe5a8c0b988ae84530d745324071ab7e56ca032c097049a37ea00ec2410cca007406d8169124e019423781ef038e082c11480711006585a126c2770cca00ac174834b1286024c1278d2f278212ac12081c70b96147423197b9306204fc070820d049a0cfc418984905fa046434b81da8957025c179c35b14f90b2e40e829b2ba245f41a280a116a23fca148c469052109de04b82e906964934697831b0632025401781d111a5087e403880d043e00ea120c81d0481096617488311c5a09062c588771a1a07bc179421590fa21fc0f6c095191e04920e2c29b05ae606c09281692c2e14ac70c418382be512a0aac3b32bc2105c20c850502fe239a068c6eb0362369a067c8792baa21ea059caff1c222bf202dc797095100a60f48499116615bc2fa882f0b1617b42f4848f2f5600a402d81c5249a52da014c097116617d4417858b0bda17a424797ab08f640e40f484990ade00a49268f9f06960ca4457879f181100a602885f5105e162c2f685e9091e5eac014806b009e2a540ec91db048202cc06782150306135412c844702a9016e014882f0b1609dc02d85ed23b65eac00c821501a207140f682cb045109de247827700323e8a120c2dd3101016e75e882f0b160b2c255824100b512ae417858b1d7a227444c8d9500b7016c6d044a9805e3b842e3814310fd0e1640b83850c410a2643c887d0512076c5e4832c894f0af40ed44958e061ce2249c72d0e521ee42704477ac7e5834c5e439190461aec35c8c7e86af0aa43a3432f821608047e9831c84030ac435c874082af22ac000411d84a21f3c3a141078f621eba079c67303b503563a082a9005d02ae15481da8047042c198400188da1c24100809f00021b0c5fd806b01e62f7c59486e90e9631243c79031036210a408f8157065e047408380bf0156035c35487a1069e013c0118ca31555008e1da80d5061a008c4f98958869f049443e432f82ae00043618bfb01e611b438486e903622284594806b0402330454a883b1452289c4ad8c0b06120b6c7168357160d055e384846d01e62ca40ec8201013e1c2423680f316520d3a079c0010d863304100809f168e03cc0ec834e81e70004361832f17f61ad40458c4910fe0ecc384846d0dda06c46608b4700d6025c6d38a948003080404f832f198203cc000815717f62c1c81883911036208c35a97ab08ee025c58390ed1076289c6058c590ce62c14580832d03264e14572447786960d3c41b8a270686302c1f6978c869f02fc1a780aa8723080404f80f302ae2fec8188001160e1c242368bdf153614843208c59149a320441b809682af03cc000820108da025c0ab8599106e2c1c5138c0b06af089c62c41578c8e025c3a5912903b220ea079c709198211b465e8b291046264c2e58a2d08ed00060278201013e2a54079835702ae00042bf8ae515ce0e4441c8a290c32385a000c15706ae080454a809f01e6019c000849323bd00065898001155d055e54a804f00ce080406b857f023a1aa40ab435784022a5404f80f3009e12542bf8357023a1aa40338157955656340ab4357952a0d5c5338a6900ce1aa43a78aab2b1a52d224ac0d706ae297a04fc7090032027a249c2dd155503ce02780f315d62c5c536857f06ae477c16e848180ce2ad2100ccc10bea132419781fb0e12086c35a97ab0bda19cc6ba899308da0ef4323820121da221c5258c4330aa06ae07981ab1925080666085f509920cbc0fd870904361ad4bd585ed10462c1c1008ebc88eb39540f542cf8e060b3c4044473863a0cb2076c0ed075d11761b18c2088b70a8ca2843fd947e29341fe435394e25a7a12bd4430c410916bec8b64830b) (ReplayFast.packedGroup 6 0x221499840e981b640c410a85c2819f042c10a85cb0b86024406d405980362c1c02c80cf05ae025c0ec8c2703ca12c444280ea819f0164092801b019e03a443c8b49028604e42e591910c82025c58381d90291033e00d825c80b30494583801b019e025c0ec883b00b2289c16b8ee1211e302c258827d0879016609288b7160e006c0ec883b144e302c02c90ed03c9016600d8125116e0164339813e829320e45138c0b01d504fe0a490ed18b2324c5268def06a25c4a08ccf4f090a658a070c1430272172c8c88330811b46449f4874680d30a6c8c981da80cb40c410a405985360a2200ec0851775006e032809700360ecc1ec924d0cca073400e8093007a4f0402c9691107e28a46488943036201a4ae88ae3305e172c34f8f2280d3013c2bf883f146623745178b91145232445138afd15562afc580933b152230fc35094850dde4a4c17288c480b3006c9268665012e00749e083df07b2019441d8a271816016449a812500d2046202cc065012e006c9268665003a4f0441d83d9011a00741b189430036493433293c1007a024c0e683e107b20a6c0e280590b961e2c1d0821503b604fca878d8d1db6038419f820d003d04663c0866505360aa40ed83311b1a05bcadf963a803b006c9268665039a025c03282fb02e2013cb48801d03d2061c08c883b145e2e44146401d803605c44189691009e0ba49268665039a14141d9809700ca167c00e849d08d220fc5148a2f144e28cc1118c911722338c46e83291f520a4441085752ba209640c18afd17c61a845318b0114fa504c0bf8f2711e2261447287611df10ca6032809700360f649268665039a05c40279691107e088c187883f144e338c5178a15145227d45318afd16022aac57f8ae1181a5714351948d0afe237c0c7885d05ca0e0c47a88c909be1caa111c09700360ecc9268665039a05c4b488b01003a11a4418804f05d2141403282fb1466237483482231f520a444108a7d04b30d8412c42239466237420b82c520d210645138aff14c62bf457086a3291a05fc2bf88df0073063cc81401d803605c44189691009e493433281cd0a0a0ecc04b806501b620fc4938a29145e289c519818919222e4467188dd003a2bf411184371f5a15d4ae8818317c61a845318b01157e504c793803884472c048348a7c803b0d8400e41718446006c926817107b2025c032883b144e302c0f480688447006c926817108d219941ec809700ca0a6c2e583a7055212ac41d4171803605c4111811900ca025c41d8a2718160f6419441199066162c17483e107b2457c7d48b25104e5ecc08c983085fb289c5198c0b11ba105c20c8aff160e2d84445888914c62bf42a2817f0d4618cc472422380360f640b88065012e20ec2e783b30446097ec828b068447289c5198c0b11ba105c20c8b0711162224609931f052a1a0a0b8c01b249a0f6404b806501b6016441d808d944e302c034c3a3160d0166332829b00520bf42e3403991e205fc4728761090a26743f34029853601642e3401b9a5e00a449a803900d23b84332822306f621c41748d5100360234b488831001238b4028827704f20d3c12f81710b76134a12fd4070a9e097a1a7c56f2a0a097e3e68744811b019404b806900520ba41118ee11072289c6058a2912d624d44388e290cce0b5c3238039024a0ae45708b070afe19dc0f2861f0f3e135c3a2926f04f2206c13b40698052025c43f98cd1ea21d2c04a82e9063e06c402bd48515f900a6697805700d25a4401482e906360d8418f81b1061e025c032883f145e285481c8db9069d00a602b8069007200a477086650b8216f4b488d5100360efa014c05700d25a4401c887d10fe00a402b887f00d2023412f434f961629fc62f8dce84bf1d2c04b80572d22019441f8a2f142a05ce57f8a7d20de2c02046c87f05d221f4b488361330211dc12c8797176210fc0b9852719fd015e6978039011a015c16b8ee10446097c2fa85c908be58fc18f81cb10665ecc5ee85ed306212440b7834684bf015c77082d7011a025c0328b071076289c605825f32d907969c28ae080af00e404681e5069e015c04b806510fa21fcc02874b0ffa0ba418d83610982006c2e584cf2ba245f423d8c971e99079601c808d00ae025c032829b10fe067c2e5874b088e117cb1f831f036208540859039107212bc6dc8a2703ca2c2210ac3311ff60cb2046c065012e12dc10a8839144e302c41982e90b16023441344b7812e019410a82d7160e12dc41d8a2718160e8a25bc097042a191c16b8b0700ca20fc24fca29144e25ac6058ae104af15fc258867707da095a1dfc05122d1067e0cf834e87476414258419f991e21fa02cc29b074e0e8c2e140399a5e0efc01c819f1dc21e0c714837b05d220c40048fa901b601621dfcd2f007224d40cf81251dc21e0c71482230cce0b5c24f84b705d220cc18f81351f5209e4bd9983100a604661df8b450231014e41982e90c1a08640298070896f3b843c1837b0446199406d85c927d24644ac28e271b0d127e01c819f1dc21e0c7148223317a1ae4c9f82d7012e2c1c55f8ae114c636945138ce323d100e604b8065033e0dec01c9691086f20fc5178b9107830c3c14640399a5e00e212fd32507da12c45834039833e0dec04b82e90072111c2e0831f036212da01cc065033e025c1bd8ee11aa2))))) (q (q (q (ReplayFast.packedGroup 6 0x2e041a4813703e204ec75e86851d8d00a604b80590016006c54a81d900c220ec5138ce3145e2e44514896b2bae013c57e8ae1160215fc7f985d31b2e02843508be3090e45d416d8831080638b41a481e30352642c5fa80291eb61eb450e8caf14c5018600d81d90016575c5808673107628cc46e8a2f172228a454a804f15fa2b8433c857f1b2e1a848ba82e11d8e1e7c7828cab118612f47938e1507921d8202cc09700160364339801b03b2002c41c8a2f1722570461f400b960e002c00d80590536162c030829b22fa21dc412881d03b25744032883b2206289c6058ce311163fcc1f681ef2695016604b801b0016016400d81d9107628a40058a271816259c16b807104be222a038c673152a2aac19683f31be1002e583801b06ee002c8be809700cb0a6c43b81890aea0764ae8883b1452289c4b58c0b19c6319c448888b110e2e5c7a78ff3167201a4462804d2351002e583800b012d00a645b86471dc221d4310824b01d9002e0328029003607640058071184e19cc0f495e10bea222c44383ed05e251441d48f63035a0d1c1aa84910a96092c1be81a526c501c6005806503d257842fa80290036076441c8a2f172201c445b81250eea12a412580752b7e1fcc3fb860d04224c2203ac24b03d22de4ad9881b0d7250c419a407195fe366c4198f4280cb00a400d81d9107628a45138c0b00ca12c2034c0030856403a032cc0b03ca0a846718afd15c22a545b0857f1e9e365c35084bc8053002c00d82d700d201d401485f5077a01942e340298016006c0ec80291076289c60582f11bc601c203ac603072a171caf08091033d01c603482d7003601c4af083dd08d20e542e59031298a0e2a038c2d7033e042c1d5406985ae22dc092877510fe03acaf0402985ae006c339832d0216067c1ed95e108d2089a005c01b001600a458380970536162c0ec95d11076289c6058ce3023212c2014cb070052002c2c580d701ca45f42ba89bd0b160a6c43b81e52ea2065a014c00b0b1621dc8be801b03b220ec5178b91144e302cba881ec80172c1c04b801b001600a402cc1d900d207648ab8afd15562a5412f83b5107228a45138a3312ce302c46e838d144a106407d861d27562bec80a4029812e006c0ec802900160b5c02c867300d33fbc555400b80162c1a020c29d0209002e04b800b116e04943ba80290b9e006c0ec80410bf201a445b88391926289c3cf8c0b16ae222c49e83ed10ea2962034c5f90fc9010600d81d9001622dc092877500d200a441d8a27181601c444588872ea20fb43cf8aa92bc2141409f93090082076441d8a271816222c1f688911462243c514895b0b9e2bf455f8a9514c62d84a28883301ee1a7c1a48e390212078c47a8f8b120e120c05482df16fe231a038c01b03b220ec5138c0b145e265c514895b001622dc09287db00d200a43398abf0cf619f457e8a9514c60bc4a28883301ee1a7c35c86bb0be6509c23d940922962f147c587c52b66232c03f83a513f24d62005c0970016006c0ec883b144e302c0b1400b8036076403480290ce620e45138c0b00e23b8433380bb05e2514441986d10d7a222421f83ed0be648dc05e800a80e319cc01480710bf24332038c06915fa006c54a8aff03b220e45148c911b5e27d44ad86a30cfa19ec1bb802914c601c42e584471f6e50043a58757036e21fc1d995a505fa22141fa808516722eb426f88c480e3076441c8a27181628bc5c88a2912b62bfc54a8afd00d64d6417888330da222246c9942707da00544654069960e00a400d82d700b20b241e1807100d2025a038c2d7116e094409280710eea0aa4af14069803600a416b8059056e01a42e385cb0bc246448b78023024a323c9e3807880d300a416b8069085a02440cf95e108c61142034c01b05ae016433981d91076289c605888b07da0f0c15b9031042a0cc42e185df0bc20bc4a2898a100ea110c0c2405980d20cb40ed85f9206246440bd4029960e00a4053801b00b2018605f80d700c22aac16e83f315e9016601480a70036076441d8a271816097c258402980b200a4583405985ae029c02c801b28ae1dd443f8edd01c20f8c759827b050a02342e585c3074e036c15880dd01be021c35d8b670fe608ccb9c4029812e029c16b802901b6016400d81d91076289c60580cf0b96464407940cf8036076416b80290b7e024464782d7152a2aac16e88ce814f029c0678b07012e0b5c77083db0036076461381e509621e7c1f68a58819f033c04b40a780b2006c053877510fe57841ee809701d60ccc58381d91076289c60580eb096207941f6879f2f9a04fc984813d0b8e172c06d91910a463f3c128839f092e60c42ad836a827b5f34043813c827f1ae42778740827b036c09e90312902476c2e181772322148c7e782511f6103ae154833101d30cbc08895be814f025c583801b03b220ec5138c0b014e0794258888501d1033e00d81d90505029e00d81d9107601640678c8f033e578405385c70b96036c2239191042a4f1c29181db07320e741cf8111063a36346ff813f01d606c481c8a2f172228a46489276827f321c01d880a81d707bc1b38dc7103606ba053c01b014e46440ed867301d307646d940a781d203040ec883b145e2e4451385c32ce6037cb6983ed067e078c075883b144e302c5ae8c9312c6029caff40eb95fa) (ReplayFast.packedGroup 6 0x427441b8a2718160794726888901222aaa072d3b105ee0b54ab4401d812e20dc58390ed144e302c7268a2f1722285451489f512b60074092800115fe2b44580990b04c618dc4448dc512c2383c3548bdb07da0fdc2a091fd03b22a5417888f5128e106c91892030e5e42cc2158064803b20dc5838b0121da289c6058e4d145e2e4450a8a2913ea324457f8afd061e642c31b948f0039037eaee843905ee312206ec00115a101060c187ed05420102034c8f5167225ac4ad8c911b2e2dfc21187e700d2019205ec57900260a3c06e806d0b524cdc28880bc81bb113c22480bc80870de43548579090a010c8548fbb0cf241da06dc2e124ce5b843664015816a005205fc5790c9a5bfa03cc3b50f2501d63848f1903aa52c40a18e4518921c92012c7ad1076289c6718be31466237451788d9142a28a460d82c7017e01d447889211346036c01283b700f2107c1388181040e0c8c06186f31bb1036e47280d901663a1a06cd2a9235d035e41d8a3311ba289c6718a2f142a28a460d83690fd2021c2b092a7134625dc14e88f081ab0f64a5840d196c247bc4b088ca819f10741358418817f0ee420f81270256375a05ec35311c901d64bb8061083900b65a48075005a5c1a043c369010d02ee59c88f1118e1d844c340b38a2e14646e540b1907628bc5c88f05144e302c9b58a151452256c60d857713c6258459c88f500ca40ec85986ad0d12231448290f90a322912054c19503d5029e57c8e87058a0702050c44d167502461f6805b85d6016a042c9a30109023635084a2810f46bc3f440858ec201e203fc57908aa469a03cc56111ce1faa03acb4901a9018633c814f1ba5016e08b83e680b32ce403988c48087112426f847d11f100766e291b10f4650640af801c80370a9c239400ba32a12f2000c09700362a540ec800b00b6010c2368001228a06c441c8a2912b6358455540018016006c02c804f152a016c0218061000207648ab8aab15fe0ed439b91df00d615fc0fd8ae080c32dec71b87851dc20a1429d404380160184359877b00b200c402d801b152a013c0ec915715562afc58083b5107244845148a271466256c4b38ce311ba0c14028802903621ccc02189d729a9010e6678ae10afe45d46be8be30d5a010c6578e9680c3016c00d8059152a013c0ec915715562afc57f83b510721aa45148a2f146625f4949895b12ce333c5c888dd0b0e2b846b0805106f20dfc59c88c50316642c1c38b0080b7006c02c8a9503b2002c3ea805b08da01d43bd86b3023a01848a28bdf06e2224c314889b069a0bc4ae9407580160164aeb805b0002006c54a8b0115fe344c5178a1517220bc40b98b5f0e96078c0fa94c9016204da030c6b30ef62d5c5bc88771dc201d202dc05900362a540ec800b157e20e45148a2f12b62e4402d877b00c221dcae881df2bca2d5c43f81b10f3e0ecc55340618d661f54aeb8a9500ea3b840308b790132224c65c40758d661dec43f83b32bc211bc2e5806b01a10186359877b009e3b84332824b06b263f468e84670669016e00d800b03b2016454a8abf2bae2c0441c8a2f1722285451489f512b60ddc7d08aff3216335c0f086371b0a1aa470781e32ba220bc23d847f0bce016c0308099086a100c0a64061905e179caeb8b0103ee018477081d30e6604ea030c6bf10fe0eccaf0930308de070c17088ce80b71d2c6248729023e553202cc06100b2016c583801b001607648ab8aab076a066c41c87031452289c4ad8c0b060a65b40d890da80c30164005805b0f0a006c0ec87d500c211b472787010c3614ec40d882110461ad435b883b1452256c2f18ee10d8621d413c81371bbe0ebc98b99510689019616f8a3c80c3019400d81d900162c1c55f8839145e289c5c88c0b19c60184359842100e347a45704061960e2bfc36881e11b62366c2c5806080cb0164005805b0f0a006c0ec82d7053621fc1d995e108de172c0358da701a206c440d86b50d6e12cc381818480c311ec339930728a1016e00d81d900162c1c092905d0faa309c131405980362a52005c00b012d014607c971880530fbc8e4400b80162bf2003c1911182001c46282c71402308c3f183690ee1002e00d81d90052002c54a804f00a21c740188839146623745178b911452259c4ad915715562c045bf83b513b635843508ccf1e4e40740db85870b0a23144a48933324e07ac07c8c2317e901462cf9039152a013c8ab8aab15fe20e45148a2f12b627d4667897d22ea2e446b0858715c206dc1c3800707822c04059830f1316127490a8fbe8053016402d802910ee162c412881d0016094c00695d70036100c17692171a9a18a43e695e116d205ac24d846927a20d241a1950503de04dc028904480b3025c014858b0036574400595d70aea21dc0ec883b146623745138ce3145e28545148c9106ee013c4418b0115fe0c3c166805910ba57145318c0d0fda07bc0aa827e80b7025c014887700b6006c0ec95d1107228a45178c911722094c25c405b812e002caeb801b03b210da02cc2cd06ce07fa014c097001600a441785cf00b207a42fa84992bc22e7402d88b70712457444c86291ca2123c07f405b83d2578424c85f5105e575c027805b066e093c984845f091e123202cc029084e002caeb801b03b220e45178b9100520f04201945105e220bc8ae80f71f52)) (q (ReplayFast.packedGroup 6 0x2b4441b8a29183628bc50a8c91144e2aac027857915220bec18786a31aaa01fc5808d73005a11343d28022808b0ba400a800107b2100c00883e6805b1f8c027807f0af20bec6e782c5005a2a0402281b13206610c3268b8e808b40e4365402da91a4e0c6b981c105ca1134157402395221a8ca4683531252268c00ec561014d005604b8b07002a2184000801d0eea008c01680450d66076441d8a27181628a44ad8c1b15a22a545b08579017e012c86885a9088e1b943808703157e29f48f79427086611246e4404b802a1acc5138ce3181628a44b3802d003a1dd400086471ea2014c443888b0f3e097c93787432bc2012c28e83712b59014e323802d152a008c00a801d000219dc30b8ae100962aac12f8a1880973d448f186b30eea51441ee95e1194a39dc7e993d10fe60912022c1d91076289c6058a2912b6306c5688a9515fa2d842bc8d9700a643442d585a90e7a11346b088c9122e012c0224053952a076441d8a27181628a44b3805307e6286430b8fc480a72b440ec883b1452306c03f8a95017e15e45138c0b16c228cc46e8a2f1722256c64887db0096224444591ef0212231c03481bf269e169c4aa404b95a2076441d8a29183601fc54a80bf0af2365c5138c0b16c228cc46e8a2f1722256c648867b284e0b9c59c842311c900b604b8b07005a0d6c00a801d14fa33440118001003a00b41ad8ad10af20d741a58a7d15fa298c11d86a1106e28a4513891b19c6111c116870f003217442b58ae118ca133a016c001003a00543ba802310762b445138c0b05d200b43598e230096089412f87011f5612c4bec8833067a03c2025c0150d66008c2bc883b003a1dd41ec94a10c8e3514035849f17da5142016c001004620ec5148c1b003a00543ba8ad10af2289c6058b61146623744b38afd00fe00b4555825f111639345488c13009616a422686a1284e269481d404b8c8e193430b887f0766105c1c7854504c100b6011857910760ba400e80150eea0f64a5086471a8a01ac18d92fb06c24a4424f80910aa634cc0294023802a0074000802d0046012c02d910300f1016e02d806500461acc3ba8703053218bc86d86e5054e39dc71381d308c209a415e82f7062221fc055842902021a5a03cc01d002a008c5554065854620cc669405b80461acc3ba89d704020ac43e387471c4e4a7c86d87f317dd012e35987751c4608943808fab05525f64b8390ad00c900b604b8b07003a0054011825f01ba2bf4000801d002a008c5558775106e43745148a2712b6259c6058e4d005a076403c8a94805b20dc5138c0b1c9a1e7c10089d721ba19cc072802d05ee0b5443a802f00960d2c1ad831903a229f2025c2d505ee00bc43a8837144e302ca138a3311ba28c44878a2f172228a44b38c1b1922437435085b1009640ec6da909525be016c0ac815302ba298c1c9841d018e08d415d955d212d012e17282e3009500b6b83802b00f62084016404b902e191c02580cb06c6298a011c77501d2008c16a82a901d64f44153402382360bc4af08ce107560ebc1538401049600fc01782bd05ee008a055c07b065a019617b802e802b025c583883732de005458340458af2306c022401581ba02ac00a8aff0da201945268c81107650ec0ec80d514f90196354857905e242445b081e523de509c1f688f5167202c40ec8a95107628a460d89f5143602fc20d8065118e137c39382670e5d02c62bc8377003a1e1417d80d52942045c53e864714c6234ca1d91df1a8a01bc51788f717224652055caff0d522c1c00a80ab0162076441d8a27181602ecc4d86732e720a8c00e80150f0a1c0c064882313ae1b94232811504d20bdc0ed40c98546007400a878508761c0c05d88332142209c35a80af260e06841888325034e202c1688eb3005e0b5443f40bb854620cc85082f128a21ad4057831d0176006c1e183ff2d0502ee06f887505dd02c600e801510660a8c3c2800105d238d411c80af016202ec33983c331362934640883b0696234c0f8834481770a8c4198e35015e08e485087850be617b4064870100ea12b409686ed0626075c1f5887e81630f6417794a08157037405581d91076289c6058db1107628a45138c0b145e2e4454a9091284e057c5708db505be12f46cd40ab8156327ccb540ab85d2007400a878500020354a5082f705aa117401782b511a6075c41d8957144e0fb4b974015802a025a048c3d90431005600a8b0680b70a8c05582b3078501164b585ab008a477200ac837144e302ccad8001012219ec33b867d15fe2b4457085790da220cc41b8a29145e289c50d8b9118160b6cb93909132da509c0f1819507da232c1a4805b002902ae41994c7016a2d02048c00115fe02442e797ef07da097c1fb83f500b61a0c0ec8541316220e2048caff15fa1a8c000909515c219fc34086d1106e38fc81d8a29145e289c64889f51722302cb9390911c9a509c0ca91fd07ca232c4a3900b0479007600e809680f70b54055401d824a007403d80011c46076441c8a2718161dec5f786b3160e1c744308ad11602427454a8e4d01622aac57095e1174651449e88ca480f7007438e8b070002218404881d9107228a46488a27181628bc5c88ad11602427457e8a9512c223f43508bf518222dc444380b12d860fdc34180bb01a201ec49c4091824a00740728b070002) (q (ReplayFast.packedGroup 6 0x2c140468a950022167c0658b00811b00040468031152a00442cf883914522c144408afe811b000488c8b07152a000458287db01ae20e4514895b07a6311c06481bd0119035e41c8a2918861a8464880c7144e302c5178b911902236c1fb8ba081ab0c0c3bb80ea81a30f0c067c2bd0391032e35088391452310c8ff8c910ebe28ac17f8c7310ce53e40db8131049250f2064c839144e302c5178b91291628a496686a11922310c0638a3311ba032498f83f728aa23b406740c98d422dc4a4588db006e0f3c4a98293188d031e3b5886704de1b2a05ec839144e302c5178b91145202ec1e28cb68177310c7b886a116e24b344cc9033267d02ce41c8a2718160b9c47280b1879e32da055c81705ca2e5c92788fb16723d3c4d088c509ca10c2054c8e51a6225142c440a78002289caa58480814b1d943278e16813b201ca9d874081371d0c2998809054a0b4a048cb6125a6511c62e408d825e04c4186408582621b2ca7c826f224501f63568474806b00d48db80868023025c0ec8ad115fa20ec514895b1886306c54a801100e700045824011a3fe01f4008807280fb20ec5148815102e01f2008c8130d4e1a942d2801080ff366c6c99091053a493a03ecc911836310c47e897d23fe4a9406d407b8d0243740ad8eee80f3042c7af80e880eb15dc81d82e105be20dc51484bd1d2e3762039c83d145223f441b8a29188647fc6488b6b097e239482f903b05c2499ca4b940080c3018441b4069a24e437201cd40125fe09c401c40659076289c6718c0b172e2152030cbc11451016e1518fec80a70acc1a694c680970a8c1e18045894e0cb4088803e80472ab45528d5515450076116824c802b0a7434640098af23d82003c51d0669000604b8007003a005471b8b7b028e00c4004804f00020e1c1a0840b1db9001e0048015152a0d4400e804f00022b44580883b0af228a45178a331836256c4b3896b13ea28545c888dd017e014c57f877b0d66012c02d903b199e008c003814b00a218a45558ec70e82047475e8dbc800f248c35688c3118a0054027857900122a541a8801d0d7e21846118045255a001c182404580122a541e3804511ca2ce415f836880b700740008009002a2a541a8883b145227d45178a1517222b440278c1b017e014c57f86b30ef628cc46e8a2719c620c444182db102a455c669811d00b63c9c0328ae100ba25dc030841880cb329450382ed007e1e7c6b1933c80bb0b7c16e881517c612f447a87ed0df22fe483480a880b700540278579003a002454a83b306020b62029c015009e0004568857900122a541a886a923be57d43d0863716be0b6c8ab82e105be100c20d8d3111ca0e6c397404b802a013c2bc801d00122a544828073036234042d64007830235b40034045922e007400a8009152a013c1d983b5078e3d4407e88e90c8e13643124043816627fc1e38f52803b025c57e80dd0012076441d8a29002a2a54027801d002a0024027857900620e1c350840b22ae25f200ec83b1452256c6488579160209d441d8a29183602fc648801d1b2e40ec170926712dd008e667932712f9007640a883b1452256c60d807f16fe365c3528011814a1b141844009812e00540278001003a20c4174802300621dec3598e2319a6002419c83ad004a4b9c00882250132010c370846b249a18b2021c2e91062334c3598b87215a110412a80630e86226c1a4401187b2004413f40259e3207540b0805c804720dc0008015003a009401683870046013c5148a2f144e28c460d8a15132e2e4406e8aff155629f458081730d520d6c16387a11c1e2d7c3a987e903c614d4a638a63017a021c32683b901ea01dc0bf8132805b20c41b081d5013a531cbe84025906e03745148a2719c628bc5c88a151462000400a888311aa0074011804f15fe2b845558be314360b940128a7d00862afc01688b31c6e2dec3c2870126e22434292924c805b29f41ad8aff160205cc3d082c716be1d4c06b4025804600545558a290002220c46a804f15fe286c1718ae1144e338c5178b9103ee01d40f08abf2b5a1edc242867911963eea011c2e9002a20c400083d90806004490b8ca3028a0ad44ab809b2afa0ab46c68b2d0691007657e80dd002a013c2bc801d004620dc5148c1b0b5601ac5178b91142a289c9ba82e905f600941b28187001252144398bb8804b00540278579008a2aac54880311602306c2d4844d0b5601fc671896b0e3a2b843508beb22ea5a7c17288c9133e138c30f86250cf2048c042401d808a0054011803105f6013c32393b101ba15e441b864d0c9228a45178a2714662c045558a1517222a4446e801d030e0024a42876f26fe21cc5a486a10362114c2c8897d296e0b94469802c803b00540118031009e03745808837146623740228aab0af2289c5488ce3145e2e444cb8a151452306c64886490c9a0bec57086a1011a2fac8ba82e5004a0d2c1ae8acf10b624a44d18761003a3a3a012c6a1005a4bfc366876301b2640c0128e54805b113493388c3058a0edc0a8808480472bf457f80450002005401180dd002a22ccb0586470002220c1c388d5177e19cc17d804f155620dc3518a29144e28cc60d896b12fa2a4446e807f0b5216ac310861f070a0b940d1844d024603e41c084dd118a23343ac82371672240c14a807d06ba105a011cafd15fe) (ReplayFast.packedGroup 6 0x2e4450a895b0d7e20c4441805101ae100c077879f0c52052c3448043102a3c9c02e405180022a546898a3311ba28a44b3895b009e15e41a882dd203a01440148ccf060e1ab402c4071800201240058a951a26013c01a80f10af201b407a836480db28bc5c88001152a002c0928121023e1bc4053404980022a541e5803506a2013c0a88c46806b01cc0008a9506a2004401a8d13016e28a201ac2f100ce100c418804f1f5204f443b82ed1e5235343e6811902720cd409b4001812e2c1c01a8073152a000403680cc8003000454a4015858e005491180868003002c01a8b0703b220ec5138c0b2ea601cc000801115c2097c580935b1c26357414d86730c8e101a01ac001006a2c1c0398a9503b220ec5138c0b145e2e445148c43190203345a1919b0eca2b4453192db2dfa20545b8403580e600d4881800b03b2004441d8a2918862aac0a4904d15fe1d3c5804035952a002c0ec8011027e20ec51988dd144e302c5178b911452256c0fb8b07085e00d4444825f0292051a01ac1d90022002c8768149155500065838035000201cc02480cd152a01b60ec883b144e28a46218c8115c22d0c8cd93e10eca5bf45684049952a167c0ec800b107628cc46e8a2719c628bc50a8a2918862c1c5708049019a01ec55f919b213a01c41638e551aba1b74b60404983b2002c41d8a3311ba289c6058a2f142a1274580909d14fa479c8bb82c71aba1b740434001806a0764583800100e62a5453e81d9001620e45148a2f1902310c50a8b43019a466c3b2909d15a2395464985372df90006008800b210219cc0368049022a0002036d08106fa15542fc80b508a25164661800d00d90126008800b124a191c6498c47079641fa01ac1d900222c1c0fb804900f6127404f8073152a076401a8ad080f72c1c0668ae1157e076441d8a27181601ec4b087fa819b002c580404983b2002c58388391452289c605804905e24efc1f697528093002c0828049152901b6005809920d901a63398020802b20fc518890f145e23645148c4302ae004c00a80cd10d204ac097825a802b289c6058adf002601b403488c7144e302c51788d9020e2ce444491b7002901a641d8a31121e1a0403441578ece0b0c433826f1fb501b63b2855f1c2e14540364155967a00ca0a9c86502a3192c568414f969a02944a6414d8a2e27fa0a4c83305e2162c66941458d020fec445413f8bea055a09ec831295e019a09bc359005d00d6005883b1452310c9528a27181628bc50a909d15c22c0484a919b006a0192080cae1157e2bfc36881ba81f70f149a0400b812e076400540ad83de08aa005c09700e6002c0188067015901260248aaa811710049aa40758d5228a45138c4313ea302c43287270c2a36c2022cbc50026079c10286fa8043310c4fa88650e4e191c202400b812e2c1c0109103001604f435f87db15a22a540398aab14fa0f2ca1d8c47145228bc5138a330ca619543258c4312b62e4460588dd1686509c5c5844b15fe4ea402281b907a22b841558b7100e9011603c82a3023603440454021812e2c1c0fb800b01f2008454a8ad100e60f2c41d8d5d147628a45178a27146632043298655188627d45c88c0b11ba2e84a138b8b07da01143688aff32b61aa48cb875b136e480c498853d190a553c397404580e62b4454a8d5d0c9620ec5138ce31452256c62186550ca6191c1e58a3b027a1afc3ed871d00f20a1c9d48d4d0236022c1e88271054e011457090951b6a241433985d305be493a045c2f10236012c01f80fb08020eaa010ca9500e610bc555400b812e2c1c045859f027a1afc3ed8101107628a45178a271722302c54a807315c229f4a13896300421aa43d9800b1b3504060459103155604f42c58a9500e629f4a1d8a271902302ca13883305e2039c17a8cd315fd039e17888330b1651442f386b5015e06141d8409d85f200ba045ca95160e01cc073883b146623745138a2f172228a44ad813d00922aac60580f903ee051c17887030d661dcc748813f0dce027414c843508de20740e995bf005e022c08040e7828a20ec5138c0b145204f40398c4300922d0c555874b05e206cc23680f91c9e1664113888711161e7c1f682cf026e3cdc0738bfa828b2a540398b07027a03e40a2883b146623745138c0b145e2e44514895b106610bc0fb8aab05e204fc0a3c6d132b62bfc55f88892e4e057c1bc83cb06fe257a0a2c70308da17d449285a30f2a1664887802f1c0e0874109413f8e061dcc669829910ed04f60088096823b20bca7a8c45173a17f408e4001800206aa041c0010105019e000806681df000407740e78002039a09dc001051504de0008c5a826700045c241278002563a092c00111dd048e000840e82430004bb0411f8002643208ec00102f104660008f7c822b0004861411180024102084c00122310416000976e820700045a940ff800263c207ec0012e9d03ee0008f7e81f3000408140f580020482079c00114d903c60008ada81db000458e40e980022b22072c00115d5037e000867081bb00041f440db80022c3a06cc001150d035e0008ab481971dac49640219886350c5a18519009225ac4ad8a27146632046058ce311ba2e848f38963284e2ce4478897f1302260c490876d004251dc1388657030222545d3408d9072324c70b8a290c2a577a008cafd0002)))) (q (q (ReplayFast.packedGroup 6 0x21e06080bc803300640394049800201e40244061a1d64a6200cc019002e0184583801d002e00a415380718002071c1184029802e01e408d80290085018600080931a1a34bc69d93cd01aa0c0c2e5821508c60c72024c25319c21aec9e6877706ad0066000808f0e1e00642e880b904160a9c5688b07106e28a46488a2f1722310c6408029008605d481c8aff15fa194c57080c72c5e0ff2021c001002e01e463b83ed0802437401f8673019d00a600088371452310c00b83b3279a35648b387770047191c075401da1d6007200bc00100520d2c021804f002e234c174883100c2008c0ea8f192962040c0a183b301ba0a04056802519a6077404380712bfa0122038c0011e3252c40a193d301fa07540818703092a01c4238408788120002011c0610046021a030c01700520d740794023808600c48758029002e08a40008029002e010c01881dd0d460ba41a58112802f0004014802300c2041c05b834b0086005c02780bb01c2192c1748d5906de02fc1d9874f03ae073c4e68973122a3b4a030c0430fb600a401180b7009e02ec07080c100c103360b38000816f008c00b80b70085008e00080170086013c014834b03aa33a4315802301e23c640818579121502fe0008043009e192c014834b1ab220dc1d98a290642306c0b240238002008c00b80290696075431581f319d20304021804f05d220c4a588103076603f437592991ab203a4238874f0c96058478640a18bfe0002011c01700520d2c06c4017802e008c01480bb010f342c06640238052005c01180e1008600c409980bb06de013a011c0010052005c0218031026602eca4c8d2e802f010c0278087002e008c41b8a291836310c06680be8047000404382e9008634344a18d2f00be03f4093816927d2035a00bc0870086013c0188017106e28a460d8023017d005e000804300620ba44a18d2f00be06c41d99039002e4a646dc80da810f021c41b8a2918860334039408780e6000402180a10062005c0478087009d04568758087810e20da089c001253251ac6dc410786b62a0a082c35d0245010e0218b07323a20da07fc0010a4a148c0b440bf817e036a070c35b14ed036600082e9015708e405540bb86b60362021c04305e600a205ac15111c5010e03980e10086000405a8a75106e28a45178a271722302c05d40e1816a03840a889ca81c30004174802900be37ea05ac0e1016a010e0008837144e302c58397c700861ecc57e8cd115fd010e41b8a29144e338c6058a2f19221a845558ae115a24254021903a816b00a46fd8001054620cc2e882b3022e02d41e1840d0be605b48a581c881c300040148a751bf60004014834b0482023c697894301fa049c0e880e1005d017e02f800081f720dc5138ce300c22b348f48ab881db2a241af8a6e8177310c57e8aab01f602ec58340e5a0a215dc0324023a1d6324462188671da60eec55686a30045035e12c800080f7000415381c71941016e15b805a809307f4558402da48220e2014c073005a03d406b8049009e2c045558a631072029473183bb1452289c51986511886338c46e919d1e8e00a403d88e515fe23c41b28be315c1035e039804901ae039441c8a29188602dc0278aab2aa62b4205bc831016d034e000846d0126180c8bd85cd10ee339484780d281d3018456b40e5805a20e45148c430199035e000802d0092013c1b688391452306c62180cd03aa33a4315871f0e961bac223941f15a103365558b012dca2bf2016c02d00e502fe09d80e881432ccc000407180020ba40ea83f904063c64a588361198e03f40a18b81005e554416887c90ad20882016c049006202fc0168070813712145f180a080e301240278839145228bc5138a3318862e4467188dd14c62aac38f8e630776194403d8aff15c21d6c1bf8be311e100b605f809b009200c40278839145228bc5198c4317222374038802d1556298c731864f0ca22bfc53e8abf0e3e0eec3ae961d06f201ec4a6402d800229d40164071809e1c040388aab06ea2b4205fc09b0092000406087db009e0ba4418823906c602ac05b80bd80c22b4205bc00106c60ba44a18d2f0126073c093935710ee172c23397b881575a8400040a784860002050cc0d0089027e0308a5c8137012401893fd1071021e5148c4302a50126024807280ff0b04138820680932c1c024993880f70fc49ff4049960e012407c8001107628a45138c4318161c7cbe3874b0f3e1ecc57f86b319a21d0c3a0809b2d4a1c04a9d405d85461acc02e40718002086c4c981fa80db0004151823900bb64fc00040518f5250aa024c073160e01245569889182220e47318a29144e28cc0288c431816237494e9091280a016628c93a8809320e45138c0b0d4228bc5c8948b1452324462180c71466237455580bd0092051446d805187e65152024c3bb07e62e2c96f404395221a845c8962f05ca2e5c52b8cdb00fe028405540358002014c4a1401185f60002005c961029d000604b800110622a54027800b06a2004435f8035009203b40788d130af228a45178a2718362854671806d0e3a1acc4f2807101ca2f8c05f804307660ed41e380d708060bc40778f290f3e18a4089814b01fe05343444043801601240768001152a344c5148c1b009e00d40788071017e03945138ce317c615e4036835100221c7451988dd145e) (ReplayFast.packedGroup 6 0x63c0a588df0c5227dc004401f802207dc000801f21d640e401787db00a604140238839005a385c6db83cf079a28a4513865302023244621818f0b42237a017c01f207243ac00881f7000200cc41b9299145228bc5138c811922310c4fa8b91181605d401781310c96194c1e68027134200d401e803f0d9211346dc81dd09260634080403591aa00d4588403f803e43ac008929903ee20dc514802f188605d43298a27181628bc5c88c81019200f201acdb9006a40ea019c01f21d600440fb8001002e02dc04788330116540401f8837253228a41d98c4302ea00bc323864b05460f0c0ed832d061651d418e80930175007e0848011003e1c740fb87db005e015c0008837145228bc5c8896b1886306c00b83770012192c97a92f9013e51241e685a910ca01bc28b81292752009c46880051cda1b044d089190066150402a4057811e0044000807b005300a4583401f8002017c08288391452289c6058a2f1722310c60d81230022044400b80b7011e20cc0459501007e14c402b864b0af24be44328c7513f609cc32c851716c2239400f896111e1015e04788332a0202dc045803f00e2329402b804b02160c74117852901bd00be000802f14b9017e02f87db002207dc0008017016e023c41b8a291836310c04f802f25ea4be403583b3017100be56e802f15a50156271805480bf005c03c8057854602dc04788330116046c068803e802300440478017016e015c94c81b107660302023cb0b1622064c5844041a07200045888b09206e08a40464011802220dc5178b9100821f6c00b808f01ae532420188310d3e078c6c880ee80831f6c0844011a1d600440188b00805f0d740644011800237ec0178839145e2e445138ce300be28a46488c4321d6005c38e859f03ee00041bb806d15da2c44537857f0ed61da4350819917c6303446f8a0b0082011ca2a80cb11d2004459c898908ae121414f406d83ee032457e405f802e43ac2c580b7011e01c4a28883301ee1ae40a38343026e07e2017d0eb03ee00040178b0b0cb20414064402f8536005c00080b701e2035403c80e1005e0eac04a82f928e10006000807280a72b740c98ad4806b063c080401f975e2c2a005cb610015006605b829b104d00060008019002e03d40298b07003e017c01a8837144e302cba98a29183628bc50a8c4314fa2c0484e8ad115c20d6c1fa942b01c9014e201883108f2038c07e8dfe806b020c00fc017010e046408f80b5003e00d4a3494c900bd00d600b811f015a0ecc00c80d3028202644f88106803f046400c80ab0f96007a000c05300da054407580350032005c05b8087019a44bc0538001160e0fb404c80c1052e0ecc876947c80db01b401a40eb80a600d4041c019002e02dc041813f015604e409283b3027603ac94c874b16021bac3a797d908ca2bfc9e8811680a704ac01ac01901ea005c01a805300be047408a405f80320422029c019009e042201ac017016e017c01a4019802e006401cc03100cd00060298000804b00940004011802200e20acc33d0001055e24a800082a7095c000414f857200020a6c2770001051e1c88000828b52c4000412d825a000209ac1350001043e08780008287334400041418472000209fc639000104ee3158000827307cc0004137964a0002099c247000104be53a80008257313c000412787f20002092cc21000104864c98000823f34bc00040898112000208cc9430001045ea4a800082273284000408180220202083cc550001040e31a800082030044c8140ff9e32000207ec489000103ee6f0800081e7363c00040f199920002075d4b9000103a6c0e800081c34f3400040dd998e000206dd3cf0001036600888f6819f33640004095812a0002060c319000102fe18a8000817b0c7c00040bb8642000205cc31b000102de1758000816b0f5400040ad87ae0002055c1d50001024e0e38000811f0d84000408786c60002041c36d0001007e000801705d6526449b401980e62c1c00f80870032000400b82eb011e1f6c060823908ba1e1c04180fb1a5e0eccbb4896c810700041b1801705d6020c02980b48057000402482a71cbd007e0008093010e005c1758019011e007c1b1823908ba00ac3c380ab028249cc080804900f2046c1ab80ad054e0e5c02140ad80020bac024807905520a9ca4a83ab06620c5c39140ab8002117411c8d2f060625b2049c06d0031023e000836d0155021e00c8017000208e473b845c80330064039406196c2021a02dc64b0c9e29dc56980e1289e083c059403da0722c241e6801d96e20ff200cc7db0182007405e8019007a0004049801705d60d8c4a18d2f14124a441d9819d1ab24a6416586470e9643ac2e5919104c9007601e805b160e02dc00e405b80320004049801705d60d8c6978a0907660124030403d960e00f402d4087879e236a01ec7db010e000400b8d2f07664f34bb4803c80b7006441b8a29188602dc8b38017011e2bf441b8a2f172228a46218ad100b6512453e835b079a02b205bc0170052012415340ad95c215dcba2806480b700041b182eb225e016caf7408f8002024c14d86033036172417c830308be00bcc0a81cb063a08fa00cc073011e03e400c87db018202f4000801705d634344a18d2f00be0ecc9e6929901fe20dc3a58a2f043e2e443cf8c3e811f000400c808f0fb6)) (q (ReplayFast.packedGroup 6 0x2b4400280091072289c6059427146623745178a151452310c001975307ee2c0402887a9004e2b8456f800b002a29f2005c1f7024e1fec55f4009800a20e45178a151452310c0018007001e002cbd48009003a219a005c003000e20e45138c0b2f1a3164876800d07ea20e45148c432892000c0038a27181628bc50a801716260ceca15800b2406116c34f8e3e801f2c1c0028003000e003c0298ad6801f001400180071072289c6058c590ce620cc00b801f01ce006432380a0800f20cc0008017016e05240038cd30efa329407080e901e60c9c7944005801e004c0028011160d00761d9814480230074006c839144e302c0088a29188651245178b910d5242445b883f70019007641c8a2918865124000859f146623745138ce3181628bc46c80030d7e299c572942723ce15dc4e08b9700ca23c41e68c9b130a4a643a5940507da0074540803500fe031406189af1bb2121c22c401d8002005c05b80ab011e033c06e8342801f2c1c00988391452306c5138c0b18865124007864b25f24fcc8f78b6118ea09cca13908a801f000c3b980170d664a5402482a700860ecc07080231ab100364788b390eb6385c51d865306e5001600988391452310c001800d001e0004537944916321aa42cf85cf145e2e444b58c1b002e0ddc00e864b0af24bd470b80fb143601bc3ad84b5011e03644c68a89000a063c736819517e6122a007c59f0fb6000c00b801d1072289c6058a291886306c00186bf0c964be49f98273289231d428b800f2751007641980b70546116c2f386b5015e0c74c1880890f2a006c09680bf05de146c222401b8266055c69182148027004c5684019853600642f386b50035004e00e80131072289c6058b0700421b440f24021853600740098839144e302c00b8a2f172228a44fa8377284e2b84cad8aff0da2258c8f386730d52364c7828021006e23ec3ae894b13421312013c00114c500760098839145e2e440018017004e2b74afd8f0915aa324c37a867308f64c1c22d80b10039009e0018017025e039c583801f907202c457f86d1003b289c6058a2f1722509c225807480272b4400e80030d661dcc0a1871d0fb620e4518890f144e338c6058a2f1722265c46c8a2912d6310c35f80171c9e007c058803323de2d84a1388eb1206009c0148a791576004c022808100562224208929910d200d402c402b907200ac5138c0b284e28cc46e8a2f11b228a462186f3110a1a349f784150166193c434402b944e302c51788d9110e222c37984130d1900a600b837717a2564c99c857f0cee1e7c05190fd201d009e0008a5f23d2296a00fc29b00f200ac06a80f916b2607c081401d800600363b98017000f1acc02e9451194a281c0068159000e4f42008c3f52001000e0018072801f024447240038006005c033800f0006013c00880010e3a00744698839145228bc5188c91188628545c8890f003e385c433864f0ca2192c56b8a5d15a629dc1e6876f25fe3a1c70a88c711d208242508b39120205f4040401f804e129200ec0170006004441b8a291886007443383b316e602dc20188311e5221dc0a6401d8f96003e0018039002d00265448b1f20de2c62001c00921d60044000800f0006234c0168e168007003c004903921d600440008017016e0ddc2cf88d3008220f470b8a3b1b7228a45178a270c9e19441d983cd036232444fa8b91181623a405e86c9131201ac0178a8914de2c640da961d0b0a02a45068003009a323422b400f801240e487580110002007c469883d1c2e4a641e68a2f144e28c40988b9119c6243c007801d15ba2a2453784af1632235457686532c3a169c5f588c726c22ce200ec01f00220004469883d145232440048aff15fa00746bf8ad0801f004400490eb003e0004469883d144e302c5148c911c2e40e4151800f29f22c1c00ec0110002234c41e8a27181628bc5c88c8121d64a641e6903915fe0074568401f801240e487580110002167c14d88d3107a385c94c8a29144e32446058085001f40e48758b11161240dc0348db08013042438e80110002003c00f8029001200ec41b80271452289c52e8ad314ee2b34966802d042d00ee000801115ba2a245888a6f01da2bb43258c2b1bae20f43508455089a01dc0378a29145e289c9af8c9111b22e4467186cb21ae4d1c5f180cb167100a600b8049054e00a200fc00f0e3a004400088d3107228a45178a271722302c00f802d1c2e311c139802715ba0184569402d80b631ea00fc2a30051003e00b800f002200b400f403584da09c4a66403380022a245378aed01362b2a017cb6111b500b6008800111a620e45148a27181628bc5c8896b002e00b46238ae10766054c583402d992219445708afd14fa2c1c4b190fb11b5007e05b829b01aa01e40708f7907564a44060832b0299003e00880f9002e007c2c580b71066457c07b8fa9030a60c4007810d1ebe053cadf803b100e06842a58346803f162c05b80d500f2038428d8f790096092c04e4011802e007c033801f009e1c7400880278af2192c00b8377106e356467e8a29079e0f3460d8c4312d64bd44328517004e23444d08919259610940aa40118022007c018804f03ee000400b8a5d15ae12945698f3d1b4a0d740528a2b1b6e28a45178a270ca232446218a151722385443380c70ede0ecc472810111e2) (q (ReplayFast.packedGroup 3 0x3840a2827f1ce6485a005c13d1062100c01886b3016e009497380ef069218a408780628013001400b8067000a00c400b80030d6603d405b8403106211e407181350c5205bc6a6400580e6002400280030002300c469800b000605141d981511ab1002e00088d301fe005c0a280ad27a651d41a580ab0226036c005800d03ba064c1ae8a68801b0aa4a5786af0661002e0a280ad0f2a050c00d4009800a0d2c0018001002e234c05580ff028a036c09083b308de3d2494c4005960e002400288391452289c6058a2f172228546219449284e2c0419d80510f52304470988e5118e48f449891fb16e201f45e14009960e) (ReplayFast.packedGroup 0 0x4b8017000a019c0048005009e000c0008017027a001c19c800b0efa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441063 : (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) p2441063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h32 h44 h48 h51 h52 h58 h59 h61 h64 h91 h112 h115 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2902,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z973 u52 52),Z3817,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u91 Z1572 91),Z2263⟩,⟨⟨(R Z446 u2 2),(R Z3210 u122 122),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1097 70),Z4043,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1751,Z2401⟩,⟨⟨Z607,Z3415,Z607,Z607⟩,⟨Z1275,(R (R Z4143 u48 48) u112 112),Z1275,Z1275⟩,(R Z1903 u69 69),Z2685⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3627,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1434,(R u57 Z2078 57),Z2787⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2942 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z3840,Z992,Z992⟩,Z1640,(R Z2299 u61 61)⟩,⟨⟨Z474,Z3255,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4062,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1812,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u6 Z635 6),Z3469,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1321 u122 122),Z4165,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1941 70),Z2704⟩,⟨⟨(R u65 Z826 65),Z3670,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1465,Z2122,(R u51 Z2807 51)⟩⟩,⟨⟨⟨Z368,Z3083,Z368,Z368⟩,⟨Z1031,Z3877,Z1031,Z1031⟩,(R u65 Z1684 65),(R Z2326 u125 125)⟩,⟨⟨Z527,Z3317,Z527,Z527⟩,⟨(R u32 Z1174 32),Z4106,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1840,Z2547⟩,⟨⟨(R u70 Z674 70),Z3512,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1370 91),(R u7 Z1976 7),(R Z2747 u125 125)⟩,⟨⟨(R Z866 u2 2),Z3722,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1488,Z2161,Z2830⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3158,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z4023,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1722,Z2363⟩,⟨⟨Z574,Z3351,Z574,Z574⟩,⟨(R u57 Z1226 57),(R (R Z4124 u48 48) u112 112),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1874 u5 5),Z2583⟩,⟨⟨Z709,Z3569,Z709,Z709⟩,(R u91 Z1403 91),(R (R Z2033 u8 8) u48 48),Z2765⟩,⟨⟨(R Z897 u66 66),Z3778,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1526,Z2203,(R (R Z2880 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2907,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z978,Z3823,Z978,Z978⟩,(R u91 Z1578 91),(R Z2270 u112 112)⟩,⟨⟨Z453,(R (R (R Z3233 u59 59) u61 61) u64 64),Z453,Z453⟩,⟨(R u70 Z1103 70),Z4047,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u51 Z1763 51),Z2420⟩,⟨⟨Z613,Z3427,Z613,Z613⟩,⟨(R Z1293 u58 58),Z4148,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),Z2689⟩,⟨⟨Z792,Z3635,Z792,Z792⟩,Z1449,Z2086,Z2792⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u121 Z3026 121),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3859,Z998,Z998⟩,(R u1 Z1650 1),Z2303⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R Z3259 u125 125),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1144 71),Z4081,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1825 u44 44) u52 52),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u6 Z647 6),Z3488,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1354 91),(R u70 Z1949 70),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z834 65),Z3701,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1476 u125 125),(R (R Z2138 u44 44) u58 58),(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3087,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z3881,Z1037,Z1037⟩,Z1695,Z2334⟩,⟨⟨(R Z551 u44 44),Z3321,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1186 u8 8),Z4111,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1845,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z682,Z3521,Z682,Z682⟩,(R u91 Z1374 91),(R u71 Z1991 71),(R Z2752 u125 125)⟩,⟨⟨Z875,Z3737,Z875,Z875⟩,(R u32 Z1493 32),(R Z2167 u122 122),Z2840⟩⟩,⟨⟨⟨Z417,(R (R (R Z3181 u58 58) u61 61) u64 64),Z417,Z417⟩,⟨(R u6 Z1069 6),Z4028,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1730,(R Z2376 u112 112)⟩,⟨⟨Z578,Z3375,Z578,Z578⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4129,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1880,(R Z2591 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3593,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u91 Z1410 91),Z2043,Z2770⟩,⟨⟨(R u51 Z911 51),Z3786,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1531 u96 96),Z2217,(R (R Z2884 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2911,Z141,Z141⟩,⟨Z982,Z3827,Z982,Z982⟩,(R u32 Z1590 32),(R Z2275 u112 112)⟩,⟨⟨Z460,(R (R Z3237 u59 59) u61 61),Z460,Z460⟩,⟨(R u7 Z1116 7),Z4053,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1777,Z2425⟩,⟨⟨Z622,Z3439,Z622,Z622⟩,⟨Z1301,Z4152,Z1301,Z1301⟩,(R u6 Z1920 6),Z2693⟩,⟨⟨(R u1 Z802 1),Z3645,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1453 u61 61),(R u121 Z2100 121),Z2797⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u121 (R u91 Z3038 91) 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z3863,Z1002,Z1002⟩,Z1661,Z2309⟩,⟨⟨(R u91 Z506 91),Z3291,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1152 71),Z4086,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1830,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z653 6),Z3498,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1358 91),Z1958,Z2729⟩,⟨⟨Z845,Z3710,Z845,Z845⟩,(R Z1480 u125 125),(R (R Z2143 u44 44) u58 58),Z2815⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3097,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1045,Z3885,Z1045,Z1045⟩,Z1705,Z2339⟩,⟨⟨Z556,Z3327,Z556,Z556⟩,⟨Z1202,(R (R Z4115 u48 48) u112 112),Z1202,Z1202⟩,Z1849,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z694 7),Z3543,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1388 32),(R u71 Z1999 71),Z2756⟩,⟨⟨Z882,Z3746,Z882,Z882⟩,Z1499,Z2181,(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z428,Z3198,Z428,Z428⟩,⟨(R u6 Z1076 6),Z4032,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1741 u66 66),(R Z2381 u112 112)⟩,⟨⟨Z584,Z3382,Z584,Z584⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4133,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1886,(R u51 Z2610 51)⟩,⟨⟨(R u71 Z729 71),Z3613,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,(R (R Z2062 u72 72) u112 112),Z2778⟩,⟨⟨(R u91 Z929 91),Z3792,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u32 Z1537 32),Z2221,Z2889⟩⟩⟩,⟨⟨⟨⟨Z187,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z187,Z187⟩,⟨Z987,Z3833,Z987,Z987⟩,(R (R u32 Z1610 32) u64 64),Z2281⟩,⟨⟨(R Z469 u66 66),Z3245,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1124 7),Z4058,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1797 u67 67) u115 115),(R Z2431 u112 112)⟩,⟨⟨(R Z630 u69 69),Z3446,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1317 u122 122),Z4161,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1925 6),(R Z2697 u115 115)⟩,⟨⟨(R u1 Z811 1),Z3658,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1457,(R u121 Z2107 121),Z2803⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z3873,Z1019,Z1019⟩,(R u65 Z1676 65),Z2317⟩,⟨⟨Z513,(R (R Z3313 u96 96) u112 112),Z513,Z513⟩,⟨Z1158,Z4102,Z1158,Z1158⟩,Z1835,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z667 70),Z3506,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1366 91),(R u7 Z1968 7),Z2738⟩,⟨⟨Z856,Z3716,Z856,Z856⟩,(R u32 Z1484 32),Z2152,Z2820⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z3101 u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z4018,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1716 u2 2),(R Z2353 u48 48)⟩,⟨⟨Z563,Z3335,Z563,Z563⟩,⟨(R (R Z1215 u72 72) u96 96),Z4120,(R (R Z1215 u72 72) u96 96),(R (R Z1215 u72 72) u96 96)⟩,Z1854,Z2573⟩,⟨⟨(R u7 Z701 7),Z3563,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1392 32),(R u71 Z2004 71),Z2760⟩,⟨⟨(R Z892 u66 66),Z3757,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1514,(R (R Z2195 u44 44) u59 59),(R Z2858 u115 115)⟩⟩,⟨⟨⟨Z437,(R (R Z3205 u122 122) u125 125),Z437,Z437⟩,⟨(R u70 Z1089 70),Z4038,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1745 u66 66),Z2395⟩,⟨⟨Z596,Z3388,Z596,Z596⟩,⟨(R u121 Z1261 121),Z4138,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1895,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z739,Z3617,Z739,Z739⟩,Z1429,(R u57 Z2070 57),Z2783⟩,⟨⟨Z952,Z3806,Z952,Z952⟩,Z1549,Z2253,Z2894⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2903,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z975 u52 52),Z3818,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u91 Z1573 91),Z2264⟩,⟨⟨Z448,Z3211,Z448,Z448⟩,⟨(R u70 Z1099 70),Z4044,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u51 Z1752 51),(R Z2404 u48 48)⟩,⟨⟨Z609,Z3417,Z609,Z609⟩,⟨Z1277,(R (R Z4144 u48 48) u112 112),Z1277,Z1277⟩,(R Z1904 u69 69),Z2686⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z3629,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1439,(R u57 Z2080 57),Z2788⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z2943 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z993,Z3841,Z993,Z993⟩,(R u1 Z1644 1),(R Z2300 u61 61)⟩,⟨⟨Z478,Z3256,Z478,Z478⟩,⟨Z1132,Z4078,Z1132,Z1132⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z638 6),Z3471,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u91 Z1350 91),Z4166,(R u91 Z1350 91),(R u91 Z1350 91)⟩,(R u70 Z1944 70),Z2706⟩,⟨⟨(R u65 Z828 65),Z3689,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1466,Z2124,Z2808⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3084,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z3878,Z1032,Z1032⟩,(R u65 Z1685 65),(R Z2327 u125 125)⟩,⟨⟨Z532,Z3318,Z532,Z532⟩,⟨Z1176,Z4108,Z1176,Z1176⟩,Z1841,Z2548⟩,⟨⟨(R u70 Z676 70),Z3514,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1371 91),(R u7 Z1977 7),(R Z2748 u125 125)⟩,⟨⟨(R Z868 u2 2),Z3724,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1490,(R Z2164 u122 122),Z2834⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3178,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1063 6),(R (R Z4024 u48 48) u112 112),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1724,Z2365⟩,⟨⟨Z575,Z3353,Z575,Z575⟩,⟨(R u57 Z1234 57),Z4125,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1875 u5 5),Z2586⟩,⟨⟨(R u71 Z714 71),Z3570,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1404 91),(R (R Z2035 u8 8) u48 48),Z2766⟩,⟨⟨Z898,Z3780,Z898,Z898⟩,(R Z1528 u96 96),Z2205,(R (R Z2881 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2908,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z3824,Z979,Z979⟩,(R u91 Z1579 91),(R Z2271 u112 112)⟩,⟨⟨Z454,(R (R (R Z3234 u59 59) u61 61) u64 64),Z454,Z454⟩,⟨Z1105,Z4049,Z1105,Z1105⟩,(R Z1768 u3 3),Z2421⟩,⟨⟨Z616,Z3433,Z616,Z616⟩,⟨(R Z1294 u58 58),Z4149,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1914 6),Z2690⟩,⟨⟨(R u1 Z795 1),Z3641,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1450 u61 61),(R u121 Z2093 121),Z2793⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u121 Z3028 121),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3860,Z999,Z999⟩,(R u1 Z1653 1),Z2304⟩,⟨⟨Z501,(R Z3260 u125 125),Z501,Z501⟩,⟨(R u71 Z1146 71),(R (R Z4082 u48 48) u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1826,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u6 Z648 6),Z3489,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1355 91),(R u70 Z1950 70),(R Z2724 u61 61)⟩,⟨⟨(R u65 Z835 65),Z3706,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1477 u125 125),(R (R Z2140 u44 44) u58 58),(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3088,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,Z3882,Z1039,Z1039⟩,Z1696,Z2335⟩,⟨⟨(R Z552 u44 44),Z3322,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1190,Z4112,Z1190,Z1190⟩,Z1846,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z686,Z3524,Z686,Z686⟩,Z1375,(R u71 Z1993 71),Z2753⟩,⟨⟨Z876,Z3739,Z876,Z876⟩,(R u32 Z1494 32),(R Z2168 u122 122),Z2841⟩⟩,⟨⟨⟨Z421,(R (R Z3182 u61 61) u64 64),Z421,Z421⟩,⟨(R u6 Z1071 6),Z4029,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1731,(R Z2377 u112 112)⟩,⟨⟨Z579,Z3376,Z579,Z579⟩,⟨(R u121 Z1249 121),Z4130,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1881,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3596,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u91 Z1411 91),Z2049,Z2771⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3787,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1533 u96 96),Z2218,(R (R Z2885 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u57 Z2926 57),Z161,Z161⟩,⟨Z984,Z3828,Z984,Z984⟩,(R u32 Z1595 32),Z2276⟩,⟨⟨Z463,Z3242,Z463,Z463⟩,⟨(R u7 Z1118 7),Z4054,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1783,Z2427⟩,⟨⟨Z625,Z3441,Z625,Z625⟩,⟨Z1306,Z4158,Z1306,Z1306⟩,(R u6 Z1921 6),(R Z2694 u115 115)⟩,⟨⟨(R u1 Z804 1),Z3653,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1454 u61 61),(R u121 Z2102 121),Z2800⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u121 (R u91 Z3041 91) 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z3864,Z1003,Z1003⟩,(R u65 Z1670 65),Z2311⟩,⟨⟨Z507,Z3292,Z507,Z507⟩,⟨(R u71 Z1153 71),Z4087,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1831,(R u121 Z2519 121)⟩,⟨⟨Z656,Z3500,Z656,Z656⟩,(R u91 Z1360 91),(R u7 Z1962 7),Z2732⟩,⟨⟨Z847,Z3712,Z847,Z847⟩,Z1481,Z2145,(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3098,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1048,Z3886,Z1048,Z1048⟩,Z1707,Z2346⟩,⟨⟨Z557,Z3328,Z557,Z557⟩,⟨(R (R Z1210 u72 72) u96 96),Z4116,(R (R Z1210 u72 72) u96 96),(R (R Z1210 u72 72) u96 96)⟩,Z1850,Z2568⟩,⟨⟨(R u7 Z695 7),Z3550,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1389,(R u71 Z2000 71),Z2757⟩,⟨⟨Z884,Z3749,Z884,Z884⟩,Z1500,(R (R Z2191 u44 44) u59 59),(R Z2854 u115 115)⟩⟩,⟨⟨⟨Z431,Z3199,Z431,Z431⟩,⟨(R u6 Z1077 6),Z4034,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1742 u66 66),Z2382⟩,⟨⟨Z586,Z3384,Z586,Z586⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4135,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,Z1889,(R u51 Z2613 51)⟩,⟨⟨(R u71 Z730 71),Z3614,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1421,(R (R Z2063 u72 72) u112 112),Z2780⟩,⟨⟨(R u91 Z935 91),Z3801,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u32 Z1538 32),Z2222,Z2890⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u121 Z2936 121),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z988,Z3835,Z988,Z988⟩,(R (R u32 Z1611 32) u64 64),Z2283⟩,⟨⟨(R Z471 u66 66),Z3246,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1126 7),Z4059,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1798 u67 67) u115 115),(R Z2432 u112 112)⟩,⟨⟨(R Z631 u69 69),Z3456,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1318 u122 122),Z4162,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1935 70),(R Z2698 u115 115)⟩,⟨⟨Z814,Z3661,Z814,Z814⟩,Z1459,(R u121 Z2109 121),Z2804⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z3874,Z1022,Z1022⟩,(R u65 Z1679 65),Z2320⟩,⟨⟨(R u91 Z516 91),(R (R Z3314 u96 96) u112 112),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1163,Z4103,Z1163,Z1163⟩,Z1836,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z668 70),Z3508,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1367 91),(R u7 Z1971 7),Z2739⟩,⟨⟨Z858,Z3718,Z858,Z858⟩,(R u32 Z1485 32),Z2154,Z2821⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z3102 u122 122),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1055 u69 69),Z4020,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1718 u2 2),Z2360⟩,⟨⟨Z567,Z3337,Z567,Z567⟩,⟨Z1216,Z4121,Z1216,Z1216⟩,Z1860,Z2577⟩,⟨⟨(R u7 Z703 7),Z3564,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1393 32),Z2005,Z2761⟩,⟨⟨(R Z894 u66 66),Z3763,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1516,(R Z2196 u59 59),Z2859⟩⟩,⟨⟨⟨Z440,(R (R Z3206 u122 122) u125 125),Z440,Z440⟩,⟨(R u70 Z1091 70),Z4039,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2396⟩,⟨⟨Z599,Z3390,Z599,Z599⟩,⟨Z1269,Z4139,Z1269,Z1269⟩,(R Z1900 u69 69),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u32 Z742 32),Z3619,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1430,(R u57 Z2072 57),Z2784⟩,⟨⟨Z954,Z3810,Z954,Z954⟩,Z1550,Z2257,Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2904,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z976 u52 52),Z3820,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1575,Z2265⟩,⟨⟨Z450,Z3231,Z450,Z450⟩,⟨(R u70 Z1100 70),Z4045,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u51 Z1754 51),(R Z2406 u48 48)⟩,⟨⟨Z610,Z3424,Z610,Z610⟩,⟨(R Z1291 u58 58),(R (R Z4145 u48 48) u112 112),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,Z2687⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z3632,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,Z1440,(R u57 Z2081 57),Z2790⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z2944 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z994,Z3854,Z994,Z994⟩,(R u1 Z1647 1),(R Z2301 u61 61)⟩,⟨⟨Z481,Z3257,Z481,Z481⟩,⟨(R u71 Z1139 71),Z4079,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1823 u44 44) u52 52),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z642 6),Z3472,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u91 Z1351 91),Z4167,(R u91 Z1351 91),(R u91 Z1351 91)⟩,(R u70 Z1946 70),Z2707⟩,⟨⟨(R u65 Z830 65),Z3690,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1468,Z2126,Z2809⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3085,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z3879,Z1034,Z1034⟩,Z1687,(R Z2328 u125 125)⟩,⟨⟨Z538,Z3319,Z538,Z538⟩,⟨(R u32 Z1178 32),Z4109,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1842,Z2551⟩,⟨⟨(R u70 Z677 70),Z3517,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1372 91),(R u7 Z1978 7),(R Z2750 u125 125)⟩,⟨⟨Z872,Z3733,Z872,Z872⟩,Z1491,Z2165,Z2835⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1065 6),Z4025,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1725,Z2372⟩,⟨⟨Z576,Z3372,Z576,Z576⟩,⟨(R u57 Z1235 57),Z4127,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1876 u5 5),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3589,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1405 91),Z2038,Z2767⟩,⟨⟨(R u51 Z902 51),Z3782,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1529 u96 96),Z2209,(R Z2882 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2909,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,Z3825,Z980,Z980⟩,(R Z1584 u96 96),(R Z2272 u112 112)⟩,⟨⟨Z457,(R (R Z3235 u61 61) u64 64),Z457,Z457⟩,⟨Z1110,Z4051,Z1110,Z1110⟩,Z1773,Z2422⟩,⟨⟨Z618,Z3434,Z618,Z618⟩,⟨(R Z1295 u58 58),Z4150,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),Z2691⟩,⟨⟨(R u1 Z798 1),Z3642,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1451 u61 61),(R u121 Z2096 121),Z2794⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u121 (R u91 Z3029 91) 121),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z3861,Z1000,Z1000⟩,(R u1 Z1655 1),Z2306⟩,⟨⟨(R u91 Z503 91),(R Z3261 u125 125),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1148 71),Z4083,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1827,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u6 Z650 6),Z3491,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1356 91),(R u70 Z1951 70),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z837 65),Z3707,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1478 u125 125),(R (R Z2141 u44 44) u58 58),(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3095,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1041,Z3883,Z1041,Z1041⟩,Z1701,Z2336⟩,⟨⟨(R Z553 u44 44),Z3323,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1193,Z4113,Z1193,Z1193⟩,Z1847,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z688 7),Z3525,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1386 32),(R u71 Z1994 71),Z2754⟩,⟨⟨Z878,Z3742,Z878,Z878⟩,(R u32 Z1496 32),(R Z2169 u122 122),Z2846⟩⟩,⟨⟨⟨Z424,(R (R Z3183 u58 58) u61 61),Z424,Z424⟩,⟨(R u6 Z1073 6),Z4030,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1733,(R Z2378 u112 112)⟩,⟨⟨Z580,Z3378,Z580,Z580⟩,⟨(R u121 Z1251 121),Z4131,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1883,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3610,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1415,(R (R Z2059 u72 72) u112 112),Z2776⟩,⟨⟨Z925,Z3789,Z925,Z925⟩,Z1534,Z2219,Z2887⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z2927 57),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z985,Z3829,Z985,Z985⟩,(R u32 Z1601 32),Z2278⟩,⟨⟨Z466,Z3243,Z466,Z466⟩,⟨(R u7 Z1120 7),(R (R Z4055 u48 48) u112 112),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1795 u67 67) u115 115),(R Z2429 u112 112)⟩,⟨⟨(R Z627 u69 69),Z3443,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,Z4159,Z1307,Z1307⟩,(R u6 Z1923 6),(R Z2695 u115 115)⟩,⟨⟨(R u1 Z806 1),Z3654,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1455,(R u121 Z2104 121),Z2801⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3052,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z3866,Z1004,Z1004⟩,(R u65 Z1673 65),Z2313⟩,⟨⟨(R u91 Z510 91),Z3295,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u71 Z1155 71),Z4088,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1832,(R u121 Z2522 121)⟩,⟨⟨(R u70 Z661 70),Z3501,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1362 91),(R u7 Z1965 7),Z2733⟩,⟨⟨Z849,Z3713,Z849,Z849⟩,(R u32 Z1482 32),Z2148,(R u51 Z2818 51)⟩⟩,⟨⟨⟨Z391,(R Z3099 u122 122),Z391,Z391⟩,⟨(R Z1051 u69 69),Z4015,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1710,Z2348⟩,⟨⟨Z561,Z3331,Z561,Z561⟩,⟨(R (R Z1213 u72 72) u96 96),Z4118,(R (R Z1213 u72 72) u96 96),(R (R Z1213 u72 72) u96 96)⟩,Z1851,Z2570⟩,⟨⟨(R u7 Z697 7),Z3555,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1390,(R u71 Z2002 71),Z2758⟩,⟨⟨Z886,Z3752,Z886,Z886⟩,Z1512,(R (R Z2193 u44 44) u59 59),(R Z2855 u115 115)⟩⟩,⟨⟨⟨Z433,Z3200,Z433,Z433⟩,⟨Z1079,Z4036,Z1079,Z1079⟩,(R Z1743 u66 66),Z2393⟩,⟨⟨Z590,Z3385,Z590,Z590⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4136,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,Z1890,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z732 71),Z3615,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1427 u96 96),Z2064,Z2781⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z3803,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,(R u32 Z1543 32),Z2251,Z2892⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u121 Z2937 121),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z989,Z3837,Z989,Z989⟩,(R (R u32 Z1612 32) u64 64),Z2289⟩,⟨⟨(R Z472 u66 66),Z3247,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1127 7),Z4060,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,(R Z2433 u112 112)⟩,⟨⟨(R Z632 u69 69),Z3462,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1319 u122 122),Z4163,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1938 70),Z2700⟩,⟨⟨(R u65 Z821 65),Z3663,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1460,Z2112,Z2805⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z3875,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1681 65),(R Z2323 u125 125)⟩,⟨⟨(R u91 Z519 91),(R (R Z3315 u96 96) u112 112),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R u32 Z1168 32),Z4104,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1837,(R Z2537 u115 115)⟩,⟨⟨(R u70 Z670 70),Z3509,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u91 Z1368 91),(R u7 Z1973 7),Z2742⟩,⟨⟨Z860,Z3719,Z860,Z860⟩,Z1486,Z2156,(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3103,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1056 u69 69),Z4021,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1720,Z2361⟩,⟨⟨Z568,Z3339,Z568,Z568⟩,⟨(R u57 Z1223 57),Z4122,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1866,Z2579⟩,⟨⟨(R u7 Z704 7),Z3566,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1394 32),Z2011,Z2762⟩,⟨⟨(R Z895 u66 66),Z3775,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1517,Z2200,Z2862⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R Z3207 u122 122) u125 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1093 70),(R (R Z4040 u48 48) u112 112),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1748,Z2398⟩,⟨⟨(R Z601 u5 5),Z3410,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1271,(R (R Z4140 u48 48) u112 112),Z1271,Z1271⟩,(R Z1901 u69 69),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u32 Z745 32),Z3620,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1431,(R u57 Z2074 57),Z2785⟩,⟨⟨Z956,Z3811,Z956,Z956⟩,(R Z1560 u27 27),Z2258,Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2906,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z977 u52 52),Z3821,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1576,Z2269⟩,⟨⟨Z451,(R (R (R Z3232 u59 59) u61 61) u64 64),Z451,Z451⟩,⟨(R u70 Z1102 70),Z4046,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u51 Z1760 51),Z2419⟩,⟨⟨Z612,Z3425,Z612,Z612⟩,⟨(R Z1292 u58 58),(R (R Z4146 u48 48) u112 112),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),Z2688⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z3633,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,Z1442,(R u57 Z2083 57),Z2791⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z995,Z3858,Z995,Z995⟩,(R u1 Z1649 1),(R Z2302 u61 61)⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R Z3258 u125 125),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1142 71),Z4080,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1824 u44 44) u52 52),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z644 6),Z3483,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1353 91),(R u70 Z1947 70),(R Z2721 u61 61)⟩,⟨⟨(R u65 Z832 65),Z3696,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1471,Z2135,Z2810⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3086,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z3880,Z1035,Z1035⟩,Z1693,Z2329⟩,⟨⟨(R Z550 u44 44),Z3320,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u32 Z1181 32),Z4110,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1843,Z2560⟩,⟨⟨(R u70 Z679 70),Z3519,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1373 91),(R u71 Z1988 71),(R Z2751 u125 125)⟩,⟨⟨Z873,Z3735,Z873,Z873⟩,(R u32 Z1492 32),(R Z2166 u122 122),Z2836⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1067 6),Z4027,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1727,Z2374⟩,⟨⟨Z577,Z3373,Z577,Z577⟩,⟨(R Z1237 u27 27),Z4128,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1879,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z720 71),Z3591,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1409 91),Z2040,Z2768⟩,⟨⟨(R u51 Z905 51),Z3784,(R u51 Z905 51),(R u51 Z905 51)⟩,(R Z1530 u96 96),Z2214,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2910,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z981,Z3826,Z981,Z981⟩,(R u32 Z1589 32),(R Z2274 u112 112)⟩,⟨⟨Z459,(R (R Z3236 u59 59) u64 64),Z459,Z459⟩,⟨(R u7 Z1113 7),Z4052,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1774,Z2424⟩,⟨⟨Z619,Z3437,Z619,Z619⟩,⟨Z1297,Z4151,Z1297,Z1297⟩,(R u6 Z1918 6),Z2692⟩,⟨⟨(R u1 Z800 1),Z3644,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1452 u61 61),(R u121 Z2098 121),Z2796⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u121 Z3037 121),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1001,Z3862,Z1001,Z1001⟩,(R u1 Z1656 1),Z2307⟩,⟨⟨Z504,(R Z3263 u125 125),Z504,Z504⟩,⟨(R u71 Z1150 71),Z4085,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1828,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z651 6),Z3495,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1357 91),Z1952,(R Z2726 u61 61)⟩,⟨⟨Z840,Z3708,Z840,Z840⟩,(R Z1479 u125 125),(R Z2142 u58 58),Z2814⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3096,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z3884,Z1043,Z1043⟩,Z1704,Z2337⟩,⟨⟨Z555,Z3325,Z555,Z555⟩,⟨Z1196,Z4114,Z1196,Z1196⟩,Z1848,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z691 7),Z3531,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1387 32),(R u71 Z1997 71),Z2755⟩,⟨⟨Z880,Z3743,Z880,Z880⟩,(R u32 Z1497 32),Z2170,Z2847⟩⟩,⟨⟨⟨Z425,(R (R Z3184 u58 58) u64 64),Z425,Z425⟩,⟨(R u6 Z1074 6),Z4031,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,(R Z2379 u112 112)⟩,⟨⟨Z583,Z3380,Z583,Z583⟩,⟨(R u121 Z1252 121),(R (R Z4132 u48 48) u112 112),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1884,(R u51 Z2606 51)⟩,⟨⟨(R u71 Z727 71),Z3611,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1416,(R (R Z2061 u72 72) u112 112),Z2777⟩,⟨⟨(R u91 Z926 91),Z3791,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u32 Z1536 32),Z2220,Z2888⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u57 Z2928 57),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z986,Z3830,Z986,Z986⟩,(R (R u32 Z1609 32) u64 64),Z2280⟩,⟨⟨(R Z468 u66 66),Z3244,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1122 7),Z4056,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1796 u67 67) u115 115),(R Z2430 u112 112)⟩,⟨⟨(R Z628 u69 69),Z3445,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1312,Z4160,Z1312,Z1312⟩,(R u6 Z1924 6),(R Z2696 u115 115)⟩,⟨⟨(R u1 Z809 1),Z3656,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1456,(R u121 Z2106 121),Z2802⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1013,Z3868,Z1013,Z1013⟩,(R u65 Z1675 65),Z2315⟩,⟨⟨(R u91 Z512 91),Z3301,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u71 Z1156 71),Z4089,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1833,(R u121 Z2523 121)⟩,⟨⟨(R u70 Z664 70),Z3505,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1365 91),(R u7 Z1967 7),Z2736⟩,⟨⟨Z854,Z3715,Z854,Z854⟩,(R u32 Z1483 32),Z2150,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R Z3100 u122 122),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z4016,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1715 u2 2),(R Z2351 u48 48)⟩,⟨⟨Z562,Z3333,Z562,Z562⟩,⟨(R (R Z1214 u72 72) u96 96),Z4119,(R (R Z1214 u72 72) u96 96),(R (R Z1214 u72 72) u96 96)⟩,Z1852,Z2571⟩,⟨⟨(R u7 Z700 7),Z3557,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1391,(R u71 Z2003 71),Z2759⟩,⟨⟨Z889,Z3756,Z889,Z889⟩,Z1513,(R (R Z2194 u44 44) u59 59),(R Z2857 u115 115)⟩⟩,⟨⟨⟨Z434,Z3204,Z434,Z434⟩,⟨(R u70 Z1086 70),Z4037,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1744 u66 66),Z2394⟩,⟨⟨Z593,Z3386,Z593,Z593⟩,⟨(R u121 Z1260 121),Z4137,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1892,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z735,Z3616,Z735,Z735⟩,Z1428,(R u57 Z2067 57),Z2782⟩,⟨⟨Z951,Z3805,Z951,Z951⟩,(R u32 Z1544 32),Z2252,Z2893⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u121 Z2938 121),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z990,Z3839,Z990,Z990⟩,(R (R u32 Z1613 32) u64 64),(R Z2297 u61 61)⟩,⟨⟨(R Z473 u66 66),Z3254,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1129 7),Z4061,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,Z2488⟩,⟨⟨Z633,Z3465,Z633,Z633⟩,⟨(R Z1320 u122 122),Z4164,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1940 70),Z2703⟩,⟨⟨(R u65 Z824 65),Z3665,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1462,Z2117,Z2806⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1027 u5 5),Z3876,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1682 65),(R Z2325 u125 125)⟩,⟨⟨(R Z522 u67 67),(R (R Z3316 u96 96) u112 112),(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u32 Z1172 32),(R (R Z4105 u48 48) u112 112),(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1839,Z2541⟩,⟨⟨(R u70 Z673 70),Z3510,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1369 91),(R u7 Z1974 7),Z2745⟩,⟨⟨Z863,Z3721,Z863,Z863⟩,Z1487,Z2158,(R u51 Z2824 51)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z3104 u122 122),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z4022,Z1057,Z1057⟩,Z1721,Z2362⟩,⟨⟨Z569,Z3341,Z569,Z569⟩,⟨(R u57 Z1225 57),Z4123,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1869,Z2580⟩,⟨⟨(R u7 Z706 7),Z3568,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1395,Z2023,Z2764⟩,⟨⟨(R Z896 u66 66),Z3776,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1525,Z2202,Z2863⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z3209 u122 122) u125 125),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1095 70),Z4041,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u51 Z1749 51),Z2399⟩,⟨⟨(R Z602 u5 5),Z3412,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1274,(R (R Z4142 u48 48) u112 112),Z1274,Z1274⟩,(R Z1902 u69 69),Z2684⟩,⟨⟨(R u32 Z751 32),Z3623,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1433,(R u57 Z2076 57),Z2786⟩,⟨⟨Z963,Z3816,Z963,Z963⟩,(R u91 Z1571 91),Z2259,Z2900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441063 ok2441063)
