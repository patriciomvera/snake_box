import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2466004 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3326245) (lf 286725) (lf 286725)) (node (lf 12416589961) (lf 131953610063926) (lf 12416589961) (lf 12416589961)) (lf 106115691372719) (lf 1827025)) (node (node (lf 1433759) (lf 3359063) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 136355548954736) (lf 12819226791) (lf 12819226791)) (lf 125907840311491) (lf 131407546245323)) (node (node (lf 819742003801809030) (lf 1106053) (lf 819742003801809030) (lf 819742003801809030)) (lf 11437233557518980268054) (lf 15906513101) (lf 69826438324271)) (node (node (lf 12819095703) (lf 10201735192) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 52232641470487) (lf 210015244632158))) (node (node (node (lf 73733) (lf 3391797) (lf 73733) (lf 73733)) (node (lf 102816082665643) (lf 116561118134336) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588483047582) (lf 15369789603)) (node (node (lf 5570207763) (lf 3424613) (lf 5570207763) (lf 5570207763)) (lf 16174686381) (lf 5839118407) (lf 59930565189709)) (node (node (lf 32437673631771) (lf 14227767301) (lf 32437673631771) (lf 32437673631771)) (lf 35737953558553) (lf 16040730831) (lf 62129856946225)) (node (node (lf 12953329817) (lf 14630920282) (lf 12953329817) (lf 12953329817)) (lf 68723839311901) (lf 50033349713947) (lf 3195139))) (node (node (node (lf 9739988966106397196292) (lf 3522875) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4094009381) (lf 138551887888456) (lf 4094009381) (lf 4094009381)) (lf 869299194305052832) (lf 1062977070778040484)) (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 1044945627757707400) (lf 132507057873069)) (node (node (lf 981871590655615122) (lf 17046683653) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622839) (lf 16174948559) (lf 1085497268139327664)) (node (node (lf 1351717) (lf 105563317338136) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 2072795) (lf 3178765))) (node (node (node (lf 1679493) (lf 3162439) (lf 1679493) (lf 1679493)) (node (lf 3288719399) (lf 17046683734) (lf 3288719399) (lf 3288719399)) (lf 14161633475) (lf 15638241481)) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464596172608782356) (lf 129207314800843) (lf 9298240007368015970476)) (node (node (lf 2214846491) (lf 1106006) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 14698586323) (lf 2039929)) (node (node (lf 3154436131) (lf 12080300084) (lf 3154436131) (lf 3154436131)) (lf 69823350956087) (lf 52232909938767) (lf 3227925)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1044936280432230564) (lf 105565599039546) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 140200686117023) (lf 14899871904)) (node (node (lf 139273) (lf 3490135) (lf 139273) (lf 139273)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (lf 125908377215173) (lf 129207851638955)) (node (node (lf 1677910037) (lf 10200743941) (lf 1677910037) (lf 1677910037)) (lf 105015642742935) (lf 1695823) (lf 132507192090831)) (node (node (lf 1318945) (lf 12215001142) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 8120885333) (lf 1720444884026638398))) (node (node (node (lf 1122437) (lf 3522869) (lf 1122437) (lf 1122437)) (node (lf 129205167038635) (lf 128655746220096) (lf 129205167038635) (lf 129205167038635)) (lf 35737953509409) (lf 1876069)) (node (node (lf 82814444134824463330082835) (lf 3424615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 113263121064070) (lf 68727060930661)) (node (node (lf 50031738740763) (lf 14630469637) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023605) (lf 16040714439) (lf 1657386792661942320)) (node (node (lf 2885984291) (lf 15704662122) (lf 2885984291) (lf 2885984291)) (lf 106115557187757) (lf 1558295504352788506) (lf 3293443))) (node (node (node (lf 237585) (lf 3350935) (lf 237585) (lf 237585)) (node (lf 11611234469) (lf 125358553464916) (lf 11611234469) (lf 11611234469)) (lf 5033730115) (lf 7449894951)) (node (node (lf 83417800140907063963435012) (lf 3424627) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12282388643) (lf 58829979623499) (lf 139104127639757)) (node (node (lf 4093878293) (lf 10201653272) (lf 4093878293) (lf 4093878293)) (lf 136902151184565) (lf 16174948553) (lf 203416228479026)) (node (node (lf 10773348923200854310916) (lf 119856968712216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 9298023808194401697964) (lf 14698586269) (lf 3293453))) (node (node (node (lf 918828892453732484) (lf 3195211) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4228243499) (lf 136354072559706) (lf 4228243499) (lf 4228243499)) (lf 55530236715075) (lf 16712016073)) (node (node (lf 30238247673875) (lf 3441021) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163571364) (lf 1053962173398221003) (lf 7584211051)) (node (node (lf 2080595991) (lf 15301927012) (lf 2080595991) (lf 2080595991)) (lf 11584834533905444192282) (lf 14698569875) (lf 136905708339384)) (node (node (lf 11745419427) (lf 131953475846196) (lf 11745419427) (lf 11745419427)) (lf 34638576148511) (lf 69825364451359) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1204359) (lf 1204359)) (node (lf 1044936280432214152) (lf 119859250413626) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 140200551866543) (lf 6778806307)) (node (node (lf 1187977) (lf 3490139) (lf 1187977) (lf 1187977)) (lf 11216124826914795126800) (lf 8412670172895966150788) (lf 1062978719843958954)) (node (node (lf 101715631349897) (lf 12214255621) (lf 101715631349897) (lf 101715631349897)) (lf 9076653869361651925142) (lf 5302214727) (lf 140203773485263)) (node (node (lf 106113677910173) (lf 12886089792) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 8120885273) (lf 140203773386943))) (node (node (node (lf 73735) (lf 3473719) (lf 73735) (lf 73735)) (node (lf 837765199746654370) (lf 139650862661696) (lf 837765199746654370) (lf 837765199746654370)) (lf 11806208975238511067168) (lf 1603336999258325028)) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 5436416071) (lf 68727060930605)) (node (node (lf 102815008792731) (lf 15704342533) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719541) (lf 62127843434573) (lf 132507191877809)) (node (node (lf 6644097059) (lf 16644186232) (lf 6644097059) (lf 6644097059)) (lf 103916399665309) (lf 14967070875) (lf 3449251))) (node (node (node (lf 368669) (lf 3522881) (lf 368669) (lf 368669)) (node (lf 12685025453) (lf 138552693194836) (lf 12685025453) (lf 12685025453)) (lf 5570617411) (lf 196819158614054)) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (lf 6863008549520194945170) (lf 12175256455500821782594) (lf 132507057823917)) (node (node (lf 1286299) (lf 12483354682) (lf 1286299) (lf 1286299)) (lf 12953526425) (lf 6107603027) (lf 1859795)) (node (node (lf 125905692565667) (lf 136349643374616) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808193998979228) (lf 2072789) (lf 3244303))) (node (node (node (lf 647199) (lf 3375437) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 131956697071716) (lf 7449600047) (lf 7449600047)) (lf 55531042054213) (lf 61030211084331)) (node (node (lf 30238650327059) (lf 3359103) (lf 30238650327059) (lf 30238650327059)) (lf 846777897163456660) (lf 7315529805) (lf 7584211023)) (node (node (lf 6375858207) (lf 16107233392) (lf 6375858207) (lf 6375858207)) (lf 103916399648923) (lf 117112149942421) (lf 2072701)) (node (node (lf 819750800901554310) (lf 102266795671606) (lf 819750800901554310) (lf 819750800901554310)) (lf 69823216672815) (lf 14967070927) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 136351925076026) (lf 58827831861283) (lf 58827831861283)) (lf 7084410014100092207262) (lf 7181459523)) (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (lf 12953460911) (lf 5302198343) (lf 68727060930667)) (node (node (lf 828746454143238280) (lf 12885426181) (lf 828746454143238280) (lf 828746454143238280)) (lf 1515577) (lf 7449862223) (lf 1080995317913600174)) (node (node (lf 12953329823) (lf 14228267092) (lf 12953329823) (lf 12953329823)) (lf 35738221977645) (lf 8120770585) (lf 140203706269886))) (node (node (node (lf 1122439) (lf 3359035) (lf 1122439) (lf 1122439)) (node (lf 3288703019) (lf 125357748158536) (lf 3288703019) (lf 3288703019)) (lf 106115691389089) (lf 125909316706469)) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (lf 3959840803) (lf 128107132035271) (lf 110016824881924623227781164)) (node (node (lf 120407194820755) (lf 16643981317) (lf 120407194820755) (lf 120407194820755)) (lf 12953526455) (lf 114912858317001) (lf 1085498367919587504)) (node (node (lf 11476983971) (lf 17046839422) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 120410684874907) (lf 3383707))) (node (node (node (lf 1417361) (lf 3178821) (lf 1417361) (lf 1417361)) (node (lf 15906349229) (lf 15704342614) (lf 15906349229) (lf 15906349229)) (lf 13624713411) (lf 132506789388489)) (node (node (lf 117108525703317) (lf 3449251) (lf 117108525703317) (lf 117108525703317)) (lf 33538661834789) (lf 129206375243971) (lf 139104127590573)) (node (node (lf 12684861589) (lf 13422878792) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 5839151171) (lf 17114800375)) (node (node (lf 15369412773) (lf 102266661453876) (lf 15369412773) (lf 15369412773)) (lf 35738356244511) (lf 16980287693) (lf 3391763))) (node (node (node (lf 1695889) (lf 3375445) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 131957099724906) (lf 16040468655) (lf 16040468655)) (lf 112713432342723) (lf 61030076801067)) (node (node (lf 100615582834835) (lf 3473791) (lf 100615582834835) (lf 100615582834835)) (lf 34638307680295) (lf 1679563) (lf 8523735147)) (node (node (lf 12819112095) (lf 16912539772) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 6376054855) (lf 208915598770236)) (node (node (lf 15637733513) (lf 12214517814) (lf 15637733513) (lf 15637733513)) (lf 106115691405495) (lf 17114587295) (lf 3178789))))) (node (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 15637881009) (lf 136351656640566) (lf 15637881009) (lf 15637881009)) (lf 106115691372703) (lf 1826977)) (node (node (lf 1695903) (lf 3408215) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (lf 125908377182403) (lf 131407546245291)) (node (node (lf 819742003734659206) (lf 1187845) (lf 819742003734659206) (lf 819742003734659206)) (lf 11437260579116744491030) (lf 1679557) (lf 8523735119)) (node (node (lf 14966579351) (lf 12080021521) (lf 14966579351) (lf 14966579351)) (lf 846779546229620890) (lf 47834326425623) (lf 210015244632126))) (node (node (node (lf 172037) (lf 3424565) (lf 172037) (lf 172037)) (node (lf 129204361732267) (lf 12885606464) (lf 129204361732267) (lf 129204361732267)) (lf 9371806279240076607646) (lf 15772442819)) (node (node (lf 1812127763) (lf 3457381) (lf 1812127763) (lf 1812127763)) (lf 132504104607917) (lf 98530627489893313900199942) (lf 59930565189677)) (node (node (lf 32437539397651) (lf 14228168788) (lf 32437539397651) (lf 32437539397651)) (lf 66524816023607) (lf 14966972619) (lf 1657386792662171728)) (node (node (lf 7084274890716363292816) (lf 15301640209) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570810925) (lf 1558297154224275530) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 3162431) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7315234853) (lf 139651399532616) (lf 7315234853) (lf 7315234853)) (lf 869299194036617376) (lf 1044961022799544484)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 12148170915) (lf 1044949476249747592) (lf 139104127639781)) (node (node (lf 1286173) (lf 17046741118) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 14027432137) (lf 811091)) (node (node (lf 55528894275619) (lf 109961363914776) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971885) (lf 1794205) (lf 3195149))) (node (node (node (lf 1417373) (lf 3424585) (lf 1417373) (lf 1417373)) (node (lf 4228259887) (lf 125358956118106) (lf 4228259887) (lf 4228259887)) (lf 15235375299) (lf 136905372803273)) (node (node (lf 7822230220957683957892) (lf 3375485) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363446580124630417428) (lf 129207314768067) (lf 9298226494919463764140)) (node (node (lf 2214846487) (lf 14630469639) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 14295916739) (lf 25233924152)) (node (node (lf 3691307043) (lf 119858847760436) (lf 3691307043) (lf 3691307043)) (lf 69823350956079) (lf 69825364451415) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1204357) (lf 1204357)) (node (lf 1044931881714614408) (lf 109963645616186) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 105015911309487) (lf 1859683)) (node (node (lf 270353) (lf 3359067) (lf 270353) (lf 270353)) (node (lf 62126769446959) (lf 139654889193596) (lf 62126769446959) (lf 62126769446959)) (lf 125908377247941) (lf 1071986469458690250)) (node (node (lf 84626873552489231146975240) (lf 10201636888) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 135802505322647) (lf 5436465227) (lf 132507192090799)) (node (node (lf 35736342749209) (lf 12482723857) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026797) (lf 5839167513) (lf 140204310388959))) (node (node (node (lf 1220741) (lf 3359031) (lf 1220741) (lf 1220741)) (node (lf 102816082649251) (lf 131954281152576) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779568176) (lf 59930162520101)) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 113263053914246) (lf 62129722662989)) (node (node (lf 50031738707987) (lf 14630821978) (lf 50031738707987) (lf 50031738707987)) (lf 66524279119897) (lf 16040845519) (lf 1657386792527724592)) (node (node (lf 6644080675) (lf 16107044881) (lf 6644080675) (lf 6644080675)) (lf 106115557187741) (lf 12765570287405265141786) (lf 3326211))) (node (node (node (lf 368657) (lf 3375425) (lf 368657) (lf 368657)) (node (lf 12684992683) (lf 128657088397396) (lf 12684992683) (lf 12684992683)) (lf 5570601027) (lf 6644359207)) (node (node (lf 83418980732527781374738436) (lf 3473779) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282388627) (lf 58829174300739) (lf 139104127639725)) (node (node (lf 10805813403) (lf 12080021511) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 8855378520966094717072) (lf 2023651)) (node (node (lf 11611185315) (lf 125354526933016) (lf 11611185315) (lf 11611185315)) (lf 9298023808194401697948) (lf 16980336845) (lf 3326221))) (node (node (node (lf 253969) (lf 3244363) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 138553095848026) (lf 7449468971) (lf 7449468971)) (lf 55531042021443) (lf 1117024664621449416)) (node (node (lf 30238650343447) (lf 3473789) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571348) (lf 5167996997) (lf 69826572574827)) (node (node (lf 6375596059) (lf 15704342535) (lf 6375596059) (lf 6375596059)) (lf 105016045559987) (lf 1744981) (lf 16712122552)) (node (node (lf 12282290339) (lf 136351522422836) (lf 12282290339) (lf 12282290339)) (lf 69823216705591) (lf 69825364418639) (lf 3162395)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 125356808634426) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 876643)) (node (node (lf 1319057) (lf 3539291) (lf 1319057) (lf 1319057)) (lf 11879702701) (lf 8412670172896167501956) (lf 1071985919098699946)) (node (node (lf 6789122479188201341064) (lf 12214902838) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9076626847213796245654) (lf 6375989323) (lf 140203773485231)) (node (node (lf 10805829789) (lf 13422362641) (lf 10805829789) (lf 10805829789)) (lf 68723570860085) (lf 8120868937) (lf 140204243271902))) (node (node (node (lf 188423) (lf 3506487) (lf 188423) (lf 188423)) (node (lf 1053937981860438178) (lf 116561655005256) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11806208974138999439392) (lf 1603340847750348836)) (node (node (lf 12013756563) (lf 3441003) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 5436416069) (lf 68726792429645)) (node (node (lf 102814874558611) (lf 15704563818) (lf 102814874558611) (lf 102814874558611)) (lf 12416639157) (lf 62127843434569) (lf 132507057660081)) (node (node (lf 87650737709102135901454371) (lf 16912449553) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021045) (lf 14698569931) (lf 3482023))) (node (node (node (lf 630829) (lf 3547567) (lf 630829) (lf 630829)) (node (lf 15906250925) (lf 139652204838996) (lf 15906250925) (lf 15906250925)) (lf 6644392003) (lf 196819963920422)) (node (node (lf 99516339626131) (lf 3375481) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 12175328513094859710530) (lf 139104396091597)) (node (node (lf 10805813397) (lf 12885426183) (lf 10805813397) (lf 10805813397)) (lf 16711688377) (lf 5704933443) (lf 1859763)) (node (node (lf 125906229436579) (lf 138548666662936) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 1745053) (lf 3260687))) (node (node (node (lf 647215) (lf 3178833) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 136354743648356) (lf 11879702699) (lf 11879702699)) (lf 55531042086981) (lf 59930565173323)) (node (node (lf 47832446984211) (lf 3383707) (lf 47832446984211) (lf 47832446984211)) (lf 1499191) (lf 7315497029) (lf 7584210991)) (node (node (lf 86441664369572614550798358) (lf 16643981319) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399583387) (lf 117112082825364) (lf 25502392428)) (node (node (lf 11208532105) (lf 105565330604086) (lf 11208532105) (lf 11208532105)) (lf 69823216672799) (lf 17114587355) (lf 3522847)))) (node (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 10994520702001000833058) (lf 138550948364346) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751548590) (lf 7181459491)) (node (node (lf 1543675923) (lf 3514795) (lf 1543675923) (lf 1543675923)) (lf 16174686383) (lf 5839069255) (lf 62129722712141)) (node (node (lf 828750302635278472) (lf 12885991488) (lf 828750302635278472) (lf 828750302635278472)) (lf 35737953558581) (lf 14027448523) (lf 1144046262788145326)) (node (node (lf 106113677893785) (lf 704529) (lf 106113677893785) (lf 106113677893785)) (lf 35738221977629) (lf 1794139) (lf 1148553160883421374))) (node (node (node (lf 1237127) (lf 3391803) (lf 1237127) (lf 1237127)) (node (lf 3020251173) (lf 128656283091016) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 130307766132933)) (node (node (lf 29138736029715) (lf 3375473) (lf 29138736029715) (lf 29138736029715)) (lf 3959840787) (lf 128107132035269) (lf 132507057873125)) (node (node (lf 120409073901723) (lf 16644087928) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 14027448525) (lf 8892402629997261095088)) (node (node (lf 12013854883) (lf 98966247473176) (lf 12013854883) (lf 12013854883)) (lf 106115557138589) (lf 999919527894007962) (lf 3211529))) (node (node (node (lf 1679505) (lf 3227973) (lf 1679505) (lf 1679505)) (node (lf 8707709976289488486564) (lf 16107044950) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15235326147) (lf 16175145189)) (node (node (lf 117110136316053) (lf 3473785) (lf 117110136316053) (lf 117110136316053)) (lf 33538930286629) (lf 129207314784459) (lf 9298240007368016167116)) (node (node (lf 1286293) (lf 14227767303) (lf 1286293) (lf 1286293)) (lf 34638710399019) (lf 5839151123) (lf 16712130743)) (node (node (lf 125906229502117) (lf 105565196386356) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956091) (lf 16980287645) (lf 3522835))) (node (node (node (lf 1302663) (lf 3391829) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 136355146301546) (lf 11745452199) (lf 11745452199)) (lf 117111478853827) (lf 13355938164705535475786)) (node (node (lf 100615985504407) (lf 3506559) (lf 100615985504407) (lf 100615985504407)) (lf 34638307581975) (lf 15906480331) (lf 7449960527)) (node (node (lf 10671579287) (lf 17046683655) (lf 10671579287) (lf 10671579287)) (lf 102816351084699) (lf 6376054807) (lf 208915598770236)) (node (node (lf 12416589989) (lf 119858981978166) (lf 12416589989) (lf 12416589989)) (lf 106115691405487) (lf 140202699612367) (lf 3195173))))) (node (node (node (node (node (lf 548883) (lf 3211559) (lf 548883) (lf 548883)) (node (lf 15637815433) (lf 138550679928886) (lf 15637815433) (lf 15637815433)) (lf 140200686117047) (lf 14966988961)) (node (node (lf 1695919) (lf 3424599) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 117111747322053) (lf 130307900137643)) (node (node (lf 1253401) (lf 1089553) (lf 1253401) (lf 1253401)) (lf 105015777091735) (lf 15906480325) (lf 8523735087)) (node (node (lf 14966841503) (lf 12080783412) (lf 14966841503) (lf 14966841503)) (lf 855786745484361882) (lf 12617996332616565440534) (lf 210015244501054))) (node (node (node (lf 303109) (lf 3473717) (lf 303109) (lf 303109)) (node (lf 102815948431523) (lf 119859653066816) (lf 102815948431523) (lf 102815948431523)) (lf 1581121) (lf 15772442787)) (node (node (lf 3422773267) (lf 3359079) (lf 3422773267) (lf 3422773267)) (lf 16174817457) (lf 113812943986883) (lf 68726792478797)) (node (node (lf 50031738724379) (lf 704517) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 16040714443) (lf 1657386792662171696)) (node (node (lf 1335331) (lf 15302008932) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 1558297154224275482) (lf 3227907))) (node (node (node (lf 13490135177) (lf 3211583) (lf 13490135177) (lf 13490135177)) (node (lf 7315365933) (lf 14227783764) (lf 7315365933) (lf 7315365933)) (lf 869298094524989600) (lf 1062975421309026468)) (node (node (lf 46732801155093) (lf 3359091) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 1044949476249731208) (lf 130307900350669)) (node (node (lf 1946378261) (lf 1187975) (lf 1946378261) (lf 1946378261)) (lf 12953526453) (lf 132505178579145) (lf 811059)) (node (node (lf 55528894341157) (lf 116558433779736) (lf 55528894341157) (lf 55528894341157)) (lf 139100905971869) (lf 14698586317) (lf 3244301))) (node (node (node (lf 1679517) (lf 3457353) (lf 1679517) (lf 1679517)) (node (lf 7449485359) (lf 128657491050586) (lf 7449485359) (lf 7449485359)) (lf 8338874188302428700867) (lf 16712081641)) (node (node (lf 7822230220957885309060) (lf 3391869) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11363464594523139899412) (lf 981897982156300482) (lf 9298240007367613317292)) (node (node (lf 4228128799) (lf 14630838362) (lf 4228128799) (lf 4228128799)) (lf 11584834534455803985946) (lf 14295916691) (lf 136905775456441)) (node (node (lf 3691372583) (lf 125356405981236) (lf 3691372583) (lf 3691372583)) (lf 69823350956063) (lf 52232909938719) (lf 3211543)))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1335429) (lf 1335429)) (node (lf 1044936279761125512) (lf 116560715481146) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 105015911309471) (lf 827491)) (node (node (lf 401425) (lf 3391835) (lf 401425) (lf 401425)) (lf 62126769446957) (lf 7822338331541218279556) (lf 1071986469458690218)) (node (node (lf 88520954929301) (lf 12080021509) (lf 88520954929301) (lf 88520954929301)) (lf 7010591510958326464662) (lf 5436465223) (lf 140203907735759)) (node (node (lf 35736342732825) (lf 12483436602) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026781) (lf 8120885321) (lf 140204310388927))) (node (node (node (lf 1351813) (lf 3408183) (lf 1351813) (lf 1351813)) (node (lf 129205167055019) (lf 136352327729216) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238779568160) (lf 1603340847750594628)) (node (node (lf 10403094675) (lf 3506535) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 1646665) (lf 62129722662957)) (node (node (lf 10404224882845128286226) (lf 15301640197) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023577) (lf 8781650092566125297862) (lf 132507192074449)) (node (node (lf 2886000675) (lf 16107315312) (lf 2886000675) (lf 2886000675)) (lf 139101174472891) (lf 14967070931) (lf 3350935))) (node (node (node (lf 630801) (lf 3408193) (lf 630801) (lf 630801)) (node (lf 15906218155) (lf 131955623329876) (lf 15906218155) (lf 15906218155)) (lf 6644342851) (lf 196819964149830)) (node (node (lf 86321931657363) (lf 3506547) (lf 86321931657363) (lf 86321931657363)) (lf 12550824099) (lf 58829979639883) (lf 139104396091621)) (node (node (lf 10537361557) (lf 12080701492) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 1728595) (lf 2023635)) (node (node (lf 12148056227) (lf 128653061865496) (lf 12148056227) (lf 12148056227)) (lf 9298023808194401632412) (lf 16980336797) (lf 3162383))) (node (node (node (lf 385041) (lf 3293515) (lf 385041) (lf 385041)) (node (lf 4228243495) (lf 139652607492186) (lf 4228243495) (lf 4228243495)) (lf 46734412161093) (lf 1925227)) (node (node (lf 47830836387863) (lf 3506557) (lf 47830836387863) (lf 47830836387863)) (lf 828761849185206420) (lf 7315497035) (lf 62129856929871)) (node (node (lf 4228112407) (lf 15704580202) (lf 4228112407) (lf 4228112407)) (lf 105016045559979) (lf 1531270608053633044) (lf 136905708339384)) (node (node (lf 12282355879) (lf 138550545711156) (lf 12282355879) (lf 12282355879)) (lf 69823216705583) (lf 69825364418591) (lf 3195163)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 128655343566906) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833775) (lf 811075)) (node (node (lf 1450129) (lf 3211615) (lf 1450129) (lf 1450129)) (lf 106114751783085) (lf 1630279) (lf 1941613)) (node (node (lf 720660063086346376) (lf 12482723845) (lf 720660063086346376) (lf 720660063086346376)) (lf 9076653869361651826838) (lf 7449731147) (lf 1144046262788374734)) (node (node (lf 106113677910169) (lf 13422960712) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 5704851481) (lf 140204243271870))) (node (node (node (lf 319495) (lf 3522871) (lf 319495) (lf 319495)) (node (lf 1053944579064422562) (lf 13422477384) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115691421881) (lf 128108474425541)) (node (node (lf 14161240211) (lf 3457387) (lf 14161240211) (lf 14161240211)) (lf 3691405347) (lf 12101424440460528091144) (lf 68726792429613)) (node (node (lf 120409073885339) (lf 16107044869) (lf 120409073885339) (lf 120409073885339)) (lf 101717107974297) (lf 62127843418185) (lf 132506789224625)) (node (node (lf 11208532131) (lf 16912621692) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 14698569883) (lf 3514795))) (node (node (node (lf 9887797121271134814212) (lf 3457347) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992677) (lf 14630469718) (lf 12684992677) (lf 12684992677)) (lf 97322144410151951708749891) (lf 1612349146315407398)) (node (node (lf 117110136283283) (lf 3408249) (lf 117110136283283) (lf 117110136283283)) (lf 33538930286643) (lf 113813212455107) (lf 139104396091565)) (node (node (lf 12684894365) (lf 12886007872) (lf 12684894365) (lf 12684894365)) (lf 136902151184537) (lf 5704933395) (lf 1728691)) (node (node (lf 12148121765) (lf 139648178307096) (lf 12148121765) (lf 12148121765)) (lf 35738356244535) (lf 2072781) (lf 3293455))) (node (node (node (lf 9961593105864873607174) (lf 3244369) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 97926090784102505085681668) (lf 59930565173291)) (node (node (lf 47832447049751) (lf 3408255) (lf 47832447049751) (lf 47832447049751)) (lf 34638441930791) (lf 12249124497688531386436) (lf 69826572574799)) (node (node (lf 10805829787) (lf 16644104312) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 6376054867) (lf 208915598770236)) (node (node (lf 15637733541) (lf 109963377180726) (lf 15637733541) (lf 15637733541)) (lf 96111964126363120197550110) (lf 14967070879) (lf 3277089)))) (node (node (node (node (lf 873787397950718084) (lf 3162419) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10994736874783114616866) (lf 139650460008506) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371810785588751548574) (lf 15772459235)) (node (node (lf 1812111379) (lf 3375461) (lf 1812111379) (lf 1812111379)) (lf 132504104607919) (lf 5302181955) (lf 62129722712109)) (node (node (lf 828750302635262088) (lf 13422362629) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339772813337) (lf 14027448519) (lf 1144045712696787118)) (node (node (lf 10805813401) (lf 1187926) (lf 10805813401) (lf 10805813401)) (lf 68723839311925) (lf 52232909905995) (lf 3162371))) (node (node (node (lf 1368199) (lf 3440955) (lf 1368199) (lf 1368199)) (node (lf 3288703013) (lf 131954818023496) (lf 3288703013) (lf 3288703013)) (lf 869299194305118384) (lf 128108474179749)) (node (node (lf 29139004465171) (lf 3408241) (lf 29139004465171) (lf 29139004465171)) (lf 92484965266054652776169490) (lf 1044949476249747652) (lf 139104396091627)) (node (node (lf 120409073868947) (lf 16912449541) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184567) (lf 14027448521) (lf 1085498367919390896)) (node (node (lf 12013887651) (lf 100065759117336) (lf 12013887651) (lf 12013887651)) (lf 139101174472885) (lf 1794261) (lf 3227913))) (node (node (node (lf 1286277) (lf 3293509) (lf 1286277) (lf 1286277)) (node (lf 1433647) (lf 16643981398) (lf 1433647) (lf 1433647)) (lf 14161600707) (lf 136904835899593)) (node (node (lf 117110136348821) (lf 3539321) (lf 117110136348821) (lf 117110136348821)) (lf 33538930286613) (lf 120410416439491) (lf 9298240007368016167084)) (node (node (lf 1548445) (lf 14228185172) (lf 1548445) (lf 1548445)) (lf 33539064487979) (lf 6107586627) (lf 17114783927)) (node (node (lf 8412526040113556504708) (lf 109963242962996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356211759) (lf 1135026967093543068) (lf 3178773))) (node (node (node (lf 1433735) (lf 3424597) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 138554169589866) (lf 12819226795) (lf 12819226795)) (lf 125907571876035) (lf 13355938164705535475754)) (node (node (lf 711652314142883974) (lf 3539327) (lf 711652314142883974) (lf 711652314142883974)) (lf 11437260579666835947558) (lf 14027432133) (lf 7449960495)) (node (node (lf 12819095707) (lf 17046757502) (lf 12819095707) (lf 12819095707)) (lf 855787295844221098) (lf 5839052823) (lf 16980476092)) (node (node (lf 15637815461) (lf 125356540198966) (lf 15637815461) (lf 15637815461)) (lf 106115691405471) (lf 140202699612319) (lf 3227941))))) (node (node (node (node (node (lf 548899) (lf 3227943) (lf 548899) (lf 548899)) (node (lf 828759099600830600) (lf 139650191573046) (lf 828759099600830600) (lf 828759099600830600)) (lf 140200686117039) (lf 1712289)) (node (node (lf 927837191354318982) (lf 3473751) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840344261) (lf 131407411962027)) (node (node (lf 18143619768341) (lf 1187973) (lf 18143619768341) (lf 18143619768341)) (lf 135802505339063) (lf 1941709) (lf 140203907735787)) (node (node (lf 8191210140627843104918) (lf 12214255633) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 5839167561) (lf 1720444884026638398))) (node (node (node (lf 565253) (lf 3506485) (lf 565253) (lf 565253)) (node (lf 129204227498147) (lf 125357211287616) (lf 129204227498147) (lf 129204227498147)) (lf 35738356228145) (lf 1053967672365564066)) (node (node (lf 5570256915) (lf 3408231) (lf 5570256915) (lf 5570256915)) (lf 8855301943827497320592) (lf 109964519030918) (lf 68726792478765)) (node (node (lf 50029859659795) (lf 1089622) (lf 50029859659795) (lf 50029859659795)) (lf 35737953542169) (lf 14966972615) (lf 13577312605488510795824)) (node (node (lf 2617548835) (lf 15704342545) (lf 2617548835) (lf 2617548835)) (lf 106115557187765) (lf 1558297154224209946) (lf 3260675))) (node (node (node (lf 7379382255801213173892) (lf 3277119) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686315) (lf 119860995244116) (lf 11879686315) (lf 11879686315)) (lf 1597507) (lf 1062977070777794724)) (node (node (lf 46732801187861) (lf 3391859) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 1663051) (lf 130307900350637)) (node (node (lf 2214830101) (lf 10200743943) (lf 2214830101) (lf 2214830101)) (lf 106115288703129) (lf 16174948557) (lf 679987)) (node (node (lf 10773132750418740527108) (lf 10201251864) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7084401006900703232156) (lf 16980336853) (lf 3260685))) (node (node (node (lf 1679533) (lf 3162443) (lf 1679533) (lf 1679533)) (node (lf 3154468903) (lf 131956025983066) (lf 3154468903) (lf 3154468903)) (lf 1613893) (lf 16175145161)) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (lf 103915996995733) (lf 1053955576194228418) (lf 1957999)) (node (node (lf 6375612447) (lf 15301640199) (lf 6375612447) (lf 6375612447)) (lf 11584825526706189451290) (lf 14698569923) (lf 16712122600)) (node (node (lf 10846928735012479320070) (lf 128654940913716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 34638576148527) (lf 69825364451407) (lf 3227927)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 1044936280432230536) (lf 12482953274) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 140200551866551) (lf 7181475939)) (node (node (lf 663569) (lf 3440987) (lf 663569) (lf 663569)) (lf 11215908654132681342992) (lf 8412634141899923931268) (lf 1071986469458493610)) (node (node (lf 88520954912905) (lf 12080685108) (lf 88520954912905) (lf 88520954912905)) (lf 9076653869361651925158) (lf 6376005711) (lf 140203907735727)) (node (node (lf 10625473221738958618640) (lf 12885426193) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723839311931) (lf 5839069209) (lf 140204310257855))) (node (node (node (lf 1613957) (lf 3424567) (lf 1613957) (lf 1613957)) (node (lf 129205167022243) (lf 138551351017536) (lf 129205167022243) (lf 129205167022243)) (lf 11806208975238779502624) (lf 1603340847750594596)) (node (node (lf 14161191059) (lf 3359083) (lf 14161191059) (lf 14161191059)) (lf 3557187619) (lf 44535120453701) (lf 68727060930637)) (node (node (lf 10404368998033204142098) (lf 15301910628) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11511308765289750364184) (lf 1712209) (lf 132507192074417)) (node (node (lf 3422871587) (lf 16643981329) (lf 3422871587) (lf 3422871587)) (lf 103916399665325) (lf 14967070923) (lf 3416479))) (node (node (node (lf 368645) (lf 3440961) (lf 368645) (lf 368645)) (node (lf 11879686309) (lf 136353669906516) (lf 11879686309) (lf 11879686309)) (lf 5033746499) (lf 196819964149798)) (node (node (lf 99516071190675) (lf 3539315) (lf 99516071190675) (lf 99516071190675)) (lf 12550824083) (lf 58829979607107) (lf 132507057823949)) (node (node (lf 12684861595) (lf 12214919222) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 5839167571) (lf 2023603)) (node (node (lf 15369281699) (lf 131951596797976) (lf 15369281699) (lf 15369281699)) (lf 9298010295745849426076) (lf 1745101) (lf 3211535))) (node (node (node (lf 647185) (lf 3342667) (lf 647185) (lf 647185)) (node (lf 7449468967) (lf 128658162139236) (lf 7449468967) (lf 7449468967)) (lf 55530505183301) (lf 61030211084363)) (node (node (lf 47832447000599) (lf 3539325) (lf 47832447000599) (lf 47832447000599)) (lf 846776247694688404) (lf 5436448837) (lf 8523751535)) (node (node (lf 6375596055) (lf 16107044871) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 14295916741) (lf 16712007864)) (node (node (lf 100617059360931) (lf 139650057355316) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705567) (lf 12913148743045081579550) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 131953878499386) (lf 58827831894059) (lf 58827831894059)) (lf 140200551833759) (lf 811043)) (node (node (lf 1712273) (lf 3318163) (lf 1712273) (lf 1712273)) (lf 132503030849709) (lf 4899528771) (lf 62129722712165)) (node (node (lf 828750302635278484) (lf 12483338298) (lf 828750302635278484) (lf 828750302635278484)) (lf 9076653868811560468630) (lf 6375989319) (lf 1144046262788374702)) (node (node (lf 10805829785) (lf 14227767313) (lf 10805829785) (lf 10805829785)) (lf 68723570860061) (lf 8120868889) (lf 140204243140798))) (node (node (node (lf 581639) (lf 3178809) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 119860189937736) (lf 1417261) (lf 1417261)) (lf 106115691421873) (lf 128108474425509)) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 128106595147973) (lf 110016824881924623630434348)) (node (node (lf 102815008776339) (lf 16107217008) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297269) (lf 12396576851988690042896) (lf 1085498367919587536)) (node (node (lf 11476967587) (lf 17046683665) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 14698504347) (lf 3547567))) (node (node (node (lf 1286289) (lf 3490115) (lf 1286289) (lf 1286289)) (node (lf 15906218149) (lf 15301640278) (lf 15906218149) (lf 15906218149)) (lf 13356277955) (lf 136905372803301)) (node (node (lf 99516339658901) (lf 3424633) (lf 99516339658901) (lf 99516339658901)) (lf 31339638579237) (lf 129206509478091) (lf 139104127590605)) (node (node (lf 1319069) (lf 13422362631) (lf 1319069) (lf 1319069)) (lf 16711622809) (lf 6107619411) (lf 135255098540210)) (node (node (lf 15369347237) (lf 100067638165556) (lf 15369347237) (lf 15369347237)) (lf 35738356244527) (lf 2072733) (lf 3326223))) (node (node (node (lf 1302673) (lf 3342673) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 97926681079912863791333380) (lf 59930564976683)) (node (node (lf 84023517438318590189256710) (lf 3441023) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 31339772698647) (lf 13758980293) (lf 69826572574767)) (node (node (lf 10805829783) (lf 16912449543) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 5839151175) (lf 25502392380)) (node (node (lf 15637880999) (lf 116560447045686) (lf 15637880999) (lf 15637880999)) (lf 96114251527134608856825886) (lf 17114587343) (lf 3391779)))) (node (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 10994736881380318609451) (lf 109964048269376) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9371810785588751483038) (lf 15369789635)) (node (node (lf 3422724115) (lf 3391845) (lf 3422724115) (lf 3422724115)) (lf 12953460909) (lf 5839052867) (lf 68726792478821)) (node (node (lf 1269787) (lf 13422862408) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 14966989007) (lf 1974385)) (node (node (lf 12953329821) (lf 14630469649) (lf 12953329821) (lf 12953329821)) (lf 68723839311917) (lf 52232909905947) (lf 3187075))) (node (node (node (lf 1630343) (lf 3506491) (lf 1630343) (lf 1630343)) (node (lf 7315267629) (lf 136352864600136) (lf 7315267629) (lf 7315267629)) (lf 869299194305118368) (lf 1062977070778040516)) (node (node (lf 46731190509587) (lf 3441009) (lf 46731190509587) (lf 46731190509587)) (lf 12282405043) (lf 936859236700815496) (lf 132507057873101)) (node (node (lf 837756402579759250) (lf 16912523388) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416639129) (lf 132505178595529) (lf 1085498367650955440)) (node (node (lf 8338730055520019054755) (lf 102264782405656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472877) (lf 1794253) (lf 3293449))) (node (node (node (lf 1417349) (lf 3342661) (lf 1417349) (lf 1417349)) (node (lf 3288719403) (lf 16912449622) (lf 3288719403) (lf 3288719403)) (lf 15235342531) (lf 16712016101)) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11363464596172608782372) (lf 129206509461699) (lf 8855504637150434525356)) (node (node (lf 1302559) (lf 704519) (lf 1302559) (lf 1302559)) (lf 32439015923739) (lf 6107586579) (lf 139654621749430)) (node (node (lf 1368103) (lf 116560312827956) (lf 1368103) (lf 1368103)) (lf 35738356211743) (lf 1826911) (lf 3195157))) (node (node (node (lf 1695879) (lf 3490133) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 139653681234026) (lf 16040452267) (lf 16040452267)) (lf 117111747289283) (lf 13355938164155175485482)) (node (node (lf 819738705199775878) (lf 1089543) (lf 819738705199775878) (lf 819738705199775878)) (lf 11437260579666835947542) (lf 1712333) (lf 69826438324303)) (node (node (lf 14966579355) (lf 10200743953) (lf 14966579355) (lf 14966579355)) (lf 855787295844221082) (lf 52232641470535) (lf 2089087)) (node (node (lf 15637880997) (lf 128655075131446) (lf 15637880997) (lf 15637880997)) (lf 140200686117051) (lf 1144036915530023070) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p2466004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd408e4c3f933a01dc4a280ab020630dc5bcc75b16f130f62c389949877162c4c04c3980ee015c05a8140986f16244d84c358dd61e02619c341062530c656e862e985f183c3174c2d89ce16ea428c8fd085a1ede3db8850985722743174c298df21932613caa31829309615982fe98471de4551caa31141308619b82bf05d1307e37c864e88df11bc3164c1d8ab21e7a60dc0ef18330f5417f4c178c1e1a84239862c982b1a7c3ba4c1385661d22608c60f181f1a5c31647a191c21e823e7c7cf00e9303615582fe981719fc33e84ed09a1302634f8ab0980f1be45e24bfd812a024c194831f17fa2642602c3890859300e19482ad07120b7a3e0c7c100a92a9655288d6958311c4316479f8f3e2b02600c3d3070e11025ffc69f0ee52ff64c48bfb880a110a5fcc39d0eed2fde06282e097eb18b455288a097e7085410c85a50b46049409584cf09922af2433c8df10cd0f2e22c84f709210f261e5806307912fc65f885d910fd2fc63be85db0da52fbe3bb88e30f7223c455a4b6b8a8e2daa5f6c50109fa18fa5f5c339061d2fa62ea8b3717cf1df443fc5d710fd2f9627c84e497c7141c03485d70dc52f86281848c97bf140c248405980b2016c04b86e30e812f6e5ed8acb8db22b2a5eecbdb0daa2b2a5edc77d077e2b2e2e68aca915f1de447187b9115e231433d859d0e912f66386853f0e7d2f5e202879697ab0d440d0811a97a71d442b94bd191b61d8a5e7c1570da52f3623e864297971d0413c873697831624490486591862192410cbc110412f26498869f12592f1e12a8068978b0f843c14bc18f5e2e1646a8762962b1bbc5da47b3869e1daa00fc939003e2c545c2875b1222249417b865f0cd21ecc4964b8586321daa58ac3190edd24763b988a3963a238a3d9c91d0c1a126c58a8bbf0ca1007e49c801f121a2e14484802500460d5c5e0875b12220aac17188250f66228c3b78b150cbe24b25e1c70715c92f063b58b8506ae2422580c3e10f09221646c8884803f24945c2801f1211240e4798880803f0d3c3b5876f003e24842c386691239007e3a78903003e036c58082eb04aa0bb25dfcb0311392ef645187830f6623e2423c07507ea1f4c45c884697771d2c5dcc1d90cb619025dbc613176b126c3264bb38c3a1d5a5d8c1d90cb62ebe30e86bb0c812eb61a28b4a96570d145954bab85820e9c1744899868a0a9421d47d791321eb603a87ad0fad2ea63ad876a974f0e4c1b14ba58ea61a325d1cb1512592e8615582e2973f0cdc3b64b85970a24925cec6cf00d12e6e381878097332c7444e4b9797221dda5cac6950ee92c56013802516292e4e244863e96d71b3c3a046d38da62daa5c8caa310452e3e3778b8d8c1a19325c5c60d0ca12e2630686ef0c9d2d1e1fc8b46970f0b1c207837e970b03bc488859112722e0e3ad8b8186821daa5bfc281010d2df6426842c96f7195c3b34b79866e1daa5bbcb7310992dd61a4876a96e7239c4104b718bbe2dbe5ae878096db239c44f4b6b8daa01a23f4c89b0fd12c863b186ef16412da6585878296cf1bbc3c14b6596ba1e125b1c6630ecd2d863d888d68fd7237c3f54b5f8f062d7647887b911a61d8a5adc8d711b2213a5acc84f16af1ec45aac8d70ec52d4e3348b2696a31e1428c87828fdb23843f64b4f8d522bf258fcb1f0f092d3637a878096970a942214b4987660dfa5a3c2c706212d1647887b911761c925a1c70d1683150439e4b3f83b219843204b3d891601a259dc38f0eed2ce63a4881f11e6231259bc6d900d12cd61a9876896672354598c8e711c92cbe3d788e50eed2cb63d788a696570a942224b298f7223c43c148298f6e20a243fc3bf00d11ed63da887e90f7239c43d4b27869a1db2592c63115a22092591c34503b20822590c783163f234c58ec8f311e12c6e58188d296331ca458bc8d711b222fa58ac60d0c61201e4688806867b0cf43b448398f7220e2589c02500460b8a588c33d0ed52c3e24484c4961b1b0c3be4b0b91b223da584c6130e912c1e24a864c90231fc445c8810960b0ab41c982de960723cc4524b018e9e1d342b982eb02ba2bfe281806895fb18343174afb8eb21daa57cc3b900d12bde2a8874895eb0aac47888f70f721ec440f884b105e0b84216810705fd2bce12f821a90b3112427584d108ee219c46f885895e3190c32085050da201a2577c6430c8214142464aed845e1a4a575c60f0d2e19f2574c60f0d3e2ac433d8ae791c623cc4574ae58eb21e4a571c4fb049a01a2570c22107012b7e386879295bb227c47388d495b703d40798aac95b320c456bc8c311552b560e0864495a718b4568c7b311452b3e07782fe959b1ebc41082e0957700240e28aba9597172c0344ac9876e2ada563c68d0d26096427d8068958b0a040df47cf8f9e1f0e02a87a38f461f0a561c6e90c9d2b063ce8008957f188c2718690957b002455dc0550f3a237c3e04ab991e620aa55bc6cb0d9201a255ac3eb0f052ace3548ab1873a1dd2557c4a509ba1192556c1e303ca2aae00480750f4223843e74aa98f9e01d2553c7490d522324552c77315471ec44744aa18e921d8c46288f311a52a7e22d84590d152a7619f811a953703542b94a99839a0bb254bc1d90c852a5619489f2952727d42c689f895232a3c4f9832913ad2a3e18f832313b52a3609f800b00d1) (ReplayFast.packedGroup 6 0x343e6878a328f93015444b87c89a1f16345224b5591b20c7c5aa4d0d8d2a1912685c6990ee9337e1a9876e8a031ce4280873e91cb2eac4ef48a586a61dbc491899906a6342c5288a45199a28cc32f86651492293424d8d0d14a62e3c45388a511ce23cc47288bb19bd343624d860d124626646858a510d521d643ca86e7177e193445288f3117612cc3914d0b875a1df421e843f04a6141c0ab80689a130d4c3b54cc399861c8a683cc3511462202682c6ef14993336666835306a233645274d03833e110267ec60d1491337637386ef149a3326152866719911e863d0800890bb225c42e47a3851e01543d18816974b2e941be485b91a2216a666ca45199a271467f8cfc999b33fc0228923199a3372680c6950d5229441d6877c99ff19a43b74cfd8b22293a67dc697149533360d0811d199a10fa67cc1b703b933de0dd81b906f933d6022811a99e703bc4e24cf183be0822677c045098933b6451877499d7239c4728774999b02ac6664ce983c6185c3274ce78d2a191a672c6f90f01338e117837c99c30b041be4bab83b22eaa66fc6ef0d521c943ba8289070e10f266eca4f148a16444e28cdb808a2f5266cca450b22271266bcbab13bd3356332876899a7197c3b44cd18d523312635cc6b1149333e334876c999b0e9c1d580e29997155c5234cc98a921cfa663c5450e7533163928cc38eea330659888bc997f121c31f4b9d870a0df40a78ac68dbb1b445ce46db8db6019c36e4c3d816a30f265ec329063e28841fc89f690c3237c4304cbb956a1e0c20ec3db13e5106e03280630dbd0c5620e808108350c3618a874f061932e61f98cb78bda1e12455c74511561e0a65ac65316d222a2659c5db0bb201a2658c5d50bae01a21e3c06500ce0f1a20fc185083d32be3b18b1b0ca132b617682e902b20382655ca15071e28a2577caef005e190a654c2b3194f0f5417e4ca58cca2c9a651c8c70e9132860e7864096ff00f45bf4c9f8e1e10443ca4c9d85361c3c39f4c9b805600bc2b94c998cae191a21ac4350ed5325e20b8796992b09441e34af7855a0aac4f84ad388e22b4c57b4c938eb22972596c49b0e922cb432647cd91be1f32569cad31195324622c84e6977f19345df862c991f0a343954c8d855a0b7a645c40f062d32261c98c8791d21de2642c7590ecd320e34a877280b3183402c487d91b221f2640c8d9114122ae45588f898ff0f8463b4c7d8d1216ea63bc2ab17f20c6c6394c758d5231dc5c7486391b2218a639c8e9189a0bfa41ac853106931c647b8782980330043c14c41857e1d5a560c60d0d522b0261cc2c70ead30de373868c85a30b443ab4c2d8c1a1bbc585c7490f022c2c4644bfd971e312c3c24b8198a62e3a587cc5f167526d646188c080af015c04b80930c1126c61628756935b139434849a58cb22e4a4cec3db0f05265624d8b8c932319643a0498d85fe2b6c17e47d18fa201d2455c8c3115619324a2c6cd0ef9220634c87728f73006409e8c2c8f632b9c33e47af98be2fe2048c47b0cd5016e3aa84e3157e0dec2dd40598d5218b202bc059131231c402b89b10eb22e0202cc057136231c43ac87670ed601641ab898080b3267402b89b100b226b463989b5128a177c04b809101de163c4ca865d0b7a26944d086a90c1a155c3b988e311d21ee43d8888111421614622862c80af26744a280571322016c04980910b22260406d83470239016e4c28057132231c463989b500b623543d788e500f226341ff8095012626a661d844080f30e4c3bb405b98e21d8c18c8bfc80af015c47287af11aa016c4c2807786521d8a02dc05711ca1ebc46a89450ec60c8c1968c371312260407c80db1881015e63989b500b226b4638894500f201dc02d8057167626343b98bf90eee1a543548699130a0e1c4d289a9058218745878c390d16139400c856302821d5c3c78c6898730b043c587910eae30e46344b0f8ac216bc3ab878b0d1501664a2899d18e231cc04b809518f626c402c8c750e7d01663838c75012e025404880590b1a2c3a63dc75918f319943b34c77914a1ee4471877298eb1634333899498e717444a24c71928a01e403b85bd0bfd2a963b186a9154931be62f8776961f2c3c4ca4c6d9606238a414c8ef10520b7a478c8f118d723cc45d4c6985820dfa633c8a30eed31963b98c6391461e02630caa50ec5317e5ab88e898bb1ba4309864c95db18945764c5b85560b7a62cc11f0b49315e1e98794987b30f43ab4c558d0e0e12629c8a90f6223dc3c04b2d965a231a628c3e11602313e17e88f7189b23644174c4b91ee312646c88a8988f02e42b64c4387120d8a609cc1305fa231c473882c987f0aac462c7b9118a1d2261ec0170032189a61bc09301220c64196811b130125164cc899d186e26640488c3f0126251408d89810b16267261dc3870eed251661f899d1332025c049809100f2251402b89071876162c4c0811501c6006462184ab098630f2621c999133a025c0488079128a016c4838c470922161c6218994988f197461e4c3b869e30ea622c467092a12fa61fc999133a30dc4cc8c3f133a30ec049809100ae241c62280f90686038c08e4c458126024403b8945020602ac1ab811c987f024c0488077128a30fc62289b116f204041a7811c988b16244ce4c43895612fa620c093012201dc4a280fd0206)) (q (ReplayFast.packedGroup 6 0x17662ed85d917cf2adc5f349a1934200540088013109134ee23b800910bd34e615688549a6f0d543b54d358eb21e5a3f3c7e70fa134ce4ac8d3190aa23d2697c7a510d534b646a8d2b8c1a2152680c2b305f933e6111868e99eb147c29384c299bb0f541c7842a997b08bc5ce4caf81ba0eec1754ca393fe1a7c4fe4c3d82fe050260fc22f1a321a324cccd190d15148e04285230d26234411849618c26307a20ec41d12c125f61ed83eb13e510763c28959083925e64b4897594fe1a7c53b497194fe2a144b6c6e90cf525a653f895d14ed2596306869f0c5925865048b0113e12576307862c9293252453c869f14e125661f5878492ab00b401582ec92a318941618756929f158c3118756929b121425f49498d321aa4537493f939203bc4fd492b82b615ca480c2c50aca1d5a479c2470d19239e22c847f11bd23865c887748b07160c18048df8d16234437248d989c6119246bc65d0ed92346345824d0d25233e1558998803b24dc00e48cd924e2332465c9231195232648d88c89187244c46148b9927e22e244dc93b1135225e4a18896912324cc448488d923e2232445c90f11152226485888890e324bc438486d922e21b2424c92b1091021e4838086807300a401c4095805a235a044c2730129011e01480468043022401040438112010a010c0310041010e0188042810f24040434015802a021a009c013010d00460088086803b25c400e48cd92c20072465c95d003923264aa801c9187253c00e48b992f2007244dc9750039225e4be801c912325b400e488d92b20072445c94d003922264a4801c90e325a400e486d92a20072424c965003901f603e801c80f701ec00e403f807e007201ec03d003900e601c801c80ff01fc00e403b8076007202ac84900a900264248008900321244004075912e01d23d4c8970f5121a644b886c8f7f225c3df47c791721f1a3d5c8b90f551e9e45c87a68f4b23443d247fd91a21ff23f3c8d10fcd1f8646887e08f7b23443de485791c221a2406c8e110191fee47087fa8fbf23843ef42bd91be0af2421c8df1085202e46f880a9007237c40147d991b21f6242ac8e7194506ce47381b28153239c054485391ce223241dc8e710752106479888a82e7214c0b947cb90a61f2a40ec85310811f4e44d87d28fef226c44847f39136222222ac8c308a91d2646787488fb723343a447d991921d223eac8cb0e9113d643884f488ab215422a47d390ae115215ec81d057906ce3fb81b282e71fcc0b940a98fb202a23e5c7db015101d63ea80748f8f1f4c03a40558f9601523e2c7c500a91eae3e3805480131eac00447a98f5200223d3c7a700111e963d28008979f183c5694af5863a2bd25dfc60d177d2b6e0198ada955b00d4556409381262f3a059c0b318791ee62b487b88f3b00943ce4c918c1a32ba5f0c6e9176d2f7e1ab8cfe966b197c59a4b4986ae33d242cc2c1169103de01980f685230234148418f8116063a065c02301950a3e046828e838f00940e341c9804a07220f3c03503cd128e01b84a288ef009c23b4537804e216223ac02708e9010604785368043008402040438042010a064c0230191235e1248cf8812b025446b4bab868a2eaa5ebc02f17c12da63ae8bd68a9700bc5ef44ab807e12aa253c03f094d12a601f84a8812f025c2a540df8056037a070c02b01c1038e01580e28347024c0d140478072011a579c23915e503f601d80fc820300ec08040ff807603fa081c03b02051236017848c81cb00ac07242a7812a0a9a0f8c03d03e112460178490891f00bc2474493805e124a0eec02d03b92c2627b8c90879700bc1e5479d8c1a185430b800903921e7446f87f893331d1415a81c70c5d235e12382a6914b187436286409143019c1e8482b914a0ffc450882b07f21d7a463c539097d22861a988a1115319943b748a1914a0ffc5298a4d0dde29141a983d30f0623dc46c88a919fe28cc3b7849b0cbe2e3c524489f8cbe1dba417c8e7118e2c22415c8a1114a0fe44fb83ff14a625744cc83fb07fa021c28483d30a8233545278cbd1a020d441a289c513be0aac4158b69105e0bfc0778a4490570aac15289971242256c3738cdd0e7e1cf43b18a330cb61a5446a88d711a6292447388d911e6183444f88f7105618b43c282fd05fe11a40b780e91559340665e895d133222941fd83fd010e150415283ff14a60f4c6808d2b16bd32f645283f913ee32f419289df138a0e9c0d08b2a9a57266449186e70df21cf468c8a4a9a030eac0cf844499ab0d4c66a4cd78d7a1df2667c4e10d1523960cd844491831ce42908740914322941ff8a53149a1bbc1e988c1149e228418c8b5e914322941ff8a53149a1bbc1e988e5149218346808c7111b2228446b862f0ec6070465e8cd691cb22941ff8a5307f227dc1e988e51a5523061a988c1199e28ca460c35319a62924680860d114a0ffc52986ef07a61e0c47b88f911b2230c45088a9118218b45c784af0e4534ae5908a4c9a5301142614d27863a2b3a45ac8c311693496022811c91cb0c6418f88e49a470b7c411c8d9104534862f18a469163239c4584d1f8eb21e5268ec4870c8d33ae67588d49a37155c5224bcf979e1df268cc6bf0d8201a268bcab70ef93456114837c8f9b1f3403a4d13849a08ca688c3a50eed3336138826f05f922964528a4f199a) (q (ReplayFast.packedGroup 6 0x1f4e2c789d48f7b162c4ea44558fb2321a021ca8b1c96119c3ad8a070556298418c860d06a60d5c51889d5073a206422a82e1104a2b44021862c8f771524261404395161ef418c875b14c2392c23383531462281c1ab89d501de0aac1ce881908aa0b8440f8ab91c3a2dcc42681c5136e250435987bb0086042e2c78a42808712b4021810a8f7b1aa4726451588ae12aa085c75b140e0c645308e4b06a628c41ab89d501de0aac1ce82e1103e2ae417f83df1c3a208c47488270fd21d944db897b1282042c28a86950d521acc54287c30f7a1424554451586a62ac45184455838a070c077839d0c1a0aac4db897b1282030c05d87d311da20cc456877b1c3a0bfc35983df0f8a1f0c3d28aa90ab2127c32685150a32115444385848fa703bc30689b712f625043e9877b1ca323a471fcc810c591f4e3f9860d0d661f143e087a50ab2127c2c287d30a2638fc592c855105920665458a31073a183423382ab06322c9416f47bd94c2162c529854908f61d0425582010985042e061818d02151eee1ce87bb0f7a1f0c40c818d052210ca725ce4b06ae394a725c75b140e29843a7874d06320d4c1ab8a3105560b4c4dc894313aa03bc7258e59143a396c41682ff07a6394472e4e5b93aa392c16989b912862dcc17083870efa396c72ec58b14a5396e2b98cb31b2609341c14e5985560f541c48e5785fe2b36566882c9ca71d344ea8e4b14c21d6c50380ef05560b4c18c8a8b1ca6207c2c58ab914a60bfc2b9892b07a6364c1a98e5514620f5450e4e558e9e0dfc1c2824b07a1394e3ad8a0705560c64170839d06a628c2728c5731b2632cc727c37f04960e12726c75b140e0aac306874d06320d4c1ab8a3113aa0e74611862d08ce392c170882311d22aca725c0b9018a15cc5294c7381de31ca724c7231c8f2c5c3b1426784ce06b410d4e4598d20e0c13e8d129c8707643204e4187c20aac6398ab09c7f0bfc70e83df0f9938f664088230c5e38ee3a282de9c73103c1be4e3789d611d271acddf0c5938ce0ec86c70d8a0ba4176815900d138be30882af0fb12aee0e18aba9c5b0e8c714c6b50ee9388e30882af10a931d663a86a91c52388a715c337061d389601b8e249c471bbc71687810a2e38ac01b87831c4605c430686a91b421c8c3e688731c5e2fd2718c8eb0ee538be28b84ef008138b6354891c9c571bbc3548e2b09621c8a715c6a91c5322f4713cb310ee538963e18e209c471bbc354826d04c62e2463587249c43145c70fc1711551387617f826d0601386e05d82b105c12cf62b9815d16792be66578af89c33198402284c09587184c5614e178026005401d4e1583420472709c5e7173538462cc858f14b9383e2c88a349c1b18344974e0b8bce1e02704c5e314ad381e0d0833b023938162a885a49c0729ac2f18a5e9c030a8c39e4dff834210fa6fec5d10b7a29aa6fdc3611bf306a411d821c9bbb377447541ab83560722594cb2911c537de47a8b669beb21cc2c380409be729346f8c58914b537be47188410b4537b62c4895a9bd720744774de98c2a1f626f3c12b024a032a5fbc32717ed12de25b8457091d1f5e3eb85ee9bcb34c43c14de38b2a28826e2c0571b8937861ed8b209b9b175c6e64b9998222e6461a4ddf95a21f526eec9b50e4536860478da09bb7164c5234dd99476164c5254dd787da2cde37b87828daf1b5c59b4dd588e230426e9c58d146d37466e28a6512662f6a2ecc56b1b9e17626e2cdc50c3a1b0c016802f0c89373e2e889229b9b345c1df8cb09b971bac3c14dc98b1229326e3c53d0c1135fe15683911afd371658683c117d1370e2c88a5a9b8306642204d8f9b1e234a6dfca5f0b1a29026dec729070e0a2421d4dbb8b22297a6dcc3970eed07be16481ee9b6f0e546dac6b10ee936ce4f486ef13dd36c615d83629b5f116427b848e97a719742448bd30c8503de04d80f69b5b208c1704d8f963a363a6d5c6410c8a19742464b91972201e26d4cb9105c1369e24c86529b4b02e42a685729b4712242b94da1811a1ca26cfc3db0f09367635d863e9b37092c3464d998c16193a6cbca7b0c1e29ca6cac6250ead16ae26985aa83df07bc1874d93829a02b406f4d918dde299a6c7c6ef0f0136361f783ed155135361598d4c930b261400880150026222a6c5c8a30f09362662f80789b0f05a4051812e8fdb1fb4097482190420b826c2c013113534f669e80ca9b071be453d4d818912191a6bfc0c705c935f6060812e9af72b5c3ea4d798dde27a2565cacb0ef935de2a985550f4135d630e86409ae7153c5304d7194620f545034c2b918a30aa226c44d10a91f9e17f8ccd0fce03da6b7c6ef145520460978811043935b63078a589ad7154c30c87d896ef2ddc1704d69855a0e446b3c0c705c1359600a8011007913b633e84ed0cfd2f9e30e86c70c8917362e585cd17cd358e3758ab49ac3207447e4d5f8aa615543cf4d5d8abe1e9235bc6b700aa22da6adc6191ab3157442a4d559aaa32ca6abc55f0aba04a45554d558db218743be8255049619143468691090614945f24d53907a223c5f983609aa30d543b74d4f8eb61d9a19ec75b067935361f582fe9617184c37c8b0a9a9723d43c04d498c2629ba6a3c6f914dd35161f783ed0f9d350e307885496231d6c5884d418eb60d0c3b54d3f82562af269ec7e10f89) (ReplayFast.packedGroup 6 0x31de030891b12260c6c15587af12761d445fc88e90fb23834017802d0cbe190a61ec78516a21f5a5e9c5911199021e61e808704fe0e1202fc92700be162c6e7405f80c2246c005800d001e22e402f805d05a60f44489892701de30bc017802b0b16232c2b985bd0e9a31dc1e983d507c221b44a1837f187a1e5a482c65f0ecd1f9e354877a80c3003c006800b0fce24ec03088b91b9e2414444858b11990186006800b001e1f9c49d806112863a34465802f0056003c006800b120a15cc444874d0ece249c5e9858f123d2f4e015802d17a63a3c4974e8d8fce24ec493858b1d193a3e007800d0016198c72e4e8d920a242a741c74b0ecd23fe331876e8fcf1f9c617802b005a23fc48783a705dd39f637f87cc82df0fcc17f816f0f09339e04e812c91ff01844a188ff1226339c48f800f001a002c70a8599111136d61d18db49cc70fcc07582fe99cf003c006800b1cda007467386611cc5339e18f802f005200b4262852f18ea1bbc4978ce71c9138561a88e149cdb199c7364e738d2a3182736c02f005239ca5e8c02f005a245e32d864691ff003c006800b117223fc444800b001a003c45c85d117a123fe489831f0ec60d4401580290232234c55c87e7075a244c18f82ab185e002c07382ff07a60dfc0bd81028fcf1f9c47f800f001a002c44d88b91cde373a47fc00b001a003c3f388b900c2250c489891707d60acc47f800d0016003c74c888b1cda24144448e7d10aa20b473d82fe9cfb0034005800f0c2622446e28e0c920b0d5470a48ff9d1e373a3f3c917122601843f3890f185e00ac016834505d91f9e4a182b3072639b43f38b9105c11f9e1c983eb0566241447f807917de23a44718c4d163a20e417f895916a20d8c04d810902d215ec3f34e15805600a470a4e6d805600a418c831d1d0501867368e7d00c13a2e22484d080c3002c006800f00c2347c44d8795120f1d344834e7d880e10247454e6d80c20034005800f0e4e1e4c3ac889b120f241c4934bd18b2e248a546c35515f51c9e3a6879280c3003c006800b119a0184007800d00161c9c44d84090bf21e5c3a68907805e00ac007800d0016162473e472788121d64257c5f90f2d018648987270e1e09fc38984af120e0182499cad717a1241e2a6800f001a002c7478e6c80c324cc030874b1d262a343098e951541189e46288d280c3017c0178061005a3a6c3c58907005e00b43218627151b2cd449d46278cc23a5c48f44af92261c9c387827f080e0a0c007871300c202142738933001a189c5468e930dce24bc007800b001a007474684af12752a36497800f0016003400e8c2f0a9a2a343ab4e8f801e0034005854f11992a36007800d00161d643c58a8d11351c9e489805f001a021c386852b0a4a1c4411987271d1e3a6e4998e93001e002c0068613003a00bc0168e9b0f2e1d2c32189270cc2247c42a88a717c13a6e373800f001a002c1e9878d166a226c74a874910aa20d445382ff0c9a15f44664e99985e00ac01683bd05dd3a5e2c98dce9d2b30bc18c831f12aa243a749c00f001a002c1598e9307fe21b2747cc2f00be01740178061001600b4747813f07fe1e5c1be874b075a241e37086448e4f021c3888933001a07c4007800b0e1a0074292852b0dce244c02e892f120e24ec3ac87270f2e3a3c1ff813e8e4f1d643cb83ff122e0acc257c6970c2600a401687d910aa38d445f88a706a619341068669040e247c14484af0e4d241e04387111266003c006800b0e1a0074497805f122608cc0f885250a561b9c4838a8d12263a34749cc2f001e003400582b3055621b44878e91874e0df2546c54d185e0174007800d0016249c2a78557119621242e385bb117204fc552837d063e0e9c4874907810e1c44386806100be003c006892f126607c4005801d0a4a14ac3738913120e01741ff8917151a0acc7468e8f8a9a003c006800b0b7621242ab88cc9d1b1a5c3098029005a1f6446288bf11a61c943b182890632081a745c5f7010d33361458ccd0e493a263a783ff1d0f17cc3cb4e8583da10041864e4b805e00b47254e839c2a242a740c1c507320b7a73fc3f1199a1e0a73ec573119539ee07788cc9cf30f8417e4e778ae613144918593123d30be007800d00161d546178e6c9ceb06842214e738a921312618cc310ec539c62fb8ade985f003c006800b185e226c737c589119939b664d88ca9cd71fe40e34e6980be00a4016820d042209d41534e6786ae1daa732c6ef1989397663a801c985f003c006800b124e30bc4918e651cb9238647082e09ccb0d5c5e34e6398ea24ba730c00b001a003c18e832711862c444644e5f924e003c006800b06ae39762c588889cb719a43b34e5987fe1e5a729c6a900393936239846b1579392e34a86a90c8a24ba6efc8c511c530be3aa8c9a978f1d3c3b54aff838a30ba4dcc6c70d8a01a24b4c0db05d523b603280630dc520ce33184c488bb117428e84aa904f127c2508aaa904b0f0c1e2806890331df41e183c515fd010e021835713a9042e3be864102ba2f1a021c0431c961d6c5038a6106320d4c51880ef0556042c72e8a770c1a119c4dc89430b8e29b42ab87d3143a20643be869519661b2c6ef896890330ed465947d387aa2c9417f410b8b16294c244810a80870d5c0218a771c9629844ea87d31486122472e47e986ae)))) (q (q (ReplayFast.packedGroup 6 0x6ee0dd81f09e1707ac1874c2587aa3092784c34b01b63492783c42d0866098c1484f0587fe1e52781c34d0ed53c0615583009dff0e7c3ba4efd8c22069c3174beb880a2faa77dc7050f0609b477a4e29872a38a2693c2ab1a4d037e00c80de9df3319c3c14515906614542614ef787ca1e1277ac60d0c9d38ae15f8e2a9de71ab43e041dd8422083c0da81dc95ab1a5456a4ef1873a0aac17048e78906239a777c3a10eed3bb61a1876c9dd7047c634481985162062774c6b1051a1c9276ec5a30ee6131c76e4ee78ace1d5a772c321018a0e741558acd1da93b8e37b83f10f053b861f18edf8e0a1e0a76ec6950d153b6e1c787749db3143c28c87229daf1bac4ce4ed587c22b3a487c323121d117e22f84aa9da708fc21541f7862e07dc1884ed18d2e2efa767c13d07053b363a9874b06720c425fac6a917e91dee636877a9d97249c2164ec988b61242763c855105a2b3a762c5571a6239a2761c11d023602ac0814ec1898614542624ebf9012079a75ec6c509021a2c29484649d770b0415f89f31d730e3c4f84eb7854a1ce2670c3b319c13ad634b867a8b071d1c2c14eb3845e1a42562c2ed05d205645624eb185820ba4757c3af076201a2756c2c30c423aae17682e90c82190c0ac8505158b096403446818c4a1a0412b8ac517393aa616682cf11853a9e116837d050a1a3259bc263166d3a963b987770d5e0e5c3e04ea38e9e0dfc1c2815d049601a247dc7f711f53a86283815d00d135762ae8d5c9d3f175c65886d3076a1df2237c6b308dd210e1c983a307ea210c3e049899312004c0088015118539be3c18b5102ce09945544add804e00943194907920e0ad43d249818ec62b7460848899302004c00a8011111139b6155831b05f939863aa874d061e0c4c0c080fc88bb131422e84c09cbf1ba44f34819851a1f3a005c00b10312be60058af8904b002c4124e178016385a36bc00b0dad26e600589b89a2f002c68b4e33801638ca085c00b02152cf60058b3c9597002c56545cd801617326b2c00b1ac935560058d54983f002c60f4cbd801632f203ec00b00f92666005899880f7002c03d403b801600ea03fc00b00fd00f6005803c807f002c01f40938016024a659c00b19651b7600586dc9963002c6584b9d80162e7268cc00b1a3132b60058cac97c7002c5f146d380161b4a5f8c00b17e12f6e0058bda97d3002c5f4487f801621fa5eec00b17b92b8e0058ae295e3002c5784069801601a2563c00b158d2ade0058ab69593002c5644e1f8c1a23126e6c15d02a20e02617c505091d2ea62c6888c96bf178c3c04abb89ee13924aac6130fb124ee1248230926f1c643cc492f8daa1df248fc151028112ce2878e1e80c3002c233852f007e00e42598060921f0f845af490b869a0baa02ec00b1b9900b62f683e50f0d00ae239846b157500a6005803d00760aa415582ad118621b43ae8c8a801f070c15782e2801b0ce4186400b80ba003c006800b0052243c0168337066a00ac44d402d92aa00a6014802d1276247c617890a923f00b4730893a805b003c006800b065200b2014c00f001a002c48f889b1cde00a248fcba91cbe00a602e802912760d045d440298016003400788cb0ba222e4630800b001e003446585d1117200a4497805d0d5224dc736891f1d3a226c2c688cc9d3b1d6c63c4b9197222c1273dc75d1cf53a6e2f18c349d3304a41ec81729d2f17a43c24e958bd62e6a4aac955121d3a4e37c87829cf7103c3ca4e7787ca1f3a734c5e30f0930be6a0805c92ab30bc4aa416782ca059c3c24e4b83461822635cc6b0e512ea65d4805c9c2b0d043b44029805224ec02e8bd38eb60d046694bd18eea249e598884c8e670cec0d0843a80c312fc4464029801e00340058029005b00b4464402f8dd21c92016c9270b2238544854029801a002c007805d00520cfc015cbd3111100a6017802b005200b40308bd10cb6190c10887510e6639da030c00d0016003c73d888b084a0ca472588b9073a00740308ceb99d61d8a725c00f001a002c7258e971cd219844464e7b80ba30bc015802d06660bb2725c6cd17a1244e1368912928706bc0d382de922709842154907856e155442a4061801e0034005806080bf17dc3c9405d80be243c617802b005a0bbc1c3891300160034007805d056621b44a188b91d26241c3bb4943985e00ac016891b87660bba483c8e916c21d8c74a893a80c31a643548e4b11221874497405d801e00340058e7b1d32226c489806112360f844a1890700b93a66489806112360f844a1875900b939ee73d8e9380be243c617831912a939ee02f890f185e00ac0168e7b106a23743b18e93127539ee48982ff00be243c617802b005a0bb473d834b121539ee489800f001a002c73d4e9580be243c617802b005a3a4e1a682ec9d1f0e6416f8e8d847a10aa706c23b157931c63fe81c89093145c3264177989a31c2043c2850841017e005800f001a233402f890b10920d5c0bb405d80c2246c4898c2f00ba003c006800b07a60f543cb879510da17dc2fc85f3010d373e11684110709359e2f18d8b17f1248e1ce842a90932124491800f001a002c2c4889a99370aac18d83df01ea0bfa63bc39b1acd301618d83d518092126007800d001615ac6e788b90b7a21242ab8c77193505de01580290016046408e81770205) (q (ReplayFast.packedGroup 6 0x40de1948c5ea06b02040418718a06715243045031937a16444fc502f8cb63aaa816c2bb118940ae3a982eca05307541784d3f824a34fa813c4170bf21e6a812c03d062d408e1c98f11204337ac1b1501f8e1e1e5280ec3931a15406e20a8417002940661ce842ca02f0fe41bf501584ee1cf2809c4c70b4540460088015112d403e2018b7f057e0cc42008e17062540363fe87c4a0171b7439d500989c63e72803c0150022004c46650058a0e01a2801c20f041a093c1534f3f857e0ccc79f500183a60bb27ffc1db158a19127fec40f0f353fee385829b0e753fe61a881a1022d3fde16282c3112d39f63808e7c9feb035c1754ff38b12295a7f8c6db04b53fbe1dd83b900d13f961f086491fc93fb64748bf89a2b0ed468a4e158cd238527f5c333057e2b127f4cfe913820c8c4de4fe9865a0c944f94fe79cc207ac01e4fe58f063f8e47a8fe196622fe27efc197082e03ec0c346df877a1d3c174877d04ae141c36f4fdd839e190a7edc6f918a625827ecc5d317e13f5e0e682e89fab1d343b54fd383a619127e8cb3100f13f3e46a88d316622c746eb8fd11f9e1bd47054fcf87de36dc7e74fd191a62c746eb88d5166236dc3c28b510bd23f3e3e68ea4895f10242574fcd9f5227e27e5c6ef133934b669687629f9329647e3c61315413f1652c86131f753f0e0318fa09f830eac1d480689da70edc1da8068923f13243e744fb8ea22bb4346891f04b213ec3724cb3876a32ca758c6e914b530563078c150d3e1ec2750c49b0bc628da122c2451da53a361208e8c80af015c7504ea380ae3a8a562c05715893ab602b8eb09d3f015c74f4e3380ae3ab202ec05700b9002e02b800a904b015c41246d780ae1b5a6e8c0571ba126e602b89b89a2f015c68b45d980ae17626aac0571c65042e02b810a967b015c59e4acb80ae2b2a68cc0571aa9307e02b8c1e997b015c65e499980ae2662009c0570025004602b8010802b015c00a4cb380ae32ca36ec0570db932c602b8cb0973b015c5ce4bf180ae34625f1c05717c51b4e02b86d297d3015c5f84bdb80ae2f6a5eec05717d121fe02b887e95e3015c5ee4ae380ae2b8a564c05715e1011e02b804680d3015c0344ac780ae2b1a55bc057156d247e02b8ac88aab0e0c1be817d123d154e2a9855515593efe2c98597146a271c02281a106a23b0a2e4c0570b9217140344fbd8eaa158c2b282ed039a00ea7ddc2ad06522a8257cc33501b62be27dcc7c502421f4270dc3271c353ede02b88250efa3ed612b82ee9b0b015c00a8d849f671e5475e83169d57015c0ec8eaa9f6316245304faf86461d8a7d6ca8507c228aa7d5c74b0e9a3e5a7d4c323161d025e30484ff012d3abe02b8eae95f3015c4b482ed15f23e9e12a815d07993e964938eda9f47015c55b868c9f43015c2e785d300d13e7e6258ef49f3b1a44345827f04613e6e02b8013002200544364f998d163e64347498d87aa0c8c4c64f998c4a09f411845cd80ae1732454c35313c222a467f89dc9f2f015c244863f0c8624ac283825700d122a61a98afb13de1f2c4f4849b0dde22a4326805706a62bec4f787cb13d2229c5b6876f0cbe279463a89ed00ba279c6ea85d113bd22a61a9860d113e27923e5c3531151048e00d84df046502fe3e187a1017e048c3e54f4b82f63d2a7cac69913cd3e4e114868c9f23199c76a4f8f923a3a4a313c7630c1e189a7c6c1e3038d3e2e1cf828d085533363e087c50f9a1ff44678ccc9f13071c3d487fe9f0f06843044f8590161f027c1c8d51f032cc459d4ce78b52168c0b58ce69eff199c3a04f7d808a12fa7bdc2970e793de6204840713093dde0c080b68a2b080428a4f7587d60acc1814f738ee6228c5804f7198ea27a27b7c0570c0a067c68c873c9edb02940964f6b842619f27b4c99d11463b6a7b3c471177d3d961f58f6390aa3d8647a878898c7318c5ff45278a4e2dfa7aecf5d13dd05b62f6878502da16127afc6f9177d1a0602b84e309b604d409e80690d0201f27aec6f913cd3d6e76d8f599146367a7abc47109362efa7aac9d90566275a7a9c31b18313d466ef87729e9f16ec0a8813e9e9b285c3548a129e9702c409f4f498d5227945fc8a269e8f27a44ef8ac113b9385e02b80111c2d3d16306862c9cbf397c4f44f438c1a11c45fa4f419af6317279fc1ed061d3cf60ac83d09e77105479b4f398e221e4a79bc7130f293cd61428718959b2b345674f3380ae004c00a8011117112ae25584c1098613f42484f31808a084276ac045041d3af61418d6580ae3592421c39d1085135631184d495ff0c8476a47178d462bfa38ac715010a1c5a483c745120d210e1d28842805700940154827806e209a26ac4d51d79390618d8e4091cf116c4734eb58c1e3ad2291c52b0a4530a63098c288967023c2594e21806e3882759c6251d653a1619c8e849c6f112471b4e39858e38e2021c759008524ee0db893a9e5f130428e84c49e5b015c0098011002a23225bfc05716fd35960098d649e570b1c3ae87569e5323a43bb4f278eb60d0c46b4f258382119c3234f23866210141874f2187d6340278fc39d18b70c6c62d4f1d859a1d5a05dc0bb05c5118623084e49e371d74163840f061d13a627484649e330e4c4704f17818a0c741704f1581b63c4e1a582ec9e230e4c3ba4f0f868a0ba2786c39319d5) (ReplayFast.packedGroup 6 0x4548a7908d11aa236c5b08b3115ae44c47f685228e6b1a64515472f812218f418a8bd70ace37dc584845708b2140c2e180692296159c2dd837906de096c39a872e81230c545eb8df722a602446c54df788b611642b3869121122a7c1bc85bb030a444a6c5c5c1062a2f5c2b38b090a06124c27e915308b6115c22c83d308ce42446c5910b1a9241bc6078a831bee2a2a88dca7314f6183c88d510b8ace16ec1bb8411002a442c296515da122456c5248a570b1229ca8adc62d15a22db447588bd0e4a2a0c5ff8a789b17362c8acc4110bf600528abc9fd063e27928a9c5bd22a545561148690a2a7140c8a8c66709251cbe12d90150e5e14b400a4d8b830a17c46c5801497af16f45eb4b09830a2c226b6cd6d14ad453e53d8a3f15022974543888118da2f828a6ca5f13da281469389d2a21f0b048874bd797ae152a897d08904521a3434884e10e3537660c08e1699f327fc34c8a008a4728a44408a2a862b33e431a8315211244bc00d8dd90a46061400a51478b5e1a2c295871aa253449c894511f943201e44f5511d82f218226ecc5671bb143263ae8c409bb30064271911c862b33e432f914719f244bc241847d223e18f428185c1003206141e9914d1bb2432418a8423068a3fbc13b8603088945360c2914b8be2180480a8014a1930afc89a90c8a293170c03451478be6447a870d14721c21dca88fd12f0032159c88f4dd9a1ca376489d90f1228f01e48a2c9e91102279a8a1c2ef05d20cd40705141949e44fe52e913d8b0e28fa89dca0d2273282c2c38a0ea193439486480e1066a0ba46ec8c3b21e144de2c38a5e9bb3238c58e90fd1d263762864d0c905de0c643b188d511a62cc458e8c3b14fa3a4c545513582b60574177512f8b7a44ba890c083224144ce19990c8a10342044f4513194fa290452f8be1150544be67c8bd78cc22f5a83cc2bf20f144b62cb8589138d44668478a4ea22714ac00a4cf9a22644642d78cf9030a16f4281854b1d92006c2918014a23316f488c512b94e6183488d512980f237ac1b0512787260e3c4ed512594262cec51351138b7a444a891cfef05d540561429014a2430214211511f88b24472607d091181d447688885ba9613020c0be8b090b75446e5398a8717ea2a02889c5c10a06124c2a584fd0796119c8899119030a43043348d8aa0cb0acc71a4d8b8bbe362c33390649b1709dc14285df07a61cf484890630ee6362c85851198796152c00c91110ace16ea88bca4b0b12296221cc60908721daa837cd4920dd44565288a5f0b122a1a837c77311d2238c6408b1d12f218b48375113803244442b385f30b75303e5b68b310ee6303a888c15102fa04fa887ceaf05dd44362c889d4a2171e343ab50a994e62a248548a869f3327f419289ca99f30a1467c8f98a213312c7495107858e159c2408757060e3ab25d4cba91199407650c8a7b150e2a0480e89eaa1cf41f42a790e6a20b0ab48115103a00e44062c488caa1ff42d468750fda1d2294a87dc4f708b2123287cc6ef142d43de7f782eea1eb28644f582ad06c543ce85a8a20a1e32944877ca5f21db161c52050eb9476161c52c50e99486161c53050e78d322962872ca8914f628fc52e90e39d26126c6258c28a1c3285434c8a16a1bf29fc34c8a84a1bb291451990db8b1e271286cca0f21af16444df50d59446287c5f08a2a98870ab462150d38c2634c474950d19d2628a2867c08508314336584845900fd432e5308a430b1a2a22864c2bf05d9431e503831f13dd431637c8a7ca1870d2c17550c18be2005285fc011003930e63ad8c38a17b22e472e8896a17716248034a95952a280c18d8a2c952b2a3c54a4b0394fe2a144bc8a61148622745818be0a17342d485bca21064627da85ac5890b2628d2859c5670ad201fa858ca610b122a22841c0ad210542be2b3856900f9303e53a8a7d181e2a0a856c9490ee942ae5518edaa15331d454050a794a242962c48a5e92f325e454544fd897613f424950a39fe62922850c06500ce0f3284fca27073a279284eca3f14ba163c4e8509b83423b0a84cca430b1a2982848c949212229d284bc2cd0502425611581bea12710442098012a12329f434b8a82a11f29742c589d0a11b3fa43b1508b8b2e26fa844c28504fa1a32843c38f1a153ec67d88a52a10b105c20a8012a107053409f4ba7855a2e9a840c9e113ce2f844ee41538232046c0a980e2a0ff184c327507d949a153c52d507b941e163c4df50799fde41de19882e8a0eb283c2a78a0ca0e729bc52b8a39093630a2838c34712d141be6a387829faf0d347eb4f5f92922a1453c8a7114b641a47af506d9482297c835c58f13a541a624d8a3c9a9318346a4506785d20bbc1a580e0a0cb2a0c5458a7d173229d2831ca4914a6292c5cc8a4ca0c30aac24d8f40a0bf27844f5905d8b1a277282dca210b2e270282bd05713d541665418a2f14fa29d41948980a0af275c4f489e713ca2a3c4c0505586320c7c1898988a0a704d40ac8382a0a32ab417e4e5d9cba21c2827c5070d1541360c0817b0709412e1408420a093183c71a493392663bd2823c3e707d22aa2822c1d9068a0bc2821c8b1114d2f762eb8bdca0831bf43275011802640427a0c6131e8140fe14c8401088524be1e1892e92370b0448d503d8cb61cda81dc58913f140e61948c5f1565))) (q (ReplayFast.packedGroup 6 0x44e2408bd708b22a3c00685670b7600640a8813f02ea02449088798801b12045eb84590ace2a3c2dd801902a204fc0ba80810106140c0348f4b0b7a11f400d863d0c6a024432d91d3046a432c8a79115161246f48df919d053e096c7f782d101c6003419c81f902264462908c72d0c1140de5448a19237e28b2240c09109023a1c81b51c18eaa16d472750378b82198481b5143848e10f281bc65b0c7a18d42de8a8f0a06024487d848d0032159c2dd815100d2455481b8eaf22070b048335037a06e3f0414f921c8903197c24050cd9d5e0b048e044818b8216f4547850301221204034813502ba37341bf8755059a0b3c2dd90cd09c61384116807b220512063308480a207361482fc013220512062de850300c6196c31a8a8f012243ec24691550032159c38a9211228604ec2409037a282445482f919d206e1cd2240c45700c6140c7e08481053e005429691fb8c0e110239ac7770ee64514910839d0e69450e31e8eaf0582450c8fd522193ce2fe4514521f8a820c5290ec4412437068488c51fda21e0b0412491fca4331c343cc52178d3e289a908c5bb2422393c16790cca42b195c3318492a427092c348520d9f820e028cfc8f523d12a3e54780911d0e1704909919f0b5e177c233830708b648348ba89791a9247a460788f4a427197c547519f951e195c28186630b7a124a570c3b515c12a3e2e08a8e9ef71c3c7bd5063857e450a547c5bd2426177c23385f322a22a3c831911b12f2162452c8a5b1732295a547c5f30b7a454488a85030b8601a43018bd7241a484c2ef809108fa450454791bd21fa2c245b78f5905260c64221919c951f454490985bd17ae11f48a085f30a06170c034920d0b62177c0488e4f04420e0424083af058e2a3c8cf90fc85a31d7c16851518b7a140c32d9150a4272f5c22d85af22ea4832908c2cd044a0e12907c34905d138ae3ad8e2aa41b17c42fa8014a4170b043ab50d5a1aa28a2904ca4d14b6162c4e7427386fa09cc21e519594b2481c52544818c7a12047e0919500d1480e90192078b0e48162c589c2a40728d42ca89c6a40328e4524859513950dae1b58a12a34f469c3c051ff853a11028feceaf06f947ce3c291f3186a47828cac221232947ee3af91eea3f3280c1f08a2ca3ef07b414351f58b2627d20fac22103ea096a28fc51f0a561cf28f9ca29160227fa8f8c58914a547be31a8756a3db1d6464f51eb94b2162c4e64bbf89361b9c5df4ce3859a338a8edc2cd23b547a658487809bef1c3c6fb505994f62a1c4b28a7299d742446759058a3cf27fc1f08a28968b30d43758b44a3cb08940df47b18d321ec468541f583ea0a1a8f1c5690eaa1d342a6889b111600f401d807d00fe00a444890551f8d47867d68a00a3bf22c433e51dd873a342a8edc22f070941c616083a720e14766513869f1451309e245910e92cb309c4b251d79df61f3a84ad09500254756759807f23a71a2c8ba871aa3a329448e7c593148147362c68a5aa38f2a4c50147658e9e1d948e3825505d5472e63a8a12a3930fac6278ab4a38f1d3c3b282eca38b27842c789baa387287c511858f1381470617782e9069e0382743c7591d0d3d667ac8b3aa37f2cec451899ca37b384450651bb8b12288a8dcc777236f449c8c6d18d13b146d616191b3858a226a8d8c75d0f2d32ae3bb877319561a6450b8b3b145546be7c39118a35b3ebc87951ab9416163450751079b3e35bc3c04e118b12283a707d1071c22383a8d4c0111751469e3c286f9218146966b28e170619468e34c87249e1f3fbc78751a1948616644ea519f96122dba8ceca23233716245105199816200ea7cacf9513d135c66b88a1ca32f28745458a3121be3b6a843d087145935ce6b98a52a2db45b43c05195852a096a8c9c9ef065228c28c8cf2d1f36367c808512d857e0ccc174423f8e5208fc3915119a23233668968cd8a31f0d9c1b18269043946361ce8a08a3171c1c3cc5189962624328c3d00d038d45fe8bf89f6a30b0acc5015183856621528c0c0ab007545fe1ea8a20a2fb45cc8bdc9e122f316444dd51779492457e8af8a50a2eb1a2c13f8690a2e70c7c19589bca2e3284c55a89fca2df23d44ac516d8dde28044ac8a16a2d7072c1034e5d80223ccc0098e5d202145a6111807d03d206fa02cc0111e66004c43880590039459e0ea82e8a2cb27f463a8a00a2c731d45155161952a415a8afcc751499456650483e113e1454e1c98366a297189411386909eab2bdc7aa511387d627da885c31916ad441e4e3858d13852a3e5478a9513ad2a8e50d83eb140925e653b8a7f151625e45518bfea1cb27f44ff8ca312b9434650d83db145d430650a83db145137de14e873c86d70f5451340918122197c1b54d0f947a296c2c789ce96131bbc37c8a788e5f4204636914486d716f41b5452386920baa1b5c0910a0619a424943158be214b2183c5030b7a1242048c5c117ae0244241847d0c7a0c542b38df71612116c22b84590a061cbc2e180690a460c1c3af875706ee0dac2dd90c104fa09dc12d430788b2115c22d8567161211f424185c300320f4c20582c7220e00543ab871521ca038c2f88307061614b43038117225a343a6c5c8d3163a4342291c5c30ace0064208840f07fe456400a85bb06f20dbc1bb825b0eae08143c690670a5a040c82f80e30c0e) (q (ReplayFast.packedGroup 6 0x289c7d489fc9e9b2cc47a652e1a5be046c76184151c2d4b7e0bc818102354b767cd8f2d1ca63b6a892d1251e9b1dcc3bb8f4d0d520e3c515529da53a0a3a96dcf55105d394e00880131ca621c296cc345039a0bc2891c34522454b5e83e91831401413e26d904ea5ab0a7c21d4f7d9efa4462969ca510b16297a968c70f080e1e62967c75d082a1e5a966c41324aa01ea965c98507263e6a964c7070d764b1a57cc2bf15f14b1e30e9089258b1a3449d8644a5871f644748b3aa5831d7420b84150bf62f5a95fc41517ad4af62a491aea577163451c52b98026005443851b1881e46c27fec75d1ff92b7e56f875d25654ade5198a3513ba153c93c52b5948a265451952b38106021438684190f314ac620a8794a55f0d4422152ad882232f403e4f3b8eba3cea955d1270ee931f63a8813d18fa3b3a954c68d0ea60e12953c4090bfa1e6246cc56711b14a962099093002a004446552a395ae26d43798ef504c21c92015c0c10055058e0b1818ea54323dc6268afea53f3a2c94ec869103521464288e92a537183457e802b0c594a664ec832b137d4a5e1148ecea52b09ec0dc81f09a9734e46a55293827a01fa948c25504a2081a947d28d00ee4672946c9df251716244f05289997628245e289f08c6b170431a52818696035c0ce8d248c6b3ddc31a90a9250216f47d852878b7a429a7f3c5670ad23f9a942c625037d4a062de9280a5072d847f64fcb950628bc7e58a1aa5033ddc31a90a9214618d47bb92812151414e833905305dd4a068af858924ff296c63a8a5ea05b357c816879ea3cb0b348f2436780060ae40d4836106ce0f64097527d859a0e0a93dc27d06fd49e615688c49edf0a743858f6ea4ef08841be52759f820fec220527385e207c400b80e0a4e30ab4937c7d90a9e2972936ca0f055a2782785c2c91e1549ae4ec8d9f13b549a61a589d0a27f0a941a28fef08793dde2de8f77149e199c89f52578d82495a933c3af03aa0b0417450098036188c80452658396089c12d526386a249860d08444a4bf188c27188d0a4bb033c789525989b63aca7bbc5bd24b133ae1678ceb1eee004292dc7510b66455292bc3af0542495a92cc66721fd495e11481d504b532f631282cd197949561678cea9cef0f8c73b52538e06128432652519dea077c187524f881a102c5eb524d8576209a925c08b011a10c2924c50d0c99491e7f7843ea48b16244cd52439d5e0b0491fc37f06fa04d491f4eff8d6a3bfa46cc62311b149062cb89d2a47f08a4034523d91aa2cc4777523b96621acc3b95239806e00d432852378b12292273bceef1ced48d623986b30c59128e2898e8a88a3145c2bf84510945052e0ba814b034548ce42f8474a46315247c34bff96622ffa917cf1121013ffe0338ffea1433fac850912ca45b1be450a522b941a2674510522996c23124840807721a9489e1598c431ea605a40518aaca44b22d447c516191623daa31ac6350cc228fc8b08a5ca44716ec0a889b886b72cc4458835b1a1535560ec861d1aaa1912910c0f900751f5e4cd895f0fad48762c48a0ca43340ec4fb52158c2a1932582ced90a2e22fc6248c2895ab2dcc5988f1115aa2c1231ac6610c6947e63b191ad0b2616f48d451ad93ba0c7c4fa51a993be0c7c4fb51618b0e16f45274c37842630da276c393055a0d821cac59913750d6e1ca839706b613b46a2463b8c7600328aec9dd0b1a27828adc39317dd45467e09016a29f1e143c086ef23c145265848782a22b0ea4126837ca207184c33e506f91ee23d46248b31226243545589080a02f0b1c80b5057a3f22a227a5cc4d1cd917ee2fd8ade9e57290424d8a5e9d9f0b3c7674ec98ace138c232868b0a52474a754c91d0f0536160ec86449753188430f8ba899d704f4607ce4f12f12abe557807e97af00446c24a8f802600548d4497d858e3aa24bcc5bf229124de1fd91fe8c6b16f487f452d98a62eda27ec4dd002912de634838304fa08ca248c7a5101d12067f68a7c852709541e841f58c3e188401d40918ace005409d85ba801b170404881f51d0e12042de8503001a12442b3801909fa0f2c54785bb0b860a4a240c5bd0a0600340fa92150922159c27e8ec9079612dc547809108ce16ec2e1813b00d2455438a852d002a088438a90911a9225e46078b09114e22f432781df050e0a248ad872514e107d62de800d0a0612442b3801909fa0f2c54785bb0b860a4c04885030b7a00342488567151e07d42e18069079616ec00c84fd1d92119c09d9155090246bc03486351d5e075488146359e56445488d905722c246741ce8cea8903486400a870f0f3107d628185bd001a12442b38a8f0b860f2c2dd801909fa07d4149c13f02ea18220fac5030b7a00342488567151e170c03483cb0b7613f476484b70122119c09d91551a92454485490910e2a303c85389790ee641bc29688d5161223a400a876322ba320414981f5084e18b47e08a2685a341640fcca2d073a27aa006c503151e16f42408bd70ace116423e800d242a00642dd8151027e020c0ba8096801b1704006411392fa35c2006c48117ae11f422c8567003216f45478503012216ec08f8151027e01a4041808102ea00340898937157e084c1258247088244548a0919d237a07e41c78b3b0eba238c8f7883905520d9a0fcd19d237a2cec5498b332359) (ReplayFast.packedGroup 6 0x472c50b4f0f8b0e295a6a3c58721b534360da803c9753161c5054adb94a228845068a4b1492294c2e2869f1ed1200633280588f5b444c506472794c21be452c45c99a8e29da2e2ca4b0df2294a224c49b0d3e3d9a1aec711204d02fe159860d0a9e1f543a48e3515ae11cc235864d0c9e33a425081e515b602fc5544121a06a4a9a02ccf7700b204842248a81143229ec2e08661147e2a1c34c86e90c2629745db849b114e2cc4458867d0b7a2a1c527854f1a160d747a0450b83ae096a224c1210c76172402c86612281048602c8f7702421714285805914e63ddc54085c514f61a5c50c8121084a1124373860d0c6a166c5b485c71406293c52e82b30a9e23143ec8f410faa38d444e88bb11661284951847315fa1c940df823d1751171609085cd00b229cc7bb8a81150e1aa450c84490c6a1c443898bd702be0484373860d135e24e43b988e911d631243d689eb0b8a293c52e926f2546193415c924c8b8b3ddc54086a90ee623a46408b4f038231240af85c520f23c3c50182a919d21c9a3d6cf7715021aa43b988e919022d3c0af82ad03861c9e354877311d23124475860d135e24e452e8f51254619342ad882682433ddc02c8a191502166c51681210b820164224866d145a29cc3068f7714322a0454386a91db60e3c47488e31e6a320441c8b4f0c5a3e242de86350e261c445eb84170eba29cc62486e714321c9c19982bf24a11c9e5278a730c1a49c44f5444980b23ddc39384490b82142e543842514e629ec50c859b17fe22f45408a7b0dd229cc34b87250e462a1c88d888109de23a44758c81116a2d3c0df8aeb047a3432224c0591eee2a043938a190b3628b4090c5c1024100ae063802a824329cc53d86970dd218344d7897312722a1c76d838f19a223a447590590f623cd41468c81136a22d410c8b4f0e4606fc27784490a163a2c437880100aa1eb400481c707b2048415890229caf03cc0608e56913720f41b147278b8218d4393889aa09f1d442d9904f11bd409e203840917ad4086159838f1db60f548104fff8eba409c95f879a913701645398f7715022a1c3548a190c6a1dcc89588e911c6320441c8b4f03823ffc44d83452106413c46f8fef09c646d417450838e961e4a44dca8714e62a046408b4f143219b43068635145a0e3c79a889b21923e264b9893914060acc1ea836306c21f640d48df90896029c248489b85a62a1c5398a8119022d3c50c860d12e624e43128623113616f404c8979149e08dc235926f05723e227ffca8714e63ddc54086a90ee623a430689eb055a16f49378a4e9e6b0a2c3798cd09e5314942734f1394b22b3c4e64e1f83b244ca6dfc54f14ad3436285821717534a7c1474b5594520c8c4ff4ad58106433a4d4c75d082a1e6a26ec0830032137409f85ba80b3170402c4811885610b412f8161102125b630689e48c6f0ab441740ab9662438202cc0590cc226a431d8f770c6a02ac3a5874f0eba471c8d5910b1b7d02ae02c85bd0cc247447bb89a9235e0164330863b0c6a02ac3a887551ffe40d431b91c70ea225b43978b5511d118de8d5875116d218dc0ec90a10c8918de2b3875123c648a40e78d0c815718d402c863b1eee26a48d790350cc202ac3ab91ab0c6e471c56a82c3058a387c232c5290a4a119403f46379eee26a402c86610c6a46ac8648b691e5102ae7bb89a900b2198431a91af2356182c2de80ab222e2ea431b85251c3f3cd43cb46378c6e1d4c70f85bb0b7e23a48418b6121ee3c4c8464ba9a3f2235446d8b3125ae2b5c34c922e815701647bb89a90cc22ea431b8753235e4b1489983330156420c18885bb0a4a3cd2962c63516d201647bb89a90cc23ca48d551af80b219846df80590cc226a431d8f770c6a46bc3a5874f0eba46ac8e3910b9ffe2b568fc88d511b62b5c840831f15a93ffe4bc896d1ffe442c4745229a45223a49554f29a452449c79452238b8626e282fc0150022417a8d7c7930c69333e3888cce9353016431d89a912f1402630992789fe3185423b4f4d89f216ea70fc7510ea618dc2dd90830eee0e1c17790e09aab138c91190088b9317244d4c1d717cd25b63b986950c8a076487048d18c3a4b1225dc3451aa9089e0e9807a837f184c4b6406189c2234202cc5bd214e18d47bb866b0b7a46bc37392e913521d8c6f99119063216fc022805900c21e5c3a5874f1c3e02040cb871912f2182408e811b00c612ec25c80ab11b200ec07181cb044e419c0df83870772077c3bb92e31ca731b477a4e1f8ec60c6475e8ec30342067494792e500d21c4c13f8279252207547f84061850a4b7c97081a108310166373875d25ba1e5c47488eb050a406c8428417190226d40088e5300b2018439149a98b7a23544698b3125ba3d3497592ed0e26387c0cc8979053e26a2976d0910ee54bae14284091c3f3e6c00a8013200e00444c488cb10e20acc2a78e1ea5bb1d745b48797050a406c20b92dca5d316f438885210a521b6c0068f7ca35f18d47bb866b0b7a1e643c9874f0eba46bc974876322320c642df804525c24b7c0ce81a116fe01a494781d525220ba2974c8d516623d349538407002a394c3b951af8c6a1e4c3ae87991eee19ac2de8083010a14f48d78418a5cf138446f498d85662632972c9891f5e3cb28d2d1a501f60afc0fb4f4da5c63d3446a52e39426))))) (q (q (q (ReplayFast.packedGroup 6 0x288c4f091271b5a43844e34f29a2e243848da8f291441472e3a6874b0b7625e487d86d10c7d471e8418321137546d67aa91b5141a28744ec89f11dca26fa8dad127236a471c4eb8dad1379471e2a791c7183620b45b9882f17ee279a8e3c9bb139a46e64aa8feca36b277c4fb89c501de36fa28ac5490ece1dbc304874b0a2a06744bc8ac90dba093c3a04aef8c3a2bba8d7c74f1d5545fe41788f4a2e3187435d91698c7e190487d81d7039e3e728afd0fb0c7d35563098dde95df07647558e4315de1d543638d54a29745d449d8690a28749e447150ed9f162042183c05919be0c1c5288a5f0a9e29d43068a1b00b23bb454590ed1f9623dc47a87d91a720acc4f6912b973e2812876ca5f21da04463b781110a2936fe1598dbe860f0c1c888c05919bd0c1e1838a5700b21dbc1a08319144e284c4fe82b306d60d5c1a689cb13ca2b3c611cc4d1fd90c1e1838059184632148554e0d9db6238c41c838f07aa40841b0809d1c19308e611805921c30d5c3b750cf871e0ab46d64c1b85660c8460d4c23a19e308a636d07d18ea35ca611c30700b2308c93f8c8514c1308e611860d18da0c1c02c834d190a153c7aa87d911d24aac3548a851456273c5008ee513d131b61838059141a2924526915f144218343548a53071e1d643c987750dce23a44758c6d190231244da862d0c9a1c8c23384950a5e12f2183cc2306a60c1a867c75b00b21d9a842ca0f20cb162c4df483394ae162c4e5430798464194183835700b2271c4198595146920ce2a485150c121d647438ae50bf605e43879006860f41941ab90848223152481981111066130c22b8306a10b016464292070a2b1524304815712f2068c04180810a2a1d0439f86c10e3941961a980591a9e28341ab9064997318344168831189a215456b88f70ab2156c9298b8b19722ab2841c31b063a2702832ca21138a45fc4fb8a4505660c845678f8110593d9e5118f298b162702787cddf15653bb602c8c849cc31f647f64dbf9fda31347a94dad864e03146d68fec9af7153c6cf8d0d9a7223d2656c2bf0ad2159c7308d0d19590386056814d01c12e7e3ad8b9e99770d5c3b64c898eb63bb227fc50709fd308e02c876e89ff13fc3a0477b93be1dec4f04acb93ca1a5c4f340b3816600642b48f290b75172e56585cb104901662e0805896cf161c52d41539c2e00440a94b038b16274a069c355012e020c761405980b2197c06948018c262cb23bdc58713b9034e2de80d282730f5491340d380b219a487888011606034c7aa813900b21d643bd8a71149228e452b849b0a9e3d0453790831d0e2b543c9871308322b060bc80968ef704e402c875901a620043c986e719761aa43bd8a0f20ca28323bdc80101a604e402c87590f261b9c65d86a916063d543bd8b6713c228d41c98c2315812d9e306854f0b0e1f6464489dc8ef7277c95a83930ef52c0e09c80590eb2034c4008b691d0e1e4c33490f1082e10545818a711492284c51c89e514ae126c156854f1e8229bc388901b210a00444384b038dce2d9c65d86a91606433a65dc60d142e296c83e8a3d13d226541568d7a96cf31b45264b038d52183495588e911c6320456092b68b6749fc63a915f147a41a47b3413980b219a42df84930271072e4718778827f3c3c51c413981a6200402c8139212204fc7aa8669039643c226ecb0314ed072e6a487731ea2238c83e8d73163a42fc63a9170827f20048488d4901a601643348b1115b643bc855872f055a42ac7a8813f1b7d04e6069880100b219a488881cb06a6444440080d300b219a40e585c30b66137409c874b0ed50a0614081f08397072c65d860d21b642ac81191e116cd436e54186ef151532ee53886ef14ed072e87890ab2372238c58e90db1976408c542413f8c1a408c83e8f508273170c02c866912f2200414f876b0e9e04e427085b7012e06640d08e5d0202039405b90bd039645a209cc5c30b7e25e42dd813921c2096409f45b392f21d442a687550ad2159c82785b3217a1b9c0e5914b22d21a5412982590e36448421e90f11eaa46e47a888e30c1a2c7486d4b67a15646e447488e319022c747a382ad0fb241f45b38d72a2232e0c02c4f479e8e27926e0d2d313a51b9628386e4827f44446e0813ea237294c889c7bd14c104e62dd88df027243841298259087a0a1421150e1a3a61a44890824b2285034e2de80d289bb236426e84a8a1b745c453b50bf96121ba453f49b1802642fa069c9b101a53b261a78cd29363197c02c48d18c3a191476481db03a63e7427088d1215e26c403e48d18e3623427afc24f04a20bba069c0d314a2297c02c85870cd22902069c0591ebe034c52490db14ad3d7e885805881a7034c40080590cd22c0c63a915f147a11c47af4b0394a6290c2388b0281a7034c8708a48a2170d3457d50e194ae016486dc6690b0e28e2069c059069a2bec06950cf941e41967ab8a0a99a30a346684c6d8d52283451092b518da3b6a069c0590cd2200485580d31fce408e3548c7514a6290c8118a3081a7200485580590cd2034c3068fe70d5231d45298d731486281c23890649fcf296c52685871479034e1a6875b057e35047f389510eae188c85e85bf20f2448c0ea80d300d137766ee8772a1573e2450e50838eb234d43c9840708121c4482cc0112571408e8558ac09f13) (ReplayFast.packedGroup 6 0x161c87e91f31479361e636865f0cd2481c52b4c6d855a31b46c3433d8f9635ea0bbca53148a1f2c8bb865f067a35440bb4d7b97b635ec5308a231eb2297a793c0430edd35ee2a782ad05a635ec1c988c510aa238c40f88f50b0e4aac8c88695249a2f2c91490df150a28c43548bf714ee2754793865d0c3a43b45034bcb8cc615245e5524d943e367c521522f944e2fdc4e54c37853630da5edca2114a63d6452845cd97b617346a44f37880e3cda7ffc011002a3ffa914cd0d220d46fe008801500262232894c3271379423e1ab8cd29fff004c4654f258c3a1aec8444d7b945e297c6bd8a8a986f199439c47e78156016461b87e70c1a29cc52e8a4f211e25e414f81d71e6244f23f3cc3701561f9c5398bdd015628641568a5d149e153c54388c511c63c927efc29f03ae3cc2792c2d3223d361e46288e300f11f9e61b80ab143217043f34ccf916a1f523f3c2ad14ba293c2a78a87072623144718ccf0fce2a02667ca4f14ba161c95e8a3e986f170405592290c2629ec3068a730c2e18543058a19150e28b452e8a4f0a9e016488c8c371b0e333c0a180c71dde26e4474887d104615b47928d7e9b0f08dc4bc4ccf95022a1c1c482ad12e626bc49c8ccf15121bbc7b4899d0d5e23dc4119250999f29ec5398a8707120ab44b989390b362fe447488e31046313441c9129101e361c8c78f53023e280c7ef8fff2446333a7ffcfff0e262f5a894c7fd249a1e926c3c7ef101e361c8c74c37815648a43098a7b0c1a29cc3058a87143228b402c86bb245e2a241ed91bf186e44a2694c5491a5149463e087c50f3e1ff4926c0c103920b92917c6bb0e0e1e6439b868b258e152487d5229815628645438a2d055a2974527854f2585489e4718b3aa3fb1d749608796a3f30f6462151f38dde352a8f1c6ad038a2bf2706c0251c1936b61ce8dac9d4b36dc75251a59e7e4692894c2d32251415670b90548a2b0aac28a51d18aa216a285fc71f217d34662e38d18925f24bc65850518baa21fa666c2ff01ea03cc8284add95ba3332706c2b31c19471e3bf91f299d704f46754e6f811a39ba8d2c34b234944a61569128a0ab359482a4fb38eba3eca467cadd119d39763328d5084e70fec13944b7858212da342c0151cb913ee11784fa8d031a143404fb780ce3eda7dfc5891f7d39161608e44a257185c8954aafa1662aba8dcc06723f9425616690949e330ab478c4f5385563d4a8d7c7132559465e36a8e00a2a70ab48a94fd785863f5a7efc5f91fbd40fe19c903e97d71d745f54c1f8c4a307a089c359022545fe21291c6894713ac2514a9585a62a52707c7611c1d400616190009c2b1d6c70a4123810a048a745c4eb1d152aee22c8aba80af096402b4f3186a23cc28b4c08b011a10ca6bac6c31ae944ae37981e10c9d449e3788aa88dfb1bf40f2907e8157170405551118c3a1b0c8b44d6187b626746b08c42a0fb352442a506ba5ae23d27fbca451442271460d89f69f97298450e89d5146235cc50382b3164a306a776d0851419395e1709279103d38ce5118587143d33ce6798a449a4f2b340ec8211041a0a640f84c4183b244b260ec55b18392e7e30e8c40959b074c71947ad83b23aac321847d1fed02ae88880aa82ef294c4ef89f7149a1eb44e286ef02ee349a393c58b13791456062831d15990c1e377915a81570c1c02c80ab1436297c51787271dda2a2c28a90db133a23dc626912b164f306c4e9834f15df449c593451594be14547d6906b14811c9e0558a5f00b21c9c6a78a2f143627b41c482ad14a2153c4bb8a051dda0f5418d8e5715163f2c47b88fd10461f643db8c8d1d1e1e72393c0ab13da297c528830700b2321428a9171145e286c1c4854f23a243844e940ab80b202ac5cf830701563bb483e80590e4e28744f88aef14120f8450b86ef0f0623d45988caa8e4f016418380ab1dda41f43938a21144627cc5188d6f0a9e0acc55a88f5105e2bbc514472780b20c1c0558eed20fa1c9c577c61d069a2bbc755874f16a5449e3a591ae8e4f47e439390e7161226747b488f70d2a33e415987d90c16390a873ca0714fe465c1598d54a0fb3bb402c85151f5a2e7c02381d9069a38cc108820d053607c27d6c34f0edd02ae02c8d4f01553ca63de8a528e4f41f46b990e7217e3da2055cf291dda0c1c7aa80ab0e4e41d45048a1d13b227c41f08fac8e4f449c39389f3146235bc5f74727a24e187402c872714b627e44f08a610dde3da47f68695104643b632081c118b51c9e39389e9237227ba393c7270a9e3d5487683db22fe46e637791bea2ff3eb450050ed80b23d542cd87270a9e1874893866d150a281c6b8831b1cae43b434a864103ae25e2876c31b224e4aac78c902111d2238c47780c70fb220e43db861721da0d82804c9bd1f5b3fb462687d91fca39b2393d12714a627dc52686ef17dd02ae7aa80ab20ea28244ec91b9142902ae7aa8f291dda02ac5108a2313e628c46b78a290a9e45fc55a40ab9e523bb40558a5b14c21c9c8f18a5881573eb48fc854f01553eb64f489ef1cbe478c4f340ab9f5a42fc80480ab133940268cb8a7f2012238a7d6ca8514023eb453c8e93015702ac47a51f994a6293452585c523c71a647b44f29860e01646a78f28a3a30ab45fb881f1046231430984809e53016477685151e5246d67aa8a45141e)) (q (ReplayFast.packedGroup 6 0xe7457a4dad855636b2914c65f069a361a90ac3e1221344246144acb959627a2606c31b181947ce0ac80e4a3db102c2068684a36b319c8a7403d84b20f4201dc03b007a0c4a627cc4f0f0536a66d4877689ab46d430e86c509b6135485991d2a36b1b1492c4c8b8eb2322a8d7c13d0ea231f48d785baa3670d343349002a35f136c75745458a8a1d028c8c6cf197d45d603280630dc145c603181db159145961608eaf1d5a0bac0ed80e1096d457e24d88ab21a5451e1a790e689ab187436284db22ea474c8a384d50b7604f48ea50ed8cbe0d3475550e785823abc75682eb03b6035c034506b8c8a00343204c8ba3da17ec7ba900692fb359400a8e17131225f464550239c9e08ca7e5c49f242936660ef8d989cf30aac18d8e7917513dd62fe8f5b88261e5a794c2ab0fb11246248821a9dcf1d648f685fb18da3ffc2fe8d349cc3104c7734dcf9cc20b3c09e8dce9dcf04ec8ed80810bfa02449664ec98822104c7964cbb8cd232ea048c4e301213986389822d235e188c6e8c4e30d2531b620892a497971e143c083d30dce32f25d4c2ab1cc12c9e3118ee6962b0aac7a84af18cba1dba56dc34915e123460558b110be6177c3e585c111a22b6c577d27f14ad2b6e46b87ad0a9e43ac09f8d3291af459450248d1a1d643f23d6d17714a5192e4ef89e10b96161c87589dc8b97172c4ec8a0d0c96283c2c38a0b0cba162c7d689be8c9702ac2f98a0d0b82283c50d90ab1752173633187bc8b9737442e685cb015617cc2f885df0f5a23443098adb220e23d4598864b0eb60cdc46b8aef18da161c5e58a5895df1d6c19b88d7148a28cc32f8c891a8d192e4688adb0156177c3d6910711ea2cc43258a231676297a325c5df220e23dc626865f0c9628bc5938a048c97177c88388f5166223dc4428c4d1f02185c30a891912a6263c4f98a2b0c9603cc3cf8ea48c971d0c2c2864b1ee923463d680ab0be617c42ef8adb220e23dc47a8c4916622bbc3ad833711ae2c5463685871446297c52d838f1db6342c34a88d114b131b651e8a41143e0e3c76d8d0b0d2a28ec468c8d10c3a43ec8e94b15948a293458a8a3295df2b6c05585df0f5a441c47a8b3111ee31345778c6d1446297c52d838f1eb6342c34a8a590c3a32b632f8e4298db153c88388f5166234cc4f98b3b14092bbe7fb834f0cbe2bba56dc6570f7b0d343b747ad815617cc3de860b0c2629fc3d6875b066e2f2a3d6c34d0cbe361c75587ad008e1d3c76447bd815617cc5298d7314c2177c3de8adb0eb60cdc46b90fc9797197c5cf8c8919592b6e8738a070c3a0acc1a6865f0f5a31b23dec6571f5a1ef22e6cdd10b8202ac2f985f10bea177c2e68a611446297c52b90071eb649fc34a869f14b21c2c61b45cd815617cc2ef85cd0c1a289c53a8f5914ed173656d854f015617cc2ef8bcb0b9a1d6c79485871f962d4c5204fe38e521aac0204fcb9eb23e6e8b18a269e531d6c05585f3151629dc5428b53204517362e68f291a66281463a89fc9e5328c45458a77140e0e3c35482b308a92f2e56d80ab0be617c42fa85df16f23ca42a78d3313e626245028f5b0b0e1a545e589f49e533f2c3328fac95b7170405585f50be23ffc2f98a531442177c5288adb22ee3d6c3858695186d374605585f30bbe276c4f785c11eb227b2699c2b31a650d763cb835d0f2536760ec86610c862b34755847d2365361e0ec8acd17b70844106827503e12c0e30e8d9c95e3195c3b747e7869a334a2e6ca8520d6453a268c2cb01f90cf62cd82d30fce177c0bb8a4f143217d42f885f317ae2a2431a833d09a218343098a7314f6374454385cd15021bbc3c088f51662447a2e6c29d0d761c2c39c44d18be62a2431a82ad14ba153c4b989af0bbe166c69c926f118a229c47a88b311d222742e68bdd14e62bc454086ef171e494c3c4849f1b1a215c268805d14f5134675a8c1709a117362f98a890bea17c45eb854f0bbe2a1c2e691f3150117361c98587147e0a742a48b950e810cf60bb87e70be628642ef85c1151228b47ac8a8682ef1f9c2ef85f50be217cc19e8177141e28347cd860d0c2617342c390eb141517365098a150b82286c50e8a0d1412173450b86ef1fc61e022e6cd871e5105de2f985f10bbe2c0c2e6860b05a61834309817717b643ac876813f21de0e4c32f8d51241247ac377878111ea2cc43ba869522be474a09fc60d027d43b672e813f0cae45c48f550eb86a633fa5edc60d14ee43f432e8cde960717042ef85f317b618343098b031e5243f4877910720133f4447a4f29827e195c8b890ea9607177c2f98bdb0e8a1d0c794866905a61dbc5ef834102262c0c8da8a5e96072c0c2c5900913813ca65308bdf1e513c9e331876f0a921d040fd86409cf33f9473c4d878d762f2a6bdc66521c10cf63f385f30be217d42ef833d141e41d450e8f9b1af641d43e58a170dde1e0458888f715ee1f626bdca1d141a17045d48a1b05a635ec50b8f890dde19743c088f70fb23d5464490649af7282450d82d31796198c34a876f156223a43ec8f550686419219ec5c10679337e793876698db153c42a88f50b0e493219ec2ad0fce17cc2f885f50bbe0b4c6bd8177067a297c545854f10aa23d43e590db0f122c44551433d85a617d42f885f30bbe35ec0bb833d18da337c6c38bdf21da197c52b50ed8a9e) (q (ReplayFast.packedGroup 6 0x3a8c149c13500d200f493b41bb8102021413f8ebd070a0df410581350525061e04886650f7a024433290e1008e3a7474f8187084216bc2e18979054223041268257007a082c0dd837c830f024404181870e3a04ec3328e9f0ece170c4bc874f05421ce4126803d0705061e048818707a604ec33290e11d3a3a7c2db874f12f208a41c183870ede1a04397c04313dd1a062dc81930b6228844ef8cf318fd16c690385b08b7327e490389f68b6f31e404845b1944627846d689c68327297c52889ed0a2a274a0c3c13b0cca438474e8e9f01ff495407f8187032639543b345ad84ee1cfa072c0911d3e03942d6865721c2011c91485f50be216c22d9c9bb0b1627822d6c0910b5a195c2e189790dba0a8446045ad812216b40728e9f0cae438402392290b6316bc14d8b6b0b860a6c32b86dd00d230dc0eb8ebd041516be7968f33200e3ffc808898911123b944c245ad8cae04ec8e5876681cb024432b8d4e81231d8404881770b962c4407288d10b820c165098a1d142e31d450d40e58ec205dc2e5864b060a011c9144091812217c42fa80e50c0616fc2e08979052a16dc3424295852a49d226ec58b09a90c1632f8d50827f0d5484d40e5812217d42f885df0b6217044bc80e50d0a1eb487790e9060a46d409f8387058249c2182c2c723da393a072c5c112f202442e185bf0b5e16c42d685f50be203940fa90fd0b7216cc1608eaf24e200420fac61d045226e434840e58eb60b1c6a08b790ed62ecc72780e5060a02dc0fa4337a40a28d209fd2bd0f5a453c57788f70a9e32047a382ab027e1f620fac2c70eae187c78e92a903e902462e0833709ba02444bc85b786a6197c14f81d71aa2011c10844fb93f227d4232c58f13790cde04885c1066e1eb487785bf12f23f0494b84fb07fa0fec34285b70ea2189423245b787a61eb489792e70d2a1b9c754904289f725e494b8ce323821192273c2ab1e2d13564e78c7513950cde04884d50c3a170c4bc89b9045244bc8aa85b7241902462e08091066e1d6c27387ad257a43bc827874f0e9616fc4bc822909f6021c210912f257e1a0446f44fb8e9e1d2c91f8ea300ae16dc34844e7866e1d6c3a7874d0e9602442e084fb0e5e006409e92550b7610842df808509cd1cbe2e08091066e1d2c3a7875b09f616ce2d985bf0b8625e43dc85b90e5e29846b98a43150a29fc8308a068f73076c86645b98b6643548a491e123ce33ac44045b394be2a2c5208a2f14fa409450244fb89f61084911908889f7135492a923f2486124c27d91db026a26e41498daa89f7222c46588b91186223400e88cd1192225c377849b0a9e0f845d48fe51969124e271897900ae455219bc0910b820cdc3d690ef0b664af482792bd0f5a43bc24987510eaa159c2b490bd045e1ee404384210d2613ec2dc92708f7315a42b3875123b632f467185b90dce0e1c8ea869520861dd44718b1d0f0612a68f083e112e1124e3d690ef1b2a1194167813d24aa1d5c1e98c7d235e0e1c71980b9016e039c2498a43150a3d0c53b44938eee23a44718c81189a2c747a38c0d1ade1e0a232d0bd0c46138c2df849311be236423284a88b6b0f4c75445b38b6a0cdc2e084dd89ba1eb48778b0921221dcc4748c490b6641ca2dac2c70b820cdc3d690ef164e16d43a88569217a08bc3dc83d323da13848ea86930d2a1b9c82187831c5623d45988775070e3f5a821ca6114863d5c53b4e2b8f0623dc47a8c8116623d1c5588f9a92e331d451347b98ad242f43a891db19c604d42dc91d5007a07ac71545b5858e2c9c6ca90bd027a49542dd84e123d90cde0488979242a0cdc21085b50ea242bc0e890968b6b16fc92d8091242a0cdc21080850f720f4c4bc8f1d21c6187c3ab83770b76197c87d8c0e866f496c90a83d312f216fc16383370ea2159c2b485b522be08940e8838300ae36aa19bd21507a616fc2e0925b1e3a30e4305861f21c604f42dd84c7066e43548a48a6114862a1453f8a8b21be25c48218be0a1ab23dc47a8c49166243548988bf921010cde19b914722c948564bc925b0b8249548e08f1d03ea485430f875705520b0432f81d70c821a5487e8b09258a47848f38613258e1dcc675c8e919d631244fc8be113e94b1e52f8a511482153c59652c5961241bc3c1515f8ace1534448888d003a233444b90bf22bd4aa61e990e39122223446690e3112d4856448888d119a232444b88c3204b126c90a41f59e3a0b1c61c861f03ea409292dc61d0b8625e44dc925b22aa08a48978f1d09c216dc27192a924aa01f438d52c182ce10b2048c083027602442df8ac11d454afe897822900ae0e0a607c64304ae18fa048c5c1181e24143d692bd21de0244827c94909ba1dcc675c8e911c6312458e90d5178b2c245e24091920a020c040871b0b82024495f904f0b7e170c4bc8d95045242f47678ceb1d5e039295fc5c1012224143d690ef181e4af404180810e36413c4bc8d95045242f47678ceb019e0e1c05c8e338f5a38cc3bb88e919024ae47a352bd91ae281a95cc2ab063636a2393c72713ed4ade048813b24aa476c03d40918102020c0484c0f82760b1c2068c0ea56b27bc4f689319ee227923e7c93112d6269c3e752ad925a259c4d187cea54b141c370529f853649ee0f6820e9e3b188478e5271a4f60e0a92cc69f13cd36561668d94a49b) (ReplayFast.packedGroup 6 0x3b2634c928f11aa2cc4955918d1a15395672a8a0f1d0f288c7e68a5e9cab162464b4e4b8e9641aa64bca51149627dc5108a4d0d320c8c6304adb832a4aba2fec75d0bfa325a118c70f17cd0186270874b0e9a01843498adb002e08c265ac6f3196939067988e33836a07c2715c9f9063e27826d5ca01063e27a201dc75d082e406c008803a9a9f105c4664ced918a0aec15c87a1001220144378c0b042e079a124c249046533ae146869d0e4932d60f28ef4919b0afc07d88cc991716244af436b86d627f2238ca3f08e229ca63eca211f5e27da639c323144d31b65648c6783ae01a261bc38b0f85055621e84431f823fbc12c8155079d2f9e3ae92b09193156c3a3832311923332143c289050d2f163079278978729145268be114652ea61518738918728644618a2c85a30b445434b27867e011494f429b853647da57dc0451d812b9e02b8fb495c72e3453a4adb810613847a74a95952a2a444f54abf8cc23f723cdd03502fa1e6a557c41124ed25f633d8ae7215925c614491a29263279c4f48d0b13d9249e20387130f3123b67308bd691bf282c5098995141d23660ed8be691a336dc4938f8a919b0cd418848c987be2ab2461ca03183649a245cc2a103aa0842450c0470415074631081d10c81225e06d82f0911b0a8410882570e75222e53d8a730d3e2a1a3dcc39d10411db61ce92b88e6b18747cb472781a215ca325c9f50b1e27e22e5c34d24cd16ce1a98afa8b5f283483a8a0b1426285423890488b5b3d9c51044938926279228acc4d181913f66338780895328bc1f08a04894f408c1c240ab8156293219bc471066d124e52480b3245d112611486c10d190a4e03288a08327183c37581778cf648943c140b393ca0aac4fe40ab8dd6292a02dc05b0eb2396c02d85f3015617043ac87930dce3a1c2098411032602cc77385fb1786322c8df9093002a41640088f3308922242059c05b0be602ac2e081930eb21e4c3738e871cb2399c0bb82930e2216fc2e18979016607548664293882610448df909318da005482c80111e66401c00e86a91ead05de2f98793082605dc2908292869345fc8944315869e2bea0c9c11100b505de209841107a626146368ec912fa3ccc8038493111104463ac8904812319a41ab8ed480b71d84048805b02ee172c32583490b82173457888d10609016e02d90eb0121040626a89d280b7024402d86630a921d9c3ad81110f7a0402088c3150bea4472080c1010122016c33187670eb61d3c3a5876f1d3e15240c981110be217d4760866317be08042d7873f0e8209fc476803d06f9064e79386d112f10406048805b0cc61d9c3ad874b0a92064c08081110bea0c5604385ad0841064e048805b0cc61d9c3ad874b0ede3a7c2a4888b020204442f88ec10cc62f7c10085af0e161cfa080c6bb1e4d016e02d809101cb19a43de405b81222f7c072810100b60f4c2e08dc1094e064c84f9163073a3dc2072c5c10122040402d83d317be37040728315094f294c5308a31140e27bc4ea8493873a145218ad14911ea2cc439a40e58c3a016c91180e483d31c9c4fc40e5a25e25e202dc10101ca07a42e092bd0f5a444c577854f00b6352426e8a2f13da2f1407fc2ab1a61016e072810103d202442e087ad2226064c1c38aef0cd203fc116805b0bbe338c767914f217a23d455f8b310d2a162c2d989d280b707a42e0925501fe08b408080e503260e1c671837d217a0aa43a7805b0eda1a5418c87b91b81064e57792bd0f5a064c26a84a90a2a24c207fc0910cd202440f485c102020394249871501fe1a1492a8315217a0b34253837d044a25e2253d0911a924af41c384a71ae62a2c58a89ee894f4af4584819309523be20c9ca2f07c2064a18ac53d094a13f418a40ff8b8203fa249c1e90b820394445868509c2495424990bd19c6476c2538eb2892713842e0810101ca188c24985bf12f248fc8aa82a90e9e1a543b683191b82446c3dcd2bd15de13542548c730ee507a65ef80908203385404840e581ca024432e8e150f72020408081e90ad20b3c09e80b723e649c20f4c1e90c3e188403e41e981020214446807d03d2073c84a488d88fa303c4bc45b39ece2ac42d947b98122385407285c10cba1ee444685af24aa232444b88c3039e45d445c864319ee121c8f280689193187c310807e9187328444b48b9a2ea00f244bcaaf08fa01fa446c5c10cba03fe2fa813b01fd1ee644587b90b5d222e2fa92b681cb039404847b989c2170c0fa897881cb197487040918ec2024407281770b96192c56d88d122751a062a0873f054625e2143c213050d039604887cb01c916de67687848a031d3c3a5822d1739129e09a803c8527170c72541bb9946479c1f09216830f344c571801b0026129c90f40e5812219943de80911d3e3a7433290e1030e17c42fa85b70536011c07281bb07a6021c825827d186e1404105869504ae1d9c034874f026a0e0c1c3911b052628844fb8a5113be16c66798e4085270a4c2d881928527481c4fc41bb8cca3a7c3b3829b0cca1d3c0dd8c370a020a4c3a78e55070a08b447645b7a00e481c7ff4187812219948708047030e0a6c2db834d042207544bc45b78122061c14d80810cca43840238e9d0b6e021c8258c370416095c4bc45b78122061c33290e1008e3a7c3b3829b0cca1d3c0dd8c370a02)))) (q (q (ReplayFast.packedGroup 6 0x249c2fd85fd0f1a1a0485d8979046e233478e8f5502be1b9c336859b11aa236c598883b136a2b5c6d08589124a27e471589e11d4a33a41c988211a221fac4058d7d231d23364bc81991fde0a7c2204681824216f42e083670bfa1e342f9859b030e00ec1138491124e16fc7ff8199119a1d8c5b088e90d01233618c924723511a0609085bd06ce17cc0c3805912f23b9c2fd874b00f21dcc55289df0d2a29240ed86408bfb17cc2cd85bd030e170401d82270922249c953905e8bf716f40c391bc86cf166c2de81870b8200ec11384911e6e3dd47bb42279e763ed201dc5c1030e4a1c21285f300b216f42cd84910eba3cec2fe91bd0f2e3ffc009822705520ab401d831906cd16ee29e8cee8ad3138438885f315da42cc4bc85bb24be4a4a2b3c01513610d9e3b188d516623b6c34a86a90b12401c4f0856714ad089e2b485f30a6e1d741138329065a162480389e11a9e271a113c569071e17cc29b875d0cda166c3b188d511ba2cc45b9883b0f6e3b6c6db8eef22d21a5435490bb02be16244928a571d4a18743f5880b044e278441082df01820d9c097918e8ad317cc29b875d0b7a3ffc20b8b0f06520cb44ef88cd1389159e30e8227973e159c2b482270c8114de38989a8892319b48539219233a3b5424882b31c211246191876311ba1edc4698ab911aa20ec248838f07aa23446538c19247a0d841b181ad01462042248ce111da9061e2de8dcf1cc2417a090c5f3192e04842488a810e1a47f43cc818700b21a0456a4187992e124454081210bf61c342a089791c9629cc2e0888b00c629ec2de8a4f1926153c2f991fd14061d3c30980831dca0a8439f873d0cce061c12b825908e234bc71a82ab13d5124664b8a7b0242170454386990b7a1ba42848a4f12e624e42f9859b14ba153c2488b69236228b450c833d175a3b6c4f582a905760ae447488eb12f2320443e8c49116a2f840df8cf10666075429b8c4705d9124664b8a030b7a325c5278a5d0a9e29ec2e08a870d32184c2488a1905663d42248cc9714f6170454386990dd2124451683ff1d123d1a248cc97127216f45278a7b0b822a1c52e8bad056a0adc1ac89730922170464b8a7b150e0d6452e89af12e624e46764d2f8b7a3b3c82944918d321ba447588b5220626d44748c491f961bf4774849099e33d147e58d2f1d1533b66858f0d1dde0e7c3e0880b0f3e127c374869918ba229c62488b1117e440c57991a2975b184c2a786991ea1048664b8ee517ae3a8c2de833d13d604846768a2d204e06645d64ced8242325c7728bd71d4628642fe8a03056616f45278a5d0a9e29ec417882d0be6306c4e88197206644f2090cc971dca2f5c7518a190bfa280c15985c10b7a293c52e854f14f6184c3ec88e9150e2a04090908699b30ab45fb4c979e9a33b42f98c9716d233642de8a4501063efa64bccd919da325c50785f300b23b9c2de8a23071e3d3c52d8eb10d323b246858979198a23a4630828918920c640ea8cf1158533b664b85f319b201646768e550e1a1a0272acced1dce325c77285890be62da402c85bf0b7a293434c8ef51fde0d142e18069053e07549319273041133b664b85f319b2142477385bd0b363954179875d0f2617ec3738cab11d223ac4718c49116a1624309892112b628346768a4c9cab1dc49598e5499b316f477285f31ee23f345229007144604842c98cd9246228d27e6cee51ee216f48cd85890be616f47ff812119b216349188a329eeb16247ba4fb58be62da42fe8f2c9eef401c2578a229eeb3ffc2578a209ee33b9c64b85bd1dca3dc42fe905e9ee316f42f98771084a3dc47ba8a45141e27e41c783d51f020c8c426842d0312164c8198a349eeb16f42f98771084a3dc42c48fff19b216340cb903314653dc638c8e550eba1e4a64bcc971e9b16f488b4c979dca3b9c2de8c971d463d346f98f4f9eee150438687370e7e094c4bc4f4d8b7a417a7a1c6a50d4e1f1264bc5f3236216f434c8f43192e0ffc74487990dce3d1e2df88811f8223ac1be88b50426440a64bc71f0ee246ec64b4f438b7a17cc8d88f43084a1c7c3b88c970ec60c8c81d4f4391aa2cc44404891802a004400988909e4f01043914ced958631747e5857719d93c3635787729c971b44725824f0e793b9e2e092869d4717cc209813b1eea3a8c3a68f4c9dcb17cc96785bd1dca3b9c7868a4f14f6297419e8a031432153c30989eb056623144718f2715024b4459d8a2c9e4f1a646858edb070e28b414c8345080e10f2786c5bd0be63b9477380591e1a3c9c7a192d11be13d0e3b88e550e1e1e6413b873f0a9242d2798c58d14153c9e5228a4d0e1e1e6413b858d0e7e15245194f0d8b7a445c2f98ee50ee216f4773871f1caa101c3cc828304f201640408fbf0b7a3c34522858d14660d14107804522313c3634c8f551dea3c3446a8f1d8ec63c5e2c48e2a9e1b2cc44178d0b0a9e41d41c989e09deb28344ef91a91e193b9e2de8ee50be610443cb87990e9e1d74387827f06fa0e1c77a8a4f14f629745408a030a9e342c30988e3118a0aac77389ea9deb17cc208879904fe1e5c3a7837d1dea16fc7e04ef58be610443cc870f1dca16f46f985f308221e6413f87970e9e0df42de9117070e16f468588e916c24a3c773c5bf1d5d3b962e09287150d3b565068fa913ed2c6e3268b1b1f5d) (q (ReplayFast.packedGroup 6 0x183400a46cb882e00421e1c5d71a2d010e04a805d0e961d6c3ac81130ba2016c57683c300862bdc2eb8cb11a2e2adc125868d0dce37921e1c05b00ba02543ac875b0226175c6588d1707861cbc7aa89e31d8a2782231c68f158e1cf4231854109c91a1656a856f8f2a14ac3cb4555810a108203fc08509c901f603e807f096f171c02d407d87661df428382c1002e01f468b80691c8a02b47db407f87661df428382c10aaa0934034807d82b6242a03dc07f00fa01ec00841d385820ecc3be8b0d0dae1b640a8913503a612da2b3ca351386162c519435d87861df20a9ccfb149104565cd87030a2e194a04ac6cb095500fe2a48667098500e632f86c309564442014c2ab06b900562a888c480271d6473340118022222404a85671af600a2008c0950ace004400980150052401c01f80390b1e04548df40958ade1a148df871f0052054c00a8013002200e470b8d650ede1dac3a5874f0eb61d644c490110e36401c24d858f1112046c08c813f01b6062405c8f2d084226141f0831b221222444d8886d0cbe02545ce456f8d0a46fc01490070b1e15ba342c71f0d0a396c014468582a600a42f987590ba21a120a9c02900260054008803f0072385c6b288cb200e161c2c591bf111204543dc811b02a606848d947b98026004400a80291196401c2c5856f86ae222208ac6630f7500a643887550e9a004c00880151b0e00745eb80391c2e401c2c48591119622242b089a1022a00a480885e30dde1e0447b8b610ec60c6482a811901b6261208ac0d9033a0452014cbd70026004400a8871200e16244658591111200e401f8a8f0ac21d543a68e17028215bc25f85d11e6600a430381148053005400980110172036c4c29055005220843dc838725963cb41ff837e929b150c4a6487197ae38cc0098011002a361c00e9007151e16242c888cb111221c44c28dcf1c7921c600a80130022036c2e885731e66122455288709c7b3cb45eb9007002600540088589119638cc3b188d5166217445fc8f329c67004c00a80110072385c18c8dcf1e5a0ca419689851112046480380db2201373e00a8013002200e470b90070b222f544444d879b0e2f5c3338a8e9b0f2f5c5478013002a004401f80390f7535f63a586c71f2518662ac861910a935ce7198210812b025404482069ae30afc7554d4f9f4a3372697c74f0e960d1475540d38eb6068472e80d299eb3b040418cf51a4f1824678c15703451bee26686fb0cf533b602b815d0c4633b2677c05702ba188c3228ced8a061164909806899a3120c02b864499970d149334cbf933e00ec4db4ca78306046a651ce3d190d30de1c68c36992f35cc623c03b15d92eb64f98eb914092bb65d68aed1489044e6b8811322b130666518a0492eb25d4545493f927e29525edc9fb07c228925d6caed199526c615589b0973f07b45f54b779c9e3cf41bf4abd96020f8428ac51511ed26c61c48b77180923368b380688e4f159439348c78d563bca365c6cb196112e60ed8068847b2bf43928efd047a461a255c77d076a32c223cc61b10a90c2e03486d7197d0c261a880451c82083a07cc0f919b504360cd8d2482072a045618a7a81f30d4408180fb119a035c08680f90a7a150c70b8401157903e602283510612040c07c82bf0972233406b810d061619a43338661173e3e1c3ae84050bee4692185c3bd0956418c8c081d503fa01a421d84790616403c25288c6924f129425f44b986a2036c7de85730a06448a081c35109723c2406d8fbd032a15cc0818503136112e61a880450972426a31ac03b0c6912e61848351008a06540c18d2501ae249c25c8f86973f1eb48548b7f8b1226a2493c181157a249c8c084790a8612fa493c181157a198400d892695db15442a78a54924f150c2a584be8957073416183bd20cd0c261a880450612020c07d81951a4e3c24493801b0955249e1a88309032a349406b80fb008a020c7608bdb03aa150c034430986a20c240d08d2486130d4402280cf01ae04344939181061213042528e1702060a6493d4309a30211e47f78069053e0c2255ecfef25aa01a24d8c2c522450c264d8820f08760c240f849b1810a020414c820f16fe10ea4d4caef14c1249e08188f3839a07ac10648cd83422332476c019020523361a88d2481770cac15880ba918707048a5860b0c611a06290852b0c1117f604f8149157917ee3a5874f21d917ce32e8faa8ad31df4238c5d510490d766118afe867b284478889e2830f286478c89ea824318744dc864503b6074c7ce80bf89f201a2030c0450cc2361a02cc471149d00ee2de805b0be604840308059007617cc09085bd030e0cf44f585bf204e249c4668bd680b300ec2f985bd017e17040c3833d13d61d745018a1905662a1c02c874f0e96293c52e854f145a3e0441688c31d5629cc30692c2817f00ec2f9812114ba16f4527835d0f261e5c51687130e0e2f5c20984170b82286402c833d14062a1c05f89ea86430c844e840bf82be0e3c54086e70ad229cc66880be8ad3488c248c61d1c8502fe54089af12e624e453986a9017d061e01d81211b9e23b201dc1210be600ec030c0850e2215a403087928077048401d85f3030e01642de8df30e0e1e4c3a5897906cf1b044798738844f094c12c8440807704842de85c10be600ec11381870b363b9c24883670b7e) (ReplayFast.packedGroup 6 0x1bbc2d88ab111c62c743c183e110da2f6a2d8ca251446178c63242a79d8602041538d73200507a67de90eb17a6171c79985b122261bbc7b38ab111c62c743c183e103d116c652989f70b622882400c2c517651d962e989b88e6b163c52f47279c961cd236fc781220e43e231dc00d139d12a62548a8a8bf720a44eb45c7950600344f489cf140228ac6d68a4c891f3d6c00843b79e76105c46543558eb20d54209841111950d563ac8d350f2a1c4c79e434f9202253c03d42fb8bc627e41f08a22859f17ec3f342cd801a4822162c2cd059d0076283843f087a055c1298068801b00345268bdf16ce28f2006c00d0b7a299a006d0e1001a004c542400d801a00746a08a2b14020f844f482ab14b6155c73488f50cbe34ac538400d9a6e354452d82fb058a119c5ef8a3d069e299c006863b0d2a29c436d8bbf185d0d3e52d801d13d20bec5468a85058a350450082ab17be155c1a7860d0cbe29c2069c35501a50d3e51e8a5b0e962cb43738b090cbe1d9217dca8d150a3504500801d13d20aac5ef8a3d0bb2171c52d8a791612299c09fc5571001034e0d0813f194e034a162c2c5125615cc05c834f0ba20bec541434f8cbe423c3a58c0f200a18fa17dc01d13d2350450082fb0eda28aa162c3571fa900765ef80db058a0d3c2b987550ac60edc00e434f97be0b141a78bc701b60d3c78a8969076e075403d847f02ba01a2162c01700320b142b2872724ba0764281848e85f71b7c17d47659b5e403a36fca8d150a0d54538860d17be28f43b585d91a82171c52d8b090dbe28045338ee713110bee17d87651ccd0bee5418a8d150a29c43068bdf147a27a458882ab14b6126c7cd8a670bc6155c76288551106229c2c282fb1cc130be00688e7185d403e4738c2f0d152c465888a00996707c48d94c23984639b22edccb30bb6345a5cbcb9705bd348e7f6839d1a453e6e2de805a9533403c4de89d7064e27ca414c9db07c227ba1a4cab1073a0d2441443b7869a2a62058c2c7081e46c43ca852b206a1c647d9827f1c720e141db80b1028133c67cd8a2e958333c434040979582025a7dbc5951d91040608089d49ccb1ac41cf8e64812f025c7db81a2a03727244e18ad3139540463888713002121a64f4886913c9403e8bf908313b5247e266891ea00f0f546094fff946e15445194fe5938a15444e4410b8cca042a7eec9f90aae27ea7e6c557146e163c4e44fbf94c2155c5364463849609442314fbd99f63a0e90390dc9ce3020c040871c846339c464c82310d95382651283db142102de05b807a9933407c3b4cf3d0f2d042e3b486d50d7a042c5f14bed8f2a06143c949ad881211020dec1511b9a0dfc0de82328f73287415689ee8ed317543b3875b0eb23a0c3be815d00d2092c12a82510e821ce446085c10a921da43dc48a19c12298a3dccd7b11411da613a81f10e3a006c4d6410b8cae1b3408587b90e961da43be815d04a201a428181fb19311ee636686570f71042e36686570e823ef45f6810a9f7b195c7414275850609d439c486993ba37544ef45138a26086c409886900ea17a42514fb782ae025a7dac65923213eb61188f929f4b094c6584f9d853a101c2214e898a0e015c7444f938eba2da42578f92907f1d742028b69095e1e542fb82790021106e1b4883f0b510f161e2841a9f2717dc0084f77843234fa47dc8fb0b450b0e16182c500f53dd62388f7083a7035c19a82ea8243074c3618b0d001605740904f7190e21df279ec5f71e793d3e3578d3e9e9b4a843c14f4789720ba279ec5f9002120fe3fb883e859f0b3c03d4f078f9a20547834f398e121c2c0084def9bde1dca79bc6f124921c8a2aac0830aa93cce4f189db13de275c4f085e31ee53cb6160838298270acc6094f1d8aae297a78cc7511deb1a34292869081ff03fc5804ef3830a00425a3c339168d039633480e519be27ba773c2ab13d13b96306846b08e6009c624855117121bbc5c787d924721e040d788f511f2214c45889b51c0a168c6d080a50a221e94407886b09a61a5c5a28aeb17e62bca356cb991e8a1aac269423da3c61ab411e4ecf88e20f0a764ca3d148231d451c4eb99af22d7a758c38306fa05f42104eab8dde2d7a20dc41b0ef93a8e209841100213a261bf911502a201a2730cc7520d22e2a72ec22f24f90fb638283ed0f05356630a8d589cab102420380109c9715942b1807b0ea22afe2448abe9b8740dc5434a9b9b86273a247c48f153601ea722ce0f21393906320863f03b6122c0344e3d83063b0a719c74f05d10ff61fe80109c2f01a414f92629bcb280419289ce9b9f1bac5404d8b868a32bc7f788cc9b0f011c1064d658d7e151c39b4d4d9f820ff42204d3d90fe10fa67dc9c7146a16545224505950e13f4544445b88b6006c03385051f392fde50782b313f12f5e58e8ab912b216046a64b9d808a00fa5a5c5511ea12b566c58762951f070c001800f05be052469e406186960182138c78104e21e124d8c351169526863308b929313155c5964985895e3cdc465c0110bee3ce2448cd3913ad222625588718bae1b5a436ca0716be27e23b2cfad01b61d947d047bb8c3a1b0c3dcc63f0a06042a021c34113fd0056021805d07860e1c04a8af70f72207c2b58af700b6165400a47b997ee139c4f94015802a28da021c6690ece1dbc3068042802b))) (q (ReplayFast.packedGroup 6 0x15bc68f83550eb234d41b585f906863af45e3830e86d7272c1aa8a570b1e385451c435598f60d5453a87591cce30842e8920086ab442c513909f06aa0dac538835511be442c4f289fd0636234401d8a63016624b44b389a30df619b4537821d0c2a185c5e18823189a0b8416f8f5301361e725e1c83d11d2310c7a78ab0843b0c6c4688c1310aa1f6446281e503c6213441e88e9103e30141b08ab105c2051c10e86af1f0929be01d904314c51bee18d8a7111a224b44b389a314de25246a486e90df625f481084cf09923dda1aad10b0076298c05983551a9242b447490430fb125d68c189f491ff2f0c52548f191e22d7a325c64b13fe27f4332834d13ae3e6c66f89fb190a1be45ff88f510d9192e6bd89bd11fe192a4a4c77102ce222c24090371ecd1a7e6c9857289031dc40b3888b12924094807810520921a54122c6630a921d043b78201840233d20ddc11f1c09059e4a49025201e199c3b8816712ea1a542a48c9d1e661cdc79e870d1f4200448118949204a403c2a485970c12065c7b34167a04a403c4a48667209247640b3832d20c63d9a0b3d04923b241844698b1d1dc223743db88db15ae352482589490e3e48e4424816707ca06ec34f8f6700a201241d0818d1e0d059e82491d920c2234c58e8ee111ba1edc5e4904b12921c7c925923d048a1f0c34f881702ce413a0ddc48118323f548249025201e252447981ba98334184824928323b1120683088d3163a2d8482491d90ee20cfc1a58c191faa301c2405061a04a403c4a4866720c2408c2cb8f670ec6418e812900f209247644a4877106320c8c1948c191faa23ce02288f30a9234a42628457019e488408c5061a0924764812900f12921d8c18c832d0652199c7b38fd5008a22e47d0426f8ca209bc326505f87ca4b02812c77120be222c2c69024a0bf417c8124ecb9d961dda82fc9491af6163c7b350599e7a3962824c7710a3e4124445501581a2046217cc2f910a93dfe15289b09c4b1a9c6728e931c4a30a24d8c5491efd147e4a4851f1ece40544a482a50a3e3d9c34a87410cce26c280ac54913631664807451f92921dc40d090592046147c7d08f8700ce0a8c2a089b124c610041c38fef1832417c637451f8342252428f8f3d080e26c228fc77112ea1a544a481a10bbe0a944d8851f24c60f4c20081850f0a306400888f7202a2d842a387631fde417e18f8fd4a0b3162481250559686004259cc2ab1672139a829cc9f1e7a1e4a827c29108611cc60cc87310a8e3532825c6b30d4a29ba13bc27700211c7639c88c10e3941263e58948a087155c52b503b8cde168a81bcd7b129111e615a84788d3f1a7c53786b50f9d1a7e353869f2559409652c869f14ad408e525869f1491403e51d869f147110062008403002118163028df6a00b44dc5284fd5a4b227927b3c9cd0d3e272a7adc2a300d13d3679e879882f73d340bd80169e9b46640bd8140935b06644d64f379f0e37dc79e4f3385423dfa5cdc6d1134918ce3e088c7038a18ca424cb9b0e06212277bc31f055605ba776c31f1dcf0e946374e618bd23bda720c60d16da2cc442a8b4f1bd70b643ba4daf834226c26d6ce4b1f2d35ce0c080fc996f254403d442f870e10ba5a6c5eb1699237e5078cb71ae60d347aa89d906ae26fc1a98a0913e2237c32f8dad142e321450e81130dde3d326d6c9bf1412042c50d802919bd35ce44f88de996f2f4c46f4ca79ae2387c5668c898c3e01ea46fcc890eb2396c5058ca711be41ea653c5b31913329c4f88a0f1912042c50d8a1d0cca1f2c6bd876f141226fc1a6802913b1329e74e8c89a156286c2e88eed141a2f7c89c48df9af6285c0098a1d0dde3504870928917be197c47b8c4911bd30863ac8e5a97c715245f1433b83420cec22145af83424aba18ac315141e16bc50c4be38cce32722d7c5d124390c5618a8a13141e1d642e88a0d211e419218acc890c52042c5f185d100ae095c5068ca713b20c5461089bf0b5e162c5fb4ca78ba2042c1698ca71eaa16ba653c5d1194e2832644c5d1141a32244f88ca79a824212644c56913b2174408582ab0b5f285c50a86970c521d6472d85ae8ed31d743b4446380761af438385d71962175423183c28a33146413287cc985f0a942a486670e82303e35e86cd0daa2f8a118c75d04612efe91d91d696cf0f9465b46f78dee0f8c3c14b49856203041714769876e3cec3b44b11937239024becf111bd613b2464c6e9220511de23b856c847b038c3ab405380a608f21adc6eb06b50d2616983488f37156446446fb8cda25f22fec77f236902c601d80b08acb183479b4563804617f20bfc17f0f350b2e30986fa83a70afc0e940e38ac60b2a06ac2c901c501ee06a807a826704cc03d4137826e01ea066c0cd00f50346068807a819f033c03d413d827a01ea05ac0b500f502be057807a8597159403d40ad815a01ea071c2cb00f5026604c807a8033006407141418032050200bc017028103f600b80fc953b46dc6374a8d839e081c1048661008d240654590db09521e0a2d8c6c303d22a1c2d889b891973cec7c945b18ba6429a153c045153907a691189b90d8e1b0c35d8695059e1d9408881e913da29ac5288a5f1516178c2c38a4121d62f4c5178a05157a3704073819d169107a632f81e9001a0d5c6a88c89033a3ccc153804521fa) (q (ReplayFast.packedGroup 6 0x3ddc4d5899b0b12265c58b90498ba226ca7bbcf77201d3f9e025804d00d601b40378049255a40944c186f507a60fe42028401131626dc3068b2113562e142a08fd11a7226cc7f385f11336155c4cf4fe79f0e3f9c4bf4b178dea023404787630d522c5a821c3330cc2329a812d025201f403c4bf50378cb62daa78ac6611ae1073678a81cd01c51bd637a898f065a0c8c194897f130e260c812c2bf133616244cb89279e2a07560ea8fa08deb266c18c85910b1216344bf8997132603e402281a119b6260c08e831f01b2261c07d9025206e3e8437a853d124d40de8c081eb206e173c0345037853e45aa812c48508f601a48c0829f03d645aa811c9ab20331bbc723ce471b41403e2c8899a9e471d7415f8f22a01b12dc4cf810b1356401e00989b711e31bbc046808f11e13fde1ce91689fcf165c2e8899697a32f448b443bd877a483a7dfcb170ec530861258cb097db2cdc1474b2d9516431457146078332181c79c873c95671ddc3b983a10d661f223f4c29f00d104fe52990b101cb039409f90fc8e5f18fc320848b03ae174c034413f948604fc3b587e914c104fe2de8fe7027e2fb45428a430e961d6c3978a0714c23efc3b7865f14ee18347fb89ef18420aac4718b2d0dce1a342c789d50ba23e84545824b048e2aca7fbca770c1a3f9c5428a4314c216f47df875b140e2fb42b48a8b0d5240341598a1d0b963e827f3c6651fce1d9a5f6ca430b7a2a145308fbf200e27bc5f68b79140d2fb67fb860d0c521a5480682b3143a2fb42e586e4a01b231471a889d08ce18bc2c781c113aa036c78a87550ae5401e7fb860d0fd21dac3ad8c2111c6163c2e88fa100ae2754545825315672acc9318a309fef29dc7fb81e9027d3fde32f8b7b1fcf1cbc3b74fd58da23e827e6d2611f0b015c4604f77854a0cea7b3c5b314453d4e2c48a549e9f29343548a489e33068419d843f053e05741e74f078c1a295a705c70f1e7a383438680111c161902555c97312722aaa74cc7950f26101c79e405f8eba017a712c61d0e0e1a32706c74b0f2d382e0cc92109bb3196c75b4c578d1e1a2c109874b18ae0d826d2c243201a06aa6a6cbd313f5351e2ab899a91e323c44cd462b932611362c6899a835718ac0d5444b8896113269ac47b01be15ca397c34d0e5d348619a80e087230e448c74d1f857e41da58bcb170e5518463088d0f8572231267ac0d10ae5006e00d862517cd228e3528e24883b4494451841c99bf1e0417d8782914326a445085e318ea29aa668c58b0c7532265cc8ee511ed0bee17d8bda990b150c24384c498f73484522493b8c3a35d4361914b0c7e2aec243847d010a24ec5f34c3f858a1d5a20bc0db082d30e61c98da8984330fc50342938eb630e4163894f01c608bc5f38f19052530660cc8d4c958f05f400b434f85820d3c1178ac71cb92fb60858095027d2f9e34686910a4a1392149c29308192f262f184fc91e323c4394440d86fa10342058010978f021404085fe96530f8459491dc827f04fc4748c4914fe2a145308be101ca290a09fcbc7027e2a2c53f8a8514ee1a5c3b9413f827e17445294bc7859e27bc32f8cde967b01f446f413f97862cf45458a6d14fe23840728a4314c22f1c4448f750f7204fa5e3ca6114fe29dc542869711c23d5c5214bc394fe22045424b3d807612dc54542eb80f60baa59cc551105d2b9608f80b695c3041c80c4ac187ca062c80c40ed81da3a62537c6e91475238658488e100262a12470cb090dd2004c53f48d1a17e2a12396ca0118ba27fa273c39309cd1bee3758eb48deb100400892d503da4a42379ce610f9a39f470545b38b1a287a2b7c5911381105e17681db167a15cc175848305850bb6176841705e1159e2f085e50fa113ee26985a2891f1bd42f38b6e882f1d4c66882c2876b1884644421d8ea60b0c0d1c4830c89044679e848e818716544ef40138222004a04bc6f3224d004e88580c3190a068c69a828500261c34396911d0021004e3ac876b1842030c0098353012e020c56041a39842030c79e870f002617e43ac876b190a0d040ff87131a9209fc13c879106321b9c0d1821d21221b6c83683b51f42096c1c3877911d232044118c490c5a420423384170fb236941704417855627d44ca89f8876b352486e8fe7066e2fd210ec0c30e2609fc3878c21034600ec3b885d10bae32c410e841711be0ed4570837d02820b1220bd0dd1a920d647aa8d0f0faa2b442b38dd523d50d5634a90510ef90d261428dd8843b00ec57685d114be155c53540c38eb23c0c06141398d523b6a061c7590ed60d4c0618c2113ba1d6473391c48187068c3068c210eb21dac18c8c8506aa105c1b588df00761994733813915da17447ee8fcd14aa296c4e38a23146a266c4af8a5f0aba0e243548ab311d223841a48c810186070c2378e0c8273237c68784fb0c1a470c3ac876b06320f5409c8a351d8e270a09cc60d0eb21dac18c821d0932126c24b899b124a1f6442a9007107a20b409c421d87aa0e2430687590ed60c642b789c71336249442a8f41167208744168ff70ba2297a2b7c3d50fb23b1c4748d47156617444e944178eb20dac1aa8f5486d71e543c984111e790d563ac805f80be2fb45f380108687066400841a38b660d541a184151e7a2b941aa8343082a105c008868102ae35040d143438eb2) (ReplayFast.packedGroup 6 0x4ad45a98ec8809301244d7804d1f36267a026c049135e004c4db804d00da26ac3e5876f131e3a741a6806a80db012480389ae809b01244d78665009901ae4c3898300d626cc1ce808b06360f84765406b809240344d7404d91e226aa025c5d71c2d012604981df0dea012c026806b00da01bc024876311b62b5c04787cf12c21bd43b188d511a62ae404689ab011e053446e87b7136e06d44c78b5b07a6024c37a9169070e33dc58b929503e20df43a7901e836b26dc025804d00d601b40378049036a4ab404981df0dea0ffc49986e7209e1e520a6c04b009a01ac036806f009206d495687cf0c1e024c0ef8b17130e1bd44c582b31e4221546a38cbe811f1bd4025804d00d601b40378049036a4ab43b188d31572024c0ef8b17130e24cc373808f13163c8468089b7197e0f4c3ca8cc70c55023e047898f00960134035806d00de01240da92ad0dea024c0ef89330dce2c5c94a808d13561d8c4698ab9130e09d41e9828105fa307c15583ab13063cb40a692d884eb023c4c7808d13560eb413a89b2875b0eb466b42758dea09d41c38c6e84eb012c026806b00da01bc02481b5255a1bd404981df12661b9c58b9295011a26ac5d28dcd17e1023e025804d00d601b40378049036a4ab437a809303be24cc3738b17252a02344d5876311ba1edc4698ab9130e32a48b48b5b13160e1c1e9837d174a0b0435e89831fee26ca046c6f500960134035806d00de01240da92ad0ec6236c56b89b5011a023c39586950d2e269c025804d00d601b40378049036a4ab428f86e70126077c58b8b89136e4a54346874b0c4a0a043ca41b581262c5c37a81b5135609d421889a70c3a1d8c46d89b51b421b9c94a868c886306d44d5809303be023404786e918d62b0a13ac695036a26ac37a808d011e3efa0dacb17130e1bd40469245132e06d44c782750d2a1b3436786dd13662f446a7839d1316260c0ec80dd221d09d60da898f0cb6024c0ef8b17130e1bd4046808b0a8a26dc13a83d30862213c6268ca91cda262c4c18bbb022115160da898f0cb62c5c4c3806f00da01ac0268049009625fc2a289831096390c58e861d180e1f3a13ac2751e7a383436981f0836b196c0498b17054a264c4db89a316863adc13a8ebd081207c40da8e0a932749144cb865b1faa264a4d1d2451faa265a4cdc8d511a62cc458e8c010ee9264e152809303be2c5c4c386f51d6e23043a086e71d7a1cc44c582b3239125fe04981df162e261c2a283e11e96213a369c1b50c81024e049899a8a8b2c5c4c386f5011a022c1f084308127024c2c689928a3f1bd4723444d8d2e392220cc6670a9232746648f7f054a1c3400880571359024e049844d131e2c5c4c38419136e0f845ad44198a3e199c2a48b171932327408884191e7a4472088d053193e1c34088451f931e26ac58b89870dea02340478b5b0ec60f541f088db131626dc4da87290dce0daa049c44d0dea023404780931316147c4d5876311b626d439486e70dde3c144db451fa01e12461528e888127024c4d984911356199c7f382a5162e261c037806d00d60134024804b11aa234c5b68fd1163a260c1a28b2304124ab40e08afd0d2a147c75b86e70e0e2ad44db44918dea0234047876311aa236c7e889b513061ca439586e90d2a1aa44d389a30cc21242049c093070e21fc1e084f912fe26ac33382a50da615124bfcb17130e0acc37a808d011e1d8c46a88db107626d43958da10d2a1b9c37786e9136e315c4d34093811a023c4bf89b70efa1a547f388db136a024c39589aa8127199c152809317b23954220497f962e261c37a83eb164226ac1528be90126265c222859706a225fa35fc66103b20ba43a98bcd0585113658c844d13261afc4db8cbf198f262c4cd8557198e263c01d8b17130e0acc37a876311aa20bc42a89a70c1a268c3308d2f1276260c7e889b2998f2c5c4c386f507aa409235fcb1913162c5c4c383eb20c62c644c5844d13261afc4cb901913560a942cb8f908d7f2c5c4c383eb203226ac333874f0dea2d6c3b1898f11aa234c1528be9163a26cc7e88ab51d26260c37389a71b161afc6635023808a0d440d08cdb1d8606047d0829f15b52c6658c83d32046418e4c78b5b962e261c37a8b5aa0472c6458b876107fe1d7a7c8c97f1d130d447c84b198dea02340458b191d12413c80c89ab2046213c47b8431131e1e0c830c6e71991408e37a8b56a0331bd480c4e8993262c5c4c386f5209e16644bf8e89131e2d6e7d78b5b24953a2637a8daf164226aa58ccb17130e1bd4046808f209e0f844c790231d12264c2cc8b18a0472c5c4c3904f07c2263c37a808d011e265c2cb8b1992fe36bc4d586ef16321d8a744cb17130e413c1f0898f0dea3a244d98be920453a26025804d00d601b403780491f564ab458b8987209e0f844c7874f18ea26ac7448f7ea09f1d3c58b89870dea01bc036806b009a01240258cbf133616442c4858d0aae25fc4cb8993124e260c1558fab1a5a4ab27d5c6611f55412e09980689bff0d446ff50498e9e3a24255502596b2492a58bc99b0b12265c58b898f204a260c37a8fe711ba1edc7fb90489fcf1bd43b14f7783420ce433080451a4a3f7c642815b00d12c5e4cd8b170b2216242c6897f132e264c3308fdf1f4134d64958d34962f012c026806b00da01bc02492ad1fce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d64072875b0e9e1d2c32f90ed0e5e1a540f488e120de337a069c35301a50bde7e0843c81a71dbc3ac8f9b0ba2039432f80d3040b26a42f188a114cd034e3ac80e521d617443b7865f1d9226a406986ef05cd034e3ac80e521d617443b7865f1d9226a424d8f9b12f60d9c3ad874f0f0223dc47a8823110a31242188b31176a194c493800d0342034c3a1896d040a16146da844501e60bdc1c385451c7525ee70190db1e56314c571404980922aca4bbc0491555159e0248da4806300c40248566914701244514633809218ca4b9c031009230f2379c03100921bca04bc0310092025a48fc0490062247a28cc04900621462423c0310092211a4b7c04900622efa289c0310092144a029c04900a525ae0248c36918f0124463496980922a3a2b1c0310092158a4b3c031009239324b1c049230d1e6e024879a92bf0124752495b80923d0a4abc0491971254e0248ccc929700c460e494780620124928493b806234ea3d1c0490f451ade02486b6903300c40248818920f00c4816402b809200c401548f1809200c494d48ed809200c44c648d78062012473b435b809200c41ad48ad809200c482348998062012469f48918062012473e4887809200c47e74865809200c47dc484f809200c456e45538092154a425c0311ab9210e0188906904f012442147f3806239ba259c03109651f460248e208f9f012441347cd806235da3e4c0311abd1f1e01880491b191f1602480311a891ea601887a8801300c400447a780621e9a3d0c0310f411f0e02480311aa51f0601880491aad1e9601887a48f3f00c43cf47ab80620124554479d806201243e8474d809200c43e6472d806201243e340758062012403a46f580921eaa369c0490f91015602480548d7f01243e2464b80921f0a315c0490f811516018879c8a3f00c40248bf289fb0124556446598962652218cc490b1e26544e543678eb60d9c50284b70eb627e43ac80e513f6178c2188367140a042c50086ef22da23dc624846513ea126c4ca85870e5a27f468c89f688cb1d6c4fc875901ca27ec2f18fdd08620d9c50284651eea19747aa893b161627fa232c75b06ce281408589f90eb203944fd85e30862237c8b688f51fba27f430688910eb60d9c502810b140227e43ac80e513f627f42f1843122da23dc76785d113fe27dc7728b98886300c43ad8367140a01f44eb8359021628044fc89110eb2039425b89fb1fba10c42f18eab11ea22c423289ff1616133c15882af0f4a203c2558a010dde1a548818af3168911963ad8367012a2812218c9f913f63f742f188fb1d550d9e3ad851f140213f41b38fd506ce1d6c28f8a0109fa3f6432543678eb6147c50083671af643ac12243678a8a13f43a5872f0eb627d42a2851f140213f43a5864b0ba610c46b2836700d110c63ad89fd09fa27e424d875901ca1b9c5c68ad711f210c46a884648a8b1d6c28f86651401147e3b8875b0eb203943a7874b0e3e235c28f90ed13ad147e3ad851f1f3627ea28fc4fd0eb61d6407289f90ee21c7c46b85f313ea126c3a585e30aae3aac47b88f51892214c7e88fa10e5a237c363901322a913f63ac80e50ee21d6c4fc874f0e96016c4fd85e30a3e27d42a288d714021bbc87684fd13ae0e7487589f28a8b1d6c4fc89f70b1635ec4de451f8eb627e42c389f6886316f466f401b9d6613e400d43bb82ae18221dbc3131ae60c3a1d6c75d0e0e3cec1db8f4c85cf163c31d4281a30a286213bca89143229cc501860d1a6509d61a286be84033fd4034413183420b0c3a7834704023a6408b868105ce04c2100c74f095e23b20bbc1850bfd04c63a784af088a09dc21f410f8d2a131c34740318062257a047c1d9068a0a9432d8acd042208240479045225a1afc1408047021e2262047c3450cb607641528211159a3fbc1dd86cf1592191c30f902b090e033c02340378d9e347201ac1c11e3d002e0ec800b0c8d00ce3b782010e7d00c60bb89630aae04c401a8031006600dc0478973075a1614443886515ae2e2c328865312ce182c30986e712d607a431f8467002625ec377896f0e6e14bc2a484b512ad059e2038226811f05dc4b18557026200cc01b8c8b12b616342c88957128e09d445388ad15ae1fcc46d85850bc625ec04789670c1a059c2e8897716621d8c18c877510aa0e1c16a82a912d2252a0b3c1670ba225da0b3c69512ce1aa40b3896f0e0e152439b408f826218a4244808f0127024c7cb4275826200d401b8b8b0ca2259c3058489011e3e5a0bbcf9b12e616f46f64131826225cc0bb896f0cc6255c2c3895b04ea16f44b14275826225cc01b803504ea259c5c588ad0fe600cc2ab8585075b178c00980e482ef00dc01a827512ce2e2c45687f3026225cc019817684eb04c432f897282ef004c4bd8c7512ee12dc4b185570bc61612098c035006600dc3b0863512c6155c0bb894b0b1a16242c8895712b6251c0988967171622b456b87f311b616142f1897b00ee254c0d08351204606d67d0829f17f505de2c685890b22255c4ad8947029b036c7848927008a0d2c0cb82c3057e23b408c41318b1a19844ab40938c42187c67a408f8e9a1d444b38643011e038c4ad85890ece25ca047c1cf12cd023637c9109089e05da045c22f045204dc09884d900d101be533810b14d101b67a4877280d7016c66f404d81ca) (ReplayFast.packedGroup 6 0x3a4228ec77d0d2a017428e83ff080a0a0472a8a7b1502184c01d8a6917ba17445398a4f15a6154451f8f411c6a14f424a84671ef9147665885d12436089a238c4711a2d13063ce880703cd12ee25d848b1b15117e10b8215123d0ede0c2852685930b241db445d89121304262851d08be11747cb486b801a0b04117823c90871a5c51348338c3a2c423e5c34b2051105e06d84172002038a0e6c75503991eee06d834b03b20bb21abc48b06ad1ed60068b7a8ef7196c1998ca6897312e483c46cb882a1b2a3adc1eb25211d663d280308d5b049448f46698ea23f4c071466383b219846c045cd8cb236022d6d26b13dd144631286908927278c6708a10816702cc218c6130dde2c143c088f711ea3124458864d0a2206fa059c91d186a02cc45a8e30816702cc20e81710f3a201c37791030ee623a46248b6112c21d8c17a81ad03cd10763778ea88167184c377841d11f2372c59b82690166468a20ec6ef136a2b5c392826112c10ef637788db11a626d458e8b370e49073e47081ce86cf187c31080ce806f076419980371d590d5e3678646866f272c2c88a56859b29ec4f3831f13fd09164a48772839f373c53d40d385022312062c6a70d4a18aa059d1df117900ce4f0855713c5003600690eb001a00cc5ee805d1a92042c7cd80d315da0d9c3a78cb1077e1df434a825704a60ef43bd82ab0fb61f543da8ad711fe498c419901b066e03142b64039a40e271a019c033001a3e6c06983670eb2039401c8c7b14a2277c41588df00d73f448b74039801a43ac006875900720d4c44f87cb135100e6006875901ca161c2c589c31aa235ec32f8ec880671d2c3a790ed00661d6400690eb01ca1f2c4d485871d9100ce3ac80d3001a1d3c3a590ed0f961eb2006cf9b01a62bb41b3875901ca1d3c3a5800d0066288401c8a510122277c2e690ed22ed00e63ac80e501a63e6c0198a4706ce28841f08c7b001a00e44ef8abd17be33ca019c00d01a63e6c1b3875901ca1d6c3b08033144a2954059806f0dde073c4f182ab17be272457f8c4d11ee01aa0e7c75901ca3e6c3b080b300de1bbc0698aed06ce1d6c7ba807d1d9e237c94482b320fa23d2059c75901ca3e6c512800d01a62bb41b3874f0e9629ac04889e30b9a299c63a90ed14c502467f68c4d1cf100ce00680d306ce1d64072803307c20242019c00d01a600cc048cbdf0b5900ce3ac80e5001a034c7cd83670eb61d3c3a580b3006617348768091040a0b3463a841d1ee617f434a9091070e20cc7eb8ea7008a32ca048ca750c1a24f40728e0314be2bb4541890117fa3b1447b88f51b8219a40228495093e128464088530982210c2d1846710d61ab2019c0b30eb2034c7cd83670eb602440198a5f1b8210c46bd88f7120100ce04880b3001a034c3ac80e5039e1b9c37782cd0cc615246bd8032839f03947548ef90d2a0e7495a8d7b04890246059800d01a61d6407280911af609146e0869503d23e3c24940918cba1d6407283670eb61d3c3a585c70dde1e0c47a8b3101220aac7aa89e113da1dcc3bb86951f2a162c1c3864113763a9c0e78357008a07c480140918eb203943ad85c70dde1e0c47e87b711ea2cc447b8c4d104619747cd8aed0e961f644178d590c2e124c0f4863f0c82121c23e81d7039e02645f38069252a02240a18091153245347c591891e1a172e3cf862a892729f452c8d6713cd02ce3ac80e5001a3e6c0698aed06ce1d6c085803909261bbc05987830cba222457888f711ea1eec5ef8f55063231344178f128927334452d40b38072042c3ac80e5001a3e6c0698aed06ce1d6c377878311ee208c059809507863d541c387d917be183424940b38dde1e0c47b8c8115da35243ec82ab016627845658f450bc63b9201cc10b0eb203947cd80d315da0d9c7ba807d1d9e237c4708d4905663d8c3ec85e311ee296c6b18a58801b00e400680d31d0500e600680d319f500367cd80d315da0d9c3ac80e50eb635ec00686ef007229145118a3507c21e0c47b8c8112fe26a452b8dd50c1a29643ec809517ed00e66bd800d0eb203943778f9b01a62bb41b3874f0e9622845108a4714660f845af849b11ee44244558c4d1496172c01c90ed21e239e44ef48a19af600343ac80e50dde3e6c0698aed06ce1d6c2c38a1f146e178c5af88f5114225fe32f90e091433b2451c860d01fe25d459e89dc8caf1d3431545cb9d8a161c67e40d381a6172c32b874b1faa1cba2e5c0d30b961ef633287bc8b97034c6bd80d30f96172a3b7c5291d81172e06988a102160d9c3ac80e50b9618344b68a75144e00a44e545cb8eb62a647d080d30eb23e6c1b380e50e9e172c3b789db1382178c2ab82ab1d8e1f641e98113111e316472745cb8216172c4f189ed1376178c1508f730d2a163c4d889dc8b970f8415585cb1d8a24fa2e5c3e118fe172a450c10b0eb20d9c0728a5f13c2271c18e87cb14460f842f98c7f073a041c765476f81a63e6c3e58a248be7297c3b689e08b9729d453589ed0c1a155c1558b25181910c653a8a6b13da18342ab8f2881a73e6c1b3875901ca1d6c06984310ba226a41028cf1229e23d459885f301a61d642e880e50eb63e6c2188205229e23dc6268cf113520d9c7d085cb0e9e249a2e5c1011836172c46f45f387c24ad41558bf914ea29ac3068ec4886317442f980d31f36)) (q (ReplayFast.packedGroup 6 0xb8460188dd0f6e234c55c8b1d1252367c5368463046229944fd8619195230946028c1b034e03cc0a381630f4e1fd24d1c75d0f2e2b7c365499f8cb2191a4cbc6170f49264e1a6876314d1263e1a68f5314d1247e1a68a690ec63ebc194832d13f6278c4e482c7123d241601d834d14d23ea44fd890511aa1d8c194832d13c6272415f891f924e247a482c38f00760d34534877f16623f446858edb0272278c5328695109e0764199861d0c8a387c8648f150ae243fa480c589148d23962c889c890d300ec50883ff130a39643ca8a651e7a09fc29389e310d227ec1638b9e90d300ec1a68a690d320c7c630484f94c600ec53b41fb887e07ec22047c38c422afa3d9c60d171609bc2604767801a005400981930ee24af459a87e70052275a39ac03900291cc659888531db9043e3a487db0fb220743fb88e906c2168c3bc8213021d1cbe3ec87c28e432ce452742fd83ca0f7417e44338e42025c0b2c42b02ca10ca36fcc710d7d19962cb8a468cbf23547e8888713c519761b3902a8c771d3c74c45c78e6218222dcc075103516862a48df71e7a3e8430482a3033241522cec1d71f4116561078b270021035e06b83671591137626485a285cf0d444724293a32e32c2037c2a524c5010e0eb8d80805300a402d801301ca1dc40c98cf109ba010c2de806e808728a46b78a2b0086178c51140438d323192014c01301ca010c006877103260a4c70a8cbb257a135401489a88527016c0c9801301ca1654021839d0ee23b24577859d257a16f41a682050b420a4c75582e685270b1c1a6855709360b4c006877111ee23d44428c49166216143ba858f01ce1a5431d8c3305261bbc6cc45a191be402436f459d802616f4072877115de0d342ab80908b2b010c006877112922ac44718b1d18f213d67cd801301ca08148f4404380b6010c26ec65f0eca0d0630e872e8087004c5e9800d211e1ed41ce80e50086273c50091e109b9010e00980e5073a016c3da800d211e2f4c66980430c262c241698a990d32477459488e911d6238c4778911137a208c45a8b1d0f6e386c56085bd037e471c37b8341099e13342ce87ab1ea20abc3d040438086479c4e684dd95ea452225bc3e118450bfe7308e130e99016e009803900b628843b882ff0c521eb474e801301ca2fe447787b711d2313401c89f71cf231fc3b683e1063635ec5708fe485ff00e4524801301ca2fe44718b1d00b6291c0068b7b149a3aac522411b851a3992085c09b05fd00e6085800d00721ecc901406d832e03ec08d403980723a740364039821612dc01c801301ca1dc47db84d4896f3504036c76b001a31e401c87710ad6004c07285c700b601b44718b1d040a453a236d2b50327003463c410b8cba1cd40068cbb00261dc44d4801309ba0392074c027004615b2061c09d028a04b200ac3530cca13d407480150ba2004c07288df07b6030c4ee8ecf096e28ec7ff86131d2623d45bc897481871d9c08580c31375042e0068f02802b005401cc00d1209005627a80e906a619940c985d10ece480446f801301ca042c00a88e1096e0d346a482ad133a358447b88f50fb222c42a885a10df6292a00ac46d17061d9c00a803888db1d9c86e419386a61994085863b147a17440c940e989ea10941a986650ece004c072810b00fa025425584b7111217444708695069a2e0c2dc8a9907c221a4074863b147a064e2ca8a4c81d30aac1f0878311ee208c8c4919507c223dc6268c0d055623f43db88231d1e23e44da8c81163a23d40748a49138a064c57a8e63099a13241cd884e81d30aac6ad855118ee2154307861b139628e4074846d0b9521a64f38bbd10d113d61a986650ed62402236c46d0a6a132427a497b899e132410a85ca92031d9c4e08a1f0ba2378a3b3c00d1ccd19960068e5a86a719941a98735801a2d8a1a9c6651c2a19940068b5313da43ac1a98a510026016c1a685510ece29d450282ab0c1a34c4480418f92f6063a332ca41200a0d4e1a9866513a600345b18735148125ee39687f490ef010402a887686a7004c2de834d0ece29d43068a8b001a0d4c4bd84ad1c2a013450284a905563b1452f497b8cca41b21a9c66506a633fc83646658ece004c8708665001a32ec54585bd12f51d9e32e800d211e41b232ec65d001a1d9a4c6c61f08b218fa4c5ccc10eed261e40687aa92a7053c0bd48978182031c2e5440988122b6a385c8d511a6356455c8952868f0d1c44b410d8a6a1e8a06cc0d9021914e652c8591139912163a282af056218c40049232821b0d4408642a7867e488418941f183e24a54385868c849f03ec153420f808a0cfc24280691e5e11ec10781eb24424052107c20d049e083a242c4850a7213124c1c33f1a4925fe2a48957808a199c69484c508ae152a479c66711e524fe1a68a69123f3d4c523491d8a023d3247fc73d0a82151c60c8010913f227c52348ab801a2dd23b5c00d1a110d3600683411cce27221a0c01301ca01bc531800d1252396c3b58a3706a60d041a68a2513f6278c1558a5515fe126c4ab48a19f3e1e0a44fc58b14a9145632584b280df00343b0889f144a004c0728d4d05e60f844bf88a100de1bbc3f38783127e14544f148a1801a22845bd8a669143004c072889f144a29ac6a6897f13920f8400686ef0f061f9c92689e2913f003459a45278582) (q (ReplayFast.packedGroup 6 0xd34534804b1f5e2892091c34d14d21b9c2ef81230efe0cf41a68a690dce2dc227ec92f0e290cf60258a25069a29a4194832d13c6272449783b303a6345c38a427994d6263c3b1412394d6263c5b7408b850a3bca025c33d0246022c02582638a562f1c38d4123869a29a452a88e50116012c79e82790f2216ba025ca3313c60d34534804b14da048c18f8b6913f5048e19e8a67069a29a40258a6d01161b9c51989e3084a24a43b188d511b62b5c0918a630c1a24cc5c6826314ca232c8088a5513f6057c7e584a1055613f421bc55b10a9098e3b188d516da478c46d8ad7136a22c434b89810cf61c942b292a3253a3a2a113c05d2069048e1a68a690ec6235452a8dd3009629b451989e317ba29ac7e8833d14ce2954434834d14d23eac480404b867a299c091804b14d6171c35486b10d5e298c113898f067a299c1a68a6901161b9c51989e3084a24a4590876316de31bc46d88d3074a26d458e864b102e098c4fd83f109660ff65f6872884c70d345348a3313c6263c3b188db15ae05c404586e712520bcc4138a551eee09b47508652844f28cc19e8a67131e1a6453286a9044e0ff44e48a630c3a022c5198263086e338c7d080e3045245541c0852515761a7a131c34d14d23f042e78664844f263c533834d14d224a4508865f0ec5048e1a68a691466278c34a85c714d6089c0918992844f1a542e38a6b067a299c04586e71466278c21288d511b6234c1138b6d136a2c740cf8ab70dae29945318c351b961c5c3928ed902e2098c2dc8bec844f1a542e38a6b11a62c7419e8a670bae32c455b822714ca18ee1e98dca8b8f263c2e3433d867a303c31d8a6a8fd30a140c2852b002118ee4c7833d0d2a171e1a68c6114d10cf619e8f7f146d10de44f89c8867b0cf421b8a6b069a29a42e88dda886f0d345348a6301161b9c4c7843714da1d8c5b788db11a62b5c58e878302e218344ca8efb10921f5a21bc08b0e0e10da19ec34d14d20cf45358be91bb5135e1529036867b0cf421bca65131e0d34534876301161b9c46d8ad7176e29521ebc17104da1f5a19ec08b0dce0d345348a3313c637143838f3914d629b40cc898f0ec62dbc46a85df1fa2171c50841ff8a92196439b408b8116299c21b834d14d236bc66489af1391048e1958aaa81170d34534808b06a20f5a045c08b14d610dc2ea843c8117048c0458a6c82470cf421b8a3313c63d344c2872d0a0223547e88a1081170cf421b8a3312521cb446a865f1662284465e8e270d2a1aa4531861d0d161a341168777070e022c1bf82c5131a137c54f80110c8a06640ff81fd0875022e11682290116004426b812320950cf63f48a650d3210dc5198a6d0c761cb446a8b311162342c19e838706fa084c46447e994ca1a641a680b314d11cb64c78992887b21fc69e843d033e1fa221bc34d14d228cc4f184370e5a0cac5358aab93920efe2eb8cb10baa0efc70b443787a628cc4f1834d14d22aac5368aad14d610dc5598a670a82152420083fb146e27ec5088af71fa220b447a8ef71cfe16344b94437955629b41e9834d14d210dc5908a66886f0d345348aad14d610dc739873c955b2ab4559829314cd2ace5558a6d07fb0f4c1fe4aad955629b41e983fd14ce2fa4523834d14d215242c98a3687fb0d345908a6887f70fec1fe4aab87fe2844555804b94aa174465885d5148e162c1df804b13912aae51989e314d63f4446a8992886f0d345348a3313c610dc55583ff14222ab46c48a6a955b3e943be4aab869a29a41528a6707a62c845364a33869a29a45198aa9946e2a3e2c68a5494771acc3254a33869a29a407c83d787ae27224ffc8ff033e2fc24dbc2b9120d26ce2e88a46935f166451b498f8e5a263c52389a3144a0d3453489af13f60c944e483b981b63e841dc87ca935f1cb44c78a47134628944d5c2bf0b9e362a4d3c1a10b9e3fbc59549a3869a29a4191832d13f627244afc2bf124d1fd66eb874d12bd1fb6306884912dd1cb639689e28b2b199c2ca424f832a093a396c34d14d229546e9834d14d20ca4512831f13f60c6419589c9127e1cb47e88a1107f236bc5338b3116da3ddc0b08a630d521e9e31782db0ee91cb60d088f50f4e40fc39647a794aa06841a68a690b1a28dc7bb923101b2173c5318a6700d231d414f8bfb14d91cb62ef8f3d14da1e043c283d31b5e3642393c2a524c1018633081d90cba35c403046ed9f42291a2c0c8db11d604e448f8a1087bf0f7c3d54531869a29a41918aa487af164452a41638cc21c9a0b0c60b0c1a298c097c6611b5902c63ae876901610276212834d14d20d640b1858111aa236c5b98ad7180602741ec8e0907aa0f5c53689fb0ed2299452a8c5d158612840d384c0813b0e241a68a690652160446e87b7085a0ab446a8b7305c2051c0b1842b1d1e300c41d892906c2310c0d48161013a097c408812f0fde1fc43fe86f50e5a072429886ed089918661948b5c82c7299c1ac834d14d20ca40b18a548b030d3403b8a6882c71d8c0b185810c310a4640a82908c330d34534832914220ab41c488d516e60b8446e87b711a62c7441d842514da38242f6842b085a310c0a387f3013a1fb22c0ca1111aa3f4453585df11a62ae41a68a69065210944d1846313f6299461286130b0249e20b1ca1111aa3f44535834d14d20ca4156838916e6) (ReplayFast.packedGroup 6 0x2ba043c07d197a038c0068069010e30fc7d18449015f239c2b9408780fa01a48dc87530c3a3454009834e80fb176c5c1815100fa004c2aa407d82a22e0c03e8379001a0ddc4a780af01c604f4056813302fa021c5d9836f1d462f94347850700d2095c177834e82a3003403e8377015e08f4305894f027a00140718bb3015a0dbc1e98b830ece17641ff852319aa039495a8471135102be0068d950ac201f40a88ac680fb16f403e8e5d003708bc02b801a80fb1744006836d129e0dd431180af07a62e0c1a9807d0d261a4437380870d2a104c75480e480fb0d4c1b680af00fa16f41e984df1d4603941d8c4c7000a00a44f080330bc623ec734436d8ba2004c057800d01c6200403e834f88da0d4a057c00d069e10d4057434f87f600344a7862309be0dd434987e90a4210e2057c2c504c60e0a03ec00d0582253c03e83a70a4639740578cb680fb16f403e800d07a62e0c1b6875101c621ac72e838707620d3c3738087082603943c188f51662006c5ca835286db0034160894f170636549058cb7016e06042d780870b720db448545b99e5a1a3c2838eae810f404404345af8d123cb427c8eae88db00a4236458182ba0f420c1d03503063ff2298c1b9024633da292cbcb23d113f601489da89e700a44ef44bd80261eb2249c2ad02521f6444d44818ee2005223ac0cb05c911c61558ec4889b237c50c444b81ca2a2221bc4cf0992172a20fcea70d221a3475885250819105e1948e8088230a8412d436787360b820d6c7cf056210da085c4f30d6d001e0f381ad000e302a04fc09f0215074e15f882503a623321a6c335057e20940e98f46857b0ed431c8c26850f0d9c70f41a38c3e068a13cc2b10f4900d601a8640832f0fc476f417582ea11020c2c14f002d05e61148cb082c314cc3788722813b0f943eb4005869a29a47a980048117194c03fc6170981012e19a8416800b1044523804b144a0d34534800513f60c8c04e8a670ba229ac0458a6d17b6264c46a88d316c22cc458e8fed180e1e0c4f18a650dce173c7d0877716761b041c38a11058208a42248eb10d1e188c03f408b81161744535834d0a9229a47d0860902c21c3c3868707002205e40cb8e0d13922e6c2408c6082c3022c3048189009628943cc83d302f23b2c693838f073a28444f182c101b63d7c573873c813b0d34534804b144a27ec191876311a62ae40c28a6d02c2295413c8a11013a306c4f1814d139109e637386e914ca022c3c9804b144a17447d08a6b1afa14c4531426384523e820b0c161069a29a40258a2506461d8c46d8ad711a62ae446a89291636193c52a84a10f36215415589e3029a23920c2c34d14d228944fd832317b62c82002ca47000a098c53182790ba206145354279869a29a45318a6700962894179808b0ba229ac4c786a90b0231d456889b515ae4a8c5368565083e28447fe86e7202224cc0af8efd0981098e1a68a69000a299c52382630d2a1bb436c86c704b209345358a65016629b420f8e391421098e7d080438cc2010a002ca47000a298c32c8489160629943098549097a12542e88a6b131e0d34534876311b62b5c32686e704f207fc1298fa0800b291c2e88a6b131e0d345348c6f00960d3452385d114d629a4306898f0ec623545b682f3095a28944948387071e0e841cf839d13c63184359862b00aa217c131863108ea001400382bd0895098e0e0912c830b0d34534898f0ec6235459886290489022e143804b030a29b42ef808b131e2f6c131408b889a278c208808b069a29a452a833311e62392226c287131e012c512834d0f5e29a2208c34d155229a2143c34d14d2104452a418594aa0d345348dd301162f8c79e412191ba1edc4698ab911aa20ec1ea8184811704841438a6d1e7a022c3ae844d1e7e278a226c44d14ca022c1438a6d00962894533809d142202c453591dd16661cb2226c28714da022c79d8f3c883f012c4828a248117012c5128a6713f6107c535853114c60a1c536808b0e5a3e0c50888d51662048449f8fa111021e546be8a64883f29541a68a690b1226ca143c34d14d2295414384119bfa240219ec33510b2038448d4287869a29a44c7876314ce177c6c7418585660e3c6548cdd06c2077c1434177858e1034091c953070904860c28121010a17fc1a68a6902ee299c0908415082229544fd8a110246298c19e8dd28247012c5128123120a29aa19ec34d14d2012c5128a11013a278c159832314aa14c43b18a6b11aa234c55c8c1b13924a04238814d14ca2bb46a14177824205dc19e8be3146d0cf61a68a8f14d109e62a486590e7d05de090808502ed098e1a68b6514d104861e9804b1e7a107c0258a2514da177c58f891e811714ac04586e7069a29a40908a6d1e7a1e2c387827f0e26299c532826314d6263c34c8c6084c7299c1a68a690c26012c5128a550246298c2c68a3704c6284424980b1065227ec4c0844d1636119c29784950ba23df2131c34d14d2184c494809d13c63cfc4fd83231f5e2c6c22688d30a1a127c55c88ec8247012c5128f751112278c04e8a1082430d3453486e70bbe1e0447b8b6104f2012c5128123142202744f1877f04c6048427e42638dce0d3453485df009628940918a11013a278c3bf8b6f065a268c4e48a4704c625fc85a412380961b9c2ef812313f62f6c3c388f716c2)))) (q (q (ReplayFast.packedGroup 6 0x343838133075a053c05781510f2a1d3c09089f902d223542c48763211a27dc4938a9482d30eb438380af02a23e044f841219e9a00ec00283231f5e04845078a130aae18345f1817a815f00341e9814f0e0e0eb4099803b000a05a47518463021e15240578a03050229745168a1914e6155c3068855105a306c0be89d0815f1c1c09983ad029e0f4c0b48ea308c6043c2a480af143627c45048faf11aa2cc43b986950307199c39b40af875a053c2318e870e0e04cc1d6814f07a605a47518463021e00ec00285570a92060c0c2817d015d0616159854906462c3c53a860d1d8e05f44e941838a9228145d68c6f02ee05f63338afa821f00ec002810f1526060c5078a090aae05f20c1c1830aae0614513817d864605f40bd41858aae0acc306858d118a29049138a1e8307297c7d48a22821f003449c828114ba28fc5168a19150e29cc2ab849b071e183442a88c50fb2043c453889d11c620f42f085e504de11bc3bc83630e9a1ad40bfc1250c5505f6783860d257505ee0bd858d141625d45c2417b97ee2a820bbc00d1fd2280c1908a2c82eb003472241698e0e053c1d685f725661e4c3a584491d3e15047d083bb0e0e00ec2ee84f91331055e0069140829f053c72a85410e0e3a643c782a516862fc40cf8608829f00343838f4d23163dbc7ce835108323912099c61d0e0e1aec345803b207a150455d81331e4a004420992c88267003438386bb029e40f42a0861d0d1600ec2a3846109ca07fc7a68223026643fc8a0414f8d76389207ec0fd0102021420782c7007639ec7d9827f02ed03f679e91b081f7003416840b5801a2a1c53d8c1514e500f600680fb058e103c3ae8317007a33dc71c827b1a26013418881f7067e191c09184891c8900f6163840f0eba03ec18b803d037209ec1b984a6807b00ec163840f0eba03f41c2817f02d2053c0a080b502ae03ec188875702ea0ccc01e4175881e03ec7664157801a0b1c2078385029e1d7407d831106660cfc5a383d10246010c7224123801a446207ec75d022103ee20782c7007603ec091837c81f70b1c01d840f01f603f413f8e7a81fb129c119806302f503ee20782c7007603f411580fa81fb41340b440fb8eba04440c182c70076103c2988f1b01f60cd407e40fb9e7a2da4112803b081e05d407d815682eb1d740888f3d1ffa40d407e416986fa06141c241578b0206f400b8b8682a324740884137865a2752083c22d08160a6a07fcdbb13a50396387801081bf0114333833f0076152479e806d0c1213140ab85030b2a1772061c00d1272286453d812b024a10da057c00d0ade28b2043c00d146228ac5168cf116420c647f48a9100c21eec879405b85661f4a01cc3870382347a006c76b001900a601d8004803719f422f867a802b18346ef8138802704a41b2400d802a00e400d802913be005401c8771002600340c987e70f5900a601480148037064c04380c30036004c02d8bd302261d9c006908f153202ba02dc0870186016a057c015003646dc3b888df144627844e380af1fa236fc0838b7c818700543b88013001a1f9c4d440878b7a006c46f80150ee2004c072800d010e1f9c678838f16a63b24102858f0202249c15f85fc810f016c00980e5002a006c46f800d17a6423c3b381131eaa2a642de80051cd223dc47a8c4d1fa22b3c4dd405b802a1dc400980292569006e00d800d002a3424014401b802a006c02d89db0ee2004c072800d0f7a1f9c678405b915622a2026c1b70491006e39a84810036016c31481930979006e0c9805b0c52109400d800d11c2004c00a85d1005213d44d48465009901f64c3821a80b71d8402d80130895016e00a8b830ece0f8403e88f51662016c0438bf9003625243da8f94810f016c00d82cf1291016e5c1876707c23aa43bf801b0ec2016c0e7407d8efe006c8a4878300b71ed42e4401b80b607a430e80150072006c4158cad09e5016e00a8039012a004c00d800d10561eb402d8ca513bd007e155831b16022af407f8c5111ee23d400f81b11046214c2d285a3014605a422987a50fde030c1b3812c803701f404380e30ac2006c6714087810e01f40068d9502a2037c1628801187e02b409b868720220df42e88fa1075246e41a740df82a201f4006894f06f637340a8800d129e0dec31181750d22116416080df0ae505d60a8800d129e0dc41bd80870dce01f45c186951b9a141c55b806904a605f42de8175028105f61a980130b7a039463282fb1d510546043807d02a21a0c02b838082a3003403e808702fa253c2e9822f0ae611fc0a88068845f003403e808702fa174c4a782c101bf02e406f800d129e021c373800d00262e0c0728d37002a0b04117881f163a1e0c01485fa845f00342e8801305822e0c3b3822f04c60c6c11e4263845e004c00685d1002a0b045c187671de208f60c9908f256908be0068d37002a0b0427e417d858a315461f41518ea60b1422c915482671a2c54f84d9125601a2057c5f31445021e131807d197a003404380af0ea6374416240af929e04f41c24087810e01f45c18767001a373405780690266096455b837d07020d4c3a982c11b26004c3498d3701ca00a441483b0826732f45d2868d1d5e3b4c7e087530c4602b45bb4087810e02be28384f90d1d021e03e8dcd197a038c04385d91f820df45d282c517e2) (q (ReplayFast.packedGroup 6 0x3ad457582cb038e133c3fc880310161d343cf81e7043604a41ec855f056e027c07880a8806705ec0fd84e3006509fe0fd817b09ca02bc21b84790066123211ac613122641020e8c65b0542074439c823503ae104211ac27f046913a62ce8fa10da21732246c1fb13da05ec4ed8b0f13b111e60fd86cd128a32c42e883c70bae094412a865b1362117c323861f091910de2728e9f09d21a5427884f313bd043e4298479105e0adc21b810e89e705ec088874b13c2269482e44f1a51605ea274c4e5015e07ec0bd803302f631844f644e583f605ec27289ed09d200cc7ca8c6089d305ec94689e102f616340b189dc89cb05ec271c5d125191386330864689bf154439841fb83f6137c4f042999b5e45f20fdc29903f627840bd84db0b120a7c7d089de853327840fd817b05323cf48be8f7920ba14f47c341fb89c207ea203c55713c107ee01489e113ae24344f4840703f60f4c1ff8f791eaa142438544e193c210644ee858d02f5101e3b1817a82cf059c79e4299880e0a6426d44df82f616444dd8227834240fc7c941fb91aa1c7c0fd822709be27820fdc9e113da236c4da88d51662137c70687990dce13848088c3b033227b421f89ad03f60a2410187250d2a1aa432089e489c31c7c4f688d516624512113c02913c2155c3cc8797044e404482492db13cd137e79e817b0532137c1a8917889bf3cf4203817b088606848bc44db863239d48be44d985a60cac1bd8fd113a512fe2a88ddf0eed045e1a8844502b2045a0f7c2ad1cad00fe39284f10e5100ee51189db0656270401d83190b1a287c3338045173a15247608529111a3e841c0403b944616cc4ed832b13820d3c18c803b03de288c022806d002212fc233803f09120e0201fc4d9007e28c226cca2b144e1364373871109b513765c78c4b1d55136e7688a28897f14f425f84c50a52198426cc03f00be28c2129c8e31e2100fe5138a2b171e2b5c47c8eab08da0e0201dc34f13b60cac4e08319008a01b4515849514460e042bb84d9097e386429e80110076094c01f44d987021224513860d08ce276c26c8f45113a2b4447585d1145e231416a877489b328ac35485d106d900fe01f8a30809f01440274001855e0002087c747021d03b60c580ec81671a6405941f580c607d225ec59b0bfd129e2cd85dc802f166c00b41418b36050209ec59b09c9001609e8004826b04d4002413b82760012240c5f5000911fe2f8800488f7170c00244718b820012237c5bf000911b62de800488cb1384002446389c60012029c4db0009013e0278052800300044b440ed8bca03b2098c2bf0261118663e8184824304840ff445f8cb631b222dc55109b911660118896854f035415340378cb200da229c33511e511260138966887300944b14435804e24ea0e9c33503a502c674f80b088530ccc78a431b86363bc2207c0250acd1036163840c803b015c00e440b89ee116a1ddc6611fbd0a56033829480c30d2c0304337866e04ca1d8d219037906ae12181aa875b38ac0c94381a33a07da1bdd29908990de685381b686ef2d540f44375a35a06c21b9cbc103fd0dc68ab813286df46a40c2435fa18e112a187d19308950c362c481fe84a73cec1a741ef869e28ac01d81ef0ed228c20f7d19d02c600fe2e88cf0807700fc24a8a231452317456b88f9114e0d3c0f6825d063207bc01d875d000a1054187855705523d020f7ca290c26276c1a782f304a500fe514861304ba276c19589c1069e0bcc18c8a2303de31744538ad711f200fc129d1932212339474a81710aea34e442341ef869e276c19589c1144628a412e891905e60c6401f91930af23f6c24f85770af22c2c15882af02e71ea475f403f83da0214022803b0eba10540f7830d061e48848ce87530eaa11ec4a684e8806700fc4f089db065a26ec1a780331eba397c06f905c807f279c1b6803b04a60dbc8c9403393c2276c1b6832d13760d3c0028033007e27bc07e91b702e62cbc4534173865a26ec01f89ef01fa27644f382f3176e27740b980df8cce2c9c06f417393ce184c4f489311f2a330c326907f198a1ec447488ef0a1a0984213842904321f64260835f0bca15f40b9403f93ce2d7c47b858d189227740228c29092a00fc1b7c9e91f2a02ca129c9db065a26ec18c89e120ba094c0228d290a923b04294888d12f10db64f681b7065228ba1b3c1e30f9100360068d8286a7003439042cd801a0b321a7c00d15290c86006851c81a700340694281801a0a0218bc00d12ed09de006827685f700346cb42d1801a370a167c00d0a09040e0068102830f00340c34059801a0162162c00d11150a6e0068d9c84f700347be426f801a493a131c00d24dd094e006863484930034813423d801a415a0fcc00d03f108ce00690a8845f003487a422b801a4072112c00d2139088e006911e840b003486541ff801a24e20fbc00d145907a60068a7a837b003450141b9801a2a020dbc00d150d06c60068a3e8327003452e4185801a293a0bdc00d13d505a600689d082a300343af414f801a19aa099c00d14e5048649085891249043e2d185a902d63db2057c00d0e0e053c0578f4d021e28b4511858d17c6287a087c70702660eb40a78463015e05447a681211436043c5024121824200343838133075a053c23180af02a23d345018a19021f0f545f1810e8243) (ReplayFast.packedGroup 6 0x376205bc14101590266237847b1eb60a0a01ac099016e00d41238bdd036e07ec34a846f08f63f0403482a30cb60a0e460874107f647ea123c03508e20b1204cc0b701320b1474f8410813306f4123834f006a00a40f4844b01320614314828308e206da141c17b055607dc0ff86a70d4a07e47f684b70eda208c6b58943018e251a123c035005208f40fb81e9089602dc04c8185037a07fc1608471058a06dc237847b1d5e01a40ed82ef05d2003405c83191df2091c1d08747018a0d9c62742478d2a02dc01a8471036e07ec01482c5058208f40fb81e9089602640c281bd03fe091c0ed825b0426003430990d31d263be415a82b711ee23d41d0887d116203142b6867f10ce1e7c2658e8a806b02dc34a8035095606da123c247052e3ac2121c1b1045f161c0c9410f8a92264201ac035089600340fd89490cb600d404c81850aa202dc1ac81e90d2a043c1528f7f16d61c747e089370506067c633410f88961a9c0de81ff03ee08f477c8783074223d406287eb021d00d605b81fb013225240f48695006907be2c381b0806b04440f781f7006a2eec0bd41ef832606141ff8daf034b162c0b440b7813206140de81e90d2a113414080b7034a07bc16281b7045e00a42a88613118a207c152808f168605ec12484e71b5e05a2117c22f089a06f422583eb03d20a04869422f813213d40c2420b863a05a20f7c355016d069e2a8851d024a051c41e888f06d219dc2d441a5816e16fc20841478aa235ac3ec861b0cea19cc44c841a816f0a042268099030a06f40f481ff03ee0f540d2817b069e0e2405b8411037218a434e869b028e112c0e78dcb189e23dc4118d6b1ad2250c4a341478c5211340bd8389037a0f540c281ff00521544309927903de304c40f80c703c61b7c62d40b7834a0d3c0bd81bd089a07dc1ea8099030a07a405b82c5036e3f4447a8147005215447e8882d0d4e18a41c481bd07aa07fc736861303c649e40f7881f018e170478f40b788e211340fb81a502f60e241a781bd07aa0a0404c818503d207fc34a85510c260d4c069849303de1f6402d8c13114e207c05c80c7107a039c0f281e318b608bc1b081c10486047c33880b70d421164315864d093a1d3205bc1330cb6159c32087510ea6187c05b41a5834a0b144978410834b06f422681f707aa0a0404c818503d207fc34a81d9034a184c32d8bb9125e2eec2b386470ea21d4c30f81b708ce0e3c0d380290d0a154439780d30fb2177c43c883d1c1a1e4c2b68363069213f20d3c1f703d2184c1ea844b09f23a4a0d2c1fb1eea06da0a3ce93089502660a3859b0b4e1a5404c82bd050102660f48613028e1a540de85a70b66166c2e881b70d4a1a9c0fb859d036207fc15e844d071e0f5432d87bb03b215841ab856702d2011c0bb81a50132069c0ef820b054201a40a18193018a252c76341a787aa184c654882d106220ec56b836306c219c410b86550932125c27b41a587aa06940f1821900f60d84176883d06323134654414783d21a540de85a70b66166c2e881b70d4a1a9c0fb862903fe05ec0fc834f0556051c2258029006a11341e483d51fa220b40d38f1f038232a40f1865b03a207241ab80690ffe050c36941a7889a07fc40f883906c60d8409286750432256c42580d2806b00a40de82ab0222064c3a585570c26231440f865b0069051e0de82ab0d4e18a40ff83e1096e1db469181a710a2051c2e0c1c90ffa256a2d9c5a70b6616fe0fd8bdd036d16ce34a85a70b6616742df891704aa3e822dfc5bd00de05a22dec1930b73163c0d845b38b4e167434a85b30b72112c2df8b43135a16f4008863d0e1e1ce22dfc2a31f4116f65a189ad0492004470584410c0a1e622dcc77f0b720a0e037865b054a3764023871d0506082a2dcc77f091618f431c82a51bb2117c38e82851a0516ce2d3859d08da1a542d9844b0b723cf43878dd88b7306c42dc81690b1e064a2dccf371f42150412a82491c161e622d9c48b0ba206dc7f7817b1f8211347e888f5037a25642d7c5e3032516762ce85a78ba20b122cec4e90b3707ec2e881b68b2b076417745818cb6159a2bec387071231040bd41e18c262584674925303c2001a2b3c621194101f6134807c8ac3187c241863e8a431d3429042bd8cb60af22aac8d71d250af60ec8bb9057a191a298c00d05a1148e155844d01fa06f2290c69d0d3618aa28ec055116e1ae2286c00d059d141e0d1807a8a0b210481d44fd81722b9227cc26311ed13de3d2886489eb153c0c944f385023d92278c5570325139637f87010cde169c09481250cad004e33880131121138e42984e3099e168a271c85310aa381415c88988153273c515838f015112365158843145110de21b8a5a88f305d402590fe886f296434c8a5e882307a40dc86970265101e52c869714ad09fe0a98a4c83f707a434c81b881530cb46374033806609fc0bd81fb0ec623544b6876901523d5442a8407005102a60548095006507ee01981fb082102a60fd8033015210463b4834e815309fc0bd89e5006602bc4f48aa513d900ce0bd827f006602a44f680f192923182054c029080e05ec13f80330ec623544f38029105e07ec4ed80a901e23a7c4ec40f186b208c47aa40a993ce05ec4f2896d121a27a472f8acb0ec624cc61888d511b6234c0d38b6d116226d49518ab9009e))) (q (ReplayFast.packedGroup 6 0xa24377872511762c7475582ee80cb02b40bd831d02d20d3c03283c105cd019618c834f015a01940bd831d02d206841af82d102860b940dc81ff0d2a10940db80850cc206c4377878311ee23d447c8c49166226d46da87250e4614d43d181e50ca6126c0c9408586320d3c056806502f60c740b481a106be0b440a181ff010a10940c9830903621bbc24d878311ee23d447c8c49166226d43298db50e4a1c8c0f2810c85cb02b41a78319054a196c172817b063a3f340b442e5869e0a9418c8fcd22f90b461e983eb08763f0422640e5854a3adc46080e481ff03fc1ba42999bce0b920f9c3a91f4104762588652815b02b41ba81bd01ff16341d640ad837a45f402281bd069e0c640d080ff023a02b42a1843d09b610fc14f81591f820f3a07fd17d069e0c640228bd5034238f47c340ad863201141a781a117aa06047614093a2fa0d3c14c9231173a0edc24840438ba219847258f9705a2024c0f980ad05a2024c0f9834d01fe0b4404981f31f4239cc02141f383d206e40db844b0326341c0f6c5e308d902b618c87c30c3e392c6d19181015a1d4c3a5860b0cc211741688093069a45f4189831103be07b40f983d31b021a5402b8d1307060d2445388f5229223443274349966213643b989ec85a319842448663152e1d4c1da8ae72549024e014834d00660b4404983650692155c21b8c6086930d940498033069a0b441b4836701fa0dfc1a48fc686ff362450a436985563f1c29c436799f231821b2c033069a0b4401481e90026064c309855706ca03f458a81bc86cb064c2ab81e90c260d341a48ddf0455024e019834d05a200a41aa855706ca07a40b48613063a024c07e837b228608aa1b2c033065645cc4e689cf01fa184c34c837b06c7450c788435583260cac4e3434d8cc2011422e40938cc2392c24481bd012645ca1a4c2ad24da435c22642d1805206dc52f8a7d13a6155c1958fc704bb0aac1568147940a03f450d4035836e0db45b74013802607ec0db80350ba2061201ac695006a004c20881fb036e07a40dc869d0326153c0a3825d08961ba430981ff17ba07dc168826f089a11c42f1803685a3004c0fd81b708e21a5401a8013082207ec0db81e903721a740c9854f028e09745ee81f708961ba430985e316be2c2c47a82a910a607fc2ea80371c0a113408f8ed306fd09760f4861303fe00a43ae8bdd0956017c18a8f750d9607dc38c817b0f2e09741c482ad0bbe1f64397888f07b2381435685a2828f004c0fd81b7028e1a54255844c828f07a43098013028e112c0c9854f03721a6c34e81fb036e07fc23885e309c6467a0a3c5090326153c0f4801303721a6c34e841103f606dc01a81ff0d2a00a43ae8bdd095617dc18a8f750f2e07dc0bd83d3055a0e240a38613107a124c6218361024a085c29042718afa3362110c3db2211060e2a4818282ff163c0b44013802611c42e88185196207a40bf844b048e07dc00685af0c2608dc0ff80371d3e113201bc55107b61e2447a885308b6138a009c17f048e0b142258013006a07a40068036834f0cd487340378c2606dc35286a70896150428481f703fe1a5416881a71892064c5da81b104422f2401b81f884433ccc17741a791d223dc2aa40138d2a004c30081a70ba23e8416284e9036208847bd8f3c8443064c2ef844b03d2003429641a7802618042ef824703ee00d4110802908e20bbc0d3844a844307a430981850326153c2ef824703ee07fc34a817f089612f40068e710e6e161c0d88659058a04cc35086a31d3e11341ed84e31ec105fe1188034802700d4009844b0eba0d52064cd0f120d031647488e3136e1f62009c349002603240db8193030a091c0fb803505e607a40bf846f05de03145fc8777167605ec1c38ebb089a076c137910f05d2348472740c5806a091c0fb81e9036e05fc0d385eb0bda1dfc474887d0a62153c0ff8695058e09bc727813b00220974110874d081a031412a8eaf02f6031c2b6858708ce267c0d841a7836e1dfc7ac844d058e09bc727813b0022088420683870a1905fe2a781ff0bc63d64226826f034e05ec0bf83870742031413888f510a63bac2d2427184e21bca0bfc5e3179205fc3bb41a78bc60e745fc8bc902ff141447140c98c5206140c9854f048e07dc38f803503d207fc3b8823108e232c42ea8889089608dc22685e307b603240bd8389055a069c1b1845b0cea224c40e836081930d340914013869206140c9854f048e07dc01a81e903fe0b1409982fb046211c465886a10d46112c2f183631d3e11341ed84e3055a0aec15c88f50f1219c438086ff09ca223c449887d103a03241b2801302fd03262a7838d12d61afc22487ab0fc215b407680c886c71f6444785a50b46047c3378f6307a60f6c22682c71c9d0d5636587968693091c01a846d0ba20b1427481b1036e07a40c9834902ea012c0bd81f91792112c8d8844d1fa2229c5db43498dce003422586cb0f31091e12381851f420a8c01a83490676174416284e902e90d2612381850ba20b1401a8fa105461a54200865b11810bbe237847b00d10a5e3b784c285273dfc023929f0e39091e2b58193048e048c0d0903303dd091e01a8247058a414465886030c020a4c151852b08021102141c5870309091e32d86950506091c008829d0c021d02141c5410a561cda123c5f91ce2) (q (ReplayFast.packedGroup 6 0xaac47b88f518922cc46da8d111e1a1ddc31586bf05ba218442d81fd08a21d0c3e481e30ca907f643e87d91fe215b20cac5511ab211da051c05501ea011418c834f03423b0c0418093030206dc0dc817b015a065435481330cc23b04377852f014506560498181036e06e43778c6483030d3c1df80f480ab01541a7905100ba1df402a4079930a324c3a5802907fe060421f84430dce3f044c485030c1a04cc10881fd0c89015602a8093036e06e402e80f5069e0c6403c83ff032a0dc4354825903422614221843f0e960a241c381810dce331212cc093036e06e40ca83710d5206c40bd82cd05f6029c453825797c2064a0cac05500f20d3c0148093036206e4056817b0556017407a8319032a0b3430986e9047326240c9419587fe18740ca81a1088610fc0fe8fc10a0619120cac61d030240440ca82118c3a0ffc21f8fc10a0618fa0c0c18107fe3d320c0c22d0e261a3203cc093030204cc0db817b089a3f444538055005206c40dc80ad03fe017410880130d5e1ac434c861d0472095c373868d042601e48a94257889a3f444538393055633a403c9153174e463c13482f507d220346d387aa80f3113440e88ef00f108e609481250256192c35f809719d21e9430a84970c99084604981b9036206dc0bd844d1fa222f41c98055005202b415581ff01ea0414788816111d208444be9105047209ac12f8cc4847304ac094882307261eac3ce87df0472185c0d484bf05310846049817b089a06dc78888e3107223a40dc8fd1117a06c40b081810266229c1c98055005202b415581ff00ba0d3c21282f507ce0fa4081874d0f3a187440a821122a604ac11c861709e2034a11cc84b1bd21e92108c2130d1a1b9c6628239051d060604981b702f611347e888bd114e015401481b1037207fc05686a91e2223a44718c81196a15943068afd1e8a034c0e184690abe1f0418b83e92209015604981b906be1bbc02a411d9dc61e04259878280ab0d7c04981b7036206e4056817b03fe0d3c21281810a6614d402a83710d521dcc75488e911d60fc41f98c81136a01d43a6872510360a3c02882370c663e8402c4055812606e41af82110a6a14cc0db80ad02f60aac0ff811d0f02341c16788f711ea0e8c1d28c4910a61afc02a8ce91ab221bc42584fa823b024c0dc835f042214d429980ad02f606dc0ff85e904ae04744538ad7166223e46da8d111dc614543c1425785ea07947548ef90f561ac41d2864a842314cc04980ad02f606dc8ad844d01ea0d3c18c81f5059a004c4408d071d5223a41f883f318922f843eb4181812602b40bd81b706be03d41a781b90632028e8ad844d034207fc2128ddd00261aa409981f50146060447a88f9166226d46de877683033b8c3c085e90bce0602051cddd22b6113434c86b10d5e0aac0ff842507a60fec3c18ef90a1223dc47a88f9074a31346248853136a1afc02a872910de1e8c13083032256356442587a509a6028c2d4420b853e0ea4114850a83eb06840ee83fb05de0ea496a41dd88ca07d417741819bba1ac435780750f56206c325828f074a262c394407380e617ba07fc6ef0371024e0ee80ad063e00cc04980ff0ba24ad207fc1dd1f4202b418f803301fe0e1c02e80f5069e0c6414f83bb03ae0dd412d820b059a4994114859306de068c06881a1087609f421181811ff1082e056831f006627bc0498dab016627b42c985d106dd03fe07f82110dce02b418f803313de01741a78eb71af103fe105866701fd082e10880ad063e082a108c1dd0ba202b418f89ed01ea0d3c18c81a1006627bc7d0829f1f422fbc77c89d907a60ea421d4093812603fa105c0331b65077678b836e80bb0d3c07a805d06320a9402b9260821b011433381dd04ae084207ac0ad22fa082c0bd40bd81ea03cc18b408583fe1d3418b80bd0c55018e2c3836e80bb0d3c031810d010a01743724085810a1b6a0cdc2ab10aa23143ea8e35117a23d444e88b50e4a30d455a862f0e2e19f437d8b370386144a053cb6d16621e9a042c10d1961018e042836f1faa02b4031831f014e0b346d58871006627bc05989ec814f02143b2836e810b0eb42c4806380c618a4056834f063205ec155831d02d202141af8259054a1b3436e86cf0d7606dc0cd82d1059a050c0b481ff0d2a0b941fd844d1fa20e4c788910512fa23d42db88e902d6085410c82170f062d44411874d0f5619e43ee87f90fb207243e680a708e90b960cd82a50d2a10ec1c3877511c62c74006878284b3015c1a780ad00c605ec18e8169010a0d7c0dc8871036e09640d0831925aa0b944dc92a485cb02141af81b910e206dc34a8e2711ea064c3778b5f08f509661fd8307089902161a7806304920c6400e40638d2a02b41a782e500c600cc18f82ab063a05a404281b70bee043412c879907a60ffc22683930ef2238c41c836104263e1c29d851b0dc2187434942598e224a92086c29f04b2498a042c6d707820c82031c35f05ca02b41a78063063e36ac5ee89ed010a3f0c4dc80b30599021618c834f00c645f40d0836f021a0b344dc808505cf056c692410d86de018c1a78bdd05ca19b4952917d069e0eec042c59306e9018e1af82e5015a0d3c18c817b063a05a40d080630dae26e40db81cf254a1a54033829f05a23aa2032c5e31a0d018e17281b906be1a5403180650326) (ReplayFast.packedGroup 6 0x34e40bd80610245013e2e88fb10ba200ec02791bb007617440278df10156378450740ab807617442c4804f949a28846f08a0c80772224003401f800e0b9400f805500c205da00fc00705ca174401d81f7089606140c9823d037a007c226828108e239a476288f711fa162c4118c4d0f6e05a461280f300c205ec1c48e8f0a8a323200fc5d1030a153c0de844b03ee001c1ac804f0d86187423881790bc6007c0bd404f837a08f42e881850372112c00382e503d2013c0bd858b00c205a2027cdcb0a9e23dc1558954807717447d885d10702174401d8df10b1209244fc403b949a09244fb40078ba204fc17285d10156001c0fb8185032611342a7803b133a23dc07f82f30372267447c89b511ee312464088f5026607fc256860d17123f2c027925310aa34e415c82bb0f3e1ea43fc88731012071c0f38afd05163f8a07fc133050218343ec403b81fe001e055800705ca174401d83810ba2428c2e88df30316283c1ed899d164223dc18c8329065a0c8c6408c4913c2271c4fc8b8d171201140e9849503be150c364827b08ce0f2c20588c32266022428880ce831717441b9818b11ee23e46408c4916c226d43b185890652283467e84610246277c327864d1f96074c02784950af215dc2a18c2d04f60ae415d84670f3e39ac318418b8b1248aa0a9c03f060504ee3d5874d0c96231c2398f4481570254003409d835e079a046c76311aa2dcc5b6874d09823bf414c894280eb15fc09d403b8dde17446f94007800e0b942e8808d027e00ec0fb8185039e0bec0c9817b089a26742a78d0c8077428c2568df3013a28a4246803b00e9027688b8df3095a1a5c03a8329251902362e8813f000e0b942e88d49161202740ff81f7002607a40dc8185026611341ed899d011a23dc47c8c4904c64a8c08182b305720aec0b9409d8ba20e0485185d1222e17445848df31a9212b434b8075065a027405588f711f2320462489b518221c8c233852f160e09ea055cb09133a384204ec697161217449158a0d0156271447b83db008a074c64091090a8631147a240758dd61d8c5b789811c922354469850f09de01044588b1d10e61bec10688670945001e17285d105d6001c03a840714b501d617585d105ca001c009858904fd001e1ac84ad1a9202740ff81f703d2112c0dc8185039e04cc0c9817b0862153c00388f711ea23e46408153136a305c43a8f26800f07a42a781b9039e066c21881ff16be00b437b87ab00ea1e7442b880902a6229c08184c1000e38bc459415396da21544ae846b04f102767d88b0902a6288c52c8a5b148a295c4f0843104b201dc0c58b2116de0ef42a8809c82a737242c481528317235446d88d316da22c471189b5163a1c5c0c5415382a6292a175c5d105d607a422581b9030a073c099819308e2178c6448b5e85d717442388cb11f62174458483811be60ecc160830914b2101c52b890f13f20c1c17543098bc62dbc183c31922cd0bd643982f4815702ac48789f682f30b041d98179083d0c0e43b872885eb231c02088190e55054e0a98a4913be183c12c87631862235446d88d3038a070c45889b5163a062a175c60f05820ecc3b18c3111a6070458e82e90c760cf2172c2e50362064c2e8828285cb174487f418b986a372c3758ed902e2062a13cc2af04f1006e0ff801303d21ba400d42dd825247e2168c2ad1096226440783910d7d0b3650b8bc514f10b2665a8ad905f90a661cd88c68277388c0d64005800a04ec79c428f93c2178c2d6427d872a2772130c58d14850876590821c84bf27bc75c89e084b30ca401d424987c22c820c5c07d15d5032e215842d0316032a10eca851cd2296a108c62f0c5a071c3ff885d1c6e168c2af855d0f5108361068a2914463a6c515420d841a296452d8ed7141d08362f18e691b3e430474d8a16840f095c0d84089841a081c3338088841307ac16441fd8f5220220f2c00d132906366408b610fb218bc16b87628197063440c409f813e032a0c0c3dd07bd03d6336801303fe19ec4bd867c818706142a8866d002607fc3ea87d9116a223c28f867c815b06f4279844c806f030c0fb86f90c2611c42e881850aa232c411b866d002607fc07a87d9107a22cc33d9103099e3a7c22683db006e08642f480ac81eb32c436a84ab19621134156835d02f5030e6178bdd036204cc37c866d00262fa40c28f57032502b622681e9002619f410b867b03fe006c26680c3071a36c418b409388de0bbc7f782a30d82181c222406b840e0824333804680c71d4c312862305d501760ec821d0975001609a8181183e001202ac06b0126064c02a805d069e3dfc0d8846d00c501ae1a78055012603d418c806b036e4144393406b812601ac226834f01ea017402a83191efe064c0d885870e4e07cc0c2406b8126064c1a780f500ba02b40bd805503ca0d7c2f1806a83cb0a945a182491b5d060623186230d15028e1f8870503ca228202ac18106320d3c07a80550126028c22581fd02b700a402281a11a4a3b0c0ad84a70bf2150c7c341fd80aa03d4811834e82c7058c02140a3812606043bf82330126028c1668181036e06e407a8055069e0eec0c9806505dd028e04981810efe08cc051818100aa024c02e80f5015a0d3c330861d17260dbc31481b7037212b40bd81ff06321bbc8ad844d03fa07d4755819283fb))))) (q (q (q (ReplayFast.packedGroup 6 0x6600381d300aa04ec019875d06321014785832b13a6066c0d08cdb008a488421f8e0702b200620e9c00102f22a946f9413b800e00045bf404f800e1d8c46a8b6d1746234c58e88db15ae2dcc86d8a83151624cc3c18ae30f0218348f18efb02e2145c09d804f1ad2211a0d9c0072149039620480e4800300040c8c185048615244ab8122818f031c7bf418b87f23dfc19c801c821b0ab429140c7854a0d44086403b874a031c6d44005874607146514001a1fe001c0c589df19fa00ec524800114a606cc5284001800e2944490876311aa2cc45b9923b1c5a0014773862b148a1644000894a800b1d8c4698b1d11b62b5c42488d510aa0aac158800713ee29443b188d51fa228344908bff1496236c56b88d3163a2cc44818a4502da2fe46308c6f14421a541c38005202d05b67118b311c5a48ec42985e31a2218ac4b785a30f3e113c0b6403b93be064401d41cf86c626fa0d9c0af129200cc091819118c106be09a8bf10009062e0c590fe8337001c8e7418ba516048c0c8818b02f1064612c9231173a12441db8dae831715243b18b611fda0e040d08cc90d0205f20bcc00706f10596003924082bb3dfc1528cc90d2a2fc43738f390322266a0a2d2790395030e0f4800d0c26030a05bc0f90245017e02f89e6816306642018442812b10143ae8f93107e12bc5cf8e8506761342003c5d1000d017e19589cc8077271419589de800f001c1df8122803728044f482ab1a55005e2a88d1a800f174400b8095000e2514366815d1d3e02dc64a8185021e090a003c0070052174405b81850aa206e40fb803b012a18a400b80330162017c3b483150dce004c0f482ad0c2603cc93c8263042a086410b881f107a22cc16e82cb00361eac6bf87fb039102de01d80070ed2051400b8007006609643bf85d1062a0e0464b82ad016e16247e240b79f8e292a01dc095002e001c0148f71028a0f1c01d80b7037a07dc0a2844d07aa001c2e88185002e0154019802903d2184c0bc40b7828a025400b800700523dc41e3803b016d0516444809481e7333c33e403b8d86187401d8cb10e22092c079402f802600bc0f440ff83c6087c0d940bf9ab2265c42a4095800e005c01980290ba205140ff81850266154404a80b10462017c3b4844d03721b9c0f482fb055a064c1318f41111e22cc07f4095800e00a42e88145030a154409981f703fe005c01981bd00aa0aac05f866d015e02540dc844d0592183446287d907aa0e2444e881f107a0b84646836118ee03046fc88f11016231a05fc007002e00cc0a281bd0556015401485d1030a154409981f7002607a417d8353179e23143ea882d0362227440f88b505fa31dc0b282cb0ba206140fb81ff000e005c01981930246326c09d81b91d3e02fc0c1c54902f905e61c481bd055615440ff819300b615ec3974165838a0e6462d4145800e005c019877f0ba20594058814482cb001c00b80330efe174405b8095028b0e0464b81450b12283c7838fba828b33f47dd8a0c817f001c2fb8ade816f005c003803304b21dfc2e88c97076202dc15585891f9102de52589f705563f1a00bcf75017e3b3c00380290ba202dc0c2855105f607a400b82810faa22d43ed87f706a6229c226813303fe24bc0dc81930dd2317407fcaeb0af2147a00bc007125e0f1400b40cd8eba17dc79e86cb1e7d02de05b80bf8ba2048c0e98067196102de76780070efe17441d88381192e24bc7ba8323078a005c18a82b3016e16246b68aa0816f292c3138a48814311ac224879f051a0e2c0b282f4802f15a401483b3058232c41268ae719c23cb42098017016d013e2a982f880771b0c586815d0c3a1a34345824b017d00de1868924800f174400380a103ee112c0c28037009e04cc01d892f02f6113415683db0c1a1af40c9826311ee033423840378142112c003803703d102862e88fb10ba20e0400380ff014216244978179000e03fc050803b08e224bc33688d511a62dcc41d8b1d1cc23b8470987ab101a0a3c70883db028905e60bc89e0828b0ab41c48dfb18050286027892f0cda174451089df04b2292467e876311aa234c46e8b7310762c743db8e9f141a0f6c1568389180634e46cf8c431d1a0d8417081c30142167c0a2881081ff03fc2e88fb0806311ac3d28899006238120bcc2590ec504ae22990fe8233295c2e48b5e81ff17441c0803b000e24bc2e880ff024643fc2c48b9d14b2283c24a822081ff277c2e286192455013e0278470819b178c2c3878903621b9c0c1404f925e1af474f861d161a03341e3804f196103ce348813d04aa33ba066cc210785013e12a8ef50d2233bc09e403b9d3e001a00fc323140d002e00b91da800f001c17285d1003e013c18c803b01fe1b0c30e80f303ee112c0dc8185089a0f6c377878311ee208c005817b0cc209c42b38d750c7e05a40eb847d008a0c2c91080cd023103ce2e882e5000e007c079804e81ff174407f81f7089606140c981e9039e11342a7899d11ea002c31b817a81ff1744079c0ab0017198470f8c4102b21b5c00540ab84b24a32027c01f000e0b942e8804f03ee112c0dc81850326153c01d844d07b602ac377899d11ee23d447e88230f6e11c4079817b07120ab46468d391ac23a3c095854481e7187421440ab889607dc22683db0ba206140c9854f037207a46e588f50c26) (ReplayFast.packedGroup 6 0x71414840a3801e112c0c980a3001e04cc0db81e917fe23d407f800d16bd028e007844b0466003c0c98133036e000430680c708da178c2ab80a30ee637bc47484eb1c7d028e0078193000204cc0bd866d018e079c226846d036e00140ff808d054a041c0b48bf10286067c1d580a3088a0ce40de41e7836e18341568f1111d2079c3ec40c7801e04cc33681b70d2a1ad435980ff018e041e000808d1efe05d2063c60d020d028e31580a30556183418480c7105a229c183410782f606dc0ff844d04460ab45c888e911c6070c3ec8839020d0c263a487d510aa20d456b830791ea398c424874c82d705ac2d140358a263392003c0070069056e003815a81bf001c06f4305800e41b2181c00709b10bfe003836c85f3001c18240fb800e03ea05ac007016900f6003803c810f001c04342f5800e3e9a175c00721b50406003810085cb001c25442df800e33c2167c007059d0b760038ec885b3001c4d44155800e0552168c00715c50b360038aee858b001c16242c9800e4af2158c00725690a7600387ac8533001c57c4297800e4282119c00704650a3e00390908457001c115428d800e2a8a145c00721a109fe003893c84fb001c53e4271800e28120dbc007036d099e0038a2e84bb001c4f64255800e274a129c00714a109360038a828497001c5454249800e2902122c00714bd090600383d0845b001c1e6416d800e29d20b3c0070db505760038a1a823333947ed88f504ce477a03ac6b51475003e003800f125a29d44f2807514e21d8c46a88db11ba2cc45b98ad70f6e36d408c8029030e344435f864b02ba289c84f8ab10866295c2ab8fcb04f22a8420782de82bb001c08c800f14ea27943b188d51fa2284c07e800f14ae00042c68a3920460cda08cc00f00ea00045388a770ec6234c58e8a571d5611b203ac007001e279453a8119015e25240ae8075144d057600781190002001c0578a570b1a28e419b85a10342173c91881670dc504665c28007001e04645138a751fc2279208cc007001e29d453b80ff02ba04640b688f4842f3f647bf415d800e003c53a8a5714ee1d8c2c6815d147105b6598824481ff11b400040c78556183435f86d31096204c0e180fe8037160c648400f970a05b400780c7006600a45528a5b0aae006c3b4800716da1834848862f00662cc442a82d92159006e00d86a91c8105b60078007006605b40148f1d1a5905b6003825c818f003c05780c702da2524057803300522e143068b6d16622bf46f588550aae288c6048a5882db00040038a5f0b1a164452089d30a92199c02282970e7e0a847d040c7801e10640ba81a106a236bc7ce8e551e7a15047c3407598be2ac2007c0070002003c03a92b5154a2a143b188d511a6240c58e88db15ae11b4003860d10922db45d1816d24fd01d6007800100ea1d8c46a8b6d16622e8c06389ef17f228c2063c0c708d9078610b87ec818f1d8c4698b1d11b62b5c30688491df6235491d8b6d166206b4481821f13b605b4511407580ea031c53041078aba0b4203ac075001e00043b188d516da2e8c236860d0ec623545b68b31035a234c58e88db15ae21244818ab902160784688816d12de057c2f48ef71e721e141e9810684431cf447f8547045a3f045d24107854a283c4fc8339020e27fc22141e182161d8c0ae89d9011a09f20d6c6b50eea0904317410b8ec6234c58e88db15ae23540858149872e31ba085cb311c521834424923b12de1f1474b40c78b2216344ea80c7148502360f9806e80eb03c4007c0070c1a2a2c4f6893d00021d8c46d88d315ae2c7477d884903c201d4517800f1506436c5908b8916de05c41f0808c801f001c517866d0ec623545b98b6d13da24f438f800f14be18343b188d3163a236c56b88491df62d9c0d6400f800e183449e82af0386003c20b82df15fa18c40a4810a835b1d8c4698ab911b62b5c46a860d035a32443d982ab0f36215203ac0070c1a1d8c4698b1d1516236c56b8efb11aa24f452f82211506436c5c78b2116de05c403a42218ec6234c58e846d000e297c7348b5f07a61b9c6d78cc902e907860038a8b0ec6234c58e88db15ae235449e90c514fa2cb45b7878302e21f4442b8a5f10921e7440388b116be07840d640199e721cdc39c8541003105b6306855710aa0ac40b6421f8ec6234c58e82ff0c56085e1d08c6e841b2ea403441e78aae11b20a3c007028d075e50b82cd04a5051e46a88d310aa49e41558146830f1abc630402b87a6340a00cc29d002100060038001003204cc0bd81b9046600ac00381b7030a04cc30686a90ee623a46408b4f05ae098a015c1b9000e06dc0c280290c1a1aa40bd8bf50ee623a46408b4f0056061c07e8007036e06f41558b4a83a70bec08688c4809f154405f4019800e000400c89df1492294452690390d52288467e87ad005220ac50682ad1e2223a400b87d88033001c00c804f14ea279484f81cf84b231ba08ac8d70c96212408a88050c2e079a027c0010032013c01982590ec62354598817917f22a94515404f800e4ad412c876316c2013c09d903919e228c209dcfed1455013e00392b504b21d8c46a8b6d1746234c58e88db15ae436c5418a8b009e24cc3c1860d1dc221241f083e5011900667f98007027600a42a880330002074c18c805506561da407e84051a92424400c8f19039d)) (q (ReplayFast.packedGroup 6 0x3e14222401d80be00d422581330c1a05d4000817b000a05a419381f7032607fc0db80550632085c7bf818b03d20dec156839308da00742ab85e307a61cba01ac05f0326112c0bd81b7000a015407281f703f200d406881b10506029c040846c814f196c35d8340806b017c0028193089606dc02a80010266029c0d8803503d207945ff88a6806b017c0c9817b01ca000409981f7089602c401a844c816318341ed82ad1d8a11b202fc0b100be45ea058c05f13c2001402a80b101a24172058c00500be278402a800120ba029e0c186670ba6083a02fc0050656096407289d5000a0cac12c80e5138e0a9402a8319014e043c26b805f0df202c418188a711ea2edc74989c307a605547bf40b187f20bda053c0050656096407289c700aa00044e5860d014e07b40a340a78656095418c82a501620c0c5ff80a707f2273434a8f390441051e47a8e0f20c21e02072c2a5000a01546d7806f034210042a0868100ae1cf200cc1eb1519001600281b701ca07e400c80af002607a4019810d0052184c07dc1930aae1152002c00501f609142c6824909d205e207dc0fb024603ec87f8019000a051c088874b1f6a15240be845f0bee067430441478a92051c00c80e502fa17dc959414781f6001406890fe81f70014274801901ca03ec01941178052091413e85570c26051a072c019000a03940c9811702d2163c20c81b0822f196c08b40e580320394091813fa1fe06842a492311e6e015c2fb8f3d1caa47fa08bc2a51b5e0d447e68e5481cb0014274801902ea0a9432d8fd501c9028e1c9845481330a2c73482448123028c4ef407d8dba0832015c86d16be2ad4507401980fa001401581b702f6112c00c81f703f2020430e86bb0326178c2ab8bc917f21b9c471868b1082404a040c1ff036e07a4009800d0c262ac447588e3116a2c7488182cb0cf639846728e9304d2133c3ce8279115d006600c8005010202640914081803200142748080805700ac04880b522ba03ee3d78f66812300ac03e800509d24a342748fb109d205e4274838109d2005c0488bf911d2048c2c48c4d01a239e44fc409189d2005c04889f70246034632c854903062e74022833f0a5232144468069033a0b9a046c16504a500ae002813f005643fc0158019010302340ba403b8b320922015c00509d205e4002801909ae3dfc1528cc91f821a5436e86e700563aa200cc07d01a206dc0bd844b089a3f4447a803b01a211340db817b1fa2220c2258019010201f40028199031e06c40c985e30aae126c2c38585030a05d407385cf054a045c07d418f8106001427481850326162c0c18168827f42642748fb081a30344946800509d24572068c00501a204fc6c48178827f13a46c480b481f71b7432d845f0c3a1c72068d1bd000a13a48d5401980fa03ec0db817b089611347e888f5003200ee0fb83db1cd2064a00cc00500fa05ec00c81b10076030e11781848077001403e817b003206c40db8fd11106112c0c985e30aae126c2c2817501ce174c36e865b0b023fe42b080d0803306dc1c982ad089619642748185007600640f48013001a030c30988ae81f703ec05a80fb22ba03ec6c480052276173c2e98fa118de1b741c381d10c3a117a07dc00509d201f407d824b13de28743dc8a5307262e4425f81c10c2604fc53f40fb800a13a403e80fb04fe09740ae8253031e099c145838916b210b42158551055a1d8c41088d511a6030469c8d59163a185c3d087f2831f13a41298551055a196400c8fc704f903ee07d8a9d000a276448686590032279c0a1c76318c231bc46d88d3072e2b5c58e83ed114503ee6c480fa827f19645d740fb81f61d8c46a8b3119063dfa09ec58d049103ee54e815c8133135c7e0806e80fb001423680fb06b204f40db817b0896061404c81f70326153c04881bd058e04fc0f48013001a184c55888e911d6238c13188b5163a0abc8818b671d2a1e0c03e821307a608dc1be8385026a090209fc2c7035e07741378e4f05dd041e0f781850326041c0d2413d88da4a3404c846d02f21d8c5b08fed07010266002809901f5041e91881a108fe120417782950021026626b865b1f8211ec36e809881f711b409f846d000a03ec0bd8185089a00ec0838242821f196c15280b1003100ee0db8fd111ea21341c982ad03ee00ec86783db133a417c2168b510e0a063a083c1b707260ab408381e9048e184c1318c8681f711b487f846d000a152432c80fb021e06cc129410fa51a46dc00291bd1fa2213447a838107b6267421586e7051211ec80540fb81f605e2083c6bb021e0a8c17740fb800a03ec9468fd1237903ee2a488f5024648c42ef847b05de1e0436e86e71c01031e0cd8252816b09242c6824480331aec00c40a384a63f445064005801e06dc0bd8005014607e405782c5005206dc0c9855703a6072a051c00f000a02bc16281b708320a9405188e90eea0e1c93181748147003c00280af02f60bec086802909e21f62002c00f0466003c00081b7026605ec22580a303ee07e438f80c7089a001401ac19308da112c2f181b703f23e842e782cf05421b0411486e70e7a1a3c34685410c4604f2002c00f036e07e40fb817b0266004c0f4800d01f600146518bff15d202d40e1884d114e23d411a8034818f0ab47e883db109a23d43c289230f06348c82f851904ca) (q (ReplayFast.packedGroup 6 0x3c0468163007500d62c88244804b000c01a8025007a03f400580b4807b009401a80050006093412e827f05d6092c122803d00aa09c43b18b2116de0aac46d817107e217ac2f18ad70f3a029c7e58ce90f4a09f42ad8fc6807b000c122803d004b000c122813d00060014126825d001e091401a805501fa0bac125802502da09fc03888a711ea0b442bc878080e312b430680010ad62db442a82d70c5e1aac2368485093e137201ac00302ba091401a8071049601cc005813c80e700f412240718006057401a8245000a093401e8055051a2c8201ecf77027900d6001824506a20684000800f00aa06d40b6860d04ba0ab4002824d05d6092c0128c2d1a7215e44538b8e804b05b42bb85751701002e1a8800502c6056a001c00b00660014158800313c20154002858d13ba3ddc011400b8016000c02a832b007a009401a80fd14c2155c039807114ed01ce30686a9031a23a43ba82d505b630aa01ac00300aa00941958319006a01cc00289c70b1a008c4e1407387f23ddc0d090ff03e64b547d040358016000c195803d004a31d4377805507f2001400084d5059a24b45af85e30aae163447b88f511f20b744428b31136a336c0228db51a22039c2c28495094225340a98fc105121cca012c003065601540128035012a01c64ea80e514c100d6005800300aa009401e8005006a155c04a8a1d0f7229dc30686a9014500d616c822706a9009601e80030016015417984250dde00d403888a7117a23d43c08eab1c2617a41aa8a0f1eee0fb451a874d102a01cc258802480e708fc1fe40719fa20c0c7bb91aa806b1dfc02a82f3000a00d201ec00306560154014803d13aa03fc7bb8204807b000c01e800b016603fc038858908da20aa038c355014e296201ec02900060cac005805505e600f450e87b912823f444538a610b12163452980eb109e18343548f1111d223ac64087d925462d3c2bb85590ab6070c0b98b8a807b00a4001800b00aa0bcc00286ef006a00f403885ed0bd615e403988a711ea194c326878304da01fa039c0551fa20c0c7bb8f3080e31bbc00287810b1223d40488fd102c63cc201ec05506aa3ddc51a859308da291201ac6ef21560b647e888a711ea1e041f680bb169a15e4012c65300fe1932001c005000600cc3b188d3163a097c001800b006627bc00280b313ce034400789e10b1a2774053802382c6048a001c0d106b2003c314800b0ec6235446d88d316622dcc4298ad7157236d401a81871a2201cc01e80230c561afc04b8867013e155c7e58279017e3f1c038800300461afc13c86f50fc61b4c3ff864b108a0d6431484250392162404082e31056026c2c6802513ea0d344de40eb94860d344ea409f8ec623545988db5030e34445b980230d7e10941ac807311a62ae446d8ad714c227e41558ce91ab2212c7e380eb14b240440af86bf0f4a0aac37a87e30da61ffc32588450fca072402f8ba1169203dc012c09f1c3a0fda011c023004a2e844884097806a0344005800f0c520d6403986e70dd203ac3b188d5166234440c38db50c960014005858d0dce1d8c46a80d1001e025c1ff836b1e9a14045378589008620aa075ca6114b20ffc48e8984807b003c314835900e600f40758a6080e3155c03885e5024e16aa075c76311aa2cc46888db5030e003c01e89410d7e192c2ab88db15ae2dcc31480971f9609e405f800301022754072cf7704c1025e00286e7217e025c30e85e50b1a137c5218163105501ce3b188d5166234440c38db511a62c7446d8ad710a62dcc05986ef16423aac247878102e22494325862b0da61afc3d587eb10ce1ffc895826d1096193c0e487450c2a0b8c2698ce6806b00a400580d1006a00de530846d23e100d63b188d5166236d44698b1d11b626d45b984250dde2c8401b82ab032e3bb45898187006900de4698b1d0dde1e0446a8b3106b21094236882b006e03642c4807280bf0aac02f40b196421bbc5b7876311aa2cc46da88d3163a236c4da8b731e1a344407282ab162602c2072c91100e603666da8f0d1a22192a039c171108a225403983f481a3002c00280d1121a00cc4f789d90ec635e459088d511a62dbc1f78b31163a27842f587f481a3003c002876311aa3f44507858d141616240b1809081631bbc7718034807b232c01e40a786a207d2005c00513d202c402a832b139e029c5388a5b001600a44658557051e03f40eb400b800a02c402a89e90656273c053800114b6163451e80d90342260c1278cdb008a29c43068935150a03442ab80e51f120fe4075885505ae0b5400540eb8aae178c073888311ea16142928495230225340a09150801700042b5800516da2cc491d90ad090a111c005922081cb155c2f1860d055a352c76287d90e061f1c4748f111a2201d2068c0b100aa00144f4832b139e029c07f40bb8bda0fbc3c240b1800a003c0588a5b1be616341a68a3c8163273c904859902c628f2053cf77239a28f2040c6d30d7e1ffc040405f8da61afc32587ff00be02060e480bb0f49017e0f18ce9060203ac04b40358c961e8c08e8728803b2c841264005800a015400e8029015e00cc07e803505fe09640fb81e90026113430981930aae49e44718ab0806b00740028fad00a9007600280550632017c0bd803502d20c9c0fb82a5003a043c26b865b05261b740aa819f0802) (ReplayFast.packedGroup 6 0x39fc5a8800e803b0004506913b0b2e03e44df400f82de1f5a005c1d50001001e46a8b311676000408589ab144d0016000834500c600143a78e331b16014c8a5400580020d1403182a50eae254416181f108c6452c1a3806a80070b4c000c0050006001c014803300160d3c00781b703fe07dc0fc81b9037a0aac00e8001030a18a45fc84bf11d623bc3b68b970c2a185c4da87b701821e7c3d087f90c2e07247c58ee90de2060200ec0070066002c00781bd055600140dc800303ee06dc1a780290326155c00e8133004623a44758823189a218c3ec89b51e3e0c6c17e8c9b0c16185430b81c1005a06c424d858f004205843ce80bd0ffa3c040e486491dd100860d881c1026606e40db86950d5e1ac432281c9010a119c3ff85330f7e008425a402d8c16122433086428047003c0038033036e000c5fc81f6803b1834787400f801e00740bc400f8046000c005834f001e001c019801d00ee091408b858d0b6218744d08248803b001c019801d0047000c005834f001e18a40038033005200141338a2b123227cc3b182ab030e2354773887b166236d435f885b00462884027859301820652012c6e90d32440c37e8ce90435008e00380330006099c0028a2b00160d3c3b188d5166236d44698ab911b62b5c5b989f305563b9c0148d59030e246400786291446163450f805f069a2702005c0070ed2001c014800b0326155c019800503d2043407e8d550455002e005802302f1002e0058003000e00cc12c800f005203f4011815d048a01dc1c482ad0aae235408b885516e618742d88e3b03821914244813c8047002c0038033003b0e7400181ce8017000c003803304b2099c3b188d51fa203f45044007800e064c00581850046112c00281b90dde000c0fb801d11d6238c4da8b1d0dee00b43c18b4d084e1d3401f8df50e51008e003800b030a001c0c9844b000a06e437781b7000607e40fb817b03fe007447488e31046312458e8fcb0dee00b45a6879d04f2098c170861701821e9200ec007036e000c0fb80050372112c08d81930dde31d40fc817b03fe3bbc78680d90d7e007447b882318923f2c13c82630c2e251a00ec6f7005a2d343d5400b800e112c00281b90dde064c00e800b11e900765af846c8017000c0fb817b1fc206da003c00300760d3c01e800300760d3c011801d000e002c02a8a210b12009202ac03b00060d3c00e805500450096001834f000a27cc6b78a2122b600940584055873a000c1a78c6e801700ec001834f003a008c5ab800a807700ec001830f007b28c44f787af049500ee0038179000e000c055800705e61d8c01d88d516622fe4001838080770014001890d13b627a43b1811b16420f8c46a88db11a62cc456b8b1d1e1a3bbc08a4007800a000c01d82eb000e07b4122403b800a00ec15889e102c6417201dc00304b2003c00281630ec623545988bf900063d9a00ec003000a0b9400e4023800600142fd8b2113d1002e00180050275000e0058055000a000c0bd81b7004600a446580fd03f607a4226861300e5008e01180710245008e00180230362064c03882828047008c0058f7700a9008e001800b00aa00140dc817b036e08cc46580fd03d211347e888a7040e0004005805500060014119840506321d740118f0b01c606dc0bd80fd089a3f4445388cb021a07a401481b902661aa430681931586155c0ef8e3517d6119c69a80d48047000c0db817b00160154002823301fa11341c981b9119607a4374840502661aa419d82891989002e001803d005200140dc817b00fe064c2ab803b01fa06f4155807903d220bc45382570362002c0114079807a00ec03f80810246000c0bd80fd037a0aac1ff81a106a237fc00583ab036226e403c403b807a00a400181930aae00140bd81b7089a0e4c01d81fb03d2184c0a2403b8006113401e807f119602040c2800302f60ab40db8393007a064c014858b02d212fc3bb8b910076238c06088390c2e000c0ff86150f3e1fe43d081bd036e05ec7e888bd000a06e40058545035606c411d8161115a13b2040c003007a01fc0c980051f4202040b481630b710206363861d053e102493190111b3501fe0018133000a000c0dc803d02f601fc22680fd037a183401481930aae0aac55381b680ff06dc354860d005201ce156839301f500f60028003089606e40bd81ff036e08cc3778071030a064c2a7807f089a00f475580650bc623d40f48c65059e214c30e86950d5e1ac41d285a300e618ac26381bd10ce474c15585091ab2134a01ec00300e206140c981ef000605ec0028071030a08cc0db803d03f607a404086130326153c58a81b68103000c0de8f77024500f6001817b000a06e42258071030a01fc2268233007a0bba03fc19303fe06dc1568fd1072623d405d8dd7169a1fd4474882304c60b8430a861701820c5a039c44b0f020b3c47a838710a606ec80b40718006064c0388005046606e40bd8163036205fc0c9844b0dde01fc0de82ab00e607a4309898908d901fe37781b707f201cc0f48be103e6312439988bf12e101ce01e8fa080e3112c00281b90dde08cc0bd81b7089a058c7e8915b0362229c47a849b176a02ec6eb8b4d011500f6363820a80770ab461c40258aa21d8c24788d511a621ec5988b1d157203a406c8ee31dee1eaa001c0050006097401282550656)))) (q (q (ReplayFast.packedGroup 6 0x24400f803f1bca3e6430690310d52003c0148005064a0acc4e385571ea10086010800e8077001c0918227001f017c0918001000a00ec02f81770632003c0ec8e1f2086310414b81a301ba011c03d875b0459003e002803b00be003c03e82df065a040202fc001000a00ec03580850226003c043832305921eec03091f500bd01ae000803d00d6018487f406b807a003c02bc2d90b120a7201fc079000900ee049803b21fe000413a8fef090e015c01f403b8002024c01d800f000a01ac14e80f90b260b7452140938076003c002809100d6058c70740918772000201dc001007602dc87f403b800200ec00780910202001c2cb829c8123000415f80f9011b249c87f406b85920c94080401f84e20c9412a400f800a003c0358113003e0014045c3b106460e0200fc001010a007c0bb8927039a1eec06d82c31f4215cc3e58467070e33b477c837712ca1722042c267064609c200fc01f146101ae00082bf001e00140358267065a0954493812a80d701ac091800100d604aa040c9cb065a289a035c00f0002001418c877b057e249c0ba83370016199c2a48fa105d20a5c150838700d61cec3bb81df0dce394a03ec1371461003e03e800f1c1e01fe1528cc90cce13fc0008fef227e2cac8908285068501f600780070245003e007800080f326fc19289f080ef14fc384873a80e72a6c3548336800b00140168005048a04f4002817900e30534000401b924e0002002c071000a006c091405f9daa2882027c0a9142d006e00080610036017c0278071800a43fa027c005009d018e07c8000800b00140ba80010f76018a002c06300360014244876311aa2cc40008fa111b232aa031c01b000a017e3b188d51662449202ac00106660822002c00500be015400d816280ab001402a805f82ea0004098892680ab015400080f9154a0cda02ac00101f2006c54d4053967e000200dc01b005a000400d805300c21eec0634053803602d4000834b0a92199c5ce8045098a115c45c8fa10a95006e00d817500aa006e00d805300021eec87f405da05e0002029c0530036001405784e900ba00140148017222e0e041d88faf11aa20bc5fb82b3243901760008659057e0a1c19a8bb91f6a45c456282f50401014e029817500a6015600d84e90245014e0008005134e04fa01ec95f000100de2b78a2280570e5c3bc40218002269c00ec41902e9006e00280af01e1001600d8021003600ac002801d003600dc5878915142e2c840c3811b07c6087a01bca09123228ac4438762800b006c002802b943a2c3c5184005800a2c3c002803713e200ac916890e800b000400d8037022600145d88ad4806f006c015803d161e00040028037141a076470f865b01ae422a01eca091232050c514403780021dec002402b80022ec4002401d806e007400d846d0ec623544698b31163a04840158e11161e36e45158a2316423c346db8b4d0f8900ae682922a803b11b47d88005006a1d8c4698b1d11b62b5c00d802b003a469c2bc8c28806b2ec4000402b80361d8c46d88d315ae2c748d3801d0c262584749884907ad007650a8b0f1451006e00d824b003a00ac1758b6f0bc60912016c03504a900ae00d81790002006c00284e9134e0c1200ec01d0037001400d802b1f62008c3b188d516622f0a015c01b1f62000400d800509d2269c8d0401b803600ac029803d0ec6234c0168b1d07d6087201ec0530056006c002803d0ec604844438df28073122c30e86c50071014e23690ff009f02dc000403f8002076427040399b0a0002015c039005643fc0008039016e00ae002876311a62c7401e815100561b9c2e98001007e122c241807d058618f487b857123dd00fe00086dd0cd200fc1da8572807f000436e864503b63e8201ec00100770afc1988caf0b9e12e201cc03908da43fa01cc001000a13a405b4033811e0002016c911110e2802011c001068a076417680dd1372017200dc005141e1d8c90e8a0f11a62c742368eab235613a450b4005800a006c010c24b0ec6234c58e8099003b11b40bc401b803629848f8801b000229842c68591148605344ea401b800a006c5138b0f1425006e002876311a62c7430688db15ae3bec46a8b6d166206b45d188dd0f6e006c085801d017605243f6401d94460e3c1ed905f12e5006e002876311a62c7430688db15ae23545b68b31035a2e8c5078a0916ce0782002c00502ba092c0b682450c1a006c13882b30ec623544698bd710a9006e0028179000f26ac00040058002001c0028a771426295c4fe83eb164229c42c889cb001f269c07c90fe800b000c003800f1282298450e8a070c1a0acc3b1858911aa234c5298b6d1662215455c81ad0a9a155c00d81e312961fe47c68afd169e1a544a48a8518760012007c00f00421d8c46a8b6d1746042c00e400f8042001c306876311aa236c4698b6d16622b5c58e8ba3035a212400e800f017636e44b74021800211b43b188d516da2e8c08582f90042283a007c00f13f1001e0118a57246e008c509846d14ee24b400387628047008c53091f10002008c3b188d516da2cc40168a850d522d3c01c8774805b000453089a72219008e3b188d516da2e8c0118c75005a37cc000810b18c225241988092805b1d8c46a8b6d1746042c236402385f2283c90e80010043269c86b400f87d60acc58e8ab912b2) (q (ReplayFast.packedGroup 6 0x6f40bb80ef00b611340ba800700be005c2a485cf1f4202345578f3d1a4e1824209814b1c9d007e1188006803b000400280070052064c2ab801703ee02bc0f48613002600f401380d3089a238c76d40178002001c00b841902ad005e06a801d000d00365a58184800f0004002844b000e005c0c985e3006a004c0068c64802f00042258193005a11b40c28033002e004c0068039003e07ba01cc001000a112c11e8ea8803f00040028007005a11b400b80130896003400f846f0b6a0234042813501c20274034403388da00b40008193020e0612016c001089a00cc0fb802d006a001a019c033000d006645a8f6a800f00140078001000e07dc00c81330326112c03785e3030a00e42c381b10a92015c1ac860d0cce01cc5e48b5f18ca0e1c1cf83a111ee23d434a86b30dea098c4298ffb0fe2381408f80a5010a04b40af8123017a1082039c0190dce048c0008193089601bc2f18133003206142c381b10cce001c0fb803900ae017c01b80bd03062e7402280a9037a08f404185bb08ae2fc460f8b011d8601dc05b88fd03120a2404c87b7085d00660008005001e064c225806f0bc6015c1ac800703ee04cc306801903d2004c0068ce511ea2cc477f804910260462037c46d0246000402b846d002e004c0c98133030a112c0068f5712fe06c2033c0051ca23b6a02bc05702460004002800f00ae0614225800703ee11341ed838f026618340c9854f00ce0a04069827704c6238c2f685eb107a23dc76d8eef06c24a2403a826b0f55019e00080bd03dd015e0028001000e07dc226844b08da064c2f18f58808f01f405f801b1f4202d42b98ced019d00b600080050896004c0068f68800f001c000804f00de05a403981850b16064a003c001005a001c0c2844b0326178c2c38047036202f409140478002001400785510266183414087d9111e11340568e050dce1c0c3828125025233243d581b100ea2b4a003c0d5000e01fc0ba40398002001422581e9001a318a016c00108da06140c981230002018c0f7400f800207fa002c1b70003022c0028001005a003c0218174800b00b4002805f00ce036c0408039017626e403480470452015c101825a80cf00e40464001805a0004002405780ce011c04440018082196c00083570dba020404a402d80ae003c016405780ae022e007812280af022c02b80b1001e028a058c0050076027c7d040a382ee3182045c00500e702c47d04057801e015c38f807280af003c54d8949000a00660518fa0801f003c0bc800500be006a007c0dd001e001402f801b0032022c6304019800a03f406f800500be006c00c805681bb037406fc0d100c243fa06ec019000a017c00d8f4f01ba1aa47f940dd803237ca000c2bd0001036e2ca800080c3018400040d781ae000206cca970001012e025800081ab269c00040d18f760002067c7cb000103362938000818f09d400040c588520002060cf23000102fe0e68000817b114c00040bb9066000203dc07b000102de0678000816b0b0c00040b39b160002058cccb0001000e001843881570a6c00040a9a5020002053c2990001028e92b8000813f499c000409da372000204dd167000102668618000812f44cc0004095a21e0002049cf3f0001023e7f78000811b3abc00040899d5a0002043cbab00010216634800081030374000407d81b6000203cc2bf000101c6001832e80d70bc4000405f8582000202ec3af0001013e1d38000808f076c000404183b2000201fc345000100ee1998000806f0d2c00040278002044416080db1f422b9c8dc8f5f1d461e345a04019800200141608019004300041a581d90cba017200fc001050e3ed40d340198032000400282c10119006600080050582249c4bf40178002495c177400f80c60004002907121fd001600080050632007c00b8177001e076470f8c41052e056411682510032048c2838000801f000c01f8005003e005c0078029010200ec013804f0d521dcc7de905b11d223ac47184ad065a320462489b5121226fc4e2860d246a2d3c7a285650aa211ac30880c50041009e00b81750002000c002801f002e05dc18c856b007e00ec040800f0eba00a4256820921b201cc54d860d00163e848998237224a2fd403d88e911d6238c013844719024a8c4208037065a271c2ab8f510c220aec3ac8210806f005c00f8036807f005c00f800504ce0cb412a403b802e048c00b81750002001400f801702ee15242e7800b1f423fac79940178002005c03087bb007e00ec00f80050b2643cc19189f4807f000400b806108f100ee00f90b70009005e00f8005002e00ec85c800101b60734493803f1f4215cc1618ced0f9500fe0008017000a007c042894906ee036c0e68fa10ae61f2c23383870ef223a464090e512ba31ca01dc005003e005c038808a80431fe443981c70082323a00bc001057e249c87f8001057e249c0bc8001057e249c00f8381237a2cec47488eb11c6320462488b51746428c00082bf124e46f400f8381071e003c06f8df30052005c17980050632184400a86a90c1a2d3c7a28f35057607042338021222e2b0c0df809d099e07f2010c001008a01b406682bf124e1d7429b80110a7a09ec24a84a50ca2077c15380892509007e010801f0245008600080f921fe007e000801f0f76008c04780431c1d007e01d80050042) (ReplayFast.packedGroup 5 0x5426986e919d6009200ac55102d64742005c00700260004002800f02661aa400181f7001a06f411980290326155c306800b1f4208dc00a8b6d1662215446780490ffd0056003800100260014008805d02661aa400a81e90dd2059c30688bd005e0a243b9825b003223aa00ac04702ea001c00080110466000c023805f1f4208a402e8aaf07060df479e814b1b8e3a8a008c00700020014009800f046600a409986a9001a06f400181f7089a0a0409c838f07aa408400a88e911d6238c79a8c81189226d441c8afd0aca0d840d487c0801b000400881b101860044006804b02e90046006801100c2048a008c00702c600360038001026608cc306800d002205d407e85cf014d00460008005002604cc02c8bf4801b00340918007000a000400982330eba003402a81690052064c2ab803b026618343548079000607dc7d0800b0136027c04b87731ea20e1c226807b11d223ac47782bb05723cd40768447189226d42b28316801b001c00280010026003c11980290326155c006803b095a04cc30686a900f20bcc00181f7020a03f400d8045089a1dcc0c2806d071e019c00a88eb11c623bc0088f3508d611cc15d82b9136a210406487b70a1200c441b805100e20282006c75d082a024a001c007000a004c0008017003e07ec0f486130dd2000c010800d036200741ff8257019a4584453401d8002004c0d886e90c2600a41408238801b00040f48613001a00a2001c007003e005c0108003007e007402f804f07fe0334139814f1bfe4a540268d86803b005c01f801d0006017c027827320b1000e0038001000a004c01080170052064c2ab8133003e07a4374861303f6113414080d30fb203cc61588e31166086410a802b037e132400140218026001c0028001002e00a40c98557003e07a4374861303f603f4060844d03be040c4538b31116220bc01582bb057203d200ec0630039007e00080170326007c0d88587030a02440ba401f80c6261400ec1230e9e173c0594017800e000400b81b1003a112c1198087089a064c0038001000a004c00781fb03d210c4309849b17c244241ad88a6803b001c0008017036208cc01180c2802f001c0008233002e007400f81e90c2600360038001000a07ec04380430502003200fc007000208cc30e8001007e02aa00ec013000a000400b844b003a07a40328192803b001c00082330c3a031200bc007000208cc237808f018d004e00380010371001e00b81230002001400b8185003a001c05781e90c26004c010865b008200dc15480d700d6098c1c38c86803b00040c880178002001c01481930aae005c0fb80af03d2184c00e8169003e))) (q (ReplayFast.packedGroup 3 0xad447488eb11de21f445a87b7059606fc26784c90f4210d40c0856d1f16158c0654015800e004c002800103d21ba40fd800d000600e2008c0050002002430e800b030a00340de800303ee0104055866100a6018418c80d9114a1a540b484670022311c3b988e910fa31342b680b902120254612844c8023004c0028001001a000c225823d0839002e00380010012002c02180d10449002e000800901a205a430e812f0b790026003800f00020014009800d037a000c0fb813304661aa4306802900220d64005818516962fd43b982b7056a11ac23988e911d6238c3d48009189226d445a92a31082204c4378565062e) (q (ReplayFast.packedGroup 1 0xc0d8800b0185000e0038001000a004c007800b030a0024314800d037a000c0fb84ad002207ec0f4861300c205a40bb8015005215445a58773056e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466004 : (runProg 6 (evenMask 217) (s2466004,get4 s2466004 0) p2466004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h64 h84 h107 h110 h112 h115 h122 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466004 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z994 84),Z4073,(R u84 Z994 84),(R u84 Z994 84)⟩,Z1565,(R u112 (R u110 Z2463 110) 112)⟩,⟨⟨(R u71 Z311 71),Z3716,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1153 71),Z4162,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1725,Z2729⟩,⟨⟨(R Z525 u107 107),Z3898,(R Z525 u107 107),(R Z525 u107 107)⟩,(R Z1346 u59 59),(R u70 Z1947 70),Z2821⟩,⟨⟨(R u71 Z729 71),Z3980,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),Z2183,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3564,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1032,Z4091,Z1032,Z1032⟩,Z1585,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z377 1),Z3778,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u84 Z1202 84),(R u51 Z1763 51),Z2759⟩,⟨⟨Z583,Z3917,Z583,Z583⟩,Z1381,(R u71 Z1994 71),Z2863⟩,⟨⟨(R u112 Z784 112),Z3998,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1497,Z2294,Z3319⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3596,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u6 Z1074 6),Z4111,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1637 u128 128),(R Z2589 u122 122)⟩,⟨⟨Z431,Z3829,Z431,Z431⟩,(R u121 Z1249 121),(R Z1849 u108 108),Z2783⟩,⟨⟨(R Z628 u69 69),Z3937,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u84 Z1410 84),(R u112 Z2045 112),(R Z2911 u128 128)⟩,⟨⟨Z845,Z4019,Z845,Z845⟩,Z1523,(R u112 (R u110 Z2358 110) 112),Z3372⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3642,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1116 7),(R Z4131 u107 107),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1684 65),(R u84 Z2689 84)⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,(R Z1292 u58 58),Z1892,Z2803⟩,⟨⟨(R u7 Z688 7),(R Z3960 u107 107),(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),(R u121 Z2096 121),Z3052⟩,⟨⟨(R u51 Z911 51),(R Z4053 u107 107),(R u51 Z911 51),(R u51 Z911 51)⟩,Z1541,Z2393,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3505,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u84 Z999 84),Z4077,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1570,(R (R u112 (R Z2486 u108 108) 112) u128 128)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3722,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1163,Z4166,Z1163,Z1163⟩,Z1733,Z2745⟩,⟨⟨(R u44 Z531 44),Z3903,(R u44 Z531 44),(R u44 Z531 44)⟩,Z1365,Z1958,Z2835⟩,⟨⟨Z739,Z3986,Z739,Z739⟩,Z1482,(R u44 Z2226 44),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3570,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1039,Z4097,Z1039,Z1039⟩,Z1604,Z2541⟩,⟨⟨Z391,Z3787,Z391,Z391⟩,Z1216,(R (R Z1797 u107 107) u115 115),Z2764⟩,⟨⟨Z596,Z3921,Z596,Z596⟩,Z1388,(R u71 Z2003 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4006,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1509,(R (R Z2301 u46 46) u61 61),Z3325⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3613,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1089 70),Z4116,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1647 1),(R u51 Z2607 51)⟩,⟨⟨Z442,Z3837,Z442,Z442⟩,(R u121 Z1257 121),Z1860,Z2787⟩,⟨⟨(R u6 Z650 6),Z3944,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1414,(R u112 Z2054 112),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z868 u20 20),Z4023,(R Z868 u20 20),(R Z868 u20 20)⟩,Z1529,(R u110 Z2362 110),Z3378⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3663,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1124 7),Z4137,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1696,(R u84 Z2693 84)⟩,⟨⟨Z477,Z3876,Z477,Z477⟩,(R Z1317 u122 122),(R Z1902 u69 69),(R u51 Z2807 51)⟩,⟨⟨(R u7 Z697 7),Z3966,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1454 u61 61),(R u121 Z2109 121),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u84 Z925 84),Z4059,(R u84 Z925 84),(R u84 Z925 84)⟩,Z1546,Z2398,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1003 84),Z4081,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1575,(R u57 Z2497 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3739,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1186 u20 20),Z1744,(R Z2751 u125 125)⟩,⟨⟨Z570,Z3909,Z570,Z570⟩,Z1371,(R u7 Z1971 7),Z2846⟩,⟨⟨Z768,Z3990,Z768,Z768⟩,Z1487,(R u44 Z2233 44),Z3257⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3577,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1051 u69 69),Z4101,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1612 u64 64),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u65 Z405 65),Z3803,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1226 57),(R u44 Z1804 44),Z2768⟩,⟨⟨Z609,Z3929,Z609,Z609⟩,Z1402,Z2014,Z2895⟩,⟨⟨(R u1 Z808 1),Z4010,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1513,(R u110 Z2306 110),Z3333⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3619,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1097 70),Z4121,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1655 1),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨Z451,Z3854,Z451,Z451⟩,Z1263,(R Z1874 u5 5),Z2792⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3952,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R u84 Z1418 84),(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨⟨Z878,Z4029,Z878,Z878⟩,Z1533,(R u112 (R u110 Z2367 110) 112),Z3385⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3671,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1130 7),Z4149,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1707,Z2704⟩,⟨⟨Z486,Z3880,Z486,Z486⟩,(R Z1321 u122 122),(R u6 Z1921 6),(R u51 Z2812 51)⟩,⟨⟨(R u7 Z706 7),Z3972,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1460,Z2152,Z3158⟩,⟨⟨(R Z950 u115 115),Z4063,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1552,(R u112 Z2410 112),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1022,Z4087,Z1022,Z1022⟩,Z1581,(R u57 Z2505 57)⟩,⟨⟨Z368,Z3757,Z368,Z368⟩,(R u84 Z1194 84),(R u51 Z1752 51),Z2755⟩,⟨⟨(R Z577 u108 108),Z3913,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1375,(R u7 Z1978 7),(R Z2855 u115 115)⟩,⟨⟨(R u112 Z775 112),Z3994,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1492,(R u44 Z2243 44),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3589,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1060 6),Z4106,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1619,Z2577⟩,⟨⟨Z421,Z3823,Z421,Z421⟩,(R u57 Z1234 57),Z1831,Z2779⟩,⟨⟨Z619,Z3933,Z619,Z619⟩,(R u84 Z1406 84),Z2038,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z830 65),Z4014,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1518,Z2320,Z3341⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3632,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1103 70),(R Z4127 u107 107),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1673 65),Z2685⟩,⟨⟨Z460,Z3861,Z460,Z460⟩,Z1274,Z1884,Z2797⟩,⟨⟨(R u70 Z676 70),Z3956,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,(R u57 Z2078 57),(R u121 Z3026 121)⟩,⟨⟨(R u84 Z886 84),Z4049,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1537,(R u110 Z2372 110),Z3403⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3707,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1146 71),Z4158,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1720,Z2713⟩,⟨⟨Z503,Z3884,Z503,Z503⟩,Z1333,(R u110 (R u70 Z1940 70) 110),(R u51 Z2817 51)⟩,⟨⟨(R u71 Z720 71),Z3976,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,(R u44 Z2175 44),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u84 Z987 84),(R Z4067 u107 107),(R u84 Z987 84),(R u84 Z987 84)⟩,Z1561,(R u112 Z2418 112),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z995 84),Z4074,(R u84 Z995 84),(R u84 Z995 84)⟩,Z1566,(R u112 (R u110 Z2465 110) 112)⟩,⟨⟨(R u71 Z312 71),Z3718,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1155 71),Z4163,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1727,Z2730⟩,⟨⟨(R Z526 u107 107),Z3900,(R Z526 u107 107),(R Z526 u107 107)⟩,(R Z1348 u59 59),(R u110 (R u70 Z1949 70) 110),(R u51 Z2823 51)⟩,⟨⟨(R u71 Z730 71),Z3983,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1479 u125 125),Z2185,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3566,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1034,(R Z4092 u107 107),Z1034,Z1034⟩,Z1586,(R u121 Z2531 121)⟩,⟨⟨(R u1 Z379 1),Z3780,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1204,Z1768,Z2760⟩,⟨⟨Z586,Z3918,Z586,Z586⟩,Z1382,(R u71 Z1999 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z786,Z4001,Z786,Z786⟩,Z1499,(R (R Z2297 u46 46) u61 61),Z3320⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3606,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u6 Z1076 6),Z4112,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1638 u128 128),(R Z2591 u122 122)⟩,⟨⟨Z433,Z3830,Z433,Z433⟩,(R u121 Z1251 121),(R Z1850 u108 108),Z2784⟩,⟨⟨Z633,Z3938,Z633,Z633⟩,Z1411,(R u112 Z2048 112),(R u57 Z2926 57)⟩,⟨⟨Z854,Z4020,Z854,Z854⟩,Z1525,(R u112 (R u110 Z2359 110) 112),Z3373⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3654,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1118 7),Z4133,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1685 65),Z2690⟩,⟨⟨Z472,Z3873,Z472,Z472⟩,(R Z1293 u58 58),Z1895,Z2804⟩,⟨⟨(R u7 Z691 7),Z3961,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),(R u121 Z2098 121),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u51 Z913 51),Z4054,(R u51 Z913 51),(R u51 Z913 51)⟩,Z1543,Z2394,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1000 84),Z4078,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1571,Z2488⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3733,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1172,Z4167,Z1172,Z1172⟩,Z1736,(R Z2747 u125 125)⟩,⟨⟨Z548,Z3904,Z548,Z548⟩,Z1367,(R u7 Z1962 7),Z2836⟩,⟨⟨Z745,Z3987,Z745,Z745⟩,Z1483,(R u44 Z2227 44),Z3254⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3572,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1041,Z4098,Z1041,Z1041⟩,(R Z1609 u64 64),Z2548⟩,⟨⟨(R u65 Z396 65),Z3789,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1220 57),(R (R Z1798 u107 107) u115 115),Z2765⟩,⟨⟨Z599,Z3922,Z599,Z599⟩,Z1391,(R u71 Z2004 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4007,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1510,(R Z2302 u61 61),Z3327⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3614,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1091 70),Z4118,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1649 1),(R u51 Z2610 51)⟩,⟨⟨Z443,Z3839,Z443,Z443⟩,(R u121 Z1258 121),Z1864,Z2788⟩,⟨⟨(R u70 Z661 70),Z3947,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u84 Z1415 84),Z2060,(R u121 Z2936 121)⟩,⟨⟨(R u84 Z872 84),Z4025,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1530,(R u110 Z2363 110),Z3380⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3665,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u7 Z1126 7),Z4138,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1701,(R Z2694 u115 115)⟩,⟨⟨Z480,Z3877,Z480,Z480⟩,(R Z1318 u122 122),(R u6 Z1912 6),Z2808⟩,⟨⟨(R u7 Z701 7),Z3969,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1455,Z2117,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨(R u84 Z926 84),Z4060,(R u84 Z926 84),(R u84 Z926 84)⟩,Z1547,Z2399,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,Z4083,Z1004,Z1004⟩,Z1576,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3741,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u84 Z1190 84),Z1745,(R Z2752 u125 125)⟩,⟨⟨Z574,Z3910,Z574,Z574⟩,Z1372,(R u7 Z1973 7),Z2847⟩,⟨⟨(R u112 Z769 112),Z3991,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1488,(R u44 Z2237 44),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3578,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1053 u69 69),Z4102,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1613 u64 64),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u65 Z411 65),Z3805,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1229 57),(R u44 Z1810 44),Z2770⟩,⟨⟨Z612,Z3930,Z612,Z612⟩,(R u84 Z1403 84),Z2017,Z2901⟩,⟨⟨Z814,Z4011,Z814,Z814⟩,Z1514,(R u110 Z2307 110),Z3335⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3620,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1099 70),Z4122,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1659 1),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨Z453,Z3858,Z453,Z453⟩,Z1269,(R Z1875 u5 5),Z2793⟩,⟨⟨(R u70 Z670 70),Z3953,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u84 Z1419 84),(R u57 Z2072 57),(R u121 Z2943 121)⟩,⟨⟨Z880,Z4030,Z880,Z880⟩,Z1534,(R u112 (R u110 Z2368 110) 112),Z3386⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3689,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1139 71),Z4150,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1710,Z2706⟩,⟨⟨Z490,Z3881,Z490,Z490⟩,Z1322,(R u6 Z1924 6),(R u51 Z2813 51)⟩,⟨⟨Z709,Z3973,Z709,Z709⟩,Z1462,(R (R Z2167 u108 108) u122 122),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u84 Z980 84),Z4064,(R u84 Z980 84),(R u84 Z980 84)⟩,Z1553,(R u112 Z2411 112),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1025 u5 5),Z4088,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1582,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z370 1),Z3763,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u84 Z1196 84),(R u51 Z1754 51),Z2756⟩,⟨⟨(R Z578 u108 108),Z3914,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1376,(R u71 Z1988 71),(R Z2857 u115 115)⟩,⟨⟨Z777,(R Z3995 u107 107),Z777,Z777⟩,Z1493,Z2276,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3591,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1063 6),Z4108,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,Z2579⟩,⟨⟨Z424,Z3826,Z424,Z424⟩,(R u57 Z1235 57),Z1837,Z2780⟩,⟨⟨Z622,Z3934,Z622,Z622⟩,Z1407,(R u112 Z2039 112),Z2908⟩,⟨⟨(R u65 Z832 65),Z4016,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1519,(R Z2328 u125 125),Z3352⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3635,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1105,(R Z4128 u107 107),Z1105,Z1105⟩,(R u65 Z1676 65),(R u84 Z2686 84)⟩,⟨⟨Z463,Z3862,Z463,Z463⟩,Z1280,Z1886,Z2800⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3957,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1430,(R u57 Z2080 57),(R u121 Z3029 121)⟩,⟨⟨Z889,Z4050,Z889,Z889⟩,Z1538,(R u110 Z2374 110),Z3410⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3708,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1148 71),Z4159,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1721,(R Z2721 u61 61)⟩,⟨⟨Z506,Z3885,Z506,Z506⟩,Z1339,(R u70 Z1941 70),(R u51 Z2818 51)⟩,⟨⟨(R u71 Z723 71),Z3977,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1471,(R u44 Z2177 44),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u84 Z988 84),Z4068,(R u84 Z988 84),(R u84 Z988 84)⟩,Z1562,Z2422,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z996 84),Z4075,(R u84 Z996 84),(R u84 Z996 84)⟩,Z1567,(R u112 Z2470 112)⟩,⟨⟨(R u71 Z313 71),Z3719,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1156 71),Z4164,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1730,Z2736⟩,⟨⟨Z527,Z3901,Z527,Z527⟩,Z1354,(R u70 Z1950 70),(R u51 Z2824 51)⟩,⟨⟨(R u71 Z732 71),Z3984,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1480 u125 125),(R Z2196 u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3568,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1035,Z4093,Z1035,Z1035⟩,Z1587,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z385 1),Z3784,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u84 Z1207 84),Z1773,Z2761⟩,⟨⟨Z590,(R Z3919 u107 107),Z590,Z590⟩,Z1385,(R u71 Z2000 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z792,Z4002,Z792,Z792⟩,Z1500,(R (R Z2299 u46 46) u61 61),Z3321⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3608,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u6 Z1077 6),(R Z4113 u107 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1639 u128 128),(R Z2592 u122 122)⟩,⟨⟨Z437,Z3833,Z437,Z437⟩,(R u121 Z1252 121),(R Z1851 u108 108),Z2785⟩,⟨⟨(R u6 Z638 6),Z3942,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u84 Z1412 84),Z2049,(R u57 Z2927 57)⟩,⟨⟨Z863,Z4021,Z863,Z863⟩,Z1526,(R u110 Z2360 110),Z3375⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3656,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1120 7),Z4135,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1687,(R u84 Z2691 84)⟩,⟨⟨Z473,Z3874,Z473,Z473⟩,(R Z1294 u58 58),(R Z1900 u69 69),Z2805⟩,⟨⟨(R u7 Z694 7),Z3962,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1452 u61 61),(R u121 Z2100 121),Z3087⟩,⟨⟨(R u51 Z916 51),Z4056,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1544,Z2395,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1001 84),Z4079,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1572,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3735,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1178,Z1741,(R Z2748 u125 125)⟩,⟨⟨Z554,Z3907,Z554,Z554⟩,Z1369,(R u7 Z1965 7),Z2840⟩,⟨⟨Z751,Z3988,Z751,Z751⟩,Z1484,(R u44 Z2231 44),Z3255⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3574,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1045,Z4099,Z1045,Z1045⟩,(R Z1610 u64 64),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3791,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1223 57),Z1799,Z2766⟩,⟨⟨(R Z601 u5 5),Z3925,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1394,Z2005,Z2891⟩,⟨⟨(R u1 Z804 1),Z4008,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1511,(R u110 Z2303 110),Z3328⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3615,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1093 70),Z4119,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1650 1),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z448,Z3840,Z448,Z448⟩,(R u121 Z1260 121),Z1866,Z2790⟩,⟨⟨(R u70 Z664 70),Z3948,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u84 Z1416 84),Z2064,(R u121 Z2937 121)⟩,⟨⟨(R u84 Z873 84),Z4027,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1531,(R u110 Z2365 110),Z3382⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3668,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u7 Z1127 7),Z4139,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1704,Z2700⟩,⟨⟨Z481,Z3878,Z481,Z481⟩,(R Z1319 u122 122),(R u6 Z1915 6),Z2809⟩,⟨⟨(R u7 Z703 7),Z3970,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1456,(R (R Z2142 u46 46) u58 58),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R u84 Z929 84),Z4061,(R u84 Z929 84),(R u84 Z929 84)⟩,Z1549,Z2401,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1013,Z4085,Z1013,Z1013⟩,Z1578,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3752,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1191,Z1746,Z2753⟩,⟨⟨(R Z575 u108 108),Z3911,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1373,(R u7 Z1974 7),(R Z2853 u115 115)⟩,⟨⟨Z771,Z3992,Z771,Z771⟩,Z1490,(R u44 Z2238 44),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3579,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1056 u69 69),(R Z4103 u107 107),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1614,Z2570⟩,⟨⟨(R u65 Z412 65),Z3806,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1231 57),(R Z1822 u52 52),Z2771⟩,⟨⟨Z616,Z3931,Z616,Z616⟩,Z1404,Z2023,Z2904⟩,⟨⟨(R u65 Z821 65),Z4012,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,(R u110 Z2309 110),Z3337⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3627,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1100 70),(R Z4123 u107 107),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1661,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨Z457,Z3859,Z457,Z457⟩,Z1270,Z1879,Z2794⟩,⟨⟨(R u70 Z673 70),Z3954,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1420,(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨⟨(R u84 Z882 84),Z4031,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1535,(R u112 (R u110 Z2369 110) 112),Z3388⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3691,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1142 71),Z4151,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1715,Z2707⟩,⟨⟨Z493,Z3882,Z493,Z493⟩,Z1327,(R Z1926 u46 46),Z2814⟩,⟨⟨(R u71 Z714 71),Z3974,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,(R u44 Z2171 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u84 Z981 84),Z4065,(R u84 Z981 84),(R u84 Z981 84)⟩,Z1555,(R u112 Z2412 112),Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3553,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1027 u5 5),Z4089,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1583,(R u121 Z2519 121)⟩,⟨⟨(R u1 Z373 1),Z3775,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1198,(R u51 Z1758 51),Z2757⟩,⟨⟨(R Z579 u108 108),Z3915,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1378,(R u71 Z1991 71),(R Z2858 u115 115)⟩,⟨⟨(R u112 Z778 112),(R Z3996 u107 107),(R u112 Z778 112),(R u112 Z778 112)⟩,Z1494,Z2287,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3593,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1069 6),Z4109,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1635 u128 128),Z2583⟩,⟨⟨Z427,Z3827,Z427,Z427⟩,Z1237,(R Z1846 u108 108),Z2781⟩,⟨⟨Z625,Z3935,Z625,Z625⟩,Z1408,(R u112 Z2042 112),(R Z2909 u128 128)⟩,⟨⟨(R u65 Z835 65),Z4017,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1520,(R u112 (R u110 Z2356 110) 112),Z3353⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3639,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1110,(R Z4129 u107 107),Z1110,Z1110⟩,(R u65 Z1681 65),Z2687⟩,⟨⟨Z466,Z3864,Z466,Z466⟩,Z1281,Z1889,Z2801⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3958,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1433,(R u57 Z2081 57),(R u121 Z3038 121)⟩,⟨⟨Z896,Z4051,Z896,Z896⟩,Z1539,(R u110 Z2380 110),Z3412⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3710,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1150 71),Z4160,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1722,(R Z2722 u61 61)⟩,⟨⟨(R Z522 u107 107),Z3886,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1344 u59 59),(R u70 Z1944 70),(R u51 Z2819 51)⟩,⟨⟨(R u71 Z726 71),Z3978,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1476 u125 125),(R u44 Z2179 44),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u84 Z990 84),Z4070,(R u84 Z990 84),(R u84 Z990 84)⟩,Z1563,Z2424,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3501,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z998 84),Z4076,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1569,(R u112 (R u110 Z2476 110) 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3721,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1158,Z4165,Z1158,Z1158⟩,Z1731,Z2739⟩,⟨⟨Z528,Z3902,Z528,Z528⟩,Z1355,(R u110 (R u70 Z1951 70) 110),Z2834⟩,⟨⟨Z735,Z3985,Z735,Z735⟩,Z1481,(R u44 Z2225 44),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3569,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1037,Z4095,Z1037,Z1037⟩,Z1592,(R Z2537 u115 115)⟩,⟨⟨(R u1 Z386 1),Z3786,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1213,(R (R Z1796 u107 107) u115 115),Z2762⟩,⟨⟨Z593,(R Z3920 u107 107),Z593,Z593⟩,Z1387,(R u71 Z2002 71),(R Z2882 u52 52)⟩,⟨⟨(R u1 Z795 1),Z4005,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1508,(R (R Z2300 u46 46) u61 61),Z3323⟩⟩,⟨⟨⟨Z189,Z3610,Z189,Z189⟩,⟨(R u70 Z1086 70),Z4114,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1640,(R Z2593 u122 122)⟩,⟨⟨Z440,Z3835,Z440,Z440⟩,(R u121 Z1255 121),Z1852,Z2786⟩,⟨⟨(R u6 Z644 6),Z3943,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1413,(R u112 Z2051 112),(R u57 Z2928 57)⟩,⟨⟨(R Z866 u20 20),(R Z4022 u107 107),(R Z866 u20 20),(R Z866 u20 20)⟩,Z1528,(R u110 Z2361 110),Z3376⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3661,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1122 7),Z4136,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1693,(R u84 Z2692 84)⟩,⟨⟨Z474,Z3875,Z474,Z474⟩,Z1301,(R Z1901 u69 69),Z2806⟩,⟨⟨(R u7 Z695 7),Z3965,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1453 u61 61),(R u121 Z2107 121),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨(R Z919 u20 20),Z4058,(R Z919 u20 20),(R Z919 u20 20)⟩,Z1545,Z2396,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1002 84),(R Z4080 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1573,(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3737,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1184 u20 20),Z1742,(R Z2750 u125 125)⟩,⟨⟨Z564,Z3908,Z564,Z564⟩,Z1370,(R u7 Z1967 7),Z2841⟩,⟨⟨(R Z761 u48 48),Z3989,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1485,(R u44 Z2232 44),Z3256⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3575,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1048,Z4100,Z1048,Z1048⟩,(R Z1611 u64 64),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u65 Z403 65),Z3801,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1225 57),Z1800,Z2767⟩,⟨⟨(R Z602 u5 5),Z3926,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1399 u20 20),Z2011,Z2892⟩,⟨⟨(R u1 Z806 1),Z4009,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1512,(R u110 Z2304 110),Z3331⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3616,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1095 70),Z4120,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1653 1),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z450,Z3841,Z450,Z450⟩,(R u121 Z1261 121),Z1869,Z2791⟩,⟨⟨(R u70 Z667 70),Z3950,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,(R u57 Z2067 57),(R u121 Z2938 121)⟩,⟨⟨(R u84 Z875 84),Z4028,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1532,(R u112 (R u110 Z2366 110) 112),Z3384⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3670,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1129 7),Z4148,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1705,Z2703⟩,⟨⟨Z484,Z3879,Z484,Z484⟩,(R Z1320 u122 122),(R u6 Z1918 6),(R u51 Z2811 51)⟩,⟨⟨(R u7 Z704 7),Z3971,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,(R u110 Z2148 110),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z935,Z4062,Z935,Z935⟩,Z1550,(R Z2404 u48 48),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,Z4086,Z1019,Z1019⟩,Z1579,(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3756,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1193,(R u51 Z1749 51),Z2754⟩,⟨⟨(R Z576 u108 108),Z3912,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1374,(R u7 Z1976 7),(R Z2854 u115 115)⟩,⟨⟨(R u112 Z772 112),Z3993,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1491,(R u44 Z2239 44),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3581,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1057,Z4104,Z1057,Z1057⟩,Z1615,Z2571⟩,⟨⟨Z417,Z3817,Z417,Z417⟩,(R u57 Z1232 57),Z1828,Z2777⟩,⟨⟨Z618,Z3932,Z618,Z618⟩,Z1405,(R Z2033 u48 48),(R Z2906 u128 128)⟩,⟨⟨(R u65 Z824 65),Z4013,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,(R u110 Z2311 110),Z3339⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3629,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1102 70),(R Z4125 u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1670 65),Z2684⟩,⟨⟨Z459,Z3860,Z459,Z459⟩,Z1271,Z1881,Z2796⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3955,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u84 Z1421 84),(R u57 Z2076 57),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u84 Z884 84),Z4048,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1536,(R u112 (R u110 Z2371 110) 112),Z3390⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3696,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1144 71),Z4152,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1716,Z2710⟩,⟨⟨Z496,Z3883,Z496,Z496⟩,Z1330,(R u70 Z1938 70),Z2815⟩,⟨⟨(R u71 Z717 71),Z3975,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,(R u44 Z2172 44),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u84 Z986 84),Z4066,(R u84 Z986 84),(R u84 Z986 84)⟩,Z1558,(R u112 Z2416 112),Z3479⟩⟩⟩,⟨⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨(R Z1028 u5 5),Z4090,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1584,(R u121 Z2522 121)⟩,⟨⟨(R u1 Z376 1),Z3776,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u84 Z1200 84),(R u51 Z1760 51),Z2758⟩,⟨⟨Z580,Z3916,Z580,Z580⟩,Z1379,(R u71 Z1993 71),Z2859⟩,⟨⟨(R u112 Z781 112),Z3997,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1496,Z2289,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3595,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1073 6),Z4110,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1636 u128 128),(R Z2588 u122 122)⟩,⟨⟨Z428,Z3828,Z428,Z428⟩,(R u121 Z1246 121),(R Z1847 u108 108),Z2782⟩,⟨⟨(R Z627 u69 69),Z3936,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u84 Z1409 84),Z2043,(R Z2910 u128 128)⟩,⟨⟨Z840,Z4018,Z840,Z840⟩,Z1522,(R u112 (R u110 Z2357 110) 112),Z3357⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3641,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1113 7),(R Z4130 u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1682 65),(R u84 Z2688 84)⟩,⟨⟨Z468,Z3866,Z468,Z468⟩,(R Z1291 u58 58),Z1890,Z2802⟩,⟨⟨Z686,(R Z3959 u107 107),Z686,Z686⟩,Z1445,(R u57 Z2083 57),(R (R Z3050 u107 107) u115 115)⟩,⟨⟨Z898,Z4052,Z898,Z898⟩,Z1540,Z2382,Z3413⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3713,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1152 71),Z4161,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1724,(R Z2726 u61 61)⟩,⟨⟨(R Z524 u107 107),Z3897,(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1345 u59 59),(R u110 (R u70 Z1946 70) 110),Z2820⟩,⟨⟨(R u71 Z727 71),Z3979,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1477 u125 125),Z2181,Z3211⟩,⟨⟨(R u84 Z992 84),Z4072,(R u84 Z992 84),(R u84 Z992 84)⟩,Z1564,(R Z2434 u107 107),Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466004 ok2466004)
