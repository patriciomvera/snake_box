import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3424567) (lf 548869) (lf 548869)) (node (lf 6789194545579406164104) (lf 139652204838996) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377247941) (lf 16712016101)) (node (node (lf 1695903) (lf 3408241) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 1695823) (lf 139104127590605)) (node (node (lf 828750302635278472) (lf 16643981317) (lf 828750302635278472) (lf 828750302635278472)) (lf 828762948696850582) (lf 8120885273) (lf 9445818463007429755056)) (node (node (lf 3422904355) (lf 16644186232) (lf 3422904355) (lf 3422904355)) (lf 1135011022429847708) (lf 6913024035) (lf 141304291885296))) (node (node (node (lf 73733) (lf 3178821) (lf 73733) (lf 73733)) (node (lf 129204227498147) (lf 16913219708) (lf 129204227498147) (lf 129204227498147)) (lf 8486466157489704943750) (lf 131407546245347)) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 14966972619) (lf 69826438324327)) (node (node (lf 6241361947) (lf 12483354682) (lf 6241361947) (lf 6241361947)) (lf 16711622839) (lf 53332555767837) (lf 16712007864)) (node (node (lf 95119098552483) (lf 136349643374616) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309487) (lf 13134568224772871192612) (lf 3326217))) (node (node (node (lf 1630343) (lf 3277139) (lf 1630343) (lf 1630343)) (node (lf 7315267629) (lf 131956831289446) (lf 7315267629) (lf 7315267629)) (lf 1663051) (lf 62129722712165)) (node (node (lf 14295474325) (lf 3506559) (lf 14295474325) (lf 14295474325)) (lf 12550824099) (lf 5704933395) (lf 140203773485287)) (node (node (lf 2214846491) (lf 16107233392) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550600218) (lf 1826911) (lf 1711436585126035516)) (node (node (lf 56628540153895) (lf 102266795671606) (lf 56628540153895) (lf 56628540153895)) (lf 1441185969645944864) (lf 1062977070777794724) (lf 3490073))) (node (node (node (lf 1417373) (lf 3539301) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 7315497035) (lf 110016382146554406048989228)) (node (node (lf 118209782145171) (lf 14227767301) (lf 118209782145171) (lf 118209782145171)) (lf 1499191) (lf 6376054807) (lf 13577312605488510795824)) (node (node (lf 8191210140627843104918) (lf 14228267092) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 1144036915261587614) (lf 14093884496544365527102)) (node (node (lf 8486322021408760414342) (lf 125356808634426) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 15235375299) (lf 1044962122311188646) (lf 3408169)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391803) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118009301034107016) (lf 126458199326806) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687948871) (lf 136905372803241)) (node (node (lf 139273) (lf 3539313) (lf 139273) (lf 139273)) (lf 3288719401) (lf 7449747535) (lf 8855504637150434525356)) (node (node (lf 1270031589472165906) (lf 17046683653) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 3825655849) (lf 8120967193) (lf 811091)) (node (node (lf 12013838499) (lf 17046839422) (lf 12013838499) (lf 12013838499)) (lf 4228309039) (lf 15369789635) (lf 3187075))) (node (node (node (lf 1122437) (lf 3227975) (lf 1122437) (lf 1122437)) (node (lf 129205167055019) (lf 15704342624) (lf 129205167055019) (lf 129205167055019)) (lf 15638077639) (lf 130307900334251)) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 16040845519) (lf 69826438291535)) (node (node (lf 10805813403) (lf 14362402902) (lf 10805813403) (lf 10805813403)) (lf 12416524441) (lf 68725718556701) (lf 8389615723)) (node (node (lf 125905692565667) (lf 102265856147496) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866527) (lf 128108474425509) (lf 3260685))) (node (node (node (lf 237585) (lf 3473751) (lf 237585) (lf 237585)) (node (lf 11611234469) (lf 131957099724906) (lf 11611234469) (lf 11611234469)) (lf 120410282221763) (lf 68726792478821)) (node (node (lf 47832447000599) (lf 1106053) (lf 47832447000599) (lf 47832447000599)) (lf 12416606357) (lf 6241820755) (lf 140203773485231)) (node (node (lf 6375596055) (lf 16912539772) (lf 6375596055) (lf 6375596055)) (lf 103916399648939) (lf 69825364418639) (lf 139104127525053)) (node (node (lf 96218610196643) (lf 12214599734) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 1612349146651181094) (lf 3424547))) (node (node (node (lf 253969) (lf 3457383) (lf 253969) (lf 253969)) (lf 4228243499) (lf 7315628109) (lf 132507057873101)) (node (node (lf 7896026205551489900678) (lf 1785861) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11437260579666835947542) (lf 12617996332616565440534) (lf 141303419363565)) (node (node (lf 2214830105) (lf 1786001) (lf 2214830105) (lf 2214830105)) (lf 68723570860077) (lf 6510338081) (lf 141304358887615)) (node (node (lf 26940786663461) (lf 136351925076026) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 136904835916005) (lf 3162411)))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 1204359) (lf 1204359)) (node (lf 58827831861283) (lf 138552827412566) (lf 58827831861283) (lf 58827831861283)) (lf 15503777987) (lf 1925227)) (node (node (lf 1187977) (lf 3473779) (lf 1187977) (lf 1187977)) (lf 62125695672361) (lf 6375989319) (lf 1957999)) (node (node (lf 120409073885339) (lf 1187975) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 122610245001371) (lf 1859763)) (node (node (lf 15235080355) (lf 116558433779736) (lf 15235080355) (lf 15235080355)) (lf 8523341855) (lf 15504007331) (lf 3285391))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 1053944579064422562) (lf 17046683744) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14027366537) (lf 131407411765419)) (node (node (lf 10182728842672787832836) (lf 3473789) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11289668611578869858322) (lf 62128917192781) (lf 140203907735787)) (node (node (lf 10805813397) (lf 1106016) (lf 10805813397) (lf 10805813397)) (lf 1116994424628641944) (lf 121510733455517) (lf 8255266875)) (node (node (lf 15369314469) (lf 11275075624) (lf 15369314469) (lf 15369314469)) (lf 1144019321196298414) (lf 130307766132933) (lf 3211535))) (node (node (node (lf 630829) (lf 3375457) (lf 630829) (lf 630829)) (node (lf 12685025453) (lf 136355548954736) (lf 12685025453) (lf 12685025453)) (lf 129206509461699) (lf 68726792478765)) (node (node (lf 87421443301523) (lf 10200743941) (lf 87421443301523) (lf 87421443301523)) (lf 12685090965) (lf 121510330671253) (lf 9372026984762366017710)) (node (node (lf 12819112095) (lf 10201735192) (lf 12819112095) (lf 12819112095)) (lf 105015911276699) (lf 140202699612375) (lf 139104060407996)) (node (node (lf 127005338443943) (lf 131953610063926) (lf 127005338443943) (lf 127005338443943)) (lf 5033746499) (lf 128108608643271) (lf 3195173))) (node (node (node (lf 9961593105864873607174) (lf 3441003) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 15906480331) (lf 130307900350637)) (node (node (lf 84626873552489231146975240) (lf 15301640197) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 101717107957911) (lf 14430027926) (lf 141303419347153)) (node (node (lf 88521290481808) (lf 15302008932) (lf 88521290481808) (lf 88521290481808)) (lf 11658900734477227884572) (lf 12986944728738600452128) (lf 140754603065534)) (node (node (lf 10920724719606218145800) (lf 14631469140) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 14295802051) (lf 16175145191) (lf 3309867)))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 96218878664867) (lf 15436824678) (lf 96218878664867) (lf 96218878664867)) (lf 118211393151171) (lf 109412288176133265261609002)) (node (node (lf 1204243) (lf 3408249) (lf 1204243) (lf 1204243)) (lf 97318524526761) (lf 14027448519) (lf 62129856897103)) (node (node (lf 120409073868947) (lf 11275395112) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 120960977551514) (lf 141303956185273)) (node (node (lf 1351717) (lf 125354526933016) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 1876069) (lf 3449251))) (node (node (node (lf 581639) (lf 3211601) (lf 581639) (lf 581639)) (node (lf 4094009387) (lf 136354743648356) (lf 4094009387) (lf 4094009387)) (lf 1044949476048404616) (lf 1071986469458493610)) (node (node (lf 14295408787) (lf 3383707) (lf 14295408787) (lf 14295408787)) (lf 1466515) (lf 16174948557) (lf 132507192058063)) (node (node (lf 14832345237) (lf 15436144742) (lf 14832345237) (lf 14832345237)) (lf 33539064487979) (lf 139103053717661) (lf 1711436586065690716)) (node (node (lf 30239321546787) (lf 131952670539816) (lf 30239321546787) (lf 30239321546787)) (lf 9371806279240076607646) (lf 1062977070778040516) (lf 3326223))) (node (node (node (lf 1679505) (lf 3375461) (lf 1679505) (lf 1679505)) (node (lf 15906349229) (lf 139654620758136) (lf 15906349229) (lf 15906349229)) (lf 1053955576194228418) (lf 68727060930637)) (node (node (lf 118208171548823) (lf 12214255621) (lf 118208171548823) (lf 118208171548823)) (lf 103366442500244) (lf 120960574849172) (lf 9372022478413690945710)) (node (node (lf 14966579355) (lf 12215001142) (lf 14966579355) (lf 14966579355)) (lf 855787295844221082) (lf 140202699579599) (lf 69826438225983)) (node (node (lf 127005875298467) (lf 116560715481146) (lf 127005875298467) (lf 127005875298467)) (lf 13624713411) (lf 131407143526567) (lf 3227943))) (node (node (node (lf 1302663) (lf 3342701) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 14832738501) (lf 132507057823949)) (node (node (lf 101715094446217) (lf 15704342533) (lf 101715094446217) (lf 101715094446217)) (lf 105015642841239) (lf 8120885333) (lf 9445818464107210014896)) (node (node (lf 2885984291) (lf 15704662122) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 6778806339) (lf 141304359002353)) (node (node (lf 101716168335497) (lf 128657088397396) (lf 101716168335497) (lf 101716168335497)) (lf 125908377182403) (lf 15638257833) (lf 3309873))))) (node (node (node (node (node (lf 286739) (lf 3473719) (lf 286739) (lf 286739)) (node (lf 8560118009301034123428) (lf 14631485526) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8412670172895966150788) (lf 136904835899561)) (node (node (lf 1695919) (lf 3441009) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 5436465227) (lf 139104127590573)) (node (node (lf 828750302635262088) (lf 16644087928) (lf 828750302635262088) (lf 828750302635262088)) (lf 855785096552431766) (lf 8120967253) (lf 1007715)) (node (node (lf 87650737709102135901454371) (lf 16912449553) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 7181459523) (lf 141304291852528))) (node (node (node (lf 172037) (lf 3195205) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 17047437438) (lf 129205167038635) (lf 129205167038635)) (lf 14027382981) (lf 131407546245323)) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328720) (lf 16040714443) (lf 61030076833839)) (node (node (lf 4093911069) (lf 14227767303) (lf 4093911069) (lf 4093911069)) (lf 101717107875993) (lf 68725987057741) (lf 140754200363192)) (node (node (lf 11342749859) (lf 138548666662936) (lf 11342749859) (lf 11342749859)) (lf 105015911309471) (lf 1603340847750348836) (lf 3178765))) (node (node (node (lf 9739988966106397196292) (lf 3342675) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4094009381) (lf 136354877866086) (lf 4094009381) (lf 4094009381)) (lf 1486230763086635074) (lf 68727060930667)) (node (node (lf 7822122132367603810436) (lf 3539327) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12550824083) (lf 5839151171) (lf 131407411994831)) (node (node (lf 4228128799) (lf 16643981319) (lf 4228128799) (lf 4228128799)) (lf 94905178124557991190806554) (lf 69825498701911) (lf 141304224653533)) (node (node (lf 56628540137507) (lf 116560447045686) (lf 56628540137507) (lf 56628540137507)) (lf 1441185969377509408) (lf 1892455) (lf 3162395))) (node (node (node (lf 1679517) (lf 3359079) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 5436448837) (lf 110016824881924623227781164)) (node (node (lf 118209782210711) (lf 14228168788) (lf 118209782210711) (lf 118209782210711)) (lf 34638441930791) (lf 5839052823) (lf 13577312605488510795824)) (node (node (lf 1318945) (lf 14362001425) (lf 1318945) (lf 1318945)) (lf 4094124077) (lf 6510338141) (lf 1720444884026638398)) (node (node (lf 8486322024707362447494) (lf 126456320278586) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1017924579749298371) (lf 1071984270166769830) (lf 3424553)))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 128657222615126) (lf 1400875) (lf 1400875)) (lf 12027664488512300269574) (lf 16175145129)) (node (node (lf 270353) (lf 3359091) (lf 270353) (lf 270353)) (lf 62125695688745) (lf 5302214727) (lf 9298240007368015970476)) (node (node (lf 120407194837147) (lf 17046741118) (lf 120407194837147) (lf 120407194837147)) (lf 3825655833) (lf 122610379350219) (lf 811059)) (node (node (lf 15235063971) (lf 92369177608216) (lf 15235063971) (lf 15235063971)) (lf 4228309023) (lf 15369789603) (lf 3195139))) (node (node (node (lf 1220741) (lf 3342663) (lf 1220741) (lf 1220741)) (node (lf 129205167022243) (lf 16107044960) (lf 129205167022243) (lf 129205167022243)) (lf 14027382921) (lf 130307900137643)) (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 8781650092566125297862) (lf 69826438291503)) (node (node (lf 10537361557) (lf 1785863) (lf 10537361557) (lf 10537361557)) (lf 16711622825) (lf 12839366271999003951132) (lf 8389615675)) (node (node (lf 15369281699) (lf 116559507521576) (lf 15369281699) (lf 15369281699)) (lf 140200551833775) (lf 130307497681093) (lf 3293453))) (node (node (node (lf 368657) (lf 3277149) (lf 368657) (lf 368657)) (node (lf 12684992683) (lf 136355146301546) (lf 12684992683) (lf 12684992683)) (lf 129206375243971) (lf 59930565189709)) (node (node (lf 47832446984211) (lf 1187845) (lf 47832446984211) (lf 47832446984211)) (lf 12685041813) (lf 5704933445) (lf 140203773452495)) (node (node (lf 6375858207) (lf 17046683655) (lf 6375858207) (lf 6375858207)) (lf 103916399648923) (lf 69825364418591) (lf 140754468831452)) (node (node (lf 100616656707747) (lf 125356540198966) (lf 100616656707747) (lf 100616656707747)) (lf 5033730115) (lf 1612345298024710182) (lf 3457315))) (node (node (node (lf 385041) (lf 3539303) (lf 385041) (lf 385041)) (lf 4228243495) (lf 14027432139) (lf 132507057873069)) (node (node (lf 7896026205551422750854) (lf 1785989) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437233557518980268054) (lf 122609976533143) (lf 141303419363561)) (node (node (lf 6509830173) (lf 786449) (lf 6509830173) (lf 6509830173)) (lf 68723570860061) (lf 6510321745) (lf 141304358756543)) (node (node (lf 31338833174565) (lf 138550948364346) (lf 31338833174565) (lf 31338833174565)) (lf 55531042086981) (lf 15638257893) (lf 3195179)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 10994520702001000833058) (lf 139652339056726) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14430101703) (lf 61030211084331)) (node (node (lf 1319057) (lf 3539315) (lf 1319057) (lf 1319057)) (lf 7583703085) (lf 7449731143) (lf 62129856929895)) (node (node (lf 102815008776339) (lf 10200743943) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 122060556427466) (lf 1851570)) (node (node (lf 12013887651) (lf 117657945423896) (lf 12013887651) (lf 12013887651)) (lf 34638576148527) (lf 15772442819) (lf 3326211))) (node (node (node (lf 73735) (lf 3293515) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 126459138850916) (lf 1417261) (lf 1417261)) (lf 15637979273) (lf 129207851638955)) (node (node (lf 10268876947) (lf 3506557) (lf 10268876947) (lf 10268876947)) (lf 1499315) (lf 12396644407632502292496) (lf 132507192090831)) (node (node (lf 12684894365) (lf 15301640199) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 139103053766861) (lf 2072701)) (node (node (lf 15369347237) (lf 125355600674856) (lf 15369347237) (lf 15369347237)) (lf 1144019321196298398) (lf 130307766132901) (lf 3244303))) (node (node (node (lf 9887797121271134814212) (lf 3408225) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906250925) (lf 138554572243056) (lf 15906250925) (lf 15906250925)) (lf 129207314800843) (lf 68727060930661)) (node (node (lf 100615582834835) (lf 10201636888) (lf 100615582834835) (lf 100615582834835)) (lf 12416491669) (lf 14765695172) (lf 8855513644349823500462)) (node (node (lf 14966595743) (lf 11274616849) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 122610245099679) (lf 1153060608667254972)) (node (node (lf 127005875314855) (lf 136351656640566) (lf 127005875314855) (lf 127005875314855)) (lf 5570617411) (lf 128108608643239) (lf 3309861))) (node (node (node (lf 1302673) (lf 3457387) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 14027432133) (lf 139104127639757)) (node (node (lf 84122774184073) (lf 15301910628) (lf 84122774184073) (lf 84122774184073)) (lf 105015777091751) (lf 122060220711062) (lf 141303419314385)) (node (node (lf 88521156264080) (lf 15435874321) (lf 88521156264080) (lf 88521156264080)) (lf 12685107373) (lf 1859683) (lf 140754602934462)) (node (node (lf 10920724719606218129416) (lf 14227865684) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 15369543875) (lf 132506789404841) (lf 3326251)))) (node (node (node (node (lf 1597603) (lf 3473729) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 15705260138) (lf 102816082665643) (lf 102816082665643)) (lf 127007486173379) (lf 109411845445267746617638954)) (node (node (lf 1812127763) (lf 3424633) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 14966989007) (lf 62129856897071)) (node (node (lf 837756402579759250) (lf 12214255623) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 122060489179290) (lf 17181909224)) (node (node (lf 55528088969251) (lf 126454038577176) (lf 55528088969251) (lf 55528088969251)) (lf 69823216705567) (lf 1603340847750594628) (lf 3482023))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (node (lf 7315234859) (lf 138553766936676) (lf 7315234859) (lf 7315234859)) (lf 127556637982856) (lf 1062978719843958954)) (node (node (lf 10537345173) (lf 3408255) (lf 10537345173) (lf 10537345173)) (lf 12550856883) (lf 1080978823360118928) (lf 132507192058031)) (node (node (lf 14832607389) (lf 15704342535) (lf 14832607389) (lf 14832607389)) (lf 94902964506261946789871642) (lf 995415378645057692) (lf 1711436586065690684)) (node (node (lf 56627600613411) (lf 136350717116456) (lf 56627600613411) (lf 56627600613411)) (lf 4094107697) (lf 1062977070778040484) (lf 3227925))) (node (node (node (lf 1286277) (lf 3391845) (lf 1286277) (lf 1286277)) (node (lf 8707709976289488486564) (lf 139654889193596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436448843) (lf 68727060930605)) (node (node (lf 118209782161559) (lf 12214902838) (lf 118209782161559) (lf 118209782161559)) (lf 101167016476820) (lf 120960574849172) (lf 1974385)) (node (node (lf 12819095703) (lf 12482723857) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 140202699579551) (lf 1720444884832075870)) (node (node (lf 127005875364007) (lf 117660227125306) (lf 127005875364007) (lf 127005875364007)) (lf 15235326147) (lf 127008828350631) (lf 3309863))) (node (node (node (lf 1433735) (lf 3285391) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 15906480325) (lf 132507057823917)) (node (node (lf 720660063086346376) (lf 15704563818) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015642742935) (lf 5839167513) (lf 8892402629997261095088)) (node (node (lf 3422855203) (lf 16107044881) (lf 3422855203) (lf 3422855203)) (lf 139100906021021) (lf 6778806307) (lf 141304358969585)) (node (node (lf 128105521225897) (lf 131955623329876) (lf 128105521225897) (lf 128105521225897)) (lf 14295867589) (lf 136905372803301) (lf 3195187))))) (node (node (node (node (node (lf 548883) (lf 3522871) (lf 548883) (lf 548883)) (node (lf 8560118005452542083208) (lf 14362083414) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1630279) (lf 15638241449)) (node (node (lf 927837191354318982) (lf 3457393) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 5436465223) (lf 9298240007368016167116)) (node (node (lf 1269787) (lf 16912449541) (lf 1269787) (lf 1269787)) (lf 855784546461073558) (lf 6510256153) (lf 1007699)) (node (node (lf 11208532131) (lf 16912621692) (lf 11208532131) (lf 11208532131)) (lf 4228341815) (lf 15504023779) (lf 141304157634800))) (node (node (node (lf 303109) (lf 3227973) (lf 303109) (lf 303109)) (node (lf 102816082649251) (lf 15301640288) (lf 102816082649251) (lf 102816082649251)) (lf 15637995717) (lf 131407546245291)) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (lf 1080961229026295952) (lf 14966972615) (lf 69826438324303)) (node (node (lf 6241394717) (lf 14228185172) (lf 6241394717) (lf 6241394717)) (lf 136901614297257) (lf 68725987057693) (lf 140754200363192)) (node (node (lf 125905424130211) (lf 139648178307096) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866551) (lf 130307766132963) (lf 3195149))) (node (node (node (lf 11342651529) (lf 3424597) (lf 11342651529) (lf 11342651529)) (node (lf 7315365933) (lf 138553901154406) (lf 7315365933) (lf 7315365933)) (lf 120410416455883) (lf 62129722712141)) (node (node (lf 1237015) (lf 1105925) (lf 1237015) (lf 1237015)) (lf 12685090995) (lf 12470386349580669698066) (lf 131407411994799)) (node (node (lf 6375612447) (lf 16644104312) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 69825498701903) (lf 141304224653501)) (node (node (lf 56628540203047) (lf 117659958689846) (lf 56628540203047) (lf 56628540203047)) (lf 1441184869865881632) (lf 61029808136231) (lf 3244315))) (node (node (node (lf 1679533) (lf 3408231) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 6241787981) (lf 132507057873125)) (node (node (lf 6715326495144419672198) (lf 14362001413) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 30239992635415) (lf 52232641470535) (lf 1657386792661942320)) (node (node (lf 2214846489) (lf 14362484822) (lf 2214846489) (lf 2214846489)) (lf 4094124061) (lf 53332690051153) (lf 14093884496544365527102)) (node (node (lf 8486322024707295297670) (lf 128655343566906) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 1071983720075411622) (lf 3457321)))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 131955757547606) (lf 58827831877675) (lf 58827831877675)) (lf 13893165251) (lf 16712016041)) (node (node (lf 401425) (lf 3391859) (lf 401425) (lf 401425)) (lf 7583703087) (lf 6375989323) (lf 9298226494919463764140)) (node (node (lf 102814874558611) (lf 1187847) (lf 102814874558611) (lf 102814874558611)) (lf 8120639543) (lf 122610379350171) (lf 679987)) (node (node (lf 11476983971) (lf 100065759117336) (lf 11476983971) (lf 11476983971)) (lf 8523341879) (lf 15772475619) (lf 3219847))) (node (node (node (lf 1351813) (lf 3162443) (lf 1351813) (lf 1351813)) (node (lf 837765199746654370) (lf 16643981408) (lf 837765199746654370) (lf 837765199746654370)) (lf 15637995657) (lf 131407411962059)) (node (node (lf 801725406134829203) (lf 3416479) (lf 801725406134829203) (lf 801725406134829203)) (lf 3691405347) (lf 1712209) (lf 110621361578709332567638062)) (node (node (lf 12684861595) (lf 1785991) (lf 12684861595) (lf 12684861595)) (lf 16711622809) (lf 121510733455565) (lf 8523833451)) (node (node (lf 11611218085) (lf 117659019165736) (lf 11611218085) (lf 11611218085)) (lf 140200551833759) (lf 130307497681061) (lf 3326221))) (node (node (node (lf 630801) (lf 3277151) (lf 630801) (lf 630801)) (node (lf 15906218155) (lf 138554169589866) (lf 15906218155) (lf 15906218155)) (lf 129207314784459) (lf 59930565189677)) (node (node (lf 47832447049751) (lf 1089553) (lf 47832447049751) (lf 47832447049751)) (lf 12013838485) (lf 6241820741) (lf 140203773452463)) (node (node (lf 10805829787) (lf 17046757502) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 12913153249393488019486) (lf 140754468831420)) (node (node (lf 127004935774371) (lf 126456051843126) (lf 127004935774371) (lf 127004935774371)) (lf 5570601027) (lf 1612349146650951718) (lf 3522851))) (node (node (node (lf 647185) (lf 3359083) (lf 647185) (lf 647185)) (lf 7449468967) (lf 13758980293) (lf 139104127639781)) (node (node (lf 1253401) (lf 786437) (lf 1253401) (lf 1253401)) (lf 11437260579666835849238) (lf 14899929286) (lf 141303419363537)) (node (node (lf 6509830169) (lf 1187936) (lf 6509830169) (lf 6509830169)) (lf 8389107757) (lf 6510321697) (lf 140203773386943)) (node (node (lf 31339370061863) (lf 139650460008506) (lf 31339370061863) (lf 31339370061863)) (lf 11953868503918561476612) (lf 128108608659625) (lf 3244331)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 10994736874783114616866) (lf 1785952) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15503843527) (lf 61030076801067)) (node (node (lf 1450129) (lf 3252619) (lf 1450129) (lf 1450129)) (lf 7583703081) (lf 7449862223) (lf 69826572574827)) (node (node (lf 120407194820755) (lf 10201653272) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 122060556427418) (lf 2039929)) (node (node (lf 15235113123) (lf 14630977560) (lf 15235113123) (lf 15235113123)) (lf 34638576148511) (lf 15772442787) (lf 3350935))) (node (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (node (lf 3288703019) (lf 128658162139236) (lf 3288703019) (lf 3288703019)) (lf 127557309087940) (lf 1071986469458690250)) (node (node (lf 117108257235091) (lf 3539325) (lf 117108257235091) (lf 117108257235091)) (lf 1532083) (lf 12396716465226540220432) (lf 132507192090799)) (node (node (lf 14832378013) (lf 15301927012) (lf 14832378013) (lf 14832378013)) (lf 34638710399027) (lf 139103053766813) (lf 68727731888189)) (node (node (lf 8412490009117514285188) (lf 126455112319016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019321196232862) (lf 128108474179749) (lf 3260687))) (node (node (node (lf 1286289) (lf 3490145) (lf 1286289) (lf 1286289)) (node (lf 12684992677) (lf 139654083887216) (lf 12684992677) (lf 12684992677)) (lf 129207314768067) (lf 62129722662989)) (node (node (lf 118207768879251) (lf 11274616837) (lf 118207768879251) (lf 118207768879251)) (lf 12684927125) (lf 14765695124) (lf 9372026984762365821102)) (node (node (lf 10671579287) (lf 11275477032) (lf 10671579287) (lf 10671579287)) (lf 102816351084699) (lf 140202699612367) (lf 2089087)) (node (node (lf 100617059360931) (lf 138550679928886) (lf 100617059360931) (lf 100617059360931)) (lf 5570650179) (lf 131407277777095) (lf 3326245))) (node (node (node (lf 1433745) (lf 3539307) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 14832771277) (lf 139104127639725)) (node (node (lf 101715094462613) (lf 15435874309) (lf 101715094462613) (lf 101715094462613)) (lf 105015777091735) (lf 122060220711062) (lf 141303419314353)) (node (node (lf 1335331) (lf 15436226662) (lf 1335331) (lf 1335331)) (lf 12685107357) (lf 6913040483) (lf 140203706269886)) (node (node (lf 97318121824421) (lf 125358553464916) (lf 97318121824421) (lf 97318121824421)) (lf 117111747289283) (lf 16712016103) (lf 3178801)))) (node (node (node (node (lf 873787397950718084) (lf 3522881) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204361732267) (lf 16107913328) (lf 129204361732267) (lf 129204361732267)) (lf 127008023044291) (lf 109412288167125515646877738)) (node (node (lf 5570224147) (lf 3449251) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 16040730831) (lf 69826572574799)) (node (node (lf 981871590655615122) (lf 12214919222) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416639145) (lf 1810525) (lf 140754200363192)) (node (node (lf 55528357437477) (lf 128653061865496) (lf 55528357437477) (lf 55528357437477)) (lf 69823216672815) (lf 1603340847750594596) (lf 3547567))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (node (lf 3288703013) (lf 139653278580836) (lf 3288703013) (lf 3288703013)) (lf 127557309087880) (lf 1071985919098699946)) (node (node (lf 117108525703317) (lf 3441023) (lf 117108525703317) (lf 117108525703317)) (lf 12282388643) (lf 5839167571) (lf 140203907735759)) (node (node (lf 8117414157133615939732) (lf 15704580202) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550665770) (lf 1135028616763637916) (lf 1711436586065559612)) (node (node (lf 30239724216359) (lf 138549740404776) (lf 30239724216359) (lf 30239724216359)) (lf 1441185969646010416) (lf 1044961022799544484) (lf 3227927))) (node (node (node (lf 1417349) (lf 3424613) (lf 1417349) (lf 1417349)) (lf 1433647) (lf 5167996997) (lf 68726792429645)) (node (node (lf 100615985488019) (lf 12482723845) (lf 100615985488019) (lf 100615985488019)) (lf 103366039732372) (lf 1761367) (lf 1657386792662171728)) (node (node (lf 14966579351) (lf 12483436602) (lf 14966579351) (lf 14966579351)) (lf 846779546229620890) (lf 1004422578034032798) (lf 1720444884832075838)) (node (node (lf 6715398561535624495238) (lf 14631256122) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624729795) (lf 1071984270166999238) (lf 3326247))) (node (node (node (lf 1695879) (lf 3342703) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 15906611405) (lf 139104396091597)) (node (node (lf 828750302635278484) (lf 16107044869) (lf 828750302635278484) (lf 828750302635278484)) (lf 855785096552530086) (lf 8120967255) (lf 9445818464107209818288)) (node (node (lf 2886000675) (lf 16107315312) (lf 2886000675) (lf 2886000675)) (lf 16980091053) (lf 7181492323) (lf 141304224751857)) (node (node (lf 128104984289417) (lf 136353669906516) (lf 128104984289417) (lf 128104984289417)) (lf 15369609413) (lf 16175145189) (lf 3359031))))) (node (node (node (node (node (lf 548899) (lf 3359035) (lf 548899) (lf 548899)) (node (lf 8560118009301034123400) (lf 125358687682646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56630687883331) (lf 16712081641)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 6376005711) (lf 9298240007368016167084)) (node (node (lf 32437673631771) (lf 16912523388) (lf 32437673631771) (lf 32437673631771)) (lf 1515577) (lf 8120868889) (lf 1007667)) (node (node (lf 11476967587) (lf 17046683665) (lf 11476967587) (lf 11476967587)) (lf 8523341883) (lf 15772459235) (lf 3162371))) (node (node (node (lf 565253) (lf 3211591) (lf 565253) (lf 565253)) (node (lf 129204361715875) (lf 15435874400) (lf 129204361715875) (lf 129204361715875)) (lf 13356277897) (lf 130307900334283)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 1080961228892078224) (lf 16040714439) (lf 69826438324271)) (node (node (lf 6241624093) (lf 14362001415) (lf 6241624093) (lf 6241624093)) (lf 136901614297241) (lf 68725718556749) (lf 8523849851)) (node (node (lf 11611185315) (lf 100066832859176) (lf 11611185315) (lf 11611185315)) (lf 140200551866543) (lf 128108474425541) (lf 3244301))) (node (node (node (lf 6198790635083801870468) (lf 3424599) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11879686315) (lf 139653412798566) (lf 11879686315) (lf 11879686315)) (lf 129206509478091) (lf 62129722712109)) (node (node (lf 30238650343447) (lf 1089543) (lf 30238650343447) (lf 30238650343447)) (lf 12416606373) (lf 1744981) (lf 140203773485263)) (node (node (lf 6375596059) (lf 16912449543) (lf 6375596059) (lf 6375596059)) (lf 105016045559963) (lf 69825498701855) (lf 141304224522429)) (node (node (lf 88858040197222780681601030) (lf 14631223350) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1597507) (lf 1612349146651181126) (lf 3277083))) (node (node (node (lf 918828892453732484) (lf 3424615) (lf 918828892453732484) (lf 918828892453732484)) (lf 3154468903) (lf 6241755205) (lf 139104396091627)) (node (node (lf 7895918115861830975622) (lf 14362386518) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437260579666835947558) (lf 52232641372183) (lf 1657386792527724592)) (node (node (lf 6509830175) (lf 1785873) (lf 6509830175) (lf 6509830175)) (lf 8389107771) (lf 53332690051105) (lf 141304358887647)) (node (node (lf 1384489) (lf 131953878499386) (lf 1384489) (lf 1384489)) (lf 55530505150531) (lf 132506789404901) (lf 3522857)))) (node (node (node (node (lf 1597573) (lf 3195197) (lf 1597573) (lf 1597573)) (node (lf 58827831894059) (lf 136353804124246) (lf 58827831894059) (lf 58827831894059)) (lf 14430036163) (lf 9150666052579048063144)) (node (node (lf 663569) (lf 3424627) (lf 663569) (lf 663569)) (lf 3288703017) (lf 7449731147) (lf 9298240007367613317292)) (node (node (lf 120407060603027) (lf 1105937) (lf 120407060603027) (lf 120407060603027)) (lf 31339772715033) (lf 121510733373595) (lf 1666398938913718322)) (node (node (lf 12013854883) (lf 102264782405656) (lf 12013854883) (lf 12013854883)) (lf 8523341871) (lf 15504007363) (lf 3227907))) (node (node (node (lf 1613957) (lf 3195211) (lf 1613957) (lf 1613957)) (node (lf 1053937981860438178) (lf 16912449632) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15638077637) (lf 131407411962027)) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 62128917192783) (lf 132507192090855)) (node (node (lf 14832345243) (lf 786439) (lf 14832345243) (lf 14832345243)) (lf 136901614182553) (lf 139103053766869) (lf 8523833403)) (node (node (lf 125905692598437) (lf 14631108648) (lf 125905692598437) (lf 125905692598437)) (lf 860289795624386718) (lf 125909316706469) (lf 3162383))) (node (node (node (lf 630813) (lf 3318163) (lf 630813) (lf 630813)) (node (lf 11879686309) (lf 139653681234026) (lf 11879686309) (lf 11879686309)) (lf 120410416439491) (lf 68726792478797)) (node (node (lf 84023517438318590189256710) (lf 1187973) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12685090981) (lf 12544200348022960848916) (lf 9372026984762366017742)) (node (node (lf 10805829783) (lf 10200743953) (lf 10805829783) (lf 10805829783)) (lf 105015911276715) (lf 122610245099727) (lf 140754468700348)) (node (node (lf 100617059377319) (lf 128655075131446) (lf 100617059377319) (lf 100617059377319)) (lf 6644342851) (lf 13208364209366475784230) (lf 3178789))) (node (node (node (lf 385055) (lf 3391851) (lf 385055) (lf 385055)) (lf 7449600047) (lf 14832738507) (lf 130307900350669)) (node (node (lf 1677910025) (lf 1089632) (lf 1677910025) (lf 1677910025)) (lf 11437260579116744491030) (lf 14899929238) (lf 141303419347177)) (node (node (lf 88521290514576) (lf 15301640209) (lf 88521290514576) (lf 88521290514576)) (lf 8389107741) (lf 53332555735073) (lf 140754603065566)) (node (node (lf 10920724719606218145828) (lf 117661971955796) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 13758931139) (lf 136905372803303) (lf 3260715)))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 10994736881380318609451) (lf 15302606948) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 15503909063) (lf 109412288176133265261609034)) (node (node (lf 1712273) (lf 3375481) (lf 1712273) (lf 1712273)) (lf 91882494582086001678942224) (lf 14027448523) (lf 69826572574823)) (node (node (lf 120409073901723) (lf 11274616839) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 999920078253801626) (lf 25233924152)) (node (node (lf 8338730055520019054755) (lf 10201333784) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705591) (lf 8634112179769926238370) (lf 3416479))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (node (lf 3020251173) (lf 131956697071716) (lf 3020251173) (lf 3020251173)) (lf 114362498449544) (lf 1071986469458690218)) (node (node (lf 10537312403) (lf 3359103) (lf 10537312403) (lf 10537312403)) (lf 1466531) (lf 16174948559) (lf 140203907735783)) (node (node (lf 12684861589) (lf 15435874311) (lf 12684861589) (lf 12684861589)) (lf 34638710399019) (lf 139103053717709) (lf 68726792364093)) (node (node (lf 1368103) (lf 128654135607336) (lf 1368103) (lf 1368103)) (lf 1144019320927797406) (lf 130307497435301) (lf 3293455))) (node (node (node (lf 1417361) (lf 3514795) (lf 1417361) (lf 1417361)) (node (lf 15906218149) (lf 138555109113976) (lf 15906218149) (lf 15906218149)) (lf 981897982156300482) (lf 62129722662957)) (node (node (lf 100615985504407) (lf 11275378728) (lf 100615985504407) (lf 100615985504407)) (lf 103366442500260) (lf 14295793812) (lf 9372026984762097385646)) (node (node (lf 12819095707) (lf 12214255633) (lf 12819095707) (lf 12819095707)) (lf 855787295844221098) (lf 140202699612319) (lf 69827243663455)) (node (node (lf 127005338427555) (lf 139650191573046) (lf 127005338427555) (lf 127005338427555)) (lf 13356277955) (lf 131407143526599) (lf 3211559))) (node (node (node (lf 1695889) (lf 3178861) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 15906513101) (lf 139104396091621)) (node (node (lf 101715094462601) (lf 15436128358) (lf 101715094462601) (lf 101715094462601)) (lf 101717107859607) (lf 6510272597) (lf 9445818464107210014928)) (node (node (lf 2617548835) (lf 15704342545) (lf 2617548835) (lf 2617548835)) (lf 16980091067) (lf 7181475939) (lf 141304359002361)) (node (node (lf 128104447402149) (lf 126458065109076) (lf 128104447402149) (lf 128104447402149)) (lf 125907840311491) (lf 136904835915945) (lf 3211569)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 102815948431523) (lf 16644784248) (lf 102815948431523) (lf 102815948431523)) (lf 127008023109831) (lf 109412288176132714901618730)) (node (node (lf 5570256915) (lf 3473785) (lf 5570256915) (lf 5570256915)) (lf 132503030833321) (lf 13893198023) (lf 69826572574767)) (node (node (lf 1286173) (lf 12482723847) (lf 1286173) (lf 1286173)) (lf 12416639129) (lf 68725987057749) (lf 17181909176)) (node (node (lf 10773096719422698307588) (lf 131951596797976) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 69823216672799) (lf 1603336999258325028) (lf 3383707))) (node (node (node (lf 1368199) (lf 3162451) (lf 1368199) (lf 1368199)) (node (lf 4094042157) (lf 128658296356966) (lf 4094042157) (lf 4094042157)) (lf 127557309071496) (lf 1941613)) (node (node (lf 14295441557) (lf 3473791) (lf 14295441557) (lf 14295441557)) (lf 12282388627) (lf 5704933443) (lf 140203907735727)) (node (node (lf 1302559) (lf 16107044871) (lf 1302559) (lf 1302559)) (lf 94905178124558541550665754) (lf 1135028616360984732) (lf 14020088513050138345532)) (node (node (lf 56628003282983) (lf 139649252048936) (lf 56628003282983) (lf 56628003282983)) (lf 1441185969646010400) (lf 1062975421309026468) (lf 3424537))) (node (node (node (lf 1679493) (lf 3457381) (lf 1679493) (lf 1679493)) (lf 3288719403) (lf 6241755211) (lf 68726792429613)) (node (node (lf 118208171532435) (lf 12483338298) (lf 118208171532435) (lf 118208171532435)) (lf 103366442385556) (lf 6376054855) (lf 1657386792662171696)) (node (node (lf 14966841503) (lf 14227767313) (lf 14966841503) (lf 14966841503)) (lf 855786745484361882) (lf 1144036915530023070) (lf 1720444884831944766)) (node (node (lf 8486285992611741450374) (lf 12483035194) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15235342531) (lf 1071984270166999206) (lf 3375401))) (node (node (node (lf 1433759) (lf 3375473) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 8707854109071898132676) (lf 139104396091565)) (node (node (lf 828746454143238280) (lf 16107217008) (lf 828746454143238280) (lf 828746454143238280)) (lf 855785096552530070) (lf 6510272537) (lf 9445818464106941382832)) (node (node (lf 3422871587) (lf 16643981329) (lf 3422871587) (lf 3422871587)) (lf 16980091037) (lf 6913024067) (lf 141304291885304)) (node (node (lf 128105521160329) (lf 138552693194836) (lf 128105521160329) (lf 128105521160329)) (lf 15369674949) (lf 132506789388457) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3431f868304ae28945558a6515a61c5c5164ad395a6070456289b095ab03340658aca95a71c1c38182e70b922b464018acd910e21a2565c1c3038a2a26544800895571c0c44b889911361e7c3cb87990ffa218c42d88830b92166c0e281c107d626c45558a2d158b183438d4aab8e0e25ac497830d05d21b7406284b309ea20dc5028789019a1ebc0384aa58ed21ddc3bc8a2d14561c4c18683df0b12163c38b84ab144a289c44d84ad0c821a4c3cc88830db91ec61a9851a88a30d345148729145e2854299896d11de14d403383790a5e1cb451887071262142c287835d06b2086c1c183a9074a02144e484a3093e1dbc3bb8a2d061a1c5c44b879f0ffa0ba4062844789ea297a1a6caab146225b44988aa50452111c04283a90f6218c45668ac5145e11441a68770888f2b145178aa50f6218ac111896d11de111c033837b159511463188633045208ac4b6893111de2b3c042849f08a2128427a801d01521c4a567c3a90ab61dd2566cac5145e1ec4552822312da23bc566846f0a72019a566cac5145e2a943d886330c561d441a4871295572b1451787b1154a08a4115822312da24c44778aab142a1154229844d003a02140338119058614d45644acb8ea22a943d88ac5159628ba562c7b1154a08a4115822312da24c447787271462285422a8453089a00740428067158a046416183a902760d62565c22312da23bc23780670a6a2852564c359158f057c28a4ac58f622a94114822b12da24c447787271462285422a8ab7003a2b0e08c85149583227c2cd885f8f36217a55fc0c905d12aa60e082e68f632a94114822312da24c44778aa90f6228c43938a2f142a045c08c8111010a2a7c54a80670c6a14cc25485128f632aa45528229044625b449888ef142a045c08c8111156e1ec454f80670a262af623e863495532aa428d8a14957713b452f4aa9954a08a41118a1512da24c44778519156e28c43938a2f155214d40334ab78aae15540424ab18b1a1c4a554c5330a312a964b688ef154a2aa4388835d15622adc5188727145e28541bd83790a322ae62998066956f2ac45528aa90e220d7c4b6893107520e9c0428a150aaa146a558caa515521c441ae835f12da24c45558a3107520e9c042845314292aa6498896d155228c455b87b10c7a2a944778ab1142a114c04283a7155e0d7a55bcaa914622a9449888ef07520d7c16082c3003a2ac450a85570a352ad61bd8a9495532a944b6893111de1c9c5178a1515521154555835d155f0b04161801c95571c9c517837b15552aa631d8a950a6a1462552c96d126223bc552812d142a045c08c8a9f154e1ec45188727155628bc54a8aa8954f18dc31e825908e2019a552caa711de24c454f8aaf0582007450a896d126223bc08b81111542115454a863d145e1c9c5524aaf91de24c454f896d06ae055c55786370c7a11c4558801d142a04442298067010a095c559c27f032d2ac622a8a14955f055c4b6893111de0a0c04286c7094628c45548727145e28540888a94955b1ddc3b94aab92da23bc3938a2f142a0de42268066955324c4477863b0b26165400e8aa782322852552ca310f631b2436380848f4b1ec43c6c0530f1a1e92551c6930b911e1e3c380089543164c22a863a953f164c2ca801c953b00240298787114a1e8a54dc2e70fe7225c119c8b90ff905d60ba89f30e5a28c438387030222046408b863f12da24c44778233010a12042aa8513093e113c2518445003a019c160821f0d06095c33f8357144a28ac1c183a513921fcc5168a998eee1dba3f9c96b125e0c3438b88971132226c3cf87970f321ff442d888305ce0ba42cd81b7018a0fac0cb859109ea289c5028693038a033436e807109662a643d7423382ea27cc3968a310e060444199863f12da23bc4b5825d074e2a6c22084710a22019c119824d0d0619fc1ab8a2514560aec3a7877513921ddc34886cd145a289c1868717112e226444d879f0f2e1e64431886d10b6220c2e485c70c3616742cd86dd02ee084c1f584850fe52a6e3968a3102ea144c2a8874f069b1ddc52f41758e5a28c40888119022e25b449888ef02ea02141d38a9704360894033834d00392a664528836952f0ad41ab434d87ea134a0bac7070e0625b449888ef12d612041a6844108a61284227844514521454394872d0e6228bc51889df0232044400e806702ea0b0410f823306f20d5c3a7875107060e943bc87770c7e1a0c12b89c90e2628ac5168a2514ca164438b8a27112e226444d86930f3e1e5c3cc87fd10da216c44182e70c36166c36e81c50426118c3f9c7f309661e5441e434d92da23bc28c85130aaa12a4518872f0e5a1c9c4ef8a29145e044454a8751069a18e254ac6750ce6019a549c453152315542894a8f8e2229ea546c3970eb92a2e20b84ec881b103422783e2951301c43c588a70f612a1e3d88070950b1ce4541c799115d2a061ed83d90c6929fe20285ca94fb036c2784a7b83a6178253cc74309b129de05c84d694eb137438b8307061a0c644e489970566297c05f84d50e8e0b62539c0bf09ad29c605f82da94df06c42de4a6d94ca0c340d88a6b862e269a534ca5f14cf0ffc2694a65860e0b5a531ca0709fa289252fca5f14c627bc27e89f294c7140c530c4f91409297e4fe8a0f09ee28b252ec02b014604ac08d807300cd) (q (ReplayFast.packedGroup 6 0xa540f84c3d880a10da61dc9651873258427b896c986f0a5436f4c3583161c4a619c6910b8d30c634a875a974315dc320869517421672617c32b0e3930b6569859c985707642f24c2983b21782613c4590a3530963bc874c98471de43a54c218b2e1c4a60fc8c3103b0efc3cec79d1039307645b879f10b2167260dc6a10b8d30662a1875a982f0aac1744c1583d21b7a541ca8310b9304e19082b305ad304635085c8981f15042894c0d81920e141744c0b8a3a30261f284d8980f18fc3a84c058382172a601c2b705720072600c7290c921cea5ffc36105ad2ff61c68b0585ce2c144004bfb8aee2fe6320859a8f17229c3c547a58f4a01c25fbc61f0c3211842214bf58e5a1a845e14bf382ce0e2c1e14bf1836e17225f7c55112d12fb62a085148f471e8c02947898a821e225f5c6fb12f92a16542889a8f13144c4b447878f121e1a5f4c59b150a21723b0c3870ec120b6452882c97cf0f64236840285ef061417b82da97cb1d3c3a6853916c92f8e393873d11521e7c45b8a8c97c302a40724bdf88ee11cc2dc4bdd8d76075c2ef4bcd883e2f325edc01b083a17742f086bb03b92f6623c840297af16142de4bd58a36144c27a80a70a6a046a55cc53515711f9620a85dc8f371f943cd8bd3913e1c5a07ec0bf01f92f4627c88e0979f072c1804bcd8d7217725e5c8990e2d2f260db85e4978f0e5c5be4bc591f219244784bc3871a1d725e0c32d0e392efe42c86970f3e22dc3b24bbd97721ce25ddc3070e412ee658c88a8976f1ac430d4bb58a862ece1c6875e908f22744234bb1865a1c7a5d7c32d0e412eb612a82da97572bf442c4ba9836217fc2dd480f914e203a5d3c5870e252e960d885ff0b0e19942dd4b6b890e2daa3dcc4d105b91e5603887950f711e463da8791109a15325d1c70b0b952e865c9875a973f046428d4b9d91ea2e2c4784b9b86421c825ccc11906bd2e5e33c80668fcf1e743f34b958d521d6a3f1c89d0fc52e4e58c88589723057c13f83b4971f0c943068720971b15143b14b8b804e00945884b8987fe16e25b2c67d16c92e1e34b8b858aea171a5c1c5750b952e062ba86970b912dfe15d83a506b12df62a1875e96f715645bcc6cb0edd2dde20b85dc96eb1d6c428cb1910a12dce13f808496e317bc38d4b6f880a171a5b6c3210e3d2dae244875a96d32d5c3ad4b67915a216a5b2c67f00cd1f0642b87c0963b1c5c34b8b1c960b2c143ae4b638c0e1c6a5b0c6a10b9d2d7e1fd84d296bb1ff445c881496b71e6444d4b598ebe2d5e45b8b558f3e225c38b4b539136227440c4b518f32226c38b4b4f8c1a2c825a6c15f076d2d2e3af84950eb92d2615a8358968f194c57c4b4586ee0d625a1c2d50b7d2d060d886050b752cfe44f8acd0b912cf6200806696770acc19082fe96730d9c39e4b378f361f9259ac54f08a6146a599c68300cd2cc620e84f4965f2264596c8ad11552cae2a0875e96531e5c4324b0f961e1f92593c6910bbd2c9622a851a96470acc18e830096430cac3904b1f88fa14f258ec75d1637225c58cc8b9116d2c5e57e8896962b226c44e88829627154427a4b118aea167a587c887113d1f6644a87d8900f1e7c4034b0d880a13c2585c3ff087d2c262f4871a8f871e243e18108960f19b43a64b05913a22f2581c4170bc12c063d98829912a20a257fc2b306420c023f7c41709e11f1e3e3887b0fdd2bf645c886295f711e40334af98aea167257bc13b0a7a11bc23e863a95eb02e426a4ae588de2b92579c25f0425208641688a510412bc62de85bb08f619ec0334ab7894e2ada577c6cd094e0212576c22b0c792bae2bb86410c312b862bb86490c2d2b7e454886d917221b255bc2830109186e3bd876e88a3164400e434d8aee187a0bac34d14521ca450a8a2f08a22b840ba861b08a2145450a461b869a28a43948a2f06ee186a555c58915bd186e1a68a29142a186c2288729145e05d60ba87508c370d345148729145e1cb4518896d142a11445558931156e0e9c3b885190c3629d61bb87508c3711041a68a290e5228bc3968a310ef228ac3bb8a150aa228145168a75112e1e7c436893112da2adc1d3855515561c0c31f874508e20d6c1ac8459041609e438883dd0c361794574c693144d2b9e238851895570d34514872d14622aac3948a2f08a21d9c1bb874e95cb11c43a54ae386961452555caab15c30d34514872906ee28ba56fc58b00392aae228834d14521ca45178a150ea205d428a4aa584360d6a228c2b5069a28a43948a2f142a14cc4b688ef0a6a019c1bc852f0e5a28c4498845106ae0d64126821b022e1434042874d0eee1dd42538aba88a311441a68a290e5228bc50a853312da23bc29a806706f21cb4518893107520e941d3808513922adc3d8835d02320e0c49888ef154a00745558a2715bb16443894aab95b62aac5124adb8b161c4a555c729145e1cb45188ad9145619045554ad98d7a2b5e3bc876e95571ca45178a150a6625b4477853500ce1cb45188aab0e861ddc3bc8a2d14561c4c18687170d26062c44d825b0f320a1c44186de955712043948a2f142a14cc4b688ef0a6a019c29789f30e5a28c43b78691094e1af45554aa589020e0c3948a2f142a14cc4b688ef0a6a019c29789f30e5a28c4552876f0d221b2c25386bd144e2aae5558a2a95a7216c45688989557) (ReplayFast.packedGroup 6 0xaac673c79712b9339602a8059192a14fa660c40512b201cc488889f110e21a42e385cd0ae615d40db81c112e225546608be10e25330604a809106521814103489b92b21c9c34b8cc11136227445e8bc299831a5c3938405012a024446789110e2e0c1c188831312aa254406a840f003a068c1008209036e18142e6897110ca194c4568cc099c72e842774ce192d2337e2978cdd996a25b2664c57308a233244ba4cdb85d21c1c3ae4cd980e624440728be1014e0d6266bc7790d6e1dba66ac097012a1a4435086fd0cce25e2669c377075d3346442881a999f2554306843c999b2e1c62b875e98a71a446294ccb98ae1d6a664c6970b8d331e1c182fc998b0ad45d34cc38c022c2a660c8ab0e7132f62d48712910b221c4424cbb955e08b2659c2b90e252fc62c281b10bda16f256ac3870eb9215e1748ad505cd1ece3d9807090ab179c2dc479f90ae21523cbc79712d11e6639486430e711e5e6588bf1074a25643b4838317421e6430d8981061a1c5c4c2830d0e22015402c853f0a3a244446788990f2e22ac3cf89790e521ce439e864906c225c465d858b0b120d7408c801c8f3f22643cb88ab112e1e7c3fe8711130a2e8428e8911119e2a7c08c851b0c660d741b0873d01721c1c65980ac8f331c4402a80590a7e25b44c28ba10a3a2444467897d0f0a1e6454f8587023225c428d86530c660d741b08741191222ac4a88797061605b440b83be8f332e8428e807700b21e64555c0190232309a3ccc5731222233c22889750f322aac4b8479992f21a4c3218729012e024439c88a9115e1e7c3cc886310ba171c2cd840507ca10da658c2b50e252fc65f88ba1196232f465fc6b10ee932f654b8cbb80ea015c117819503261c4a65cc52f14bd32de56f861899632fc45d0807500e6015c02a8775056a0d5c1ac8c65023a005c658871298cb04646328712996b140c4b04cb3818a0ba2656c45515420d5428d4bf1856a2fc2647c6530b352fc63a38ba100ee016402a853d17e21dec3ba871318ca006408c851b06be18c422c4c6580ee01d448888cf08a22a7c3694bf197e225643a3898506c226043c2830d174214743ba86b112f21ca463e4bf18e8e25b44c28361174214743ba87130d2231944c087850d6e1ac44bc87290e7a22a43cf886317e20c7c6474bf192ea15cc5f882fc98cb01dc03a8911119e1dec59d832105fa1764369862f153e029c1af4ba1974231944b28cad130232246578950996318bc1174c89812602441968c88995f13fc4b64cad98ca32ae6508964995313f44c04b398e562ce2585c09701222c2a653c6070dfd329638382e6994725e435886fc994313f44b64c9f8d6e1ac44ba857d12f12a1638b86531509327662b85cc980b15d46024c9795fa22a263fc70b0b9131966328bef18fe150428e807700e6157c2868c9699371b7445bc8b7193322e443f4c97930a25644c4872700ea01cc1db8bb3116e1e7c454873d06c20d9c5a4895c992b024c048830706262544644c0bf020531966448981189e319263dcbb90e79319663d8c8918c9324e39c8c9197721d6a647c50912a131ee63d897d17de31fc4c28c8913121c9c2a0851d012e025444b88990f3e1e5c45b88ab0eb61ce4348863f191b1dfc37e4c8b950a1c5a63ec73d16a32d444574c7b97de31fc4c28c89130226243938ba10a8225b463d89750d2e1d6c45b879f112e1c5c284830718fa2542644cbef18fe321e1908c858e421c7c30387809907024c0488c8181b60c9c0804c7f974201dc039852f0abd31f65d0809701260244080810309d6134421b4c7b812e024448888cf082e1fbc21b80e107e2007422882bd0e2531e6349857d0b8d2c360628b0c986710146194c77818a13c263ac0b905b9313e0498091060e0c3418c8c4f12b131ce05f895098d702fc1984c3b98921c4a5d0c05900aa30ec5d085510a752e86625896112da2e84635897c98e318bc1af4c6f812e02543be85ef0dfd31ae281898118c71df45b14ba180b2015429d850b187625b4625896118c6256463589890db6150404b809100ee01d44888059119e31a44ba86d70d2e2e844bc8c6f12e215d46388403086e101427585c710ce1e6445e875b0ec61cbc1c1895d05761c4c17f83050b2a0c940ef4c7180ea015c00d85930c7a1c4c15d822c97431a5c396857d0eb622dc45e879f0f3221fc4338c710c0218342e4897112aa190460a8ba098e3025c0488b6f087930c63968c3098df01d402b866d0b0e18ec38982bb057a08b2631c98912c2150463185031302262439689790e061b6c4b08093012201dc03a8c6912ea1b5c34b850512a231bc275832d020131be04b809100b2233c21b843d07ca317c300886312e2100c3cf8a8110b231b631f859a9603102c580807098c7318c635c5031301318e631897518d3025c0488c67882e17d421e4c638d2e1d6c45e879910ce318c281898118be1c82631c6970eb622dc3cf8897060e318c632c7171301318e1968c618a0a254262fc6010c1a25c44aa857518bb07042e44b2983821c3c2e48b291119316e1c68bb305ce316645e8801913a200262bc8bd18ab22744334c538d2e1a544ba897918a3163431a4c4f92a2313606d81009897016402a853e9893005c00c8596988f07044aa44519222233c2c78450988b0acc621c5850e2531061b0873c987f))) (q (ReplayFast.packedGroup 6 0x10455b40e5807a0392073c03d01cd03a601e80e883c700fc0f141dd807e0772075c03d01d50a8e04a82a282df024c0b741e1807e07820f2c03f03c9077e01f81de880700bc20141b5805a06d2683c46d1a0d2f9e0178be69b4b1c2c156819f0b39368e15d8d409b43114c2894d9f88a618ea6cec8b70eb9366e22986349b331be424e87009b2f114c2c686c30c69365622984aa9b27104c2764873910e21ca6c8c0450205363e315851890df22b44374d8d87fa17026c5c15906b13626334866b00cd361e54a874c9b0b088c1ab47af8f5e01c26c1c24d045d17162e282e684df09bc13682e69b030e7c6bfc5470ebd1e463c880708f57014c42787aa9afb190c39d4d7b97721e626bcc6030e4135de2028d549aeb15cc3894d738e4e1cea3c5c78b001135c6062840509e5209644a88249047229c4114d6f8c8227e26b6c18f031a0d5a6b5cc191ad322dc36f4d67808a04026b2c361115722b4455873a9ac709241ab4d618d821dd26afc5f90e4135760e185810b91356e350875a9ab308ac1ab4d5787e616e26aac75b1aa715042764d51881e13b26a6c59d0dbe17240cc8d4c9a9f15443ba4d4d850e06dc1004c998ca6351a431cc9910c5352e27f89f28e4718343914d49932214244f94d478dbe1cec59688809a8b0ff42dc4d4386be0d5c0968aa6972f18fc37346878cf62e5a342c68500ca1a1a2bcc59d0b4615e41f64d4183a60bf2433c89d10ce172269fc2ab072e0cfa69ec1d9060934ee03180610d1134e6297874f1a6f14542898259025a2b940334ca582b60ece0af84ee87630ecc03f83b09937326c5464c298b2230a2434c86710d2227444388bd100632943ae4d35852a0e1c1de4d338a7214dc0334d31820210b42784d2f82be0ed2696c717162e172a695c2db05ae04dc0614d2986ce2792693c3091a4b0aac1c282e69a470aa43894d218c1230ba68fc77b16c52236446870e9a3b06942dd4d1b861231960e08c650b8d34663bd8b7096e700fc5b94d178d7e0e9c3b84be597ca3456015802f09ad344e2fd871a9a23056c2774d0f925a0212686c5fb0b81342e4a280849a1315d42bb8a3e8f5f22943d74d0787b211625d5c5c71756166a682c02b026e2d9267cc02b005e1362674c13709a9337e3c2876e99b325b444d898109fa1e5a65dc4dd14bd32261d2830498cb2b441734c618ef61c6a625c7290c921ce260cc727183130f6393873898730a54373485b8b36216c4568aaf910230da54fc097012230f2422c89d108929761aa871291371e5c02a805910ba25b429f8c8909fe254242ec79712d214bc61c4805913a21723cbc89b13021e5c4b48965174201d403988cf122213bc27688050eee1dcc38f82f5075e2974389835118962aba52ec0750f2e226c4c088050eee25a44b28ba10ee613bc38f82f500e601dc3b783af09da1c6c2ea87110c0e3194369862d0a3520164b48965113626043cb852f12c225b44028c8318c11efe44e87be900b26245d0896912ca226c4c0879709da10142778093012201d40398057119e244402c8959076e0e3454f87470e861df44be88050e42297438985730ba233e467a897519be22fa52ec0a917c2040c15a82b714ba0074625c3dd0a3520164be898912b2031403a8057119e244403b830718960ba4402881f118633e463489750dae1a5c65d875d0e5a25e2625c959055625741968cd8953f25645d0896912ca226c4c084ef09da0e3438f871b18d20c1c4ac807312222a7c19680e4953f25d420280c500ee016405480a719d225743008607055625c44be82e915a22e1a3cbc969189625b444d8981174225942778a9f00ea01cc488807700b232244a880e517c2029c68289890e2633fc28d862d0eea1dbc3cb83ae9a0b13bc053895900ee01646828383072e33a44ae4d0589de029c062898512b21d5403a807300ee01641db816d061633a44ae836705560efc5ae82e899d32aac1af8713190f18cc28d4a9f92ca226c4c08ba109de0384643898912d225945d0889b130213b40398055119e244403b805916da0acc3cb871302362a7c1ef8c26990f1d546434ce18e4e194c5c38c970e71226e4b28ce111362e846744c9f8ae633b244dc89b17422a2a44dc959193e26241c6889a99c715f43508c5c9137226c0628ce29137256464f8989130a226c4be8ba100ea01cc28e83b7061a13bc5a88959061a34144ae87270e7a0d8466c8d0716ab0bb43fecb550ff9341e4ba8095012206dc0e089550652182c1034d0596720aac681c8af10020ba267ec81f100932ee38986350c6e11540c98cba99cf15cc2e34cdf959a171a64fc96919be226c4be8ba100aa01644b6853f19fa227c443886919ce1a4435b8c9f12ea34062e3840509d933fe00c80a7184d339e5d0898512da015402c853f19fa226445688ab0a3a1dbc59c8ce699fb1c5c2848c9509de254406d895899f71cb43ae4cf98e22233c4888cf50eba1cbc396895d12f22a7c08c851b19ef18cc1af4cf58d2e1a544ba858d12f133ce039805519e302ac08d4cef8d26171a676c2b30e25226e5d0889b19d313bc06d8ce912a133ae283896099d314244b64ce585761c4a660c6910c6d226e5d0889b151625d2601c8cf1222300c389489b92b2338c0628ce1130a2e8428e84ed113626246728717112e330445c86910ffa1dd43b7838305d2) (q (ReplayFast.packedGroup 6 0xf3e1e7881e9d170d84082833e9d13389c04d833e9c4f0ba41378e27019d3a1e4d08e4d13a5320e4ac895119062592742c1050a293a0e2b483be8f8f04243e382149d0315dc5054583897e160c3fd4e7f8b2a088431b4e7d8192262a73dc4bd0ff539e600a8011007d39de28489a288c31864230861e9ceb161c33885be9ce716142f385ba9ce3195425886dc9cdf15dc32586189a6f1d3c69b874a9cdb12846834d398a5e1d3c3a5825919f234e4735813700ce2b9428c80a31bb539ae29784d49cd31abc2ee4e678d2a12ca732c80d1185398e51386971455398628189f09cbf14144ca4e5d8d2e12ca72dc4bf09821e1a72cc5411caf03142774e55870e394e18b8b589ca3036c3f74e4f92e624dc3d24e4d81b613ba725c2950779392606d82fe9c8f0a544644e45905a1e8a721c13b0a7539063ce88c29c7f0a243d24e3d8c021c6a71dc39705d138e62be86a1103e22ec3ad4e378b0a17a42ee4e3587360e643d24e338e220bfa711c2ab1c4538c6193871e9a1f17d438d496992d2343a717c9f5144a13dc5034e2d852a2312715c5750aee28643608a1a9c531cbc5114e219c4227c2713c7bd0f6538966e58e23903e22ea710ca151c3f13dc5014e1d8f1e20c270dc72f13b938663978de49c2f288c50a8e158a86280a709c2ab05cd384610e86389c1f15642ad80149c1b126c252843c9c1737bc1ef84f09c130e141b383bc9c0f08ac6a14e05896212bc3d24e039c06269c18d898c9c070c4c188898a9c03273c32489ca9bff01dc039855e9bfb09f4140819683af075c2f24dfb8456362431b4df99b1218d26fbc083094237d631e88cf045937ce395872913c937c625284a107c537be020803d09e137b60ae80e89bd705b42b84de9894a10826f3c729143530462be8c109bcb37446f1c3870ebd37666ec8de1949e192451e4ddf949e29545238ddd8d26185a6edc159023537665278dcd1479375e6848dd58c92166a6e9c367180137465d989c09b9f223443d8dcd8aee166a6b3cd671492192451b4dcb872e1d7a602ca3d137e291c60289d69b9312a436b8dc780fe15826e2c02d00560b6a6e1c5951b830adc3894dbf80fa01e42b04dbd8dd61bbc31a4dbb8e561c9c4f64db98b261c4a6dbc15d01cd36d61f88436925324d44944db382ba03aa6d8c58f0bb92ba65748a289b5f0adc389818b05ad36b616c82df056e06d20c1c2ab0aee06e40cd821105d6060c4014dab9b56269c185898a9b570c54184898c9acf190c3298a349a7b135426980c11a0e2f6e08d8518974328942848998929b265406489c6926b24d45028501132d25262c985950039251626b813909a524565d0852d1229250607082fe927b1cac4ee4939848e18da49ac4fd0a12264a498c89309fa229a496c3d907ea2462488c01705722442494ca2d141e13fc4d0492580c6046a490c02d00560b7a48ec041007e179248cc635119e1a3a48ac50b0a62233c03349118172243e16d82d904aa06d2483c5f50e4123ee1c28309077923ae22a83e2919f18d4126863c919305b418a83c4918b0aac1c2830903820b9c5ae83bc9173067457c48ad8b1e2f6a00ec8ff0039229e47388ac914b238c453489d91b6229244ac9071139224e47788949123240c449488f92162242446c8fb111d222e469888c910f23dc445487b91e6221a427c8d710f5210e46f884e908323ac4214085919e021241fc8cf1081204e466883e807700a401d4031918e00c200fc01f1025011e0148046804302240198020810b23240424015802a0212009c013010900460088084803b250400e48ad92520072453c9250039229648e801c913b252400e489592620072449c945003922464a6801c911f24f400e488d922a0072445c9390039221e49a801c90f7246400e484f92420072421c92d00392106488801c907f243c00e407b80f6007203cc07900390106020801c807f00fc00e403b80760072018c0310039204e462801c80fb01f400e403d807a0072029c81300a5002640980088fab204c3ea47dd90261f723d0c8130f4101c642780709067213c41947a990f61ea23c9c87b0f251e3e44a878e8f7b22543de47bb912a1eea158c8a7056120be453882e8fd7229c3f547d1914e1f423e4c8a50f911fa645287e88ff722743fd47b5913a1ed240fc8ad1119202645688088f9b22e43e647ad903e1eb2406c81f1019060e44381828e1f224c38747fb911e1c3a3e6c88b0e1d1f2e448870e898b210426247c9907e13123dbc84309890ac63fd82b083071f2c0c147b58f92060a3d6c7cd030501c63db80708f531ed403840538f5a014a3d3c7a700a51e4e3d4805280131e4c004478f8f1e0022576c59515d92eae2ba8baa97b700545ed4acb806e2b2a61dc0ab187529a638a8a689a5b15d469642f7857a0bda3b0c72f0ec12f1e3978bc696c315f45b04bdd857a34f25a2c32f1acd2bbe15a8b44951b16445ee44b580822bba067c035019d0a5e046829689671cbc546419f804a067a0e3c037038d102e01c840a87db009c1f64043811e12ca010c021008502c604784b48047008c0584da98e4e1d72570c72915c1369e300872097b300bc5ec4be1807a2f82210c041084112ee04b84ba818700ac06142a1812a0a82152c09505490a9e04a82a682e3024c0b840478076011a0b9c09302e52bce11a8af2956f) (ReplayFast.packedGroup 6 0x1eba1cfc39f05d205243af4fbf873e031c1744ad595aa23ba7dec00d0016003c02f4fbb8a12222a247c48f1f730f2c2214c4198820d627dbc23305d53cae3958f2a9f6b310416e4b3f83820c4459f87169f670c1c1004b298d2615f45944b8d8e5e0e6c6bf469d8d3a2e32091c3c302460ef27d8c69d0a8a1d6a7d7c50311dd3e9e1a4822c9f4b0a3413786de80b7016c4774cf9873a09bc3ae405b801e0034005805a985b08a431b4ad5801e0034005851d0a3e33e4452405b80b62244281805e924324c444848df96961e4246bc38d05cd233638b8890918f1cbc56a484d905e110a3e7c6af1d491ea661687168a9b057c0ac835a80bf3454452405d8f52213427c854c80b70ad47d3892100be1f3c02e805b0efa0e023e7cfa70e3d017e4778fa7001e0034005801d00be235c3068fa4858b396c3e7819e80bf0acc46d8fa712420ad402d805d07020b1448588df0e5e0e141b0805f1a2a238c26e82a9119a231c1848295077a206440b88151002202458c82e9067e12cc5a58d81013614147134fad8bba3eae2f086bb03b93e9e007800d00160cb47d3888a9f53016c0158029020603fc06c816e9f4f23bc68a850511c53e9602e8029005a0814104827305453e8e14a81c11eba172247dc29511f537a66f484369f43040c07f814f02dd239e333863480bf239c7d1800b001a003c02f88951f4a3e844774fa58a5e210202fcfa300b6017c3998d150a7d3e8e47788e719f23e8627b88e29f3f194c00e4f9d87d60fa454e4f9b8f9a22a27cbc4a10a310b161628f969f33055c1d74f978eee1c7a7cac15302dd3e4e32f836d0e813e46338866f00cd3e3e1968f8d817e0b627c5c607087d3e26203840915113e1e1be837f00cd2bee3a6874b06fa0dfc57d470f99fa1c3a7c2c1110a313e0e1eb84209f0328c427b8a009eff0d64125835e9efb0d9c7164f7b8dba2c5438b4f7984ce05f41094f7796920d7413d8d829eeb06c42dd4f738ae63d367a6859a9ee31c4c05282c10081216e2bb869510b53dbe1b7816907893d561748f5507161eba45bc761116e30da7b6c321063e24a27b5c3a506ad0fb622e83ec8f971f2c2cd4f698e563d7e0ba89de9cd325b40098011112533861d680e6998f06dc6634c158b1a39a25b5c7270ca615d434b8c150eb63d7c2e38bab19c2219462a802708ce2d9c596888315f21cec78386dd024e090c0298b6b0aca20f40214f5f8d2e1c9c60a875b0aea194c2488f5f110622044028b2d0b361ce41e48f69104e137c2054f6988ce208c26683ec9ecb0c8417e4f6180723d827afc7270d2e30543ad849100721d747af814b0aea194c78386dd0f5e1e5441b882b1eca166c42f88b10e723d9e232856500853d9624883c908c6102c2a18042982b1a5c2ba87270ca622f445d88bf100a3154596888515f2166c5c58b81182a1ce439d8f07048605dc23381271ec71eac3e9819e9ec31e347ab4f5f8d2e194c135826317023d7643186de9eb705540724f598b1e16444464f578922052c5434f5585d209ac1754b3d89aa135c09d8b3c9ea71814022843a954715f45514df58e2237d27a8c013002a00f27a7c6af0bbd3d361f284d29e97100442a4f4982f208dc10a4f399e7222c27a3c6530dcd3d1640688b49e871c5c50f4f41897a26aa79fcbfb1e7b2e4c6184f3b89f226aa3e5c85f0f953ce644286dc9e0f023c7834f378d3e1d72599c68116653cd62be881e9e67119c54e4edd8b0a3b72798ce410ebd3cbe2f787208adb15b41df4f2d862a3b2a795cf271e521e8c29186590e713ca6292836b0e793b7e15e8ede9e4f0da432d873a982b2e043298c1515f13c963c686550dcd3c8e18a816d07853c860e08e128b0316040dd85c89d8f0e1c7634f1f8f1a059c1448a869e3b1e7c2b84f1b8a5e134a78cc50314013c5e2978a669e2b02f426a4f1389ee26b2788cb2d0ffd3c3e30085ba9e1b22d43ce8ec89e170c9c784c6070e410a46148865b0dbd3c1e04686e49e0b13fc5014e05811e3812781c0ff020204c40b74f01864e1c8277fc5f516ed3bf6413840a9df715cc5b74ef99bb61462772cee50a253bde33285b89deb0afc3894ef38fd20852778c5e70b0a19dc2dd4eef949615dc51c4eed818a1fba3fec4ef018a1ff41744eeb857a3ba62ca87129dcf0af456d4de38e5e378a772c1590a313b8e0ae84f09dc339344cd4edf83aa0bf23f9c1c10e2e1fcc7094edd8bd62dda76dc50513e13b6633687509daf140c4e14ed5913e2b342e64ed3841618da768c50314be39344d04ecf86d21cec11d833c9d9b197c45c4e3b855638ea765c3871d912a6e0e08a9b0e2d3b261b38ec782da0efa762c4fd14253b0e28f89f09d8304d40814ebf93ee1a5c4fd484b8a06287a295c52b0f26212a75ec013109d3aee00988909d67274c75989a09d73161c2df4eb78d42290a75ac0db05fe13c418182bd057e134c1eb803e9d6715042a18e4d141d3ac672689ee9d5f0ffc26b4ead81b603fa755c50912853aa61fc84d2898b000c00384c48c2b185410a4ea78e9e1d343418ab89d4b17c45bb4ea38d4228a2750ca2b0d2a28a274fc50513453a7625f84c10f153a6e2c385ba9d3306341164e978ffe22ec1748e590ebd3a5627b8a109d2714144d24e91897a284a747c38513ad3a360ec841f1cf107ce044808d03e509b6132826d03dd)))) (q (q (ReplayFast.packedGroup 6 0x317e4ba832b064225544ac8c3710c6317a669c6db0e3e1c6c44d807500e6015c02c874f0e96169434486210ee20c846694d6d9ada0772818c10302020284075502f8a8625b2816c0bf09a940ae21e8f83087d40a621083df204f0f7431a502586ce2702811c377152d40863208616a03f27044f68ce313c94076180808505fd406e115863aa0270b6c16b81372025406615a82d7202f0dcc1ba8066a02b0adc2c582db05ae16ec2de813708f6404e12c80669567165431182571566350a808c2c105862272807c22906ae0a0c31b4f3784c63cda806c5f71641402e39c873d0cb20dac3d1500986560cb402350078b1616fa802c47d0276019a801c2b51f19400620b87ef1d4a178c6d880d50b2200fa7ffc3790e993ff63a7874b06f62d927fdca9506fe1d3a7fcc1d10bbd3fde4ac80130022005444e4ff58b12162c44e4ff395161fbc0ae80e49d073a0c2b1873c9d0722d43ce8e829fe30adc15c8dee9fdf1d745a5814304ca2a1a7f6c2b90b1a0adc48e82b3056a37d423883d907ba17742f281dd17e217cc3474feb804e00942d148d191a2253c3d54fe980560ab43c7466180a621e43304fe78e2e2b4c5fd4bc9872e12cc173869117913e5e7cb85149fcb254400980150022222a7f1c7731b6e0c127f0cfdf05ce0ba40e080c913353f7e5048f2113b52bee28c89688017002c57d4f8780163e1a7a8c00b1ea12cce0058b329f23002c7c84d878016361a59ec00b16793dc60058f709a6f002c69b4ea780163a9a75ac00b1d693a360058e8c9cf3002c73c4dfb801637ea703c00b1c0d01ee005807a9b7f002c6df4df9801637e248ac00b122901e60058078807b002c01e407d801601f201fc00b007d01060058040923b002c48e4e0b8016382a699c00b1a651a1e00586869a87002c6a14d8980163622695c00b1a552d960058b649573002c55c4af180162bc2033c00b00cd2a9e0058aa6952b002c54a4ab580162ad27eec55112d13f6609d812f06b53ebe5af86889bdf002c6f74fa988da115a7d3c24b1f4d0a8e12882a29f4b002c03c807d1bde15827bdc12d02353d56124822c91a704bc08e403180163e944698891107e2a541bf8faf00621c5a6d2c8a5018f140c44940318016228c3ce88970466227c442889916ce3e94336887b0cce00744698891107e2a5408f863f0062204c00f88931fb222747d48f7b0dbe30dc73884af051a0a4c3d187ab018e1f4c6d28f549fb3002c01f803d16460c14180884f07060c7c7dec2951e46222a7d7c30706320b6405d888a9f53002c7d288d3112219b443d883f152a18fc005830d0e2e22645b3869106fe00fc02088930052221c57c819905ba02ec7dd4fa58016234c448883f152a199c00e86730c7e1c4415a82b3108622747d2888f0e5e0e5c1868717112e2c643ae86910d2e24744434fa580160acc44e82b510860aa403c807b00fa224c1d78385061a1c5c44f8897110a08cc7d282e9018e1a446fa877508ae154449840c780160c3438b889f110a047c01e803b0062007c7bd86df186e0a4c4278e05018e222c19480bb01fd23be16c82dd065606d2469c00b007e20fc54a837f0cce19cc33a866d00f600ec15188ef1f520b5c46981b49f53002c1bf8041007601f419581b505ba03042018a9d897610da477c00b0cea20fc54a837f11de0b2454e874f1572210254ec00b0e86224c6f784d5114e13dc45248ef8016199c33a807b054620fc54a837f0cda224c47780bb0182222c28288a491df002c01f803b1b5a234e3068206805316342f2400f95f222e40cd8a9c801b038c17f400b801e00340058fbd00523ebc44840299f7a23bc014800f001a002c28284f711a6229c1938fa89f6b16343628c2c9e6b1b043b84489852a30dc61c88c90912010a75cc41708753716147819d03dd3456140877095ab2dac00e490b8d4233ea481c3830ee923ce1c887a491c7144c254863491b71b1c2aa87748287050c0a2875e919b1dd43758772810b09fc0ef405b877a1cec017cb2d102d00b61358261077900ae15784c1103d00a6005800d001e236c01482ab108600ac44a8ad5005d00ae02d802b005a017e1bb82dc805f003c006800b00be23bc005800f001a233402d802b005a00bc4578b5b0e2e240c6e282da805f00a4383805b005600b47da402991b6016c017802b001e0034005802d00520e0c1c2838d1086242c16e836106ee225456a88e30e7a1d0404287290c7e23cc75c888c91c7002c007800d00b600ac0168d1511c623bc16d88cd115e2d6c38b89031b8b0cb447fc505111502161b0805b001e003400587411f8a300431f88ff111a210435887750aae15540428fcb0452144431c48f78e523cd2014c029119b016c1838dc48053016c015800f001a002c0168029100233f440c88a30e2e240c16d82dd065a0d844458fd9077d00a6007800d001600a440c8b5b119a236c17382e9018a016c015800f001a002c01682db06560cb4427888b0382032447b87ef114d3f6e3be8b708053236c17480c500b600ac014800f001a002c01682dd06c20efc0b180fb11163f660b688ee9faf0e9c1ab423d847a0ef27eac6b10f093f4e114835e9fa312442e34fcf845218f27e6c283076d3f2e11483a706bd3f26117835c9f8f1a5467d414f829e03aa46fc8df0ebd3f1632987409f8707742f24fc18d4a) (q (ReplayFast.packedGroup 6 0x25437f86fb0cce1dfa66ec0ef0be6177c0db8d2311ad33264ac8cc913020c3466dcb5712b20e3403a875500e60edc03b8da90ec633ec46389850a8225e44ae896910ba144c28a8455023220fc1159022999f199c3a54cc9994225f465ac609164132864ac8b4f12da26041868717112e08cc58c838d1942336c3b180c50a82150c2778964994332844b280ef0d221a5c4ba85f916ed32ae2fb81e5040132a609283be925b0fe44964c9586de14a439e4c83865a241a639c30d05d9313e32d82930dbd311e57f83b6980f1a7c1ce8da897ff06ac16e4beb81de145438982b519e52fa639583670e752c2e1b683bc890f121c24a86dc95f71a544634a7b88aa144a3cbc5ed14f51e2614a83c48b570c341c68717163633ea228c377180d03be077896c81eb0b6c0508d2a81df03bc4c080f5196910861ef8420848309041de40f581ea261442e84d50f120f6c57d89790b561e241f28971012e02445ff896508a210f4202841712ea1e5c4be86930c822eaa3cbc0ef1302025c048843d082e25d42028797159a227c62787168f2f03d44c28573012e025460d85c713121a443bc86fe88a32ffc4b2897901ea261442e84d50f120f6c1f280ef1302109427884ed0142114441f818b03221e5c30589551616217c44f8717063631ca585c78907ca16ac4b880f5130a21742b9807300ee166c31f87511846157c1bb8d3c8f2f16ac4b880ef13020254048897d0c1e3ecc7f3478981ea261442e84d28b5716ac45e80f5130a16142c38be917d625f45ff87970f1226244b2807500e601dc7ee8bff12ca2fa407789810b16162441f84ef01aa2c2c67589508f13016403b85870b1211644bc878918612ffe4b680ef19512fae04b809500ea01dc33b86fb0e021de436c4be98b4e03bc4c08cd917d116ae2c289750b0e25e42b98097012231542d585a70bfa10dc4be840519dd16ae62a858512ea161c4bc8573012e0254048843f087a16ac20285c70d221a4c5f540f599b203d20cdc11906b903d60778981012a02440cd896d17fe13f4281850912ca25844a88a67151613b427784d31c9a02d44b88975080a0f7c21280f512b220fc64a818b1a5a08246234bff92da03bc4c084d519692a7e324859c8337066c4c48541190625e44b68a9f12fa33d46188643117622fc5968885187a15ac36e4a9f9906066c04b809500ea01dc65589710b0a17f45ff8a9e995725b4641897901de26043248cab1ee632d2655c0ef1302066c4c48ca112ca1c9c2a0885910be2c6444f875f0a061c5c1c189610a120c1c64a89511d6a2562641c58d12ea066c4c4858712e22dac4be85930b2a20fc07789811942259404b809512da37fc64184d309aa028c050851909e2189c31684250df5320e0778cb513012ffe04b80910bfa16ac21f4be989a633720cdc07500e601dc7ee819a96c7194c5f4419b81de32ac4c040ef9136066c4b084d517fe226c0cd896109a60f6c26a80ef15f7165405c883e81df2bec4b88b6312fa25d444d819b12c2134c1f280ef12f231243208693190626243bb89851bae2d9c4408c37169e2552641cb6312fa1a4c57d89710c82226c04b80911df630c445e88bf18aa22146648c37080a333a57dc89b0336258426983db09aa01d4039807700b2161c2c58459107e028c57d4b639136066c4b084d301de025c04a807500ee1dec5b189710b0a161c2d385ab153d2d8e44d819b12c213545b18bff817211425b1c0591136066c4b084d307b6166430380ef0ef61df426a8097012a01d402b8077017220fc2ca868d153f1b6437d483b805e0efa2e8c55f09dd066e04b809100b2131c5b1903303363e2c4be44898a3e1e620cdca9f00b2131c5b1903312e203bc44d8711012e024402b843f086e1c6430685d1080a0f7c4aa8975190626243bb898512da147c81a881710ca22046738c390d2612c44bc8595107e06d40cd885f11622ffc3a0419b813225544b887110ae6243404388cb0b3a166c0cd83e90f1e003c487883b06de02cc2448950a06b1c442b98b67165a16743a0902f83322ffa641cefb205e2b3445f8c82a0670f6c201502f812e024421f84370ba210145c38974990733d4618875b12f21cbc641895c9df701d4039807700b21504817896509da13bc3c483df12d2116428a8595014e20fa54fcb6312e2131c077889b00ea01cc03b80590ca619044c289790eee16342ca8593131225d441f840319ea2a7c5c38acd117e231c4ae8c830a822b0c4b44c838b2a164c41f871100ea01cc03b8763070625a408c8cf70a312d8e2c3858501de025c04a809100ea01dc5b1897d0ef617ec36c86fb0b563e2a5b1cb6312d9317e08c851896c7161c4bc8b63130a18042c289750d26025c048851f0f3222bc21e8c551df52d8e07786010e420c1c2c389790b0a25d42c4889b0ae6025c04880770eee25b44c4832b12aa0a5421f843d0b5610142108751183613741b0886b0f3a0ef4464838d190503be38d860101de262438f871b1136015c02c8b6312fa33d481989850e9618fc344858d18bd40ce077898916c625f44b88b6b1a1e25d2669cc570eb903be38d80ef0c0e25f2651c097012a18fc3248ca281df1c6c3008cd3130a25b438f83070e3625c4329832b065a0c844aa895112b20a542fa897518be0704348877107063c8c40c881504661f8c17680ef03e1) (ReplayFast.packedGroup 6 0x37c03c505b82b602b282cc235052d415e1cb82ab05dd4156068807899271c9c64950538e4e30f4828cbb91765413e0b38e04a09b231c5dc8be8a0971a446485049903e22ec3b24c918e5232446254ab380aa115422681110232019c559807aa08f2fa4822cbb91bc5410e35080589bab15dc6ea504188de11627cdcf9b0e7140fe0ad83aea07b146c289812f023540ee030853ea073279c32989e0a06f029c08d503580aa1dcc7a5876ea05f0c2c1c28ec89ea301540088f50a04315d42cd501b944e14144cd4ec39d8628527f6c1b7050e080a7f4cfdd0a36144c09784750a7d3f7624b846b09753ece5f3851b0a2604bc23c853e9f4f03642774f89839e0bf27b5c16f02e204c402280fe9eb71564363876e9eb30a0c3694f5780aa004c00a801111293d5621d843d08e6100a7a5c15b156d3ca61408c689e4f038c2774efb8a0a264a634c05518d13b46761873897930aac5e4485b8c82216a73cc4c71cf1375e3088dd692830afc4a046d180aa04ac03346cf8d9e020c3684ecf8e163fa275ac0391f113a663958ece9cf314147684e398e5a38e2496c3db1259393e47a8e4e9c330ccc70c4e3f8aee40826ffc72b1e5137de33c8f4a9b971cac7934d9d895237da60dc57d1835364601c8f5683af16440eb4d3f8e5e372a69ec72f1a7d34ae2ca901a99eb1b0401443ed87960fb2679c2bb1ed533be13c8e9899d7064c7d34ce7830e3d5266ec0a71eb5336e2c68f5899b310ec24c843e99ab01540098011002a221a3f2c7e519930154008801500262472661c0b501592dce02a8b7298d3004c73c49819d2a27fa4b8c3271b4d25b6381875a92c30e0c3ae4951872e384a02ac05512e225b46348981198625842828951195f0cb46d34c6992da14246344cab8642369a637c017035634aa593c2c10e2526263bb871a930b150c618497d85760e9417e49798566036c18f830092bb0acc69580f5002e40724acc727176923ee1b388fa92ab180c04a489b8a8a2e52165c0bf06520b6a077c51d09a502561978720812317ac2ef4087831e077203ac1b7164d01560438c6f113601544c48091059601d431f8751130a194c4bc877b12f901d615982b701220b3403a8955056a25744ac8055131231bc077895117621ddc3bd898512fa024e1b38be9005e23ea048c0ef12a231bc196809280eb31bc0778951012a024403a832f19560822653c1870369328e05f84d8994308ac31b4c6f930203bc634c95112da140c66c902d12c1314e05f82dc97a7217c5e94093812602440814bef870a305a4b2c329017e3642077c0ef00aa26244b685091302226c2828caf12c22594269871b084a2fbc276497980aa26243298ca312f903be02a898912da03bc3bb897881df01544c4896d130a14244c0877b12fa194c077871312da05b415a82b312ba2564395836706160e1441d873a98070efc1e28263052d2fb61f884d297d722bc40082ea94bb147c5b1457b8af605dc2ce49798a1226024bac6ab1b5209ac37f490d96ce166a465cc570ec521a663d875c90bb1824390483f8a3e30f2407c23f052d1bfe2ba85c88d3b0acc7b241bd86423cba04bc6490aee3004817859c80ab0154159808781de1c4a02bc3170e2d01564ac86ff12aa0c2402b805912ea015466d898080ef195c3d1405986120e342ba81c110d2172202ac0551fb625f402b8959071a25b402c881516321d8c2a18c6912c9016637f8955052a015c02a885d0e662564184838d12da2434043812307860ef40b383610ea218fc36f8059110621fc38187070e5e20144008b190b3a235c34e819d037a0dc44078a8680af01544ac86ff12aa0c2402b88bd16b61c5c4c0809700ee25d204bc69712fa1df466a407780aa25b44ac86ff12aa0c2402b88bd16b61c5c4c088c30f3a1a441c68c6f12fa0a547918c8312a1015e4ac805510ba03bc02b872f19622572039c5f50bbd015e039807500ee2fac4b4405592b21bfc4aa838d0eaa025c04a89850e4e015402b86530c9225f44bc8a5d0df61bf4303877e80af01544c287270dfe25544ac838d00ea1d5403983b700ae25e42bb856712fa20fc3ae88bb165a21bc39d861906c20d9c1058a9712b920fe3aa8097012a1a4435086fb0dfa25d42f7877e8acf1a5402c405780e601d403b896d12b226144b480550e4e1bfc4aa8309071a03bc02b897d19b201643488c530c6e115441f856717da2eca2b3c295117622fc4618b2d110a1e7461e8c390ade0f0a02ccd9d186d015e039807500ee25644c289690dfe255402a8727071a03bc52e863508aa300a02ac9850e4e256437f895506120e344b68599121a021c02b88cb00b218fc347868d00aa260438b8899112e228c5968b190f3a30f439d8d8117662d2c09385230ace0db471f83c280ab256437f8955071a1c9c52e8097012a329c039807500ee01544b44beb976615045f54a5d8d221abc3ae8975117a15d40e0886680ab1ba4650889b01de015400c84550a2618f428c8a5d1bb532860778c028dff16640778097012a024403a805700b232844be8cc90d2233744c086090dfe1bec3be868d0656081c67381e51fda1c4a673c095012208240c2820699bb2564650897d19921a441868717112e08cc38a875519ba25d435089790c16339a41fc07300aa20fc00b822b023520fe03a8057107e04641164ce7812e))) (q (ReplayFast.packedGroup 6 0xb728b6cf970a32341c26c516b8d661ad47a851698e260adc15c8040a2cf1c4416d516594e602fc26a84791a663e1c8b1c1ad05bd458606c8f50a09f413c1e1515f8b0a17b42ef4e4b862e392a8aecbe7087145562ad9154a00317c4800515b8b22163c44e51598ef243f28abc0d5015945562ac8c68a2a716142f5906ea2a30afc00881db20d5453e01f83049e8b3d1419f4ee18a123b828a6c3ab075a00528a5c1cf06052a3e2fc8411151d360e0ca8d82a28f44dc2ad91469c1f005420c8e0ea1a71b2c8695149883a01028a3d1370ab200428a2d11b228200f28a1cf290bc11e5e2c28796a28310742f2513f8fde038488d513d84ea1bf289dc011002a223a89cc4a902be0a0c009513781c213d289ad11b0bc944ce36286c31ea144c635c86bb1ea144be22a9080a25b0acc18e8d40a2570a546a35129802a004400988a6a24f0acc18e910e9d1b076c74684f4a24b1e143b94e8596720cfc28e8e84a24704e406151219ea20eac7948774a23f1b1c3ba511d85660c747c4511b8b22163c01e5119818601840da51178366404c2df4e0f9c1e13d288ac3a50ee92dd65ba8570a2270ae415b888e9f831a9c7e0511186ee29d416c80bb16c9443e0e98300a21b140c512510b81060204033811d08a64424152868504b5442637a86ef04b5441e28a8513022211340335105864e0c940234d8586f23612881c319061a2632880c319133943fe39889dca1fb2f9487890fb8e9a1d2c29b8f86a1f30eac8334ccb8d42332c60850f7852a3c8a87ac1a305ad43ce3a7874b21e319f47c34339917a22ec43787fb06721862877c047086d00b61c2802c844f089c00950ed8d9a1dc2875c35d02ae0472874c75121cf0dec1bc8066a1cb1d3c3a5837b1665438e3bc8ffc98d70b5c63582dca1c315dc6008649196d09061228240847b090c11e50df86120ab40dc88d6a1bb202469e50db86a641e286cc30705b5435e35986b50021401605a84d480ab0154802500980aa4022809c0552025406602a90189ffb01547fe501580aa4052005c05500153e1e02a8f86966701545994f9180aa3e426c3c0551b0d2cf602a8b3c9a6f015469b4ea780aa3a9a69cc0551a713a3602a8e8c9bf701546fd4e0780aa381a6fcc0551bf1004e02a801280230154008401580aa0052707c0551c1d34ce02a8d328d0f01543434d4380aa350a6c4c0551b11341602a8d0497cb01545f24b6580aa2d9255cc055157112d602a84b495e30154578404780aa011a55bc055156d019e02a8066954f01545534a9580aa2a5255ac0551569234e1ae835702ae234a565c4bf09822b2a86ac5f10d72434e20a85e2a1a301546348011002a004c02085e2989b0c8c62650cf8cce18e2866c0550a6214b403350cb817e432609a84d4a18f0c7c862c0bf2155041e3d381070f652a7e2bb8a9ea1870c8c72450c18b12162c44850bf80aa3e1c3a690bd84ae0b7275dc055002a3aea685c0550aaa155c68550bb80aa34cc34550b980aa06c47ba85bd08f6404a85bc30d0e2d42d61c68a54a16713ac6f650b18e160baa857c9c90382289a856c38d05d100b6186802d0e2d405e02a9016a1573e3416d90a984aa429e09d8380a14b096412b82dea1473b2c850c02f17d1427e28f8c4aa13b17d421a509b80aa2a5431b4ebd80aa005475e4f4b80aa0c042f08f4b0bbd42660d882daa12f128c84ac51b1626144c849c12f206d42464e4850313a5423e277908d81420392845c3a706ae09f43ba4d8b82be362a844c7110bc236c4792c28103b9241614a8f2313460cb41de83610246260c4a389050aea070479289eb056a400c16b89ff033207bc3f087df16ce2bf41198af90b3e172c17386550cae0f243d38ecf8e0e3b3a792c57517e60ef40918e1306c6200c4428acd0b961724249869b1c0a3c94543508798ae1bfa465c69711962e02842c52d0a31420e1c68762a0ff288c839c72714411d26529872714a91c8e02a8ffb20ea41fc31f866d0e922a5433a812f02721c8c15a907306ba0b74183822b033223bc50b8a1f0e061ea2391c7231ff641d44ee507f80aa1c8c7fd874d06fa0ddc69989d920fe277a840c63b0c6a09f4116507f8a0614144f48bb1131d41de282898e909701540098011002a210a391c0551ff641d483b837d1a6627c450a8723109541ee31a907b0c71210618688568e4701547fd9075066638a483b837d02761d247c3846f142a34cc4f8907d143a1c8c3b9877109521b244b4855b1c3d1c8e02a836106661c8c31d863504fa41e436386c1002628641d689c71c5a2b144d7472380aa0d8419987110b2a164c2c68841143241e431c82830d8e00441d6815b02ae271c0568e2d05a21c8c4d7507d80aa1ac46fc86390ee241ee2ca907984f608b283bc0551ff641d46c38a150a7227c42818a1f0e3e0cb472f507580aa14cc29a8f871b0d3fee02a8ffb0e9541ce02a83771b0e1d3c838c13905b141be02a83ff14ce16e42de894508fa095c033506d893e0f7422b4b038bf22c0a835c0e1060906960d28dfca0d3006407350678d9a1dd281bc155206d41960af8ef2a0c704441ae4ef382ae14526e5c1c10386067a090c36d05260ef2016c8a30f3a225c119889910122cb4395836705562ce45f48dcb1c260cfc19e84690242190c3d1802d02fa3bca830c6bd0edd417e14d86fca0bb) (q (ReplayFast.packedGroup 6 0x1cbc39689e4a46327b43988a4ea45f15842789037025a1d42913c76b0e9548965f381fb0a264894913522d8bea18349065175814647aa89ac5412312359c89a91ab238645d43af88bd100a166c886513589e2029c89a522797ce1464289922700fe020c1d88be70a2615845f38519084a13c405382f9007a48ae1ed8712a44f48a41d5855114be17d43069226a45337cc4f587311499489e91389eb149a27fc5228a5313aa26f450882ab165312f45945227a3560f946b38c3b0f960f6c03d47cb8e260aa43e58e2ea3ab289427b89f48f97166c3e5885f23aa22c45f4522584ea0a0c21786fd0c0e488e3b5877ea44328ec5268bf914a5487e6b3873aa43b2dac5284dd993fe140c517451789f22842223cdd914b508060318065070107ee0fd90650026145c22381fb04024194009916f068e044413a827b07f6019c90dc1a704b5486638c8daea42f0c345ab444783f641942238012a3cb37cc4e089cf134e0d9c8f2521585ea484e3c0871ea42328c4905c509134939067208f2ca3d3359c9058a3a888f111c28bc59523fd111e03f8201002e47a48b7420183f6111c100858b0b6a483c9088013022e057c28b8d07045618dc2f585fd0dad4846160827f044a065a907c3a70752004a100c44703f6006c1c183e508062f9c2398d2b08661094289815f2272004c1d383a103ae0804306860723ea1504906d1a7235647f4903875f117a20142cd8d67241729343208a528403057c00983a104ea0e9c5b991f5040148268818716a30b461452c51f58ea20d1c28c42019a5646ac2a08383234e470c8fa860b221646143af88bd16b61c5c2818307040206648fb8a24a30b28f45278a55230a275a8fad13923e92b4e52d8ad317b5481e4d98a33146a272c485920598ae338a42dca4110b628fa8fec9bf14b6291c5278a5513ae37640e0885915fa2a8a8e5c9f9138627d44fd89f713561a5402c51a7a34e472a77cc05713592f6e02b89be888f006c00b84470b4e100c5f380631df2144a223c1fb084a2f6c2da860123fa341c8ff801302be47fc009815b088d480e6dd872f13d548063af875d23661a5c8da51ff850609ec31b51fd8a26057c0098b7304f60adc0cb51fb8aa2297a5edc01b08062f9c0318bdaa3f347e44df8a5b147a291c4f68a4f14aa0a543498367193147e66dd91cba396296a8fbc5410b3e216458c875f2375470e8e18a58a3eb323430751f390b2217c58c889f0ebe1c5c52c51f18b361f2c43082ab0f3a27244d390f713192f6e5ed91ef82be055c28b4bdb802e2f6a8f6c3ad0756004a8f5c12b0235465e0d1819683f7465c0fd8081002e3e5c8f4c11b025613525fdca3b14a62fec52651e7948626ec4f48a4b14ae1cc48f2c2950d26190c6a351e38afa17228f0c9fb097a28328efc9f90afa27da8eeca5714a629344de89d5148a476e34991d98afa2cfa8ebd0af1361465e8cb85b50b163c3c8ca91d2a3ab276c25e89d8a3a7297c8e8c42509d9473e52d8a4d199629128e3ce77145d465e0fd80830102006c00b840317ce018c08d91970769464e8c989f4a32f155428b41fb83f6181c8cb91c70a9e47128e6ca4b1472375452b51cb8e4e1cb452651c98b222c9a8e3d1971b26471626a80bf1251470e5258a391486295c4858b931bad2b4e5698dd8a38346fc6d44eb79d6e292a8dfca350d4228ca8cbc1fb0c0e461c8cb51bd94b246ee8ba8a009df7284427e8a2e8b470a8464641fb858207ec77d8f97068e04441a9860d07f6168c03350f5865643d28dcc32b05ad168e61a85a2a36f296c5088543145d46668cc8a06a36b289c2a18a08a3672954506854314553bee8c38efaa363040c27d51a99c8243da8d1ca551482332c5244efb83f63bec00d840317ce11cc21285f52352468a8d7c72d199546b65298a5b1422293451d8a2f0c82166c5c98984a357342451a857d146546a62a78519068e1d4427d808301020edc3c08e309f033e0450951a78e4e1ca452751a5a32227ea0fdd18703f5468e69586cf0955461e2c58b2683f73e5c1a9834703f6127c28884450222019c25187512346461c30751a38bf216442d181850bc9467e50785431459168e041919e83f7465c7cb83470ea204441a98efb01060f9469585130a82153c1fd80672312168c30781a104b607ec80c45a39ace15041c185f9233e066476287270ebe22f440285a32343298c51c4ec594623b1452c519f854a096a8cec7830e95466e5b58a26a32f2f9c8cb51998a8628928cbc513232b153c52f51938a3e28928c8ca0d231f13dc515518994a6296c5268f3f1475442e4fa8a0113f23cfc4fd50e9940e28345fd8a0a9df70b0456d855521d2462416080171f2e0d4c1a381110a261c4c22284a303161dbc306910a9a972f9c28944fb9df613ec6a5899089f713dc27d89969df7281477d89eea31b43dc3ce8860a1d3463422290e8a31b145c1a38750a31711b428951898f0a155428984a30edd461e0d18fb31f2e0fec1a981112032019c0fd825aa30b0c347f3518386f6019a8c0c5091fc92b5656a887aa2ff019c2268df8a2fb0ad431b86691b12418e80b9062a2f709fc1db517982aa029c0754b178dfe2c5c38b51778bfa2e228bac503146145ce1c98395150d1a8e0df86a30b9144ee009913aa2e30df433f874c80bf0ad402f516f9f2e341c28c5113a226) (ReplayFast.packedGroup 6 0x47c40fd84d10a6210cc21284ed235a47dc91085f5075e05bc92192390e26165c624819101ce2bfa91cc2bd057e01f2910c4ed2441298e8f487cb14c6166c42f88b10e723bea57ad1e915e948868f783aea3ef47c468380111a9547c604081571a0e146a8f7c3ad238305bc9218928a35b07ec075852f0a62020c03f82831a0e146c08d876f187617d42f887848f9728e452b8b6314a103ae0fd847917ce10945ec90330032218407587cb0a3540c62b08c8d81060ed23e5c7cb02be0ed41d8815f010615845dfc71305f213c23e5c76b026b3e1c3a640eb83f611e4219903317b210bc2128be70a3a0e0c1f2922901d640c40af87cb002a46542a786070bea46b48f481348f971504914851d070607ac303860d0bea47e48d587cb14a648845df8a448f9747a491487ca90b726d442d8a3283d715041c18c8d1476293452d8a57231215dc2f8860b148a26f466591cd03d647da646c27504fe0a0c28e83830bca04d46468d66a06307ec7decbe717b200646a5c8610a351f2e1c18135a3561ce445788a9100a2c64223859b238103ae914801910c20e0c28d815f0ed61db42a8855516e600548a6853f0bca09d40758139026a46ac37e80fb23d2297c30687cb13d628ec52989ff142212f48f84af596ce2cb439c922090c304bc0ab811a83f721841ff8d4b10c2169c8ff8af503f640c40af925d0c020fcc7de925aa063352c91c88609293405c16e486190c247bc8328af5129240c492e81fb07e201f42b08fbda4ba37ba430d1ef20ca2bd44a4903124ba352c0fd83e50ed61db42a88555150210945b98cf519aa1d2c43d85751cd20e0c7ab926d1122181c306801d109e194c2cd8861205a1e747de5031929247bc8328af51a9607ec04183a70742499c212900509aa42342788560929347bc8328af51a9607ec53d8ac3220e145403d887b00fa00f40208223068e1d447ab84f31292223c81886370b1a33545b5801d0c0e49b475d5031808200f4279807b00fa49c44988eba929307ec6a58af5158629ec03d807d20ca14541a387511eae010401e84f306a2441c1118061007e00ec289838307ca0e9467a8ff719aa15d4389862d0ede49cc430885f0f3a227c85b8891176e183438c8949109e39a40b790311f7949ce7b9859f0ca60664884801ca3df2bd46a581fb17ce47bc62f851324ce49bc3b684a9002a229403e92711d76140c73452718c0e17d436b526f8c720d4c28c526785062a0403d4af595ea0ffc6a58af50b4e47fc0fd92671b3a18040af8011002a48f492d52679a962bd491cc5a723fe07ec53d84250c023bcc6d0803d09e6496a6d0cda100212bd657a81fb1a96499c8329269247200446e78f96a4732bd40fd8d4b24ce419491c83f1247a36fa91cc1fb1a96499c8328af5152600540088b7300823d44589926d112248e41d7526d802a49ae0088930a4d3373c28a4af583f6352c933828315022bd403d521d9472296452b921d1485499e5f391ef21d224942898d9d095240cc032907a924b2f9c49250e98506384483d4d4b9a9643a42d3923322dd49968c2926398ae242a7aed185052a1a4c3218f5ca4c33694448525f95864904289525d8022128462f525b9122229427c88a6a4b3135405084f098eb0ae463a5257949a27545228ce31379495639e851f13f235f44fd525385be45d428c501f93c6407c4d452518daa332291dc4ef247613b2927c9e30d2e279a7efc9c51fbe26b2926ca2b144e28a44e49185136143a68748d4b0b4e33b41d8524b98ae306a922ca4f0c862952874d2451a96169c0fd90e907f245bc38980ab00f633b41d750e99a9618048745249914a224c27b88a6a1d347ec87452458102341c8f7524381f60bd4081513581060eba874cd4b0b4e07ec38985150a2602ac9204d4b9a9644d40fd916f0232490428983470ea20d4483283e52486491487483b6a48f1a843b252458a260e0c1d38a910aa200547ab8893111a21ec2bb86490b3621843ce87130b2e24c46858f8f0bde17dc7f2801d21ee3af2921c3a50e260f6c7d252419a0e0f6403e523f85660b6a91ec54f002a00446f7523b81c21064020523989aa2bfc81680b901cd48de05c807aa46b0c9438f522f884a0fc427880e100f548b634a8d28a457278451e89b3144a2664720ce411bc5489652686a114893f9e4f289e113d23f9c4f351f586520b6289acd4b22de055c6e7d17509a9352e9128be723ea44d491281fb0706373c91792351a9648ac9164fc38bee3f0a916c54107ca48b2915d22f057648ac2fa859719c948d60fd9225226a181c917523386a21c4a917cdcf17ce47bc1c183e5245e144c2a0919522760054008888d10f63cfc00e522f87ca352c2a0919500223aec30591cd23e70c5c75e4dcf97ce47bc21283e5074a2a447fb801500223d447ab88a5111a21ec58986492252373c42c8afd09f23aec30385f50c1a007475e8cd5230b07045515135a44a2f9c0fd851902320d44874d22b00f52fe68d38541221644d48d3910b230a2fe43af88bd100a43a427c8eeea39b469c8f984470ebe22f45ad8717239948969128be723de0ed45f38a91124b146400a8011124a100a8d6ca3b149a15dc8d652279ef61d42912c07f17ce14649128513244e020c212922e97f348cc3af88bd100a43a427c8a3914962fe45285233942613e452c5231a462))))) (q (q (q (ReplayFast.packedGroup 6 0x49c691491ab173e22bc4028b5b2342375c2cf8a4b0332436438b52338a2649a48e0c0811a0d1bd62cb81950026064435f87710dea0a126cfd239057a0afc448807b00f2499a610c9f90a0628a25cfd1f70e7a312c69441eb83d61a5c34a8a3e83d729043508a4881d703ac0f581fb87b632c20f5c1eb238230840fd847903d6181c07583e5084a100c29884d10a5e4334219842f0c1a17d41118d9f25361c442ca8b9f0a1e463680b835c973f18e4141927109522e7c03e4d9f87060e9c1d48d9502de367c66a80111cd23d447ab8ebd003a21ec07d86530aea166c8c68fe4984307ac61091c18b4e16d47874c2183f611e40f580eb0806134486685f5056a25240d38c2083d747041f981ea9f9309ec13a825a95030e8415d8fc883d703ac8e083b907e207aa1dcc3db07b218ec8ff8a8106a6146c0af83b883d707ec94f91c107ae03ac0f592a715720de491952a7a53a297a919c7830e9907ae07591c123e207ec21783db07ae0f641f281eb24651f2e51c8a4b0aee1f2a0f5c1eb074e155400a529fa3820fc48e083db07b203ac0fd929f15724a9c958c2230c754a9e94f80eb03f62ae430585f1085e47041eb83d907ca0de494a92b1254e297a958c38304f609d41d0825b03324ac451c8a59149626ec521904313a54ac68d591bb240e167c42c885f1632227c90a8057255b140c4d8529f81d647041ec83db253e48ce919851aa54712ac00a529f81d647041ec83d7085e4a540fd83db07ca057c0f591ff15021acc00a41eb82be469c8ca81eb00294a561d383a9002a155435e84aaa38307ec94a929f08f213440758425086643348e092ac991f28f452a8c8f14b5470629883a307424a8c8e052af876e47c60af91f09d033a0450352ad856a405c4a48249034e0d7408b811900f60eda955c547144d4aa67a8916b08a618e2953d2a3076e4a960ad815f09e54a8e1d184ed0a9e48f6009923ca543154494e8ab70edd4a7e0fd929501d614c41d4816f074a43342688479084a10cc94e89490492095415a81ad05b20d74198917901f536562aa86c71b294a762a884ec92930ad44a4529583f603ac5ec85b50bfa4a4494a529ba3fe088c31b863b08a61b5a94cc15b1ea1499652c8a4b1376290c528926513a54a5e4e7864313a14a5623c82b523de14fc949c78300154a4652f855123a14a3e285863509521b5a946cc1913b54a2e5ae90f6a50b142c3b68634a0630c4454d4d4b803211546a54bbf865a13ea075c0eb07fe40c407585b50b4e3c3c21291fb07622efc52f52838a7e3fc48f7521593f24854500524385ba0b5c18f80c2a42b242c4fb51ef827204ec16e503181d60ffc81851ad863a48fa89ec9db0192263a818c0eb0b6a169c78791d29f7b141c27c89929e430acc16e43b5863e48fa075c1fb01d63c840af850b21d20ed454083b9895200521dac0eb03f63c8428590e902be3ef48668d9f09a214c4286903107ca10cc1dc83b50a5e057c28e876d0aaa2454008884b1eae15cc43d801d0e562d8a1dcc15f1b3e181c89e8561077236fc91c80ad01a624a289ec15f0aaa46b41d74fbd88f22f64819801b1b3a0052790d03101d607ec219842f1f7a14c4268852f219a0fc4790913d076247bc8e092431cfe0ed48ff90e900f64854941524385060ed26cfc221002616546cf513d8a5e181c1d8913d23df3bac0ad815700f20afc0564f2183f603ac7de83f109a210bc2199031084a0f9479090cd0a5e14c48f792430c1a4a1414183af02ae146c944cdc30c5a4a1e6598078a50b43342988e7f0ede1c64942891100f14a160b783af020647fc874807b01d24a0e388850f0159490e29787850ede0a0c9215281996649fe6e18078a3df14741d683ab23de17d494086c723da49fa940cd951cfe49fe7ab80111096335400e887b24fb1cac93dc57516c53c860fd80eb085e10cc8188479084a14741f286b11502100c29884d10a5e3654358861b235a3c84921c3af207e49ea790c60b0be20e0c8ff85730e22165403d8911060e3c8445787f324861c1c39589c113c627a454d89a88fe727ac4ea8a4514ae1fcc4de52438e7a0d8416e819923ee167c42f889f0e2e2ce44f451f796722782790c80116b61c5c4f489bb14863c844e951ad875a0eac8f6816f002239a475d92431f7540c607581fb084a47440af850b0a9e43a47a884f081d746b48fb815f206249f40fd91ad01d614bc21284f124fe48541d8527f8c0e49f68fb8541235a07ec075852f245214741c183e524fa47a48c48739115e22a44028b190ebe111a93ed1f702be07ec075842f0a5e46b489ec3b50efe0a0c89e51f7a3ee46b48f883b4a4f7054493cc0fb125147de0fd80eb085e10948d684ed0a5e14741f291f70c0e0ec4939c78116d947de914827504fe0a0c3bf86fd23ee298a910c4f3206e146a8d6c1fb01d614bc91490cd0a3a0f948d6815f0ed61db42aa842516e610bc8fb922124e600540088f57002621ec3038b63003949ce8fb827b04ea0eac37e83f107ca18342fa92730b2e062c12d836124ea49de4f589d5148a294c71689bca4eb47a4914873915ea22bc40b88050b3627844e58a3711f626ca939c71319660adc03d52218aaa15443b6876b02be4884936cd0b24cf005492dc01324d5488613a86fd14c547de2b985e5235546b60fd91ad00320f646a551ad81d6) (q (ReplayFast.packedGroup 6 0x297c2ab81a1219a1c4c285859524d6089e3648e108343174c4908425085e365494e929f0aae297c1fd84d5017a019c49490051262165411381a100264bd60e48196817b02f4494529f81fe174c49085f925ea3ecc1fd842525b2134486684ed253e4bea96cc51308a6135493492d900fe1b5a97dc1ad05b60ca449452f98d92087431b52f7822a01e293ec9e91472295c521927d14a14bd607f80eb224924862e980ff0c1e10947328920a5e34bc46b049218c1e16349198cb312414bc62c68d971e6a155c3b38cf50c6e09e46644e658b1a365c27687ef0aa63d4489986370bca08746774d558b1a365c5ec840317ce019431d8ee5044e4202531c7750dea144a2e9c0ff24520f942e98e6525e2147422384250bf246ac0f58a6315ea22ec6aa52f1a1b24bc2979c1ad05ad37564e58b6b13a12e4e5c98dd4a5e3100c5f380630bf2144c977c519257330ec6ed519b8a82442c8c491bd2572140c512919b1455399691483e51cca1474212929d0bf246ac5314e659cca4a4295ac59b2325174e07f80eb07ca109495a85d321b2147491487cb088e183c91992f109da13c46f7854101c2035497752f1a452298c4908573196548ce15b8adca1b348cc6cfd16f239a135237ac4a31a0d174e30783e517b2100c5f3806300ca144c28c92df1dca15046ed903719e2005c2e981b5237a367c86c86f4a5df380c37a52b581fe1094219860f245203ac1f2929d2522399428e853109a2298c2b9871325121b3436592b51a0e146c81b8cf1029a49e2944c7850ee13996919916f09aa155c8ba4925870e38643978e65068103fe07f8425124a4adc6118ccf0ea21bac94492ed87f63e1a975c0b512514ba61c689c0a5134adc2018be700c6019428985191dca4a22972c0df12514b8e27880a11bdd4b5e2ca82270c6d4a2631a86391bb6029c2ca822d09e2020c2b04925924a03fc96b8bd909a24334305842f25c64b9494492e700f2045428d815d057202b2973c595044218ea972c77f25c94b8e3bf92e50d6a435c3598013111e225442788431122224c971920306ce0c5c1c38e82a5cb1bf4123824f04a218dc38882dca5af182c96b52dba5be13528a7c10b022a453c03352d781fe4b5c96d92891dc94b6e96b80ff085e249496d83fb25ce135296dc07f080601942d152d7a5b603fc2f892d70d221ad486b86b300263af466a8ebb1fee21ec18b81c1162d4b5e07f892525ae0fec26a92e524d14b5e2018be700c6146431a8cf10b2a4b5a96dc0ff084a03ac96d82b325c24712973d2d925cb150497252e38d6a435c89d8ebd10964b8c75d52e5818202e40338e7f111e213c421889125c7480c72a52e189e21c4c070859500794b7e28991cd0a314b6e2018be700c60194289851902b2376c678903721ae18e46778304924b03fc49286b117b2433426892db122a142c388863904924b7612582dca5b703ac46652d98a2a49a436880a3229f39fc03c4925924a182c07580ff0be21ac43b892d90e220aa46de863717ce064c26a80a5110e213c4218891113a0c348a752d981d603fc46685570c16109494e87130b2a471496bc40317ce01941008519036a4b568ba82dca5a7221c4278843112222748a7c3851535249615980eb01fe23342ab86b1084a4a7454987130b2a4b4c49284d5205a02e46db914e924b2f9c49286390a3209e481b8304a5a7018c20192d181821352967ca0b14524aec5be52cb85fe0bf401e81d51ea148461cb89c281ff03fc95b92c32422100c5f3851900c6376c2f88c3aa18f431c908d16f1cd647360ac9174a18f4adc2018be700c6146481b84f114bd174e38985d3060942ae855830705bd42ae91892ce9d8b315c3b24d9f93d228e45258a5713a6192469f8b931b991bd68e68717258a22645b38dd481ff3b142a086f5246203ac1f28433084a10bc2f8860b1b3e484486392d125724b2c38b902d017e0c1c855891101fe0adc01e52d1888e147496850c787ca1504908923117b2100c5f392d100c6146495c92cb1bb640dc38b80a3060e03fa6cfc54107ca4b4c96a92d71dbe4b646cf90c720594b5e96b92bca5b33b7c6cf89111b7e36dc181818505b613440608ddb22dd3b7e2a7855309e225047a88edf1bdd4b5e9188307259f473438b8899112e2d9c58c875b237e4b3c95d52d587ca2b4e5698a58a5a72f642018be70a32018c032903702b213c42b080830952168a968ca59205a46ea908d2d124222962968d23125724b2c7018716a59f1a846eb8a44a59b28b44d0850513f94b2e44c889716ce2c649638dd50ebd4b261cb89d2a58b27ac1cb89d49bab4b141cb8dd4829f040c488814f01fd111e51e8a4f14b6111c5418c4aa58f27ac5228a4d13aa1a842594dd59baa2782962d2c5139537566ea89e4a58b273c7008dcca587144c9198be6a4e30e1c4f04ec58dea0f947d985f10c164b0c3f991d11d8a4af4962902d017e1474938929f8e224a7a961cfb3084a13b46cf92c324654b169188e032412227c44b8acd163208cc80f8de5070e46d47ef8b7d121628a2961d0c712514b061c389eaa57f1a8446352bd93d20e1c8e152bb870e279295cc9e913a60e5c8e152b78a5e2f6237ac425253a03ac37a52b58aaa155c93652b38022046a37ac5f1119a155c2aa86f50e264a7e65982b712411fce4f58a57137a275418883850fe5) (ReplayFast.packedGroup 6 0x88c10f8891109e2234443801d23b62272236c2b508da2f9c80b85b506ae2d244a481190da2088c10f9240803f3c3c99492b7003e1d441bf8f8708da02f43a587190c1a1c4c96f933522cd49d69389206a4d713dc5044f0f803e17d400f86071e1d371e0418dc6a45701ec03e807915a93c3e0498781003e183499483e516da4cc4935851d263e3c3c8d592749e1f18343c08b6d26624c7c1f28f0f268e48aa98fca451476294c4de89d524f71a5c02c522ba66249ec787d3312406379445d8b2d0f022ec4787857324562d8c98f527ba36a46cc93d92d996d62782935d26b09aa4b649a053478a82474296cd26b07f6135406080670172109404992d9268e370c97153479b7e372473f5331a662296a95cce65203949ae00f93290bea181c2018063084a2f9c5ec80930a26146493592b894bb28f452d8a4714aa280451885751b7629729a2c9ed148e29544df8e2d13ad4d0e62c82eea6834b7c8b78d07267f02048ba5333939e28fc71689b6a66327b45238a55137e3df44eb4f0f9966370c9984093803e3c3c2fa80929e1f007c3bb8d390e961d345ec8ab904aa169c787532d945e3656508890589fe268a049d32901d6007c99686070c1a024c4f58a3b145e291452989bd1b2a134499b89d51a4e0e141848801103224126cad0d909aa370c05c8894812718341f293331b2a1474268933724f6290451989b5139a194c049527ba4f626e44e8933d9a4e4cee7888b38a4f71cac93d933993663df44e5533785660c8491f8713266b062c487533393c226a44f189e7207215d42cd8b67110230dc34886930ee2279438c8dc31222210a6cac60d085e109486c84d51b2a370c05c8e65109e01ec03c8887003a2cec7be8ff6a663213c421801d113a221c7be8894a65b007c9948bd908062f9c996532f93be276427b89daa65b080403180bd00ca1c4c96f82dd031623ba995c8810dbd4ca6300801e834306844fb52cba596284297eca530a3e28aa0d0c1a114894a4e16e82d7065a030a05ec5191dca33c200fc0bd003e17f497e9292a08b411459c532793d24a0e59c8bb9118d007e00f928301794c9634b88c6a50716d41ff8a5f08f24a0a98dd31b13b14c8e38b8f3b862e3cea693c1c11a4d4b4e15c92d2a6431cf439c8d290c864c7e59c89e69e773cec4d6531d912e228c58c879d118e26a44f389c1071a392a00fc0bd25fa007c3a585fd0f054c6e27c89da803f02f42fe801ea617495c62b92c6a607338c62b84b2a57f289c95f89dea5770acc724895ca4a727dc2818a269dbf1d7c95d86a12621007e985801f25fa02f476f9252a5ff190c36f529fa06e1452929d3030bd618141ff9315245216d48e885410a9e4bfc6f28d07060e22f445d925318aa2cb494f52c993d24b24932531594aa29645278a47137e476c4eb4edf803e4bf405e80eb262a10941ff85eb0c0a474476f830725ff15048de81eb25fe479e8f38a50a633279460889e2a62f029c01e5315a60602f28f3d1e713d20d9c52b4e8f9d1e27b2989c9eb13be147c4ec5311870e278a985c01f26154c3e8cf8a58a61b27b452d924517d13a467488a00a61702046838ee4a6130c5c5ab528d918e27ac94689de803f02f42fe801e91c7114c47153079b8601ea970c2b3063a0b5a00fd2e1017a169c38982b705724a0403e807b003d4b8605e82b3084a0ffc9708a5ea60b145428c85551a0d4c0e1ff8a5e9c8f264472389aa8f131e244da53018022043c409d2f900cd007e75d801310963d5c7fb801d003e204c01652fd817a0ffc94852d3860e0aa415b92d2a5e3276c4e283851fbd4bb65148aa3144d4bae030810f00f608b2973c9e91376290c5288f7d13a54b2e502851f13dd4a7e91483610c0a477492a924ca4fb0e144e850c7870a270a6aac31d2595075e15589d281ff33240eb891c817b02f495b80ff1dca0204683844d19873e1c3a8492181963ad207fc921017a4adc07f8cc3084a355497687509ccb028401e4d55a56e2f9c28991fb24d5330e49080bd256e03ac6cb8d5524d2109473292f10ac1323e198890e924302f495b92c3084a431a2e9c9cb139e3cfc4e841a18a3e289a0acc63504fa18ea05ec5d301fe24842fc8425253e06849358c8f010201fc2a9815d02b21b5c05e8dbf24fa1c446618928a4fb4a3c97584d4817b0fec2ca8e7f251e019c05e84d4991f03fc2e989210bf2109494f81a124d6323c6e485610106114c31a86390e221654673822d04960b7426892de991f03fc2e989210bf24a7c0d08c8f243948be89d869713a234fc4f3513b93c634fc4e64c8f8bf2153c56a842524d60fec2a083e522761354866850b0a1a08749738e110c7601ec91786910ae61c4405680d522061c5c97f889916ce323a89dc54f24fa44ec97e4ad580222b5297fd20316d144ee05c81ad15aa01ec15b92fe95ab3d5c66a801315aa44ea97fc21d25ea01ea97ec0c100cd49f62ca92e2a4d72f642018be700c6019428c8ee5206e376c00b84f11b92158431c8083045906862e989210bf203fc212929d253e155c2178d9507ca297c93e81a10e224bf4866850b25f24b9c93552fd87ca03fc2e989210bf24a7c212842f1b2a4a7452f927d03421c441fd855709aa02f4052806725f24bee0098930a4fb155c685927d0d92147496b84d5017222420d0c5d3253e10942178d95253a))) (q (ReplayFast.packedGroup 6 0xad412493668f9729145268bf513a911b610d92a28127010401e84f2803f11b40fd850d0a16150423c80eb07ca1f2c04985510a9e154c00f84250c0218342fa84f120663d4436b8bbf24621c4c1598135059a48c409a91ab03d649d442d9365117a201462a859b0dfe19044db81c1139d2efe5df8aa515712efe29f813b16910b3652389bf149e275c4f6918515a2349a09ac9b9148227440e091a2803f024c2a881fb0a1a03ac86683f1003e3dfc1f782c31f49024e23681fb08f20b3404987770269024e23681fb08f2024c29f8061027204ec790860d177e36b2049c2cd03f64334075850d1bb60fc40494ddb856a3dfa166c7cb08da07ec286847901d63cfc55c85350a5e376c6e3801b07b610cc30685f5251e2bbc1188f95054a002c7c387190e26096c16691b0a0bf49d48e584f726913cfe3e5846d03f6150423c80eb1e42371c79f8403206618342fa8dc9251e47f279fc1fb219a0fc46edc1fb0a1a03ac6ed4f218c0211b26edc01f07de3dfc1618dbe8f97181c236cf211bb6154423687cb14ba0f941f98f3d8a82442c79f8f3d14b13cfe2a08503237628945158f3f14512fe613e93608f973c8482f80eb03f614343e58ab908da376c9b68aa514ba0f6c9b185f10c162fe45258a59148628e44dd86a100b233b44e94bf9a46215048dd91ab07ca2fe476f88bd100a2d6c2cf871703320c1c18692bb134e39544e04aa586f22a9282fc1fb0f962ae423685550aae1de421780150d7e417a3e5ca5d1e4211b40fd85410a3a0f948558a5f0aa2469c1f9910b23d21f2c8c484470e7222a458c85031d421d6a855c1fb08f2297429f813b02720184790846d003614342a0851d01d60f946ed855126c6111c2f8860b036a2d248554f2188da0f6c0fd850b02b24db46edca5f14bb0fc423643ef8582087c1af41fb88da00641ec83db07de07ec28943ef8ea21464772871306963dea0fdc46d07b20f6c9ad83ef003600640fd8a5d260a155c2a892df1bb63dec030812907e610cc1f8860d036a3c848bc9350972748a492a8a2924524c846be8d6294bb07ec913854108da0f641ed935b07de0f9486c83f30c1a17d452e9273245248349858b93265547f600d91fd0bea077c34e536d8a9e154c00a535f89521b529a8c0fb09f54b564ff92bd9d3e28ba0fdc1fb08d94ad64e4851f138544368868a28a3fb0f6c1eb801b07ca3f0c95a860123f94ad68d383e5265622f445d880518aa2cb492b83f323d246ac95a8c3ca44f181c1f7519b8eb61a849ae43ef88da0f641f7851295a73dec96a43ef88da0f6400c83ef15a61464772922695a72b4c9af846ca32b0e144f04ad388da0f641f783db26b63b942a080eb07ca0fcc95e83f12216465400a8ad30bf244748cd4ad3a4522b4c79e850313be39544d852bd88da0fbc1ec83db26b60fcc28c80191bb601847728f7b25be150400d83e50be2182c9a881b5215742ac95e535193da296c1b39350a6d728b49b4c51f20893b7e76f875a9e7b292c51c8a510c823cf29afc55126bd0fbe23683d90a32044477283f107de465400a80eb00ce086c15a9367a02e0d5a79eca4b1472294479e8dcca6cb1d7c9ae8c3121694d8e1f9846ca6c309e42f2535f87e2297a8edc21b23b6096a535c30d14d54d765d989cea6b73b94471815900294d663bd8d16a39f469c8e7535786aa18ea67bc7110a2233da6acc2c11ab133a667480668b4f0b042d3535585421bf29a9c9b50d4226da9a8ca3d149e46fc52d534f897a38e2995c1eb0eb54bf60c88712a523292c52b91bf147149861c689cea4a31cb45b4524985861c4a5e9cbd30b3d35a661886951ad1490610f8196a40f0b048de4cb78e52190c65b8d7ca3b707dc14251bd80f601f403c9250a16b42d44e84fbb871a27326b1d2fd13f516d643786188b4f08ac1af446d803e03ac15a846d0b4e11e426890cd202e358c4a445a78b6a17d423684d5003e03ac2d34f0f93960e3490345a78182169c15a83fb202e019c1ab8713043e088c2cb45d3880225222dac01f08da03ac81684d5018202e41fd82b5202e019c1ab821f11223eec449446d803e03ac236847917b2405c2f586010bfa2d2408c85b488db007c075846d18be29d41f28f0f0806109403185d30c0e18342fa91bd24564a7492451bd9a56476c1b08af5a35647a457a859b10be2d9c4588881237a26f45228a53149a1a4c61b51db856a0d5c0c39292a37b487c600874102ea443628f89f895eb46ac8f48a33147628dc4d98a3523261ca4349829515ea4caa2e9c01f01d611b462f85d3239249826aad10d13e9174e787801f14ea03ac2368c5f056a0f942e9860b24c234ac94891a714be144c77285410a9e004c112835706c22b4c5fc8d55237a46fe6eb8a83180146f652b89bd148a1a848ed4d559842292a5fcca39136646fc8ed45d39e1e007c53a842501d611b462f82b507ca183c9a78d2b23d24a9c8d386cf14be144c28c8ee50a82153c8c48ad5044a07241428357050e46f46aa836103d6174c9208bf8a69f224401e807b00fa01e49158b1324b54d365258057136d4d2e4ba87a4a69328244d68a0b208627129a3c9f7135627e482189c2a6530e344e952419a8e42d28edc31716d145fe358917e9e1f007c2d3c5a719611b5e31a81590dad16d62da82b50c0a0ff480b894906ae2d2408886d12486) (q (ReplayFast.packedGroup 6 0x22fc44288bb165a200452b897f1286240490189bb03820a4482b85c90b9a03142bf840509e2283c20480cd01963ad43c58787051620e4795900b0dbe1b942348042813318141cd80990bfa21348ee4e9981a600f272eca5f14e624a2580c2b30b7e0b6c2c4858b2571213698a8897163207ac463439b8c0a29b44f58099240617f44d491dd13c6279c34b8899113e225c596886f159a2c643ae875b262a278c34b895b263227940df857d0c86306c3cc86171b2235f41e8845f1099026653692030bfa16c4302839b01321c5c7018a731602330684889c2960316c45398717062219be95689aa88cb16cc3379012866f02ec16f4099a4060cdc44b8b19013229145298e5d13a9026644b8b19013248bc24a875908ca274434b89cc88cb1a4444b8233163222644048b2d05563a64232863f1f2219c461e811f254e2c0434b869f136a27dc1888527073e393a580c9b920622902232c2ab112e08cc44c880916b6161c6bd85bf0c6e18d466081b30356082c673844d06c20d0c03d8067020a0ae405b80ad05b203141838e3a8133225c58c889f159a221444c8b2d09661d743ad89a7123623644ab89d1139a0e641488581013235cc61e86dd090e0dac2328e34813327344e8895711b2246c2c3863f0cb235ec2df81b30356420444e844d0132019c08f87a71ec21e3c264c57f0b8d0e6e4f589e313ce26a44e090830d2e2cfc38b870b113e225c5668b1904662c0219bc1eb2616301c19b87171c0629cc1cd88bb165a47646b98c3d252e273c4e689c30afa132419c529785560c444da89b71356132447b51d9a52e0c444dc8643136d0e6e0f5932b26a212cc1cc839b139e246c4ab89d1139a4a5c4e18d7d0a0601726bec4870922220c62a8c1a866f07ac44c889f112e2cb4437888516324cac9a884b3139e246c46c895713a2273494b857d1afa121c19b4c0793c626a44f291d913812c0648f895b13c626a44e08697167e0704603839f0eb615fc17585cd09ce124458053158b0e33b2953c0c1254d499655088909983202c45e833d0eba082c660416982d21e9219bc36906d60cdc2308e34a3bb1c5c18382b319da16242c585a92572459a841c9a9062227022d8c5b101d529b622d85b314da19bc7c88111056a405c8f78d8f06b91d266b287490e4e29144ea8697210535963af875b216a1a5c7dd4a6d88b6169467685fd08b616c42d2860514da4c9c9324a6d856a469c31f93610d1611c423e91dd262a07ac289854126ca2da445d8d6514d94d8615a91a700ca445c1b9824d060e0d5c1c193150e2e2c6c9a8c1eb0eb94ca623e8512a64f4ca452c5321a19a145292ed25d158546c68d88a90a60b15548304f2186a2113c28d445b8bfa116c790919ca3e746748f98ab8a5770e8c1d08012a3e709546ed4e1d85820d7c14281170025066e161819a9bbf29d40d98ab888b7331422d4d7b88aa0f8c31a84a70dad116e2fe91a708b6296452d82b51af616242c585a9111e377c44c8717060e46ec05c82da9bbf291c527857d248a2954596886f0f32377c28e844118bd35ee00f85bf0362339498a445ba34e17f40f58cb10ae635ec2a0932b117a22ec45f8c5510de22148f989011286290c5288a57149643042018ccb0c86026430b86190dba120c22d83d1088605f470e51f3a34e150499588bd16b616a415a81eb16d20c1c16d86050b12162c7328307203a0c3490480b31fe935ee15a81eb23e635ea5decbbd0eb947ce2d4858b0b120ad495d83072032019454b807d00f201ec30291f2a57707ac3028717112e2c643ae83832486489a953d0cd09b12a5e15a8119152e2b0a951c40f07c54a3e73284d69af7294452b8a4b2182490c56183830a3a35ec3ae52758a2a144c088844900cd495e28e84410a25489e91390c0a48704645618f7f06b2146c866813b08de14fa913c58b0b121c442b9842f110e00fc4278305167e3fd2906d0cd09a51036206807ca3fb2cb46be4ebb80223aea808c2bb202130b635a8c2ca3b7114c3598634a3a70ad400b8119158602e454b852d03662522748d1371d21472e7bf90cca363113c03e51a3889e005281dc0652075417e8f792429d2310bc27a4aad9cf228b254bc51b08de405c52ecb4906ba09ec11744ab8f1e1fb2217c5890b1600f2201ca431836292a00fc0eb0bea007a0fdc015022e146a00fc1fb234614bc00f91d28533271427c89c281d7007c07591a305322ab48d18299003e29740fd847926c6100c8e8860d0c0e2f9c28d85351572006c00c903301d60f9421790370236020403f86d7054a08c47c38b3b0e26096c154819908da48c48d5859f10b22bf43e6924d20be3a42236d275147910be00f8a5d03f611e49b1829923a2468c5f3851b0a6a2ae4219903306f2045c672874d02de45e438c810109f50a6652e8425254e29749b18be703f6007c8d18535084a0a649108a5e853329749b18be703f611e4201801f2346146c55c842f2066109407583792562045c236860f0d9e12ac00a829923b511b652e936317ce07ec23c8403003e468c28d811715720de4217842501d61d34375846d152d468e52e9363003e3eca8c4c3871d1d442e4f289ed13c62fd44e050aba64e2962594c9f3136228a459489c89e7f405c15a92929e432ae41bc8ddb8f063a9a3e5ca5b24ae315c3e54bbf935607044e1485b9292) (ReplayFast.packedGroup 6 0x676281819c827f199c281813f04db1cbc7af413f8a06067444b8b19169604fa0cec383070e277c15a8a751b0a2ae209fc503113e2b340df85751ae2225c1198b190eba067434889c914be150426e8791027e392a02ec05d24a5098e1368da904c609ac0f74a6189be1e3202ec05d0cdd0c6e32f836d1ae501762a0805d0e2e297c188831b1ca6140c737405d9aa6014402e831106362984737c54113e6270c4c885431d6129862a0850314c2394e4e48e4d132d23ae2c988ea9c9713b42778413081e038496b809280bb1dfc6ec805d1c8b257c214c50312d5017644c8b671d9a35dc44f8acd037e15d46b88b8b165a150470189f300ba10a427c84ed1409380e39385450a8e2a1c3c681458a4a0dbc39e405d91322d9c7668d770e4e227c56681bf0aea35c45c588a30f3a225c58c8b2d0a823254281878d00ba36a45a58691150e05141e183bf050e0d9c37e89df0c7e19ac61e851d220d06fe0df86ab0dfd376e1c192c1056a405c1ab8d5906b2088c0da86d105b92046451879d11322d9c4084d9188d2166a6bdc22300cd32a6451879d11322cb41b78ca90e7935de5968b670cba40842338c3c9ae300e401b85ca80bb15d444b8b19113e2b344ba875902961bfc2e3803700b9354e04c8d549a6b2ae48834c6d889a11fa585c28f16150176248805c80a302648d58051146a30849a6889916ce301c539899d0a1228a2603c3e518da03aa58bc78d016214940b5857091e7092465348b9992a23ca408c2411171067618b819c8fb7225c119889f159a07042e58d7105d906ee00381bb0816172a26fc3eb0cba166a0cec1c10b960bb42738149180d0146396809900a226d451984df1022067452287db1ca523465ad80569023226402b419d91ea24dc4b98b67165a2a7c6eb8c4b180206741f28467024e204445e8b5b0e2e133418d89f714e6266a408c7a30e5a1d6c3af83911f81137e51984e51132137c52292530a5e330487e47db87063eec98882b306ee408c577811902222d9453a8ab90a5e092482f44e58a821c5c188831b139a266c72691b489bf23d449b897316ce2cb44378a9f1bae312c600824308ce049c02987a3106a05fc57092ab1f8105fe2468fb880a31cb404c91ab0d4234d402888d512a605fc3ad8b69199622f40db8c5516b6306c1b889bd061a0c644d3898b12f213921b8c72d0eb622ec4378b2d117a20146488a9f1bae300457084670486049c2458e451f7105fe4a989170a820dc40bf830d0632269c4c584df1c9a1396991852f2059137e44f8acd182206dc4bc89ad0a8626c20bfc6a10e5a1c5c58b8899113e225c5668b191836242c5fa8491071e052c03887b30fb620a40e383d302fe207a1b8c5410d4226f453688651836101426f84ed135901468d5831700a10cd65b38b2d012d0146350872d0e2e2c5c5b48899113e225c45181c1166e2b3458c879d18360cd4399805100960124045804d011a255c0f983c50566231c0cc836106e20b5c408831f12d6142446840519216052c248886f037607040df80370d421cb46c887b30fd620a446383d300a2207a19ac717112e2c64485889f159a306c44c86a1162e06ec0e081bf0e5a2da42a0833514da260a19ac14b092221bc59680370e5a36443d987eb10520f4c40f833500a3001402882131cdd0f4e24884e507a6102a19ac333066a30049604005905e1fac0024d35813226cc350872d23560c5c38b8b69113e2b3463b919899831bbc158c01f09a5001615880050886185c30f864d1ef131de5b48a9b0b8d2c6e3508b1a980f140c3c84b1b90ca22ec6bb8c1a953710146a94a6d90de2cb4625925715c10ce645d833923f92486070840f00812136032911688b70c5c18c898a866f278c35089e4813302642d883370b0e19b422d857f8b6616fa19bc605066d0dee05c84d8866f0cdc2fe8a5506f615fc16645b38b66248219bc5b101320cdc33685870b7e17f4426492183662ae476c484d8cda47ca2d9c2550cda161c0d58f87089a420219bc3370aff0acc2bf85a50e2515fe2fe80991bb63e1c299919c8727231c4ec43378bfa0dec19b860525910cde30285fd06f602642d88393166616cc341837f254e0cdc0f58c070e2e2c6c2bf4337860e0cdc701457f83d612cc660439383d615fc3a88361263a0e4c204838711861e7485b869993a2392c4d3457f8a663e1c6ed446593ce12cc4e84409918e442a1bdc5fd0132116c599837b1bb50e6e43988be8727407c62b910a813318141c9809914da17f498a89bf14b627b43958a55148e293c92283958d260a2a1c9c60514da02644f689d7055617f452c8a5b14aa291c4a58909130e26fc1888717153622641ca8393165a0e6c34c87af1e5628c21cdca4703820c444f682ab0e2e225c11982eb113e2b3454d8393072a24244c38d5d0b9a101463b89211425026630280988197146c0978f90813329b404c89e914ae17f452889bb0812230c3ce80cb060e0d9c69a40cb8812230c3ce80cb013217f453689e9056626ec1cd858714a216c42328d7b160206cc0d590811122113403380b7021e0b64056836101a6268414a8387062a0ef2204c0990bfa29b44f48a43264a29421cdc6050bfa026452b8a6d240627a44dd8a511496190c521869705170d9c89540cb8c0a02644e98a430bfa294434b8a6d13d212cc45e8c551aba)))) (q (q (ReplayFast.packedGroup 6 0xd061a0801f1e36014452184df14961a8439689bb0a52332c3ad81c1117a274c62a8403080a27f45168a5f0a0a29f44d0454990723af2294c541013201444fe8a4309be292c3508a391376016455689d289bf0d0400f8e6f1cee01444fe809914860d0426f801f1cde26ec29489e91bc622f47c38cc30e9a20045168ab90dd6349c73f89d30a92152e28289a08a930acc18f82d905ae02cc12492648a5301441a0801f1cde3e1c661874d15721bac1118e7f15423ac226fc01f1e3628e44fe8541261e007c1588a2d0a8e15142a189bb12fe250c26f89e90a52392c4e945298e5e15d40e08d2700b20aac3ff88030d56207c56687b3097e2e0c414840a89bf34d41bc8223033622446ac82c11cfe1ec41ae81171f990d0602880991472295c1a0837087d7292c393930f09a614746258b2d16350dc60c085411496290c350872714da2c6c8cf41819486292c350872712fe24041b8875b18ae100a002c9fd000a26ea007c6490e4e15d4671886516ce2cb40158dd709be312c1f48529001d001604c8a3914ae292c3248a430d4241344f480991472295c2a08333000a39e45074005948628e452586a100b2295c02e87270aea25fc4a189010a92152c25e8005071e2a1c3f583eb042616040c088f710c90fae324861921c221c41b7880514c100165218a4b0d42295c3938a390aea25fc4a191c312160fac45e88bb18aa1fec4378c110d4616040028a869cf3290c52586a114da13b4432840508051ec61d183a11d76114c35987b10c71392e27780e322d6392a703c1190586490c59a835f0aa608a40084c418b2a0b047034961950e02c40a185708b470b0c921434180a2295c04c801f1472290c4dd834114e6268451685a313d239042a0930f0562135c05c883d9b86024a2d1c757117204fc34886b30d6a016475d83a313a50d0602880991472168c52142159cf2274a0ddc7270aea06ec3558cd3037d06ee54387b3105206ea0cececd0cbe06720ddc7eb0c221e3408f8dff06d614fc45788a90a2a31544038105037608541a045a393fa295c4dd89610b464dac4f445a39376295c02e87270aea1b6c15a8a2d0a3e2a0c41e88b900ca113425c85a30d221acc35a875b1d7622ec08b8b2d1881168e3bf85a2907b147c393897f128624041c1875f117a22ec4608c55165a1e7c0df8c9500a61e3441e8ebd09021aa402c89d31ebf0e8c1d08eba9d7b2a1c05881670ae13ac60cd889092c3295c393801f0a82258422684b908fe147498782b10a36041474389e9070e0d9c59c928311521a44403863904160d02743cd2b023222424b0c54114ae01744fe801f0aea25fc4a18901145a4c3c28f85450a8e0ac45418ebd12c227a459c88af116a20043ce8d271e5a3a1a4b0ca570e4e22e475889609d7b017445e88bb18aa2cb40df8e029d6325fc4a189010d221aac543878d023e019c29f8e7f15862242541c65d09be0676541883e80bb3b34541831a80a3014402e866f033939de2978cc29cab4334883419d833a026402e801f14e62e8263bc22124350ac62c9845525450676028805d033a14bc33382b0833b014402e819d0cdf19ac6c484e5a19a4b420cec05100ba007c0ce875718ee13945398057112e2c643af838311723954248c49113bd1396393826d07a729cc73b419d80a201743ab85410cde014402e875707a629143938a27136a0c5c0ce89e326220d9c741419d80a201743ab83d3148a26d4272889716321c9c0ce83831f760aec75847578cd2113425c83fb0a5a11fa1e9c05100ba15041e9866f8cd6433499086d109a90f4e1e987270eae26f42ba8057113e19bc5668b6e87a7007c02e83d318ef26c42848a7313150f4e98483d300ad2046284894e892314244c743d3913e2b3400f857500a2017418b83d309221d6463b928c89230c5c451879d0eba20443488f2b0a8229cc75e851d09213cae045808d07853af628a8a7b17170dec26c914f23d5124644f8acd037e15d46b8889916ce2e2c8e38b2d1aee2ce470189de87a70c5c451879d00a20f4c045808d0786405c15a83830fb50f4e44f8acd037e15d46b8889700a206741c187590296171c24887b310520f4c3e682a91d63405c3ed466f8a8213b48db419d803e014402e875d0d2204fe80b82b509a643341118eb10c710176929805d00a204fc0ce866e9aa7004475e419d8cce007c737819d0e5e1bf44ec86671f0e330c15a872315721bac1118eb1219d0676737819d1aa53ac6287835c9aa7015c72a889713b22c643af8bb30706354c4e1419d80ae225c58c819c9cdf199c22684b90a6611fa0cec75f0cce06726edc44d097211fa6a9c2bb0fb636148c1413f8132355409f866e962f028c16e413f8aea017404c80510db6015c44c889f112e22845b38b2d159a2c643cf8b8b1ae206fc722813f13fe27cc393831b1aee2e543af8391150e1ebc41b8b16827f04fc37ec50304d904fe3bf8057062e2da409f869100ca19a422684b90b47168c37e82710c7104fe44c8b67112e2c643af813f1d9a376a45cd017056a1f6e1ac8357022235ea214caa1114904fe44f8acd037e15d46b8889916ce2e2c44b8b19172a1d7c6ed8b2d1aee22e202ec0511aa60174929866f062e1c5c09f854108520e0c1c3838d13b2270c15d8d851a6910a64f9854313de15d42a085090fb639ba09fc429027d) (q (ReplayFast.packedGroup 6 0x1429f8565089a41f20ddc60b207600141b890db0aca018c097813b03762dfc19845658de6182c023903b003e0014358917f0a7e16542c9844d0c72420c4668d4f1bd108b630580050aca08b2897cb3913bd08b681d8b170d6208b409c813b1b5a0c7c88b8637194e4b4c16e51178e2216540da91ee845b40ec58b86b122fe14fc1c087110b2a11340da863905ba08b4059807aa1b70ad48f7903b0d6214fc25c8d1726a9394e38b850314be0c342a88e528acb182c81d8371056a007c00291ef22fe16542c98564a1071dac86d851a9e33154404980d509dd159615a8e5d013337bc059811922ad001604c8a31000a15943c18a5908133c6411ec52f0e9e1d2c1bb8f8708f611c496f84d88133026411e8a3917420264002860f0652159411e8a390f06420c8b28408983f307c4854ab5952a14d455a874e9a9335242838503132d442e284850713e5442628a84ef014e3dea87ec2230335438629990e70e99424613c818d03c93cf62698a5e9a9b046403e4c0f8a661d2a419ca950ea11096515850313f5100e4ef850313b108f679e84251342001452885650132183c0f38d4d212208f418e87830e9e1d2c1bb8f8706fe11c460792df247d08f652586410e5a290c34b857513a64c9c185890b117a22ec45f88c3100a315443788850f3a166c2ce84031aba185c36e8463047a12143e9c19f1f7220cc3e950918a5e27f42828a2c9a9b00148488564981f292c396863f148615d40cc81ad0b3a019c42c84711632303c995442581320014307804506523cf45218a510d2e15d42b290911496190421290e106ee27a446388bd117e201462a88851a9943863c1874e884b001404c860f0aca42445258329148614bc2998ab913fa10947c381ad233e283c16b84bd055238e2848c78320e1363e0888d8f023d3cf62b280051e7a1e0c841ccb90e961d3c7c3847b1cb93cf62b280050f0641c4204852f09a613543a78377268110262b280050f0641c404c860f084a1024396826d0a122672204d071081234dc3a5874f1a760ddc7c38ae525dd102683881eb0a662ae47c381ad0e9a4b841269209112e2c649a884090706408a212c565000a1e0c83880990c1e0ca402290910a662ae429a9083035a0f942128be720323cf49105091a0e234dc3a5874f0aa634ec1bb8f8702de2b9496f8102a1070114194853315723e1c0d682d70e220ae415b8ff1081a103c54e5075856639344bc8e490a9e154c5b95071a0ea3fea82fc1ad00cd233e4678e548acb1594518800501324874905856514620264002921d0c1e0ca42818ee114013f0685290cc9dc340b405f8a731f824332756c51d205936a661990cc9aab28ac284899e92e72dac515465987f648320cbc22b032d15960028099243a183c6aa8565146e28cc51d86970e4e19645b4830706320c344cc89cb017e011475691a08cb31a5c5128a3b126625bc47891990cb21c5c85b8ba1060e41c44e546599132227c44b8b2d110a2c646278da9071e380c32c85231879159682f8a41148a289c2b289730e2e42dc28484fd060e27344cd9071141125ce39386531132225c5968b19063630f43ad8fb10ebe148c292869f0722393a2b2ca27148a23d449b89730a8246d42b290b71dc227322b2c6531132227c5968885063630f42b285230dba1a7c701505fa0be28bc8488717216e142427e830713aa420c4d15091a0be28bc2ba889916ce301c1e9505f96d628ac5b5905f0e2e142485b84fd060e267c4e8908397b641c605f80451d59417e5b5857511322d9c2848c0714e6267a6aac005013248749298d552026417c6ec50638b2a065a82fcb6b20b7140c5154133826204cc16c50219aa23fc280fc98f1672268a809c9fb16d627fa5edca0d16d62842002c60b0132001451e8a470aea29645ed889916ce301c51891bb0a1229cc4d2500ba05a482a7e0d0a501d53d862028b829d7b19a43d84371836a062c0c383709d63087c0d391089d0f0b049204e7985820d7273bc27b06b1341610d835697cb14bc5f28ccf0e962d94682812d22d939a600a8e689cdf362435a8e109c6b005c0614d5b98924922695cf7917ed300e3968d5a8f2325ac3c84125824a300a665c32913410016305800484d71bfc135875c80a319ac0284c579d0e146a619c373035a0ad416b43698cbe0da46b94b1b80fa1162556c59523b62ab40094b178036164c8974aad8d6a4b5a530c59308aa0f8c6198df892c3164c22a88ce91ef2ce44f148b385722c5a3d8c44d1a5514a6226813900cd137e452851f11250fae161924320b600421b8c11f089a18ea1a0c59308aa476c61681fa8377019c80b813905bd06068388066823f0ad4831806680a30dcc14f8223035a096a002c3410dde001433f867d15723e1c3a7400580a2026451c8a4314ae047c0c08541000a4c3c8e883ea823f01441b889e914ae02641a0863f1472290c3358d890cd2411c08f89bb09ca15044f48a570aea25fc4a1890113fa28b42a185450a8e2a0c0ce8e3503750dc60288a57013228e41b8805106821b6c3358d8909ca02645218a391376295c26f811f0e4e18fc2ba897f128624044fe8a2d107e147c541819d115e22a4459878d18aa2c643cf8839037e2e544b044df8222047c31f857512fe250c4808541264227f451685450a8e20fc541819d115e1e3462a81bf150d) (ReplayFast.packedGroup 6 0x309e8b084ee984b00440098f9f10f52f9615b91969717290451989e30342194c39587388c3b478430e89d0957b113455e49119ea213ba467c52d0a622336277929d206e103c61347cd8f0a031e2fe80c68de7321c521467f8ef22f92305c3a90b4601e20a6c58723b504a60a681292565137e28f89f6868311bc28d423193b22efc70989c2827f162c11840c7800a137c3e680c681d72ae433f8ffe818f031c00284df0682342c09f83a70aa20ad452f860b01d611ec34690171a0904fe09f86ef1a2d04fe11486bf074e30b409f8638868300141a088cc891f2d9c596886f091d182e0638a4b14ae28e430584d28683031c00284df074e0ea475d83412609182e52185750a3a312c4578805180e3972261c453119d0d0600280c709be0e9c1d48ebb0d7a2444377801f000a1bcc06384df074e0ea475d8a571472290c1a08d93141e130c15484e50e26182c2cb8b8b219a019c222851297170dcc758460b87c20f7c94a44c3874e0ea475d86ef0682292c2408383184a130c56185150a2646c40888347088a3ac403344c38c921ca44e9857512fe250c480851d0a5a312c7cd88af098620144008857153e0c1c0cc90188683114c1a08c5689bf137c002877920fa2f9452f44df818e290c00284df1ca61bac3058a619a9e297a305ca5713fa27a43958367145a147c39e88af10021dac30589bb1a4e085226fc0c713d2295c1b38a431472001426f8c01115e29845c588cd1a16330635f8770990f349c4e94b8b900227a46438b8b13a5321e1d683ab260a3aea530c4df018e295c51c89e906ce46fc1f280050dd629846a78e5c94c3137c0638a57147227a41b38c01116a1e748df83e5145a0e0c30589bb14e6268418a8ec889bf031c4f4800514961ac426f8c8714c21dc265fc3670e562cb44048be9067a18fc7694a61818e00146858a430756274c53087ff1717349c30589ba94c3031c52b8a43147215d45b38b2d180e03bc59c44df800a031c5258a43147215d4377801f198221945c585571a162ab43ab84e509be2984113807b0a160dea5c5c005018e292c65f80c714961bbc0028cc10ffe007c37986b113d2290c5c590cd1a9639fc448860b1376369469389d3075a45ae1d58eba998327a452b8b2d16721474660461d8556207a063c0050c3a031c729493593de281484f8a10818f001430e80c720fa24d472e902d017e03ac23d90cd22af095c4a450e38026005443d4c25874a23323e6d0e3157219fc1bc8c248c3b031c00287cd0aa2455c52f448f8e52312c6eb8c010c922a7c013846706c2049c12183570f46082c4168619091e18728abc2b5000a1dac377801f09a6445e28691ca8f9b001437580c70f9a244652f8acf1a9e13bc1d38d931ea11f3630586eb222a1bbc00f8a73066224443e68e5ca217136448782db034e43323e6d115159e039427742e58b960b943e643d3a21a2932063c00507a6031c5f28e52a1b74acc00a8c26a107468c22c40c787a600140638e5394be4a742a8903509dd031e1e9800520fa3bec00283d320fa031c86d87172106394a86dc00507a641f4063922911322cb45cf851d205a24d2841c935060e03ac23d80bf214a1a3283ec551119a4a8483cc5511a210f4e00283d30aa2297c00283d30aa21bbc00f8e5394e624d21e9c0c7000a1de41e98e5311322cb46ec8dd3a4522e7c98991931ba644321e9c3d319813c664d98d2713950f4e06380050ef248a428e83d31ca622645968b9f1bb1394e38b8d492216297c7298e4d061a270a1e9c0c7000a1de4914851d1e3222645968b9f145e1bbc00f83d29fbf02840734f198dde007c38b8e5d14e64a7426b84ef2206104c20788cd23da39926f4c3a7188201ea636cde90a292e2e53d851518da2e2a725c51b22ea135a6f4d17509b1376e27e8fde9b4b007c229851b0146135a653c4fd2251321e358876e96ff164c22a935a8cdf0464643819a827f33dc46640c7818e19bc09f44e580c24a9a09fc0c70eae04fc26fc4e500cd04fe0028b7f018e007c5398da511322cb43ab86b11cfe04fc269851d194e1dc43b79305250a155c26f4da5a41224d42a88e4a994f147400286b11cfe007c5bf8ca711b623342ab891509bf142c2c982270022137a653c51d000a1dac6a58a7709bf369444a40c7800a1ac406386ef0376297a214c7410e761cac98941bb8aa21dba069cca71421031e0698061000a1ac42148637018e2c5c03181bb09be2ab42ab914f0a29137e97584de994f4b2c459cb3913b510a606380d300c22c5c2ca8d4908520012069c0d31a91137e8fd851481a7182c06381bb003e00143588ddb00ce39fc26f89f513ee27644d5857500ae227c44b8acd0466349c4e182b3063e40740698a611149137e00286b1003e06ec6ed80671cfe03b40638b7f1ca622645968ca723b618dc31a92f90496092422a88b3112a137c6d248b3916600442ab85149b4b2ce44214ca7800a164c214cf1914bd031e0dd80050d620ad4063806300c2044445c811f1f960ea4937822b24ba11546d240c78376007c00286b11bb6019c80b8e7f044643f421480050d6239fc111837321fa2a8406341bb800a06ec5bfc77920e115961d4920f002a0044452422d81aa00f20ddd03b000a1ac4305822d0376159409c813b222e476c31b8635194e142c16f8331119a47b483c4565a076))) (q (ReplayFast.packedGroup 6 0xacc53688651176304448581b707063d923e9ce4d12b9189e0cc8a9e8c1f48444ec457f94261a8450544ab93f21a8450044638a5e34da0ffc681181d04fe56c8eba813f027c302813e8393144c849851a827f072406381ff23ce027c30281c9013e031c0ff85b1027e366c4dd89e91496294423184ab1eb23ca467682b3218233fc18244ab894e128c24e85130a3643bc29a9037023633c400b831f203904fe0e489bb018e027c00281ff13d2292c2d88a5108c63cf409f84ab0a2a144c227923922ea125c24f871321de16a41da44639486274c3798ad1230907fe04f85b10b0e07fc336857e83ff031c0e4809f14ae161c3028ced25cd027e0e480c7013e29444f4860f1472292c320873103fe366c521857508c61454289926922ea110425189fd1bba21c44028af9033246b44e991c305562332231c1c9018e29444f4860f03ce027c231852f0a6a14cc00291cb03fd027e04f81c903fe001436486c71d7641c46e187cd0e86189a3e6ca7b25ee1452313c005003e1b1c3648dc301be397204fc1c903fe001436486c71d7618445218a390aea031c4f48a5114ae1cac3298be906ce22bc45487cd100a201c5a3859b013e0eb489241ff800a031c0e489e914a2183c0f381ff08c6240c5168a391496190452186930e6225fc4a189010c4e1454289810508823774438887510de200462a880d11021b7436f84af1ca63dec50789d318f20aac203833f0776215a313c0050392031c52889e90c1e079c0ff84630a5e2ae41be81ad25c2465a231ca391496190452186930e6215d452b8be906ce326445788b1252232dc1498805110a21cc1088b470dba377423184830fa5067e41a87d5033d07fe00281ff0a2611347cd8515152629ec063860f039234dc3138b23152a1d14087889102560adc0d182dc9647453c7cf8eba8c4f00147cd916d0c4e1dd477987512212297a255cf3d095507fe7cd8005018e183c59180050c1e40fc0ff4919957a246273dc2ab0e560d9c5f483851e8912ae8b58774813f250c48089d305560e1419f833d0ff605e47a483cd013e12aa466ce7b141d1f36146869b193106a634181a90b7d07f64f189e713ca1a4c8fe41c9818e07244668d9b23b21f340fe85b123ba47cc52f51fd93ce30dc4d451f38a26128c8e18514a3b3031c00287cd039207f42d888cd1b3647748ec51eb894611628f0cb430ea140a65208cb993a2349c4dc4a69947e273c69389b6919b32e43e681c903fa23345344cbd836246b265cc7cd039207f44668cb8827f2ae434185350a663cf483c876f21b60a943a38c57027e48e465e48cd800a353c81488cd0a2a144c27791e1226a470a466c0052052353c299853509de40dc28d91e1226a23328f0cd4f20f2038417c91a315b600f28eec52f18d907f606381c903fa366c8ee85150a26128c8e1926914bd47760e481fd0f9a001429791d98a6614d48e5ca5f119e23328e1c4ef206e018c276840f08b1467e5038a0d1c7e467650486931419465e8cb8a5e8f8f27d43e389f6a32f2ae43b78d4f20521d0c8cb41fd818e07243e6800503fa4b0c2698a5f1ca714542779029206e44247294f7b9e7a30ec7bd811b1ca734ec3a841fd8f9a001429781fd0e86394a89ac081226907f63e685350a6614bc0e4800503fa020c4668a5ea0f30eac3ba41fd8f9a14d4299852f039200140fe90db14be40a683c8d4e9e7b0eb43ba41fd8f9a14d429780050102315c0fe83af14c1315e0408019089e046c28d41fd818e072430787cd000a1dbc3a38081003e14d455c92390e2631242cb811b032a062c28d825b1fba127c0fe84368f8f1a4c71f41c98f9a031c0e4860f0cda161c2d8857e839307243e687c70a2a144c31686230e26007c3a880ab1ef6315c79e47c7800a072436486c70f9a14bc55c8675003e370c52f80df89de40a406f8f5082830ef41df825f02821f1a76bced7139140a615880929b2314144c64be5889a18d2233c4671b21072600287cd018e0724591d07123061dd454983ab075a2dcc7a88b22839340fc0ff851514f62a4c289844d19862a54313862b0216043c018801303922f920ffd071000a2ae429987430e8e06b400f8e7f233a020425d902911d601e415c82d703fe10da8cec1ad0eea465e7e483aea07f41c48e882b109de353c6e1903f007a0ae405387130a2a146c3138ab90e8e06b47e4518395721d1c8bfc1ad25c145b6297851524d229ec289810b089a2a548a751618402116284bcd292665392e25384a307c601f26cdc08100fe1b4a58bc6c71b35233e25390968f9b233c52f80c71f362c5c7258f5922c21a443e684ef19fe489c810871299ff029c67f851b08de1452467cf9b018e2c5c72586d300fe1f342d8800518da233c72e4e4b9f361f340028081094e128c84a8a5f0b62392a065ca7b2076032a58bc7cd0b62161c58b8e5c9ceb06cc73a4b1785623fc438940cb88aa29ec0658b16a2c318143e6507d88264a727cfd2d7260201ea7cdc005018e337a6eec57d1bb93ac60d985be827f39d42df813f04b5345e68b87729b4b114c48c47cd800a031c3e687730ede345c1418da51eb2499c0ab851b0c46007c72e4da58d8e128c28d85131876218268bc28320f213bc55b90971ea1092e553824b070100b6478896f146e278401689ca990f1ce439e83672071315e28a815509dd) (q (ReplayFast.packedGroup 6 0x3c04f852f09aa1454269812b003e2a549a0473f9876037e00c91eb0a35027e06f800f013e1ddc3b98a990b4a41c47ac84a30a2614cc4268f8710c24b8439f4861801e027c06f87770b4a41c454c87731eb2128c289884d17621cfc190895c909b14cc55c8f8704ae1d3206fc09f0c02037a3e9c79d1c8d1f1e070901c88cb3a9c0ff8f86851716c414540df813e18343e987c7013e003c2d2846513c627dc5238a33139a26d4397839710c2037c51f86410acd1f4e04f800f0b4a1f4c52047c7813e18344268a33148e027c00785a51482278c4da87c7101a46d451f81eb0c8222da426c09f0fa71834232c09f001e169464b87d308ca213427781c909da0f7424f845900c614cc94f4c6f84ae429463782d688cb29540f584648fa7325c04f800f0f8e03cc64c47c78566027c19087130fa613bc0e4818b07c23d02079c5a5160248c468d84fb1f0216945d882b3064246ac46388bd117622fc62a886f110a171c2e48405036e2bfc73880f313563c4c4d840f3852a30dc372863f095a007c21b80f305b21d1c7c3847f088219043e3919f1e8b13dc5124e7193f2388e50584f71451346e4ed89ed13c226a44ef89e50a860a543208d689933027c0078c970b4a279c52a89fb149207ac46388bd18aa306c20284ed2321325e04f800f0b4a037c8d2880d109b21344f689e1135249ec4e0484d909a21d65128a31136249ec4e4484d909a26fc4d98875134e1cbc34b88c70aea388a426cc97109a284c93d89c4992f28f48cc89cb18b71cbc15581c111170c2462d484d909a07046938803159a2e047c0484d89ee270a2d2c77d22e22ae487943cba1e21d3a007c09f0c02003a145c60306421694676400f801e2914607809f1116289c1e589e30c1a290451986530e5626d41458be90d2222d43b787750f3a1c641c190f71dc2266a1e5c3cb013e18340078a451466303c5208653148e222c4f1872b136a21340f5828a98df0294061488b813e180400789f711163d144304b8b89ee289a445cc0f001e291c4f18a41013e222c51f81eb148a190c4fb8a27107e22bc4548601100a2c645198a9f096626143068199139a1f4c504488b813e180400789e3148e222c4e68397181e2914395809f171622a458c92010c1a037a445c00f1116319643089f69117303c98a8c9901bd21869358a269087041486e45a98826103c22c81c888db11f434743cb8c02027a007c09f0c02003a0fec58b1b81003e04f860d001d053e03c807d00f6436a007c5a9001e131c04f8c0f08da3d140a78685003e139453984d309ae011c28e852d017207f41b083cb1eca486439fc7730ede44d47ac43cb98ae12ec21b842107ba1c4c28d886119e2366c3ba41fda3d246ac91492770e7e22bc458880118aa2214439924d03fa29a465c8f9b16c631e46ee86931ce20f2c24583ed1042110a0a7cdc318ca0f9400f83fb07e210cc31f868f04b2095c0a78c75114e21ec427888b108622742ba859b061e032415581c11f6e2162632cdc314e6134c26b80470a3a14b405c8f651b72352c47582a90eea10143488d1b18de27ac51d89bd134627542ba830f070a3192637cf9b170a194c64b8c550e5631ba7cdd33913c1325e5c28c97190d346e4f389b9146e274493e85751a353d96020807d153911b60078c0f0b5221348fc846d03d64c7c5b58464960307ac3498a4e909b303c426801f07f60fc4347825904ae31d46e1922a909b303c04f84d70172370c9158db90592484a2d4c00f013e0c841598f650b62180c2d2884d241916962d485a516013d96159809f0642003c60792731e8a1c4c7cd86851892007c2728f9f0b2e06440c58aff1eca48fc1d680bf01cd3e7e159871318ae0f848a681c916753e6e306880c9f2704bc6784f7b93623df44e44f49a12e2792232ca4913722744902846498df220c8fe400f813e18040074981856e31ba42bc03d15fd003e04f860d001e28ec2ba8c0f14a626047a28a5b0d2e27ac04f89bd01be13bc8f484ed018a10145c2886510d62d9c67e859d03321f4c42b89d48fa70c843e9400f93023d146078cb7001e28dc51e8697013e18346078f45147a037c8f4904c9e8b027c306809f09de13b481081c90826103c81a87130e323d042ca916124313d06732890e9e731a84826400f813e18340074c998c1a027a007cc0f1302037c27684051932003c5b58a311402293c6028c97213d003e5248a5511fa24fc4bd89fb1372003c4e84c99981e037c04f8c9923f1037e04f84ed081e104c81084ef23a220346e187130392037c0f08e650c5a18cc1d88285054e093e127825105b93a5679c8738996f32dc4f64cff9d2a28ba4c0ccff130228ba67fd32f013e18346078cff23d248a479ed1a5072a3cf427b89ad141646741454f3d93622ba4145439593f20e544d54cff813e183467f4ef38022438a67fccff265d394e18482951032220c4578bf3186e30e47e28f930d360dbc7024cff9c5e1cac607857519fe34dc30e865317d222bc4008e5325e226b418489c49ca715d425e87fb055613dc4e4461d9372274430e87ff1a4d34de4fd89ab1efa270a67fc80d013d32de96c89e699332dac3ea8a48981f181c04f4b2396ba349a0a7c0bf065a053a568cc5905d9240e0c2803e90eb3d044d648578382415a406c3211b860acc99b8713203a164c73247d58d42) (ReplayFast.packedGroup 6 0x222a398c0a901ea034c903461d89ee03d2069c7d301a61ddc30e873108ca41c41598321176225744268713266e1d3c624813701851cc63bb92348c3b187450689c520e211945058a070d2619047d18ac51359187627b89c9145641c41558a290e622b1459440d399fe02a43e985550aae18743958b93140a44a450680d306ce0eac45a911d0f3a26b414a88c9132625c45038fed0ca63cf25c9c0a90aae155427b8e6914560eac34e81b7172622bc62a911d25da345698a880c97270d9c5f48b391726194c98a91928c3b33fc3958b4f0c3a34544e28f7d1359345627b90128fa702a468f85a50fa633061908f088fa7150427d92010fa6296c4ea89bd1c32316469347d388ba1f4c8b284bd0e561fec45e875f1f011f4e15589d7256a41121cac3951ea231a457f43958756330207ac0a90a820e546e38a011bc622f438e85a51a5e1f4c4fa86011a2a0c8415989710d3a2cec80a81df036203d268ac801195e3c323e9cdc71a5e27ec50083870a82232c3e98bc1836e1a723e9ca01070e27ec2a088cb09f648045df471d940227fc38e87811f8a18048498caf21b91c764ff89f3192e3c221cac9f3015215542ab91f9072a27fc2d2877713f641c423289f913ea1a4c320871d0756345434e471d93861c747d1860d13551c768638bc10e3a2644786832b100226ac40c90f6872b02a42ab855523f2347c1ca89f5085310a42c38ced1a6d10a64fd83670e5627cc92a91cb21c622d41d5911d0fa50e564fd83670152155c2aa91f90b32194c21488af1162201462a8885168e06641ca8d3707563fb688e880c9a6f2d3c69b43958e5627e41ca869325fe478c195860d1fd9452e191914a827b043c09e5207a40213ea4aac9552025476627b8e68999f1dec2b991d923561ac46678667250a1dc2901ce6909ee44a28fcc011002a47e2660c77b19814806022860d1c1a15840ae8153168947f63bb8e3ca3f3004c45251f38b0e19948ff51d98efa344a23bc4770975472e4b890e2a2cb1ccc9659045142544862fd8c609ca7194c72943398c860ce2888c7552401436607191208acf19042b347c7802e1f1a836c2c3222141ae194916496031b6c5804f35857e41aa0ddc6c10376163479a8b7b0ede156c5b985e5199209ec31e91ff08e241b219cc73106713fbe86c84d29b1f363c0334feb8eaa4d921f5c11907d53d960468fee8acf1cb42b345799fd615e2214c733085137ce01d8f64973f37cc5cf4c9b8e5e326a3e3c2bf0f8d1e464978790858b009416251118e22481a52ec2b514b92b5600a8ad495670ad4888462b8c562aca85fc065217d3dde15a8f76984b0054612485b80ca216a8c4c4d126811a8e2be86a2a113006c84450958aa242528b8c5311e2941d618f90749cdf01847374de98d9237a2580c5c31601352e6a58a7aa1eb0adc87a4c2b8b2230aa048c585012142ee23e90ba834b162c0d24dfb8b2a37ea22ec333231106a62c581a882ff11740bf4fb988ba3ee26fbc5851bed3ede3aa92029f530f647d4405584b2015274dc08b011a0f12723c66d1d350bc62a18c02829b0a5c1e040cb8cca0532054c00f0152032c1788e470b5213bc39081c920123f745f3843e8b53161c33685b30b750bc60078baf0b52003c8b884fb0a2a3edc27780a7085e1c4c17887208e8b1d146c68f86a2e316a427d85150a263c4c7db832105664cdc91f871303460f842cb4f0d93de264460689c28b53003c5d785a89a3713dc430492189de248427645a9815214cc27d84ef0b5213b261ac505133d032e054800f0efa1c6a054cd1b1c8e30d4007900909de13b40548fe9039210fc8108413174e341a054cd1b013e40241908e47186a003c3bd80a9019627ac52d92c718b245c2065c00f186a391c68d809f01521dec27780c520120cac1968321060e472c78640a9819602a2786cf0d1a35472e7ac91cb13da27944e089a9071a0704568890aa3972c8c8e58a2923b2316495f51cb8a3e472c8f3cb39005e3b2a7accf5913e52c8e51889a51d1e275c4df8b231d9102a627785870cca1c4c2dd80a90312024a749ce93140145c6522917123bb275469389bca3b3289c8b891d19392349c4d851cb933a1a849414e939d2628c28e1c1b125c140560d59014a33f11e42dc5197917633ea8c8c98f13b214144ef517183620cac80a8209040a0a740f2516d82b2339c31d48ff91fe224a8b5cda7064e13ea8b0c43d087e3e0c253914da26a1dd2884c5890b7143c609e815102e143be6068996a1c734dc4aa90dda18e270c4c8830b13e627bc4e189911d92425e5ae8c0ca1270c8438e4c0d85560c2c6065043964643da81fc8b50f3a40ba809cf7b145530d661a8d1b2012003c7d98fe9087d22de86388b713853e2e1558ec91319325e183832106560cb47c58c9692e728bc5128a2712e628c27e2d01313e93c3618381a11e1930d67238d1b186a0c8419685151f6f33742774f8b8a3e3e2c4eb933d137d3e2e28f8b39115e22d4400879d1d962634693898a9eb3325c4ec4f13814604ac0614f0d865a326261ace47001e1c84276903b214e4024810840f17b23e2c23a853f027247bc61a88ee9c8f13ec1968d1b801e1c8264cc9e3148a291c513931113363c3447b4c9793fe280486389ab132208c45ae8f2c916f0c2c7644861944a28c44d88a292086272204fc71b001f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x222c088929311e63d7681183831eba3e027f6c54315cd3e064fa89fb140227e42b389aa9ce32c640f58cfb1ce13d7627b8f811e7f28945158a291d7b159c4d84bb783ea0814809859701a60ddc15a832b23720b640d68ab914ba49d49008f1290eb289c43a8a2a96533c3c51e4ae783d61d8a445c2b514ba0d74032806111e63cfa0fac0d31eba19bc0fa8c651bd21dec5db93050aae4762337c2b50b2a08ac863917d0d66004c08b835d1d7a405a0facf5d01a60ad486e8b29068a371c7ae80d3056a081486e81f5101a2ca433790d7068a04641db801124ba3dfc1ac849b00aa0a8430386fa8cdf046415a90e2868b04643378ae70a3507d665a8f5c81bb164c06982b5111603741d08fec81bb037486b832b0b260ad4008925d08a607d48dc916700aa399431c8345167507d606e80110232114c28d849b21ae18241958593056a43bc0cd82d90c52399437d81f515fd43be06e80110232114c28d849b24ba435c30482b505aa015405692a90df60d140fa869c81bb0e8c06e8b3aa1c3291451d8a5b137a01644ea50dd81a63d7486382b510ae437408c90e121c7034427d50e182320edc008925d06b201548ed418182320ad404080d107d60b540cd8d8b03010fae08c80ad1bda0faa068c0b301a202b286ec0d31eba0ad459450c78d6a08a48be4b299b72222e594807b00f2222a7aec20501a63d746328ff51846424c3058e6909ee47e2849cc650026483c67f4ff58eee41c27aec20501a6404c2c98595162e3bd64b984f70c39311e47981b504aa066a58bc2b506ee2c5c87e8d85007e01ec03c803d188d187630e89f69b1f4c7c52d43718456005c15a8377204643d41ae8111152a4a4c94d83709a8b2af40334ae7889a405a236c68f08da2b9a0c0c119056a441c2d1851b068a11340c04b17957229d43398d8e90af3bd46dc803f10ad08163e991210409159633c8d44840b034c662916b2026159430082048acb45ac06987d3198a047c0d88b1713ee27ec4fc89c30aca26ac431c69310c508162c5858901a6047c1028721065a3f2c032903b18be2b0c2508458840b162c2c4803b007e213c1958204962f404c2c5916b01a61f4c662811f036206cc427811909ee29740ba8a2b15d228bc4d88361162e44aa427c58b0b123fd400e888d112a213c7ae8886a02732c4069501180c601843454ffd8b0e0ad40d581968fa71f4c27d4fcb856a2a5c08c8ded14ba0b440564fc580c206cc57847d38fa617ec5d74f3d8cf20ff468647d381a6047c3e94d69852a35a26efca5b14aa293c4eb89bf248a2c04431d18510c630da3e9c4fb0f020cb43e94ac796ba0bb2232c603065642e20ffc2b5202e406416c81b30176019a08fc2b508ca0ddc0ff8f0d1e7a047c3a185330a6a2ae46ef9293203204640cd871915de086c95785c0823f0ddc53a8b330d021a0c088811f15de3ddc1128ac7076d3cf67868377056a0c84145901505ae377c59981111eed3c362c3866d1bbe16fc00f85ba9def4d643bd93051c4a44a2753c50f06b5322663288db19fe3352634cc69002a3d447fb9011191138be7bf822e851b0e2414683c289930aec17e4407880e132258bc63f0c8628a42c38c65162e348473440f58bf603d2712c5571c470ea43b94cd18dbe33441e2456593fe18fc32189f90b0e319458b856519fe47e20ffc7771d4e07fc8734de9a6b21dec982856523f2155c3b94dd598923bd26e4c28d0dbd34de870874a9a430ea467f4c6598ca0b0c08c8fca99ff045c2d3860b80fe155c667860a812b183404a4ccf88aa07ea632c6c9045237a42c98c5b88aa18f2611c55511b6114c3638a910a3640ec23683530c7115961d38564972740ec23640eb8efa03ac7fe4b2988a61acc6dc8aed00f925563af875b07061a44620488ba40647e23e9c6010e491cc65ed8a068e3b37544ea461d9f8a28021e5c72b0e5e296a069c0d314bd0e5639782ab1c4909ce0d8901503c9082633685b30b5216c42df41e58412081413981e485ef0f2c61140f58b0e3bda079ccaf09f5034e632932f01a615f42ba80f305ee03d471786010b52388c8ef40f5815237242ba85410f021c741ca80f50c3a1804849461d8afa1c2c2b9845d09ee28c45148a2f1bc632fc45d42f781e60bdc3bb907108ca46aa17bc0a90aae15542ba857305ee28345038a1119da0d9c4e28e2d135a10a61958d7885ef15cc17b842919da15f4385857309ee27245148e69145e0e143648cbf12aa1ffc8774429a3f210a44ff42f78aea4752079c5750ae602a42a080f31b8e34bc2d2871d01ea17ec1ca82f706420acc34e90152172077a1cad16514210bde2ba80f50bf615f42b982f71eea13dc51889c918b626c217bc63f0cca29348238a4e81eb28ec51e9369144903ce05485550aae333c1ca877b1a4244842ba870b0ae646ac51d89cb136646543588d27197e1ffa069cc65265e02a42a080f50fa6034c6e38d2f0c3a03cc5098a0d0d3a378c34b81b710ce22f2079c0a901a6371c69787d31b92463c39883210d3a2cec0ef80170322063417b8db701762db439087810516426c07947318fa6034c0548dc71a5e463c2a083250d3a06dc27b8a31070e232c6bc8a248c3b03d43e980d30152150430e8a13138a1cbc6b288bd1002349c90389ac8c3b03d406980a90a821cc430e8a31139226c48eb872f0556) (q (ReplayFast.packedGroup 6 0x15d45b38b37159a301c2e581ef056210140cc92e3222508160378b4f032a047c0548541051622f44008caf065a1c84102820da052279a102c28b11861e7445d886f117a315440088050c121a5c1f5872f0c220e1c78c8b87119615d401c820514d21904575856707722be42bd820d058a0e52102cdc30409184630789f5177e232a304d311136a27344f18309052a38ec1e180c502c634c2102c69707d63c645c3857504090fae4d489e100b22702104c58704110a2e9178e1925d21d8a12ac9910616270a128c603065609ca102c40509e2035401e8c0711d506560378b8f20ea0acc190895d032a1c4c3e39337031644620cac32105161c8208fc11f0f020954037819504a247a44b9861d07d62e2c3048541040a377a304c4ed09de104c2078bb1091f337423bc51b208214521f5c11f042d094608f80f2832b047c93940e181c237ba08fc255023e356c12a811f00de0fac0ca82510a82154c07284f1080a11da1f4c1eb07d222f445f8c55110a2e142478a3e88ef3a4c1f488bd18aa11dc4fb89f5170e27ea23bc1eb235611dc80d8b87186a28aa23bc5c71465094627782ef19ba039428d8515010241020cac3eb023e0954367806f057633945c781950afe0e8430484eb00de15fc2a7804719ca094415387191a6e11dc21b847b2065182670584c983220c12153c43b07b63d52128c3a1099209e4811419599ca0aec27683df1bde06440ca8413257638741ab8251054d15fe2a785532479152615d83a11f110fde9318c1a87d7095408f806f012a0fdc19682b506ee0fac16b888b036a143412b8a74891f29044da846d8c8230da232ca3f00b226da1fbc4ed081e37bc19683eb86ee36ba1f4cae71f762b9c60192608773273c4e88d69134d0dc638c8da685df13b427783dd19ba146a12ac06f056a370c5d387131b722c5c9158e0702320d1459a855304aa00447e682290336405c1b9844d08da18e212ac3a107462b5210bc78115890816399883f11522c643a441f581b62f3a0f2c255201d067e55a8d3682eb2dcc18040f38f0238f206ecea72561034e1fb85b880df034c0ba89ef141228140378ef7141a03cc503857501ba282c42691e9233a4b2c50889350e523a5445788b116c612c42578805110a21cc1f48b47186e313c6ee8aeb088605e40cf40dd9dee31947fa8c232126182c894406f82ea281450489ef142601bc505857f0e5a037450887d3140e2f6c84f88a916321d741c68cc1138906060d891b881bb05d4504806f141615f42bf8a1301a60ad42d28377023e2834503864101ba27149a4838d2372242c0cc8c1c81bb19041bb872d0afa0ad419082d70332167442c886d1ce22bac1c1820b204501be0ba8a13140a28244f7892712c6239406981f5259628443938181140e2f6c2ba8b6b0cde03744e2806f135a017402c830915061aa4355814d11762304596879f192a380c3c68548829b0e343938d8117662a1c701878d116a05ac1b7881c80df27141c68a09140e15d439389ef0c222814493896311ca0ad419981e706560144304806f107e414c45788a90a8e1514402880116321d7435587b30f7a05343fd82af055a13ec3c7804507d207940cc85a0829b0e3438684c115960bbc46b830b019d01be5b585750e4e197432f814d117a22ec4228b2d00561cf464a83610f4e1e8c47782d70fd202bc0cc806f099e1fec1f48ece80df1ef4400838d0e1a12fc3c781c305de235c3da830b042e01bc067414d871a1c9c3ae8b4b1b022ecc3558e03150e01c445a878d0ff21e740b5836f02990376069866f056a215c06e880c830305d450980d303ea284439382b50b0e4c5423289c5135a0c241c682050bf6032c07a86650cde431c7e285bb2252045c1b888a70302034416983ea86e30fdc1dc88b8840b28240e08a0d22221a5c45e880118aa31fc17341f583ea32c42c98b1683eb3c342d2859506e105d606982b5040a07d40ba85a5091e1f544fb89f313ea27e44ff8de914024d1c1788321066a22ea3eac17501a61f549ac877b260a38948ec47d5891e08140ba85a503ea1f545c58d1b1466291c51f8b3b13992e2e52d922521c11f560ba85a503ea081406982b517160c847a284f7146228a451787d5066a150445d8c02967706848da8af58c92414a247ccb502eb08140fa91ab01a60ad45db884d23d22d3c0ba89f712be27d44fd89f913fe26ac3498fa3186e270c44083a5091d05d60ba918e899b29344ea89bd0d263e8a017c02f119111fe51989b3147628d414a87290d26351a0bac175169e07d410280d3176e21348f491ab171613dc57489c91f4626c20bac0d3176e0ad4190897d25fa034c5db83a516760c844be8b4f03ea0814426868523d20ad47a08ce503be0f841ed828104f24454679835f0a1a0d8480b847f095a2bd48d284f7099a05d45748e95145d3bd656192751119213615a83770eee1d343a78d3b15722134126819b25252ede1028ef5176e08140fa91ab01a60ad41bb90f51eba3fb453a8f810c7e404e5238a5513ae26fc5808fa29fdb005c29a8ab9034e4a4a7c0c205176e034c1bb90f51eba21d40fa8b29002e46ac15a8a750c7e34ec9498199030e408c1c18c1d1fd93d765db80d306ee43d40fa8205056a0c8416b81871eb92ede1028bb71de9377e6ef8a46976f07d410280d3056a0ddc8098c49176e) (ReplayFast.packedGroup 6 0xd3e03785f500de0d3c2c2858d0b22163c6c7853317b234da1a7c0ff00de47241a74cad85061b521cdc72d0735325e34a872d0c8215dc1cdc617073633ea1a7d249192e1c4c67283510a2a146c29a834f237a0f746b4828304fe17921a7c34f195a426c03c8fcc992f368c3898c9706a214d428d8cad07ba377a07fc06f01fe03ac2d18d3101fe03ac2d1806f0bde32c46d7c58f0b22161466d888f1126229401f88a70082225443d851f0a86412c2f14da3807e01042f04c978a26145408b8cff18ff0f740204c4f882a42725a2c06f0b1e16442c28c7e81ff01bc6278b451b46325c2d18b931f66333407f8d97164e40ec8de914907c611bc29f8fd917f208ba64bc06f168a368c64b841f09d9325e2998c970b1a2aac6664c978a6603745558c969b472b0c698cc97199b163c2c88092992f1c4c1608ccc968b01bc07f8b450e22163c2c8807d0232168c5618f7f15712d1607f80830102313c03785f5082a1f9424e8da3168a168c64b801b17b2427264bcfb308192d166d1806f01fe020c04085f5192a326429a8c9702de34c428d9179168a13ea6d1c0ff00de17d464c851283f71e0438d40ff989e01bc0fd85a301fe163c2c88c7f9f663fa46d140ff83f6313c0378daf172617d463f85a307a63ed400a8013008203fa6d7c1fb00de36bc2fa8c7f9bbe104463f4ddf8bc2177414086d49b5f168c03783d314f617d407f804118821b1400940ffa28603fa0fdcc4f00de07ec2c785910b1a363c29992b709762aac6d1c0412139363e037858d0b22163c561851324be010468dcfdd213907ee0fd806f1a360374672871320da17d46b6c411211135a636a8fc29ab71a544fc4d479d4228c268dc06f15c617d468d41fb989e01bc2fb81fb0b1e16442c68aa50a664adc69bc4bb1556010401d8438954b2b0c289925f008200ec7ee843883f701bc2fb8d370e2603748368411154a17840e881fa81bb14cc8738ab90a6a2a5411180dc9a6f01bc2fb8ae31a371c4c28985151a3641b2571c7131a6a2b8c33a87509a630c946d14aa595720f7428785dd154a1b52656ca951959346e1ee811719ff178479485dc999b45242764c4f989e2c263c08b0900dd3266251849f0bb9325e29990e719ca35b264ac5df094e1782627c06f1e1a17a42c28c4f1572235c1f98c7fa0da1c4a627cc4f0a2a044459985b9230e497a627c66d1db216e41fe90e6986b0ea41d3920f18d20054779801119aa3d5c6a9801d0aea194c7d14c078a3604641a88b990e252f6e25191870a3604645cc8e4a979f127c21a4935926a268a5e1c57d0c312efe4028dcc977b1f4c0cd82c100f52ee62c4858b00f52ede59d807a973316242c5807c96770b0c5cc4b2383821a5c5824ae78e4e1d7c5dc8d7295ab0e3470048698e4e21a255acac3044a086c93a807a94d327844f189ed13ce2dac4f5497d91ae16e4238806692bb1c9c5de47318e62282249ac99b133e2dac4cc48ff82860efa46bc5bd04ae16e2465c1eb178511fe4eb871d13990f4e05481170b46169c03c40a980fe0204667406f80de047c2a880a9253a13bc2028413081e40d43bb877b1fd2222c7a883a718ca353c2d186911e52024c160918721163ecc8f491ab06c2232c072809508fe0f4c52089b5148a28fc61b8a6d11010f4e5c28865165a13343a08a6d07a513362668a5288ff47a423f8a36919705d45c7897d008e1c6421f488b81022b3c1d48cff1b351e962c48cec8e9329543298a3c8d1729144de89d50382473a255c4ab13ed182647c893b12ee1e922d2c8f1126625bc3d242cf88fa1a2a103c8ff114905d606d832702ea39220d0c29d039e081a08fc2cf0152150408f85a50e9218240d0487594b60ee440ecc591bc906863038baf03421c841838f59257a207442bcb2313d920760d083071eb24af46dd8de5117a200440e884da3a2277a40ecc9720ed0ee68ee89ea834326d44cd81a1062a3262167c11f0c0e01bc30480eb0e421d2415a9009065a1c4c16782a70826103c3ea91a7040a356c5c585970a82154c009818b103a0d8480b84b9087e0f941dc8a4f237e28f240ec2b5252604443e947d5856a1c4c166804102320d142a990b3002202b416887d2859f0cb415a858703fa16241028fa50a9e154c08c80110fa6405c1678f3c8fa739dc1ae47c789de13b406a840f085e2c9c6f747b58b2611549b686b51f9d1e7e7d984ef056208b23a4ccc1023d09de38086f704ee0a82367cdef01aa13c2308c0e31ea1182665a811e891f3a7c4ff43b985de22a458c820885df1cf46b983d30c92464a166c2c11dd10a2e192885c8413466c7dd875e840b13b427782ef0826123a0cac27904fe0d5a08fc11f032a2d3c102820910ea0a2c4f68e8f148e29544eb89bf20862692145cb4f032a0824102804700de047c05485530a9e150414588bd118620043ce820d07721a5c1f5872f070e3c645b58ccd1b1e1014278847301ca42345f080170e26243c624871920e108265a78195023e18249988a5504120b32304cb4f040a011c0ca806f023e02a42a78541051622f446188010f3a08341dc86010e361e042d49191070e29a4239840507ed11ce21e843b08e612ea1dcca27262226d487b899a840b2d3c0ca811f00de08144f68a4714aa275c4df9345059a0cb46578d2706120a540e083611b861c8451e87ff1006))) (q (ReplayFast.packedGroup 6 0x28cc4da816d052a2d7440b88810f120a345f98f6f0dce0db470246a38d4646ac55789b1131613fc4d64aaf9f462ba43498a49933a13fc50546a39396269c4e7869316ba2aba1c5cdab23d246ac520897b11fa267c4e88a0d146e29244dc80c903822d743ff886505d60bb435185cb055e0e2c1568eb496bb2d9c5968f730a3a312a261c5550d8e114c261851b0b263532305c011002a00ea1a2c16f0262432211ec0810c1508362aa834500f9037e3dc823d001e027c3bd877701be13bc39080c519ba072410283070a2a1474169820d13d6294c51789d513460aac1c282e91002206487b8b2113790b4e2c3906e841b1c8418384ef018a08344e489df1ed20aac1c28d03190d083627780c5169e3f743908307008e10fc81083e50e2615cc31687750706083416987070e56237448f89e3138227844d482e91002394a169c2d316c628ca169cb631f35037e169823d001e027c3bd8a6707fe2234837852d09ae020489a8587173245d406f877485a72d3c11e800f013e1dec3bb804705a645847ee85130a5a12ec89a88da847b1ee411e492d816a135a3dcd02d017e0cb47e0832d14e6007c390423d813e1dec2a887770ece1ee411e8587122a299a11ed32d0b6224b4455884f11560d9c11e899b131a38b45a7898a847b08f4563c4ff138924b62d890390ca628944cc8a07099a272a455ca051392277c7b48997181a0d9c45587fe911b299c1ff906f0a5a108425d84348f73027c3bb877b0aa215543dc484f93b6212e27f898e8f731ee45a780470c02299c815852d09751ee65a782d28b63267c4e88a2b141a279c266d097205d0b4e8f482d308c747a48d584cd14890b4e8d5820d1e92118c1698f7b13bd118e4cd89b51412278c4e6909711f50b4e34991e51f4626a44c5823da07e2fa2106c99f13a228ac4f3820d16ba40ba04fcac5013d067e7f280a5a25213fc734409f813e345404f80a5059a31940cf8e251a3e0ad43898db9174e15cc5d8823d0ee2236c644869118d23d5c0088d53184a3e8c00e423d98ca3894169823d0edd0b4e34886c7186908f61c185510aaa31a47f2912919aa00447348d531b5605b4064801d052a070456383c2814b34e468f82d3013e370c11e80a520121c7a169c5511a2e1dba11ec7730ee2236c2ab86c91eae33540088d53002a212c7fb8f7d0039029604f8dc31a72347c89a871b001e155c3b683af04f6029426984d5125a48da052d0cd0a5a142c48a84bb0c721c44210843700aa095c3dc409f814a02040418555260a1dcc3b78ab7093a128c289851b219a027c6038351068e0d4c389823d054b0cac619423d88c61a14152825b0316165c5d880471b69027e0528555013d02960528d1f0da61dbc3b88557002a0044009888d05a6335400a801100260074349823d1c7a1c6c3068c3485a73d445b98aff075d081e55f8b5d1d91029668f82070ee20294389871f059216c2052c3a7014a34e45dc86850e3e16c47f782d105a63f2486640a59b4a1c4c05285b0840f2ec410345b18e3639ac26b85b11ad1081e11e82070e2638f438d871f0d0a007c16484d6840f01fc1418f291b7e08f43b985510e223f8c5628421008e213c3428473003e10dc10384d29b7f369465945b18e3616c426b4da59c7a31226b4c685003d34de3628ff898af1b0c6d24bb799320f7467f4af588aa40f2540c6c50c79229628d8513025e315a07fc06f01d603fc2ab83a91ac2472443dc117075201fc15a8ccc81ff03ac03780ff0bde1dec9ac93050d6e434207fc0eb01fe12962a8806f0937320c27d44398b0a32c220dc6cd00f60d3e2088db081ff03ac03782a7069e34dc07f4133826605ba1a7c06f01d60a9c00b81191586004428d86cb08a6111454c834e854f0e9c83340ff81fe004c037859101d61b2c3f240ff81d601bc07f858f0b1a1614020803b00fa2a945ec8439040f11d425d40ff9b4603fc6989067002903fe365841b0bb903ae03780ff1962163c2c8858d01d6045c0af8e0681d70a9c5db80eb00de17bc658858d0b22163c38880ff0936153c0ba820700220e848a842078b22163c103449b8ac2371c6df84a5093612a408c925d0bc6333481d81d305422a0402a86fa854f2edc075806f0bde32c42c685910e2203fc2a0887b023232b404186bb1b8e1f4c15385e316e63862153c4eb015a0b4439040f78b0a105c15384f10e4203dc023487b8b0a16442c78cdb22b6224c44788a510f6225428f8af4976f01bc2fa8bb6995b0edc6664bb780de03fc5db84a5082e15825dbc06f196216342c8858f0e2203fc5db8083095201f408c8ccd1ad20eda5dbcbb716e632b42f14bb7976e43442f1807b1c3309e459d4bb7a6be09f45db4e0780fe01e41618ccc951b2a340094c7b8e4e31ec3ad4de9894a12a42ee4daf8d2a2baa6c7c06f1ab717d40fd4ccd9c5e0d7a555cd5b13f5066e111866b0c6d03fe03780ff0bde03ac65885910b1a2aac08c8ac30682146c81d8083088a066a555cccd1b5d0d0608c834115850d3e81d819b8a7e08bc09d819a81ff0d3c555806f0b22163c03e81190a36127c2518083010203fc1db85f51ad3178c17987209857114c3618aec95572c9c5554b458946127c6154aab81fe0d3c92487131e4201f21a7c06f069e32c42c68b451b1e04641a0c341155534de2fa806e9a6333fc5b98ab70bbd) (q (ReplayFast.packedGroup 6 0x8966cd81570ee9063e031844900f2046a00ec1f9007e0a9c1ff91d3031e13945b183a5044a144c00e8441149629448608a4314ae274c321897d0e522082112c3ff056a433429683731a2e2c9c206822515bd00760fc82a707fe13945b183a5031e474c15a85130a2a136408b801d00ca0dcc593840d2105007608b86d1088a11c400e88878356401a00ed2751dea227403d8887003a2a942be86930c0a2cfc6a94b638a5e2ccc53a42a7856a07e401f8d751732292c5288a39054e0f945dc8a5717b61ca428e8b62977300fc2978513205a19666678d06854f00fc5cc8a4b147229443208a2d03f2131c78d8a57054e290c3498a6d11021b7425780ef0cb12e660fc8b9907e20fec5dc8bdb219a134444589490232069c049893097b70fec1f8803f0a2611642518cde97732e641fd83f103f200fc2978513205a333c22c4b99856a134c8668373164e345c01f81f914e62e646c98e5c973346047344b27874e341255acab51fad168e5458e5c874b063c1ff803f19be0aec1d2871317b61b4c2d18bb895bf00546f9440d87fe2e64593840c831f0ffc2f5818e8f3320147a646598e5215dc3cc8b63116221cc32c8ae0854f00fc52b8a51054e337c34886cb1d76045c28a851b0a3a11043cc8adf15c1345e1d481171efd333e6c9892883f300fc2a881f918770ffc72e48218c0a37744dd887118aa461211ec5570aaa08f40098df28ecf17ac20d41f9807e07e45258a51147215dc68183e50ece32223b6ccc31a761a246788cd88ecf14742978a570e522d8a0fcc5570aaa15440fc8cce8cb30fb44108fb883f300fc0fc87670cb21db42ab85550aa21b3468183e507e20fec7368c3b0a3214745e592291a2e226438b83071252431415c82b7126130ee61d807b056e1c4c0c58ad31997405c1124bcb856a445a32cc52f0e961d3c66582590d1107e62ab85550aa2333c01f86590a5e143428e855103f248a469c82b9017202b46708ded14e643141f283071796345e8f48d169a73196429781f9245247a4866851d1a060f941f8918900f60adc0d382db060e1c5c44c8d1796ce2cb439c8bfa9a0700fc2a88e5c99c30eac94441f9807e0e9c0fc877099b3330c7c390bc99ab10441f146599fde155c2aa85510cb2333e11e925a991300fc2a891c48d0b163c2c8807a8cb300fc32c83a725111966342875121ce0de432c46858d0a155c2aa8c89199611648738c5f044a01ea665c3fb1e3532261f88f1a98d3348475d48a59cfe020c22988a500fa18e46fa80b919ce4b72619ca7b0a261454226810b1b12453a612c1150a35130e363845315da130a123c639048e1bea603c31f05fd2d764e986f3181a332c4dd4b1b874a2c6a5a2c52f245214b486685310a3a2e7c39e8fc50366162c2c48361029f31d40a74b1b85c20aec88a8f7f0d7e1af408b8c68844b0b040098225241e0d5a574c3292171037e2a88083083e118c89b80de920b262c277441b8b0a326468385b9202225f21edc58f0b2201e21a2c6cd19bd0d0605c888a83f314bc3c2418f8b0a461c2dc88d70e2642ec93a82c31b45027e5258a390c92295a01fc09f007e1544545403f813e17d40fc858d0d822ac42ee85df0822063c659803e83f307e404f89070bea106c1a086cb08c6434c17987748683106c04f91530bea1c6c3bb8d1f23d207e4483830706820f941f8918908ee262c26a81050a3a241408a80ab00220d1438986cd21f2419c2b9838316e6178c21380fb07b62d3c9148ae90b6328bc4ea8a11137a27ac2d889a295d32e7c45588a9116a201c3ce8ae906ce3e2c19f4ae996c62782482c5f524662ba220dc09f0bea1c6c68f81f9120e15542ab876721a20d041f8841b00f6164456e818f0bbd106e2fa89070682462426a850d173632cc38880ad190637b21a0c4d30a5a12ec804843e83f3027c2fa8d1f120e4724482841b054e0d0404086cb082a434c3f291151b6207743888aa500fa02540fc811901d210ec26880ac86830d04574cae907e200ec020847295d3134c2968df309762abe20884348837241404f91c90bea1c6c2aa85570ed61d9c868841b0586046488b89b5a2de134a4c5c1c908b211dc0319036920b027c55886c10b1a0b3463282c30986247411e8cce911b07442f1488b856a25241b9824906b91f1e1ee8db08f130e142d8d09721ed118e365914c87b716c452941cf8b1e1c4a0cfc6b70c35037e81e91a3168a2c6a04fc0df013e15442778d93124247b486c869c813f037c04f877b171e073c406819e851b3e0c239420d89a6135c2968915016a164c6f941cf9b4e18041ff910519b222320cfc7b901be0acc19087131892067c0c8803f07c208340e783db09ca08f47cf8da90a2508f62aa8557002908360ef8281010a40746db8774833f0c841598aff19c20bf206fc09f0ef61ddc06f819f047a08342a88205012a1f1c231420d813e1ddc06f819f047a1dec1068a11145e118c04a8904847b3194166823d09863d5a0cfc0df013e1dec3bb819f0aa213bc445828d0f720812146cc65059a130c7a8419f81be027c3bd819f041b18041ff906f111a15545cc81190a363f745e7419f813e1ddc06f877b051a0b3411e8c65056a1ee43898db9041a067a146c7b905191a8e512838b933213fc503428da3d20ad45a787131b560e2c35188f5126e266c5138a3f139a) (ReplayFast.packedGroup 6 0x5bc1128a2d0432283c09489e9068a0d8c0078a39003a27f420284ef03923f745f3843f084e26ec022854a884f290c4e986f30382200c5668b8286c71b246a7827f082e33d21a2c225025200fc10c8a0f01063544482433ba16e270a14dc58d01fa1bbc8ff428586ce3a1211aca2f139228a451286491cf500c6041898b006201ea112c03f044a08d43649079018e353c1c1829b1b860a14283850309de03544cb42f3835a0b7214dc01d13b2270c155830d0ff90a1603f8af500f508d61128083007e08d4063424793be0e144e44235a53a13bc207898a844b00741d382250d7e2982112c129074e00fc8924129807e04a210cc01d19750836022827282e32bc40d7806682df1afc56b4129856a0ddc094413d9fba4572094cab5164e2ae208dc363077a08d419d41158032163c2f283dd207903ee2f4858519fd03464558a2e807f0074252803e818f007452f403f803a47ea01ec5f91119007608a90cd003a00f435885311b1239fc4b080fb0eae00fc03c914f057202e4056815b0ee900fe01e803f003a031c07d80d1022a1ac486685311b12046c73f89611d7600440499266823712dc2298246822b00f4549803f01a203ec00e86b118663aec6d08a7b002639a47a880411626329a068c0fb007e0074063803d0eae1ac433f807f18ca41e407e81150a3a14c48668d8902de03444b08e6f05362ab4388850f0df601ec3ba8383023602e405680e912ca43143f98307025227a4507933b16b904a638b8899112e2cb41198ddb225d046e27684ef08464a3a08ac0fb0a2a00f4632807f1b9d03f603f80831ac2163469840fb8aae15542a8803f24da00f400e8c89219a142c73740d19b12204a01ec0d1007e007406382250a624334296811b07fe0fc4268803d01f60acc676823d049e03f435b86f50d7a165c0e491ed099103f600e90790eea1bec8f884b721b503ee068803f022a03441128531219a14b408d83f109a200f401f801d0cfe031c09e86b70dea1afc35e851b039204a407e80fb12ca0c1c21387f3212a2d14457880116b64bc438b8b5d13d104f606882250a624334296811b07e2134401e914d01a2089429890cd0a5a046c1f884d1007a00fc00e80c7027a47c43ba413d87e2262c23b84d10a5a4334298816f19e2436c07d823d053610c437d403d803a00fc15a9017163625244458d1705b206b40d3811902de0cc401d803d01f5046e11290cd0a6200fc00e80c702361a1c09e411b82e20894296853101a200fc00e80c7041a33b408d86b70d7e1af486d83ad0ee61bb421a8f270841046e159852d0a62007483c8775075a436c08d8dd50172434c10c82f32215046e08d903c841b00fc539820c82e329cc11290cd01a200fc0b8801c844b00fc81680d10a261964269421983a6434a106c0d102290756153851a82e32c6c08a414f87521dd208dc4b7179d0456102892881a300fc2a8892901a202e415c803f003a19fc0a783ff0aaa155c00886bf0aa2031c816851d219a143408a8171053608f405690c50df6031418384231966312408d81b72342075452589e914ae274c62582ab17d5075677d8b51173d05c600e90cd05360ffc35f83ab1baa076c2f182850846093437d40c78be2031a0a7c0d10aa200fc11240d18aae15542a8803f24da340c1fd83f10aae15542a8801d007e1afc03d82b7199646240a78531219a0a6c10c823d01a2007c37d8f951b6610c493c414f8aaa155c1fd83f100f6332c6cf413d8366170208dc6b70be2178a08ac3a7179503461d581d5050900c61d581d5057a0c1200ec01d007e046c1ff83fb02e200c415c80b9027a08341a2814f08c6045406892e50159118e0088da10d8e2294866414f82360fec018801d02e204f40a7434589861a3a09ec0170a5e1f3409e403182360fc400e927f023605c4018803f003a0fc41a28f511d76004c0208b13126100c600e83f107f600c41a283ff00fe3194364807b25ae0adc347825904ae2b4c16e84d10a2900c601f852f19863e1c8168a950062030415b8eeb05ba0b640d1833082e3046c1fd801d007e15442aa855708c60ae405c80110d9204f46708171200a37b40568511021e019c70884c384b2095c63a4171a19a142c11e8e10827b02e42978cc31f0e40140b8813d1529118e2ab85550aa2046c1f8803f08c64bec6854463803a046c1f89306841b31941064345898607e208dca77023508f602a90bc8237046c00e823d056220f211ec03f1cb908964968928841b130c690801083f30204229903c829f00fc3648cde8237134c08d803f0aa224a208dc52d003a135c05a823d0d9224542ca820c803b00740fc811b044a0ffc1fd814f0b461bd46cd873f207908961ff83fb029e00fc1a28cdf05661bd438985130a6208921a2c03f07fe0fec0a7834507e2139429885d908c6341a2ecc51b0bb21d9e08a83db1b8201e22ecc51b08c64aca272ca6323e20eba0a7d1890a5e145428991c10ed9046e00e81f91e36053c08d4225807e337c1a286cb0b1e176423b898b060a055c959414f8ece003c27281fd044a433429681b311ae17042c48055029d089628a822518d91d9e3b385eb0b0a07f466a840d9966368a08dc40d09a614b401f8f1b003a13940fc85a31b361cfc81e811b054e13b472e45a3807e337a206c03f03f2168a1d2d1891cd50a9e24f83dd08ed)))) (q (q (ReplayFast.packedGroup 6 0x1d7451488bd1176230c4008b2d0f3a437c55f8b0b055e065451280d10aae312c60083c7024e3cca0cac5850b720ffc27d40d18e363f6c3908b211736402419684fb0aba164444980b909ae065421183fb0aba16342c8824f008218fc34680b922ae03422aeccb30e260adc44945579ed21a44357875d145222f43248bbe849f289451787110b1a16442eb8a2900821bec32480b9049e03440da8948832b28945178c151eaa10f421d8a2907f61bb432485dd0bc60344388859103ba405c0ca45559f6e0b348d34551a02e0fec539454b902a2c6440c88011bca3964856453f918e4ba43ae44e58e5a286a264c38d138d130e979806680ef195403b44bb80de288a25ac1b300cd11de21d843f093212ec23a8a6687930f24205444fa01628c2218c05521f5109e7c780bf0e8e3e1c1fd84da8513326422c4169877a0efc14481688837288450c8a1716d6287220ac55d003a15821d7c74d08fa14ea1b1c4130ab213b2002c01d00090d167618a20859f1cc4509429b8b0a17ac2dc421981823aba081c0c1065a432c081421581aa45120fcc32b1abe01ba0eac2b505b24064060825700cd063e51180eb017232c48e4858f111d053e03789dc827f00744ee413d8b0e3e442df81b3035642042378066820b00742a784171bbd037600e91ba81970c2c4d040c78cd624e437c4087836616ea01fc5ed1ee900c63f688311a55007600e803f0062031c03780dd0d82032c71b8105029e021a082c01d082a01ba043c0c70196007403785e901ba1b042c685df006204140438ab0820b0074063806f01ba1b0406580ff007e35846a58031075e16342f485df039a4a1a065c01d018e03fc018803f00de03746b086c10196067c0828f990b1a17d42ef851520762e4c6778636820b16340a784531b2e4ca462b40dd807e031c00e806f033e032c07f80dd0bd2161420d87130a26146c7c9801d018e01bc06580dd0bd2106c2c2803f0a26146c81d82cf0216467c03340dd818e007403780dd1a1d03ee2fb8c2e81bb031c3bd803f003a032c7f48fb301ba020403780fb0ece11da07dc5f5155d037e8f7929281bb0374063801d01fe01bc018803f16f2005400980de81bb037406580c7003a01bc018803f0ef61da42fa90d11f663fa462740df802211dc81e8011031e116206ec0c7003a03fc0378031007e1dcc3ba877b0d9612d400880130c160372065c03f018e1ddc3b980df02ae032c00e806f15321b0466b91f11a36146a06fc0cb003a031c037803f0eee2de466b80ff00620044009860b01f603762fa813d2079032e00e80c700de00fc54c87770baa1c6a063c0c7007e037c08280cb01ba007446d86c708a62cd454981f9021e40ec29f932920f504161b1801d13fa28b401f8215018e00fc08284ec825340fc59c410586c6032c4f482ab007e28b400e89fd01be295c28f872b16720d9c1c288a9100e0cfc08281d481bf032c06380df0252114c20990948253037c0658363018e00c401f8ebb02522c4c84a815b08aa0d146a741299d7604a4207834482533aec6888d4e81bf0d8c065801d018e00c401f80dd01022b644678d4f0ede109c06f800f08262c4c5ea914705f2036c227889115b604f410c804681bb0d8c01f80c700623aec516801d13fa3e9c2a540cb86c600c401f80dd027e04a40658c68827f03741b180c7006200740948c690d8e114c59a88db18462bb4088811906a610c44484129818e00fc6c98363006200fc14d8eba81bb0d8c0638031007e03743bc813e81bb13b406e84c3082604a2261c41f083a3aec252c11708ed118e33d86fa81971b1c0658cde888b16142f385dc8863362455040df8102107c06f844517a9109e46791351a9d0d8e1b1907d018d0d8e01f8031018e244400e8fa71a910d169408dc30c5a309404942a7909a289a151c9c9048e0ba214dc11710f6006c23b42938eea3f543b940fd8d3603f20c6c18d03b9053e6b086c10b1a0eb466440dd85263aec05483a901ba053a149c6c705261dba06ec1170b4e037403c862f1675037606e8ae28527114c5488d350e86088c31c4235816632f2112c591121d086618e91832362068c0e592e10546080a0e4c123209d05be124822e827f389409f41298da6053c75d41158526191c36f40fd838a1bfa048c2b30121035e0e9915e8123035c6034031807e0074018806f01fe419c366827b0c362a6404881150b1a03f48ff863d0bd22e4c238868f09de14540309036822b00c401f8091003a01bc03f86cd01fe419c13f811501062412048c03f003a00c403780910bea03f2048c083003a00c403786cd007e419c13f807f01fe04540488a990c3647a41d5838308ee04148ba85f51a621c442c8932f0252294c73d89d0825304a42fa8c8302de374c73d88b5131a1e747648b21060e243a0b7cb210b6104a611a89de806300c401f81290756089400e803113fa28b452b851f007e086409483a713d22ce445a879d1152201c457880106ce1cac1418cdf141e1dbc1c1807f13a60aac19f902f020a268428a816f1a960a6c8f98bd9001e1bcc4dd80450f3e10fc3788aac82df146c15384ec82531dcc3ba86bf0f0900c61128129007e0864507807f010605bc83c83ab0d923ca479a903d00620f74276416f8432089450783450d92353c0b785870cda47fa0b7c219044a283c01f84ed007e) (q (ReplayFast.packedGroup 6 0x1f4c1db8b4880f301f403d80790021024e15a832d05b202cc05d900301fe1a3c03e80790abe024a347c2b50e26382c2c980d9023a297233dc2b506ee19ea33fce1f13e119ee87590228cd7105c2fa8a8b0cb3383423944f3856a0ddc3a6874f160e2ccc341812f23de06ac52e442d948e007450c4133975e04cc06d842d09e5175e6b789f4814b193c61e4041862207044a8403b8e1a1c2462e87592061004e3398be48023175c00a8013002200ec7a8804109e244a473484ff065a3f9201dc03b1fca004c00a801100823d4427880a480770054009801100763d4478145d79d76004c00a801100823d4427889308aab0184111909a85930cac797413da5aa155409e8d5b0bde3cbc2eb82c909a915561958553996a484a25bc4ed09e2154c2a78cdd1ea22f843e9413d948a27544de81c1145e36544d1816d061612dc2aa87cb0b0e2e9c7f8813d07f225122aaca4514762e2c33582b5059a36e432c8895017206360c684d6896f296c1c68707234e3edc2aa82e7056a20045d38db9103222541df8361096d19ae4de89d5038221d41dc8541100613b45668f608cb3405c16684b71129175e5178d950e42268c28e8a5b13aa0cac0238a8b082e319c2a08c15095a469c2eb8dea859302e4164858f0b222252164c2c90e25191e500851f14b518be15990b88c3713ac0ae8cfe8c2337a47718cfe8c170e0c5e041519e5e0c841374133865a0acc6408e4902a204ca2f0d0a11c11176679285e08ae31c4480b89490da20d743e986291b05155e3f78ea501b244c20d2c797083a074c2f68585192a035c79a8da3057a2f740d28610882311e416e91ef09a214ea1c5c3f909b201542df42ef92ce00744c3419f8a8606564eb818f803a271a09eccb303fa32c46f783f9027a3aa20c6c47909a90346068818d054628c20c6c0d10e663cbc196832b0642093c0c68541033e065426e8e17040e0ad40c78cb115ba16342c7888f188e2a5c0328948840f275c4f682ab040d06560c6854101a22a2c509418d81a23cbc80482ef049e06340ca8d19147a284c0b6838b10a62cb459c8c4b13da18b4527438b8ae212b4633418d81a23cbc19684ff03190656797832d01a206364d2801d132904a6222801d084503463998f2f065a0cac19082ef049e1d5409480d1082206340ca838a88230cb41958321060e15042a18a8b1406264c8f389db056a32c456e858d0b1e229c30d83731f9506560688f2f06420cb40c68195158e26320cac7551e5e0c840c680d106561ccc0948727065a0c1c17785ef20a21cf46258361032a22f44008a490b1a1abc2ef81b7082211742ab441196e23cbc804832d0656093c2f78411096f0ad400b80b90c36135c26a88ef08f210f6030853c88230ad466d85df087a104448182dd0182176452441958ebe1d6c6f2935d07061a4415a858d188236e4659891c831b0344797832b06421ccc3aa812916e21c9c804832d060e17bc6338a8b082e1fbc7f984b70dda178c0ae925916e6157c5e581951152182c58c8dd081a33cbc19583210e4e0bbc12785ef144a2724068818d151622a42a08b19176518b62c68cb08c37311c63a419585de093c2f78739173e18fc60a858d0d5e409c0ca460b8eaa117439388a9116a2cb458c879d16fa3e2c30589931d2e2632305c75508ba3b222eccc150d5e37ec63f8df88baf21445d9449b9392265c60689de840f117451889d714b6284c4d289ed1b56081a1edc59107b61a1403e90d085df06f42f78b2105dd123e95a89d485df17bc630851d05de126c247443d8bba1bb421e448f891e3cbc19685ef0baa1354269923301720bdc0ca8fa524be462217bc58f05ed175650185b189fe265224dc51d05de17bc4568ff109aa02e456e8dee891f3cbc19685ef049e034426a80b91fe50bde1eb8fac85df147417781290efa43ca177c51d003a1dec17b83448547007450a426f9fb604a613781290bde2ebc12acedb132904a613785ef049e126c5d788ad01fe0a8c0ca8129115e407c5cf85b08253123c12a812920ed06562f78c150b1a370c6598040825306544eb81291349065640084dd1b7611746d58367167206548f38be311520aac71d8913129e2c64403904502922d2c74442559322280412a91e713b10a8e2f780ff08ba09bc1278baf26260f2c2ea851f256a0a8c50082ab102e0d9c59682ef0b1a1abc65f45d584de17bc5d7848e8b6314144ff42a38a3e22dc4c8426f8bde093c24d8baf09ba23b4497896b146226c44cb89c913e628941368a2f06160e3450a80ff13be0aac1b3826f0a4e0a8c4058819117a0cfc5858de51696051c0b442a39392277c15589970616200477682a284df2724155830b04da06348229283115e12544008fbf04de1e420c6d12f0e72312c31f8a290b1a1abc7da85df031a18da2d1c0ff1429165e81289d48ac30d741ab81571f991176747845d25d1157670089d48aaf384c89e82ec888b378452d4423942e28843248a1a869f2534501424f96e2093c0d58e730bde4054196858515e20adc3748edd23de4b4427d424f8bde2e6c12785ef07e610445f8834e881b1174709434f8b0a3eac222424f8bde161420641959392275c4ea898d23ce2702068c195069e03420cac71b1fb628bc7b48b9b13921c841968997140a3184518838d164226c44b5892f11da0c1c34886e90d5e) (ReplayFast.packedGroup 6 0x31ba144c3a50f8e0f6c1444685883a36c21d2c4a30daa47ac03f8685176d0dee1bd83a51e35240e481801d234e01849184903920624166f38a20920701844474683a1ca34cc3418ffe91b7139451148d784fe078a469c69717f9233e49a89a4916f156483048ab8d8e1b2400848a7944a28a43208a2a914b0734581489d8b0a105c3698e36912b45549af45d985660ae48a485d891270bfc17e8db7002e077a307c60f140122461c389dc815b02b403c488fa1fe286a446c397248d1b4e2fa8417151612a4369467b856a0ddc02f835d014604ac33d45658bfa159243dc01d135d21d64db8649136517761fc85be8bb317642ee43af875e1d3a42aca3d003a285a429c0bb1d81196632c84ec90a3349c50c484d8e96390c3a6483d8b0a2152410c2b7057201e2409c0bb063e0b62208c4110ea102de05b8078901712a420a47fd896a0b5a0c9cbbd0fa6064c161c2c300f11f562d784d88d671acc35a801082670acc1938e4912f22e4409940a1810202821f3c78b07ce1e323e6c2b506b91f2e55489ae8d7f0aac3878e1287670ad435f8ab107651afe15a82290fa60d5c1d0828319ba1f2c16e82d901060ad4166871309e206d435f85930faa019422b8e108f970ad43e9822906ae0e8466e83a7014636e427782cd1f490ece15a83b305ae0b64479835706ba055c3e5801087670ad419087fd11e608ac16e87130b2601e473280a306b21f341d980108f9b02043e683b68ffb0d5c1ae876d02ae337400887cd8ab213ba3e5c0a3025604742a7880d211d1e7e80b82d103191e5e1d08fd28efb020464647698ed227c23b6c35d06ae055c1db47699cbe285239fcb7b0e7e1d9e1d483a700211cfe5bd873e8eaf03fc4f8473f8ee643b42ad80108e6314c4037470994f62b0c03c46f5948e275c4df8d2713d916f61fc85bc8de308ac73c43998d560e643ae46eda156295a374c99f0a022832369c4f10c3613b2368d1530d951b362dd85b90366100403346cb9a924b32362c5850bd61af235fc25703691af66f48cfe8cff17b433f46bb8d8a0042347d1490bca4a945b945df8bbe325436a467f8b0a42e2314c711056e0ae48de45d18d2a29422d6c40d1e222fa2085c10b0a31168e0e985f30a7515c635d86b9002114ee2c68f4e88e7284c00e8a0287d3295c63d8a588683007450e42a5803a287a146c2b525bd09ce18f8e48849b396471d41f78cee2ea20c0d0cd2059054e19480450c0a06c4574901504e62f5c15c83f31b45037e0228e4d01b631340a98f6a814f03643f740938ab61564008407b80de271a030c377056a024c3bb877d00f6005c06f85c303020a9403080b9014e0b64477832120121c6403284d70682044c14680a181060eda030c181054a024c1bd807b0eee01f415a837708e63c4c05087d31c4201841db8d8b09dd01861bb807d00f60dec06f818108e6028400b8f1300c20ad42e1832115fe203416b81f71641060603e8377056a060402383e906f601ec00b80930e262e9c030810d01462ccc16c805f14ea1c642d7853b08ea10fa030c2b506ee0d7452e80610499037e1bd82b50e26037c2c28a1881bf037c15a807b0e260dec00b807d06ee029c2398f13016e0d741268a5d0b1a2862126c065049a14ec53a447386f601ec00b82b506ee23bc03280610a763362053c2a500f60dec0498777056a0ddc05c8c75169e329499b88f3076e0d7404180a70ba1037e1bd80df14050f7e19082d881bf037c1ef83e980f60ddc05c8c75036634cc26a43df86f60fa206fc0930eee0dec03d877d00fa0ddc152838301be288a1bdc07b0032005c049877701d61a3c5618c5f06f62c5c73642a580f6005c15a837715de028c42d88ee81bf0fa400c8017056a02e463a82d911de0cac190806504ae0924445856102260edc04184570c723cfc50d8a1d130a230c3ce89af0ace43dc4cc407b81261df43bb807d056a0ddc03d8a7501be0a941ef82d901863c4c69d835d0fa62d243148ce501fe0edc6c5815b09de38821f4ca1509ee27c21efc093054a037c07f807b14ea1df43bb82b506ee0cac19083df2526018c03085710e250f7e15a837704ae23cc0da902306ba158433d801b0316055c0318d3b076e18f40418456854b0a9403d8a750d0619b41bb82b501be01f47898adb14b90a9615a807b14ea017c2d6871281bf01ec53a80df1666030402f85b709b5037e06f807b012629d43be8faf25a22a5210fc0c11529075626984d508f61b4206fc07b14ea18fc049877d0eee01f415a837700ca018433a824d0d060a940ea902306ba19ec02383210e32045c66e8f1b076e1c4c04185730d0a0a342398b2909de10142a083e9202501ee049877d0eee01f415a83770e861a3c46980df1a6614e415285370492087c02382d7082201e4190807b0e2602041ef8a9c81bf037c0c3824900f219fc2d186b78b121c4a33fc0790186019c16c88ef08f21c64884409386ee1d3c33f8093003a1a3e29780ea8cff0ddc3a6874f08fa13cc15a80170b46361c0338f77014642fa2d1c061027223ba049c3770e9a1d3c23e84f3056a234c1268d3300ce037c09c818711dd01f615a8377065a400c16b82d901fe02ec059867b0492019c03e874d08fa1d3a03ec377065a400c2d182b506ee0cb416c80bb200603fc059867b05ae061c1248777012619fa03dc2b5023a))) (q (ReplayFast.packedGroup 6 0x193c51a442b80220e8c21742758a3a31f20d0c5f1082e30a43f780e30d0900f60e990d5046a17c46a0910f02b600442b88275034200f421586fa8db31be46cc86d88c9328cc3248a3e8d7b1c54399809f065a1ccc04f8f091acd1a162b8868501c1035627884ed01b2035435e497d92fa2892328c651146a197c30446518ca219242d2497d8c9228a24a6ca0b0c92281a498c9f90c9227d2449c30723d224c444989bc926321d418391e911270c5c784809e820702fc0818fa0909f2674324899882ab213c0aa8016909f4c5c0aa801890972e543548fd088633d2c17e40738d2201ca07ac0f51906212c80480f50862279c63180d113d510c64c789df01ea1b6c218484b920e03d2335c321120d13ae19082b305fa2bfc0ad906881cf056c07344e39b8601e2218c66b12f9053e2fa80f6827f208438940f5829e03d4655813e866f15045ba40f5827e03d46d383ff0c02402423b40f5827e17ec63084311352270418489df08ba27b4631894d027e17ec4f181c11b4e0ffc804832d01ea10ec42789e5080a0cdc5b04431865635e409f43eb8c5e32f480a828b8b1201e209fc13f05150c9627584311ff50a2e4ef832513820a2c4ed89e107d6318c4a689e313da150c42589a90382224c62a8b8309c624c2449c9ed07d60a2c19289db0a86318c4a688bd1bc9212e4ed809510950c961f58c63064a27740f383eb029e0a2c3dc832105662e6c6078dc71a5e224a192c9a9064a154a498c9e3138207044f6845d1bca0c24568428b93c20fac631894d13da278c14589c1196a26a40e086070e420c1c22e83371706101427684f10a8203145688de4866f21ac5668cfd117e0bb472c8de485170fac145814f13c20fac63189eb13c627b42ba880d13ca0cdc324893109a60f942cd8bab10b22c6420284ed0a82300a498c6490aea147461e8c91115e150462a8d0087d727b44f189e7196e1a5c4f589dd07d62e3c49843eb93c62d3c1f5497d89fe276a48ac7b900dd223e48a888e929b27ac1e5801d1279099624a82650f5d250641082dc92732d3c49ac0470cd524c640680bc923b1aac48e492d9aee4d2a34fc69f123b0e3c3ae4915803a48c2488c32301bd232e14a8bf3024607243d78077187122362c785911cc9204e0ae913282d30c540b442858e560a122a5c2e10a951e5e39388ca8e4b1ccc392455b8aea3e8a227c72d111910362278a5885ef0b8420642c980360bda137c2c904dd15664108f4087331cbc1cc41f5857a07d2217c1131c0d0eb6159881282a30b240a843ab85761e5a139c2b304e50afe3608c50846b2a3c05c411d803a38aa05cc2bd023901e605c8078821b043403c4113822601e205ac0b500f102ce05980788233046403c40ab815601e2051c0a300f1047615f80788033006408e4017802e0472072c01701c9039e00b80e683fb0acc0fe855b0ab22dcc1d541fd856607f411a83ab85fe25042178cec846b0eb45b941fd83fa260491d41fd856609cc06d8979075a0eac70791551d1a07f40ef823500f122763ad8de3249d003e007899e8fcb047c51147c7935e2c8c50c47318126388c00845e9945e05b44d145e18c020b4a1dcc429195e19b408f8ba7056a0acc332863f143a271c6d589af0bc227ac5228a2f13460ee41c2928a8bc30a542f089dc856332cc6dc8078823f3e4400e82b10bd2047c39892d08bd30ac42f4801d0cda19940fd472597d24c4a158c7250b0e1c4c7f883f30561191e3238a308e4b30ec52f46d597f22a02344cd370d11043e087807887970f2c6dd89ea8da7004459a8a5e8d1f169c89c8aec85870b04161468980221b0c3f24341868246ca0c8c7110602064480e4629817e0ed2007c341001d17662ba81c106121cf445788b5100a31543ce8ecd18ba2e0c1df83bd092605ac78f400f99060cb42ec800e8aa30ad42a88f8c801f003c39987810e49183600e8c848bef0d0452a45d9943a01f6770806e801f320c52985d9141a02544dc8bb1175e01f43bb89e70266295439789d105560c242fb8541001e28722fbca551482274485a8d6518b22aa22ecca5308e31374641807d1762279c3bb8a552366378c45e88010bb2109c23845d9990629041598095197113ae3a785391b0d107e2fa87ef01ee035606a911a82eb0c9c7268a7d083e13ac0af85d90e2205d2275c94109d5176653e841f1c9a057c0ba8ab7057a0afc34744eba29213ac5ee447180de28721edc0bf1f410e965138ea314610ae630682b886f7300c54d8c1a857302f400e81fa851315c42f1419f9392067c4e241cf934a284c27f8a3081ef1b4c5bb40eb803a356a05ec37b017a2ae407b837d01d606b419591b905be0ae489140eb86f603ac07b84fa820b1c4415b85d8817b02f407bc37b190601ba075cc6306f601bc2fa8a8b01ee041205ec37b00de403405e40c39f8e4b3a05ec0bd19660dec03785f501ee13ea05ec37b00de030c05e80eb06f601bc2f4889d1dca144c6f48414817b318c06180bd1a761d44096851881d7163c2c88078817b030c1bd806f003a03ac05e8289039e01e2144c0c306f601bc00e80eb017a2b72061cc63003a0dec03780c30512112403c85910c521c4a061c3a50e961c64631837b00de17a42fb8751003a330c1bf8449018618a41128712874b318c1bd806f003a11c414485e90d1234ec12c874f0e32) (q (ReplayFast.packedGroup 6 0x7e4010465986ce31f22e5cfb5002116a6161835c8aa30c644d244bb85662ac2072ca8b0fde0574072443794e6134c26b8945008e01e4033840f086d12e658a86e68813295420484b914b6296451885090a06269450084b7147a29cc1f283f1104240b428e84bb060e154486244bb8e2e2a143818ac08973102452d8a5914aa28c43298a3d0a12140c4d28a01096f0ffc53944b58352328a204c409144511c61ff81a909b20a2c0608b3316861d4a204c78314b21024518410b827604dc0858455015902d605a84d6888f1e0400f871a883707ec01087811b1e343c20d4291837e1aac1c78cd28433267c4e88c0d141907ee30081fb0c02018410c85a9017908660308caf0c02081c10c85730b0a2e6c010874301ea1cbc023853f143222f462a84fb16de196210cc13f0c0232bc02384fb081e1962103c5871c8e19b48b685b91f520ff41f9808319ce17da010c0210c02081c1488587088e16ec10c80610b66288a10cc021040e0a4410c8b091445111e01082070fca0a4210cc5870c0203cc3368b88840f0084300820707fe369c10c90090d0e10fc68684b90969081e010824f0975073e1618712804300840e78c831272318c0688a5a839f008464181ce83030acc6b68820804328f451889bf130e24244a58a470aea060415982b513ae1bd422e81c10612200c4008885166e2b3440c8dc50b96317424980211426111c4d284b7040d111e184832d190a3c2423880fd1195008620282b313ae0c2441083c709ba4084278840b02ba20ac5f087a101da0cb40108f09187e29520c0ca47146226fc43689d7061206044d284470dea215c22e880114b6206425bcc6321ee2952223c4bb147a291c2ba886d13ae26fc0e088750302011c0308a5b190a1e7c48180b1088e03bc28e8a2310ca13542e582d1096d1e7e3cf83b2888f296c51e8575052202c4223860701de0f944328a7f087521d60e7818194460cb40378181017e2eb47c6486d86423214631886c886f11d421b486d901a0a422d8c5b11b750b7e05f82de909f055c00b4797856a16543cf807905b91cde15a82b104562a9c37845f78c6e18ec25184568bb70d5c1d183a1002109de032847d04ed16c607f907e88e723ec07a4291852222c44428a4f14aa0a8c42789bf08e628f43208c3714a911ce39b80f285231cdc0798a4f14aa11cc39b8a5b0c8628c4500898712120a8c4818a3d1896288c28e85250a460ae44df84d307ca373442c8b6710da22045708aeb05224bfc36e84410f56014c25787f1106a110c0038af306664b6a239ca231462293c52a848910e90a8e2ed874308e617dc6418797054600742d8442d8e8610b443ac01d017a296a216c743085a288c4c48a20909f0ae4511483980f20b6235ec87b137d178e38885910b1e01e411244b7880a12da2edc7970d7a17dc21686911072176c20b85e28bb7176c276809303a224d241cc5f70d223bfa3cbc797085a26243a187368d7b107c2fbc5f70e861b1400e8a190bee1d0c362801d0d7917de3a185f68fab163c2c880788e871d0c3aa8797885a07ea3a1c0bd143a1a5450d4737817a288a081c32d02051b165808a468d7b1a4c50d442d8bea07ac2fb85f503d610b44c58a4e885b17d40f5869308590c2e190830a8d070aec6dc86828d7716dc337838316561c22341cce51dd61c2408c83ab0a323e5c008906519ed1776357863687f30fe43e985150a32128400843f9822e2b221c5c72d0d2a38fa16fc2df03662cf426b82d907f2208216fc2db07160b7a2dfc5a7188230ac08b86ba8b6f22e4337844d0cd214b428c8b7f02310f7e15983de87171c441c5882089a313440d4cd3306fa06a2268c4d1166603041bf84d90b6e0fe44a044d18b7e13448f0828b8b160a2a2dfc4d909a3100466141a98a7234cc59981b303520b7438885dd104106a669981b30a722ccc26881a888231a0c15a86bd1a6614bc3a181b308220b740d4c5bf03520a2a35ec2b514ea2ccc34080c112921f5438946858fde036436284ec8ca31dbc3b883a70125193e5298daf149919263cb860b81de22ea2aecdb90165111650c855b14390dee1419298866b194c5f4430b85660cd443288bb1822182c48542f19396273c48180b101a227344e4830b032a22ec432837b05e22712185c57701df2d9c596859b0e720f9407740b18e6604a404f80b10d7a213a0a2c607175d02c66b387330252027c0588d1f088902c63998129013e240c32481450aba2b54185897d02da13fc4a68b4f10ea070439b8931048a0dbc058890b117a200462a82ed161a2d82058cbc50c9e19443c688390c921a146b386db127628d423286ab0d52053430480b11182151c78e49318c921ccc094809f12062f143278c1f127625dc2ec8a348e6f1cdc2b18f31077d05166b387330252330404f41298e66051409446518c9e01a4035806d0ca1224e0498d93184d0f6e19483da828b25f432487271126225c58c891d11322cb4327889b11fe051432848ff872235fa449c8931262140c4be48938e661c5c18388930632213c4b28045017e432c7d048b7872223fa41dc31f1f191cf641d873c8e631dec9ac88b70e61262e00e8a1a8def001437b46498c921a166b387330d0a034404f4981823202b2342c97d1ace142427e8685109e253405385708d0b359c28484fd109e40044a6464f8cba) (ReplayFast.packedGroup 6 0x1c4c2c9892b00de1aec08c80790a5a222c866424b98c6251c39385750b8600dc01c85cf10ca2b3445f88c70eba1d6c07a83830a8224ac0378a6d0b6e24ea0f9c3cd129603c4499803716d61a5c5c08947159a018445f88c7123d07c6553822b0495044e1e6894a81e300dc01c80f1128e318c3bb8061127e252c48f8697193a231a078cb4f122e00dc019803501e2252c3bd893f195e244c18a8c3f0fbe180457e8233173635c4858891a81e324bc2e1892b00de1ee44898371006e00d401c872117360c1c48d838d05da200c4008acd10322d84765893b198a03d203ec07d1255002e0d8800b0b81037e5b0893a80fb01f4064c94309fa24ba03ec01d129601f44978543019221244238acd117a037c49f80f109fe244a078cc63128e3c044ac891a81bf00dc01c869712da173a064c01d129624bc2a1807d006a00e427487050e1a13fc4898f011236252c01b803517660e349a1407d925e03244a185c309fe244c495832d00f903262e18715000a24aa057c58b0b1202d2047c2b303a644b418e91271e96223416c408d8d420fdc1e8839a811724f4510408987520d646ac8db9022501d603f80810bb61db2025ca1d18c6287a024c04b12fe01245a7895280db105c34240698ebe1d8c38385c480970bbc0348957071a012a035cd330ea1012e0348957009642dc5a98f2a80d301244a9896b0a1213f44a7891112c5013618e860507d5012e0248953060e25ac18c830d129e255c27e80df12c50126045897f062e25ac045897f0f36022c4bf827100d201ac025806d0092013403a8e4f011a0224045897f03e207044ab82b303e6066416b831f1021022e177808b1306318c0f38755011e25bc0fd8f1712cd023e034806b009601b4024804d00ea393c045898318c625ec34b8f0710fe2c644418c550aea2e0462e81b712ae018434e895b07061cbc3ae408b811e1f8c057808b12f601a4035804b00da012402680751c9e14ec4c38b6b1b4e25ba057c06900d6012c0368049009a01d4727808d01120c1c19081f10382255a047c08b12f601a4035804b00da012402680751c9e023404788830dca1a5c177408b81160c1c784408b80ea079c0458e9b1e560d841b3838312b60ad40578957071a261c398877b0ee61dc46c5880a815f0ad4609869d030a077c04182790bb5022e40c87e300d201ac025806d0092013403a8e4f011a02240f881c11982255a03ac0750dce02bc1598957056a022c4ad407580ea02bc15a895b0566255c150898301e225fc045c0c9011a022c1c283c311a22062150c04b00da0134035804900d201d4304808d011e0c44068897b0546190c15086e286230324025806d009a01ac024806900ea18244bf8311097225ea188c0af03ce17c40c042a1815e0ad44ad82b312ae0e144a788890f3a43dc4b540c9815e0a84064897e85430c441598956815f14044bf80af03320c5c150450180ea012c026806900d601b40248c430b4a02bc0cc8501009601b4026806b009201a4304808d011e07cc3f087e316ce220c54f898318c625ec15186410dc11406025806d009a01ac024806900ea182462185a5015e0664046808f177617bc4bd82a30c821b844418805153e03c44c144b9811a023c32184b881e302f44b340c9860e241a057c0750a0225fc05782db05ba0c1c1968361129e3a6c2f2881b13062214068887b12f502be280897f015e1f044a785e500ea260c068897b10f622243ce88830f7e0224045831501e23a6c795836106ce304c4ad8957071a03244c389630b661cfa2f2c50112fe01d4631806112f6256c43d831511121e7479585e5070a204a43dc6db05463c1a3e0c5010dcf320c4bf45e586c23a6a280c3170bca14044b180af0dce02fc72246e78112022c4a787ef00ae031445087c101e1179616e827186c221ea03ac5e50b1a1b9c4bf831700ea25bc138897b0cca39cc0cc82a084e3023404782a10e2e066444f85bb110a2e5a03ac6e712fe01d44c1808d011e015c44f888504e23d1c4bd4271811a1b9c4bf83170112179413846e780ea260c2c6808d00da01ac034804d0092023c02580d112f623042d286530dce220459683351962256a460c1e70bca06045d345b38db61e0429dc75505dd12e625c871685431c5c58781f2840f391c1038f0d0b6501d62f2853b12fe2eec29d897f054225ec046808b00c2256c03a83c3070e0bba03ac5e50b1a0234044881910361f8c44280748a77163429d831119da255a29dc2a112f617942c6808d01121c5c44f8885166e01d6783807503e10a86631897f062e1794046808904e31c5c44f8b3703e206dc29d40c78c6e1be40638271054117962f28317118117962f288c18bea25fa409cc1312ad179638b889f166e023404481f1036e204c2f28ab090f71c5c5a98e9a8bcb20842f2896309f2257c43ac3f109ad17962c685e49027023404481f1036e163455888210a02258c2f2c41d0bca13b440984f08a0313e4280895f017e253a043c587010d21b603c84d48f9f16343e7485d8042102242bcd8908111f9686680dc80432d3c01040fb8f0203ea3d0c50914291d4e98b84f48e8715d450343cf9286240454443cd803a24aa195c3cd079d02161598979010a39220fcc01d065607e4297821700410cae00e80210656007442e80208deb06b415982db0cdb36e403c41f9803a))))) (q (q (q (ReplayFast.packedGroup 6 0x372a03fc08300fe105235cc13906fe0b62132c26503e9186e7528a8b0fde17c435c861a8edf208c17742bd90520baa126c24d1a7d039e15e80e6893302e4070901c88430ffc21d843f093210848374743865a0b7a39fc82d03e91c965d88427806a109a2afc54d0abd10f6032843c8e4714dc26a471f856620ea382c32922c51b9e82a80ac8dbb163c66a4689905e0bba2e8c4010ba10fae630813c877717fc18e83ea85c703041458eb100cd05760ae8be084c3165431d4239a0462772000c001008715f439686971afa1d6c45e88bb18aa21bc2e3848b1bb9000639686970d12010c618800110e621bc45888810e723d9c36e400184c20eec0a582eb0fb209c441a82ef0e5a1a5c6ee8bc3000222bc4588c5516b6221460887170dbe0b8c0be81ed038d00066b98739024e08e422f81f70002110a021c8bb117e2cb443788850e72377436e845f0ad6010a344c3bb04c220dc1c882a087771cb434b875d163a22ec45f8b2d110a35cc1dd86de84c315f4396869704c222fc7e38f3704d21a2497f42618d2e221456686df04c230422d3c2a30b4d19e62c4858b0165129615d84a5002107ce0d8831d03e640622e8c6790b810f8648488f50d4223e2040c07f022e020400d85d1056a33340af851b07c21c4a2e8c081015211542c98ee5219a088c95882590a9912961d18ccc821702c439c4081822e042c990801d05860204111837300e9042e04082c302be057488b810b1dc902061618081094a057c88b81171369169e2e88a4a8217045c1ac8f7f089a169c08580668c130c0417f81b70c111a6e34d8dc88dc708ac83146e182321462366c0b9034e06b418f8e9920391aee3379017044604643e6469d854a4c3a344c5b511011a160b581670f8607d2330c4ff142918563a18a088c130e0c1e74603854207d22f2c8bd0e16219a1e7cec50dfd012602483ce8bb3012433040338066012446f4265809200cc13245cf809200cc46545cd809200cc49645c5809200cc2ec4077809201da1f3c04900660f9a2dbc03300923e720b4c033009205a22d9c0491ec5072601981c8829b00cc024814c8b4b00cc72945578066012442042c580660b1229dc0490066380a295c049006645ca083c0490066041a280c049159513a60198f6489cb00cc74e44b98066396a1e6c0490a550ee601980491c4d0026019800886e300cc3c5431180661e3a187c0330f0d0bbe0198049150d0bae01980490f650a8602480330f5d09c601980490f2901c6019804900e1092e0248792843f01243d540538092014a0fec0490f4d07de024878c83eb01243d141d78a5e330c10f8e6a82ab17ec34386cc829f1c9439c40e78602039c17e411383ae27a207bd13b148d03c62fc858d0d11037e2c7859120b903560aa84f08193155c20b88ad09e21644116409b809200cc40482ab096634fc1cb8e3b19f20e7c24a8e2700e2027404d87f1103e34f41a182390c2901f639184e4806f1c9c0ca4035904202fc43a403380fa250c064891b006600dc01a8c73071a044a019c07d128600cc67e88a300ad00ce03e8943122e07d408980d5017e24ac0198e6b128d00ce497807d1286032448d8037006a0e346398801117a00cc49b8959016a249a064c92f00fa250c0648927006624dc2848e511225032603e80c881ab248c03e82ef128502d62fc841701a901f603e8927006624dc49784ff1906244a03ec033126e343c03e8033126e24ac05e858d029d01f64a38033126e01f4068893e80fb1b6c1e687808073161407b403380fa249c05a80f10b8600dc01c80330ae615f42ba893b12660ee406f85cd0d2207dc4a586971a2624fa0fbc7710ede47fc0494033816a03c456280b51ae221ac078891700662db448d403381e201f449380b51762244c67e87e7006e00cc01a830f05d60bb415580f5187e0e3449f87311295037e43587e7016a03c401b80330e361c7c2fd8603060e24fc61f8916816b250c08980b51236037c49f830d0495037e05a891b125e0c3401b80391a5a24cc38b8503113e248c56685fd05a6037a05ac1f500fa249c0fb892f0a06248c53e83ff081e3b9c05a41f7926607d403e892703ee0c1c7268a7d081e104c05c8e4902be2dcc4bc41f7807200dc69641f59226142449741f38cf23632078c0f1128607cc48d830d054107ce0f9894701e2250c03e8927006e00cc188893303ee07d448b81fd0ef224fc3cd8c3e83fb24bc078894303e6251c18889330f0619dc0fe891f14ea06a41b841fd92960c4449982b300720e1c1fb827083eb24bc03e8927062224cc0fa891301e23aaa0faccbd063a07d43d280b283ef250c1838319062e244c48b897903ea41ac65e81fd01661e0c2c481f6862307cc4a380f1128600dc01c8d2d06320c5c489891720d60c421b8c50312450c4649182ef8a0624ba150c0f1128600dc01a8717113e225c5668233216235c20f9c0f10e6601f44938037006a00e415081f3113e225c566823305de246c5d182ea85df07cc44f8acd193e35c2150c94306320c34489891b04e6488c726427987fe0a2c26b4271974e24ea125c03700721a5c76a871683e703c438b894281e30f344a580f1126600dc01c81f3127e092c350893b1706252c2e18037006a21ac5668cfd117e09c448f8de320ae1504495891b181e2e6a138c2b518c6251c39385c3059a) (q (ReplayFast.packedGroup 6 0x24a452f8a730a3a04ac27e87151252079c5358a5f017e00d41f283ff07f60fc451281751df63e1c7358d3305ba08f4124819917a615cc2bb85f7145105d651281e71ed21c5c5428c7d1916226451583610c7e25f45b382dd033223cc2cf8b110ae61774513412b8e2a24a452f812b205a00d405f84d70a3a0f941ff83fb07e205d450881bb1df2062c44c8199165a252445941bb808a0ca40cec85307b5062e50389c5061a1c5c44c8b670b3e18545588e8082eb281c05f84d707ca40b47c38e6b1a660b748fa823d0332092477c889916ce167c2b985f71d0104ee10f87f882571c5452f8929025604e68168f6d05be00d405f8f8d076a243c26b813b034e0fec0334133857a102a095ca030e2a24a40228a5f22e20f6a048c5411c2a265472689c6811727c402dc503142900be0178a210116286c02d8a1d04aa285c5a789af00462854216806101ea190414a86df11121e744418c550eee2db44e39185070a05d450c408b804600bc5108777064a016c50e8b4f135e0a540118a15005e28843bb825501161d343a783af0cea04e403083df1b5a03d44e3832d070a265479187891032280c40081bb10a1022e0178a21011619cc7c3408b86c2016c50e8b4f135e0a54011802f14421ddc12a884d15ca0afc50c806101ea23140c5402f8256016c3998a1d142a2d3c4d78255052a00bc0458091132a04cc4648f2306c20e0c15a835906ae356447982dd0cda3c4a099c091132a285476d805b143a2d3c4d78a1504aa285c329881b110a30e42588c370d2200bc40c8805102e2cb4399808b025623a4099856b0e8102460488819169e26bc02d8a1d04aa285c3298091110630e450a8295033a15bc017873502560f141838309120e062e40689c681230244399802f01161c0c02d8a1d04aa285c32988050b3a066415a832d14e10246399802f0116016c50e8b4f135e04ac12a8a170ca6008c0c586910d921b043638445186a004404889c683171ccc1a2818b033b1ccc017808b00b6287412a8a170ca6008c50a8b4f135e23a4457874106c20ad41968c8305ae286447985a519e6271a0c5c733005e022c381812b00b6287412a8a170ca620142ce8199056a0cb480c82db05ae018c0c5402f942a00bc4f88505132a285402d8a1d04aa285c329802f1da222d43ce88af100a2d3c4d7832d120e28645a38199033a304c16b89c7056a11ca0cecb4f135e016c50e832d120e28641b0819d05660ad44e38e2d01e9067650a805b143a095450b8653005e3b444578805169e26bc1968733120e28645a381991162221461b869102560b6c05d818b8aba05162ca81f0805f2d3c12a812b0e6600bc08180bf065a1c8401a84331f1e0b6c48784db11e6062c57b402f969e26bc12a8a1700b6287414a812b0ca628544ca802f06c20d9c07a83b31e0900be017873a82670ad46dc84c706c20db41b781fd104a15e40cc82d705ba1e5c06080790e6e213c6ac412b80b6287412a8a170ca628545a789af1206286c1518577186e220459680ef1da1016e3038c610045012e329829500b5005e15a82d905ae23cc3e680751e2604ac00b80190165008e50a8021004641fc0308e1a804704cc50e8023028a2652011c02104aa285c38a81330096288450e80d11432008c07a8b4f135e23a4720805d05220c540a6d1e70a8a151c29185250c05008e010802313e21c54099804b1442095450e80d11432053450d8b4f190a0cb43cf85d4829b2d3c4d78255142e1a841858059138d04ce0108255142e1b6c0998a2116d6356c50c4133804627c409989c7033a01840a6419d969e26bc18a8995084e38c20a6c021112203d409989c7169e26bc14a8255142e23a43358a190d2e0a4446388bf118622143ce8c370dca195c0e44133969e008417089af061210a412a8a17071a159c50d858d004627c40998d33029a05d687b8c83132905361c68b4f135e0c2440c881510022c645da875d14061a44126855501e904ce5a7802105c226bc184842904aa285c1c685671436163401189f10266206440a880116322ed43af8a030a82134c26a824d09da0f5c7b880f482672d3c4d7802104aa285c2b38a1b052a008c4f890f7077a26541b08f151065008e01087150046012c12a8b4f0266271c50b89af24f6141450c899509ee107c50140239c3e008451084c70b620d1409989c704aa285c5a789af11d21324184817504de28642ba819d0522016454186a10d52171450d814d06c20d9c1b788bd117603d40fe8845100200ac1d987bb1552437c2db80ed00461c342674175898e2d3c20d41339c3e04cc5108e5f0042095450b8175064e1c8450c8b6b0c0e2872099ce1f00c204cc72f42c7a10e1d72090c3dd0241095671e82c700421dec3008caf169e011c12a83ff08ed095650a8caf04a90b1e20c8a1d0bf62ebc163441988321d5471e86db0f0110a650c8697135e271c26481c10f8e17943ae44078b0a3392163c4190eaa38f43c0824f0ed2265450c8e3d08321d543c085fb1736271c264866114061c84203871110420b1c2de4407885226bc0e08315080e200462a82ed018a2e9c2788a1b080a2d82203c8bd080d10663aa8b4f18c613440fd440792162e9c50d412188321b5a066c30d216e227c44b88a3159a08cc3ce82e905ce155c06681c5080e0bbc13887d110fa1ab432987a90242) (ReplayFast.packedGroup 6 0x3a6418f81fc811300bc50f8a1504de3982004c02f143e2854730802f143e16640048a2105b60224167871711322d9c59681f1017e04741b0836713ba0ad404e82dd143206640da8b11087a302208ec1f1005e287c0048a2105b63ab463e40fd817e47d204ec0091442166415a862d0e26042c09487d5181502262cc80091b86108c50d8a2105b600bc50f82b71916226428e8b671b9a0f9404484d8801300bc50f8a23001215cc38585750aee04746768a191436271c38983250c5a0c3485b882113ba225c1c282331c260ba40db914119ea0d3c1ee83d7017e29e415f4009805e287c16985990012271c6768195056628540178a1f0a12265431480bf063e4cd2035ca15005e287c159837710760a32004c02f143e288c00482a90556277403583830112017c42d81991a6611443d44089942a00bc1a48a1e80d700bc50f8a1500d61ea40cc838880d70ddc0178a1f22b2287438b88a30f3a227c5668885142a23a431f86570c8201ac53a8a1b143234cc04480fd04462c9c33d8969035a12042e789ae801300bc50f8a2322b2287438b88970466285447482b10c7e190450d8dc30012277415a806b14ea286469982231b0a19ec1c181ad0f95002638b8899103e228c3ce8897046620245b384c7070a34945f7809d0012167c1958177077e0d9403b84fd0f9105de32a865702d61a1403b834302fa0c3a004c717112e08cc5f7809d018a34941c288991012131c0cc8177075e0f1c00443af904201e416e8e8b01590ac60178a1f0e2e226440f889704662d9c2638a1511d21ea42cd819906560ebc4ee838517de0ac404e8008875f00bc50f8a150713017c1a4c0bf051901ae31f8641143616343608ab10aaa18dc1a4806a8013002427e87b6868b2b3c09543379aa208b2193c7cd0c7204346c4430b8b2a164c31984a1093e1d4c3e642dfa05a26520f8c2df1329024e328876b012608a40f88fd9163d0bee102812a825300bc50f8a17143604a46e642f197da21b2173c02f143e41cc5ac42e58506057c2548010856f0b6c15b42df805e1e8450f42d585aa135216dc02f143e0b4e1698317135d0b4e0178a15143e3984167c02f142a287c0ba828c857b15d442585cc844b27c402dc02f00b6287a0a9c605036208943178152856f00bc7a142b18af60ab4173420d86521814106428d8a1226520cfc60505a5065650a802f143e04ac28489111329063e049812a826304c47fe82b0829b105c27a407b85f63d2a01bc195138e00dc4ea82b7017a3c6c1fd81d6806f067c15b818f139a1ccc38e82f1139600dc5a789a700f6263446c89c90c0e1c846d5805d0522053407a879f158d09e628e84e309a905360a68e40833f0adc0c78b4f00f6011e023860107fe108421d840f04f245a20c7c2bd00f624e40c782cf13aa275c146819f13922d3c4d3807b131a01844e0872f08ba46a46f242cf851a1b6c167428d857a2742142c28d05090b3e399818f1ab50af663180d113a90ade4e189c91b2201ee03d87b9138d01ee641807a850b11542c68a7b09b236741eb86d5002109be20084b4819f07141c482e68077225c58c838d16962ecc44f8acd123a093c818803b05d61c2c15787bd05ca139c067424f862e07045aa42258cf2459a10bc8c30f3a15b2102c6c90125078e05d867915e1072e33787088373225c1198b19113225440dc809a814b148c052418b82ca0e4460f417381d627c20a8c38d138504f62c8858f01660892098c1e103c6235c1408c4081ff011c804909880df093c03740eb898e095401780ff0e6603aa07fc0ff005e131c00e815081ff131c12a40fb826205ca04ac0ff005d00e60e586e28047025401180390c0e0faa04accc10047062c01180fb012a008c01c8934812b284401c89a309fe28ba011c18b0046062c10b818b0072025468a813c812b062c01c92730d16150410291b6807302540c580391c621e04785803999062ebc01c818b14b6181c98f4255831601bc0114039831638f43c0825504de2884300803900dd09be0c582550c0209bc4b885e90e4244145178a5b22a60ffc53382d31dce10fc28e8903244a2484256833684df180465783ea84ab32bc99641fd997a40720efc3711df906160c281de83e300741d382291fb218e4237853c839311e48c541bd8b120f642dc41bb856e2ffa0cec7eb05dd03a621984da803f00bc5a7801f01ea03a40cf82ab003a00840ce87330f0206ec06891b51a4e1ffc5968809070e150414240e9803a06743998781171e03a40e481bd1a2903a600e8021003e03d41c3836701d246d448588bb165a3004655919881d300740ce8733037a1e0200fc0ff01d233940ce8733003a1e040408b8f03e21c64377801f0bde135c0c88f0b1fbd07c65cd80e9833a1ccc00e8781004203a406891b481d30074010819f071a0674399878101fe07c40e480810a821a8448588bb14da46648c38743056a32c40748589051626020f8c0810a823954359806512c21aea0ddc9b1037626b20e4ca290376282a0cec19d0e3506ee2a1818b004106760ce818b0c0e00842a18733037617d416741bb8e6603ca0cec6070e6617d40c580f312e5062e00e802e827338a470d89ec815f0ffc0579176825704ac27e87151252297c09c89b102eb0114194819d205904e638a8a5f1252079c09c871514be24a405f84d50e2a))) (q (ReplayFast.packedGroup 6 0x204041871500c22d3c9a480ee80c32d3c044806118c6008c00f808101aa166405880ff012e34240418903006e02940108861176a414c45e851d0f3102460ce821280c3020409c808101aa1664030809123d1018604b80810546020c044890300c20d04052813480c303fc06a8083006e156c030802316d61af207fc0970112282451384ff00121ee44cd40d58e2a0354077c0a500b5035604080d501d61d5c0408083012e03bc5a78f0e81df1ccc3aa80f3012e020c15a874301de03fc128804681df030414581548113025c04080830252055c0c6873100423c3c0ab8081031a1cc40108097031e4d4c0418037032a0c2451f86a50d4e3eec631812907c2008c04a80b12356240c07787ff102e22ec74b90df16160824157854109de0314176808910be22c461e851d09aa134c81680c1211e33741fd82f1194a0fbc03340898b3a166c0f483c30246050c044419582ae02040c687310042025c0c79353012a04a463180230162020c8d58903006e1a840e0926101de0c243ff88bb05da39649ae418f831e06346318023012a020409480b1012e020c398802102ae46ac4818037071a0164232895d0eba0e6c46a851d117a22ec22f84d3100a2cb443783e51ae60c6c30c85a1024e05e42d9418f831a318c0118095010204a4058809701061cc401091ab12063eec305875c831b020406a80a5010204a4058809502ae025c8d58903010600dc01086491651055e0408cb502730ae40044129812a028e05185891961028e8c380a2821b14c400440a38146399475740a381460b0c03c80ac8147461c0518eae81ab024401140cd803a02f46ad409780c2024e01180a501a2356a048c0bd00110206040809481130f9c1774081859a02040458092810302241668080811302240498db906aa2fb47ec8a9508fa18fc04880970d22008c28e801f0a7a324c0fc40a5803a0022050cf850011024e04b8089019a024c312835b04b2015426983f519d1024e1668089012e0334040c00901022a82048c09701120b340488093021a0332049c3f11289024605082cd012e02240488067031a024c05280cd858631c40e740a5859a02840488067031a024c22590850011024e0518db90b26112c9ab409181420b3404482230126134c26a80910e220b0c1ec92b08127022405080a506f2088c03280931efe0b0c550853c8127022405080a506f2088c03282cd0696024c29e40a584460d5c1ad871105864ac455083dd01a9028604b86211961025e0448c41012e0024040c2290446020472a90cd002212847cb86e106aa36e204bc08918820024049871118b60b0a049cdb902320d7a048cdb901460d7a044c08906a20b346dc808b82320022044c0090106007404083b704f61f3480b844d2109020e15d80950012020c6dc86831dd614b4866811904464632041c321001202f4306407d857636e416680e080eb0d1c056406b81ea27a202dc02114b100be807863b0c6e1db425185da80330a7c12d4009805e287c045802f143e28541a4805b144201d469985371f0e14e4004802f143e01ac511813911b601f442d888b04462a543c18157003217dc35990cf08ae0c2c095406b80b6288403a81a9142e34cc0048703005e287c8ac8a1d0106286c447864100be01ac0cc81ad14d61ea2041c02f143e04ac02d8a2100ea14e454a8d33142a00bc50f850909ae265444983631f52089a03ac02f143e2854816828c80b7002449e873320fe379c0178a1f00b61ac4455878507520bec3b9405b801224f4399907f005e287c1a280090e6641fc49e802f143e016c3c286510255016e004893d0e6641fc6f38a15005e287c02d89f100ea25a41d38775082a142404982de80eb002449e82b51bce36e46e180790e6641fc0178a1f0106063c240802f143e01d450c80091bce24f46628a17056e225c11982b50e6641fc394872705b61c1c38188e9222a447c4e3838305d203340628a0309ea02b424f834706a60c9a03ac0091bce1634658893c8077165465040079822071c0be800717ed005e15d8ce5156216442c7842f01c23a341824009805e287c50a828d0252277415a80090eaa00bc50f8a1501da005c4e3808906ee089420880fd18d623cc4d780570472158403a8897014245ec58c855f11fe2ecc01d8e17143248cc10a84ee811300bc50f8a151cc200bc50f8a150012005c2648a21138e0c34076812913ba0ad447480bf205a29cc28e8479202e252407e8199135e0adc1738c7d1132227c44b854706da2cb459b8b190076098c50c853b014a18b450d40178252277415a802f143e0c7c0ca89af062e005c0ff80891442089441d80bf08020d8413a84d881130c7c09489dd002e02240ff4017832a0c7c09489dd056a00243aa809106ee20ec00b4091832a26bc0178a1f142a285c02b8897163222645968b67063e0b84076812913ba0ad40048a21044a02fc0488097121e255450d4129805e287c169812883730acc7c383ad098504a60948a21005e287c50a80090a06142427e89f1132a05d401a902d135e14dc7c38057107606e44e341b5863e0acc7c383ad0ff9026e0ec890f166202ca001cb4b0556026c00183b882ef0e1c10b85631bc504a60048387142a0b6c1b38e830ebe085c8224009844a002450b802f143e285428484b71329047614585af0ba502762c585850cf2) (q (ReplayFast.packedGroup 6 0x1b2c3e78a4300c227a43769045070e0d9c59c84950d5615042b48547115e22a445a82a11c9a2004403879d0fea044c37983c120b20cf2030c00f00aa1b2c00482b50cde01843da809880c319bc15a806f03961acc81d806080df0ad40e5866f207601cc28d844d1172405c03740738222020c08c406f966a1f4c5928073002101861e98117015201ca02ac00f14bd00ee00789110d9500de01b902c803b003c88180cb13a500160028905003a469a00ac3e512190016004801d0796015408b8015058604641158595000a18f46a1803b0c56114c95d83b6800b003c00e83cb00aa045c359806f003a0f2c6628055000a00741e581170d66005408c82c3022201dc3118513227216fc6ac825903aa018203bc5950f62238c033801103ca37f200ac01500ed020e2c989611a890056007801d002a0f2c02a81110a1a215c5bf40158e4e00741e58055000a006c384801500ca258417288b880c3003c00e921d01ba1874393806080ef003c00e83cb00aa045c00a89610d661154289800500df1c9c2044015801e11542c9801d0796015408b811100ce00542898e55039211f455e8a5f07c61acc20e8120802b003c00e83cb00aa04440338cc508aa164c08b850d16fe362423d8df1002a08a4540921d00de1c9c03084d313fd01be0338b7f08f6134c06e4055803a0f2c02a845500ee1464393805b0fca2c9422a806e80ab003c00e83cb058601540c9835906ba1bc411183f9219a1b4c039c15f02b6146c29480ac80ab003c041801d079601cc393901706ea11340a286e100aa11d455e877f0812163437b4073803a020c1e58373202e0dd4226814500e61b82041c01d07960b0c041844d0c624632041c51b001e00741e582c30d22150434786e10a3a0b941af835904520d842bf812b07d101de00e83cb08aa2c9428c807300df01bc4b04073801e295c8668dd880df12a42c98223256209641ad854d05060052002c01d07960444287806f0232164c66280051bf22462002c01d079601bc08c85930a1e045c00280150506056423e88b8800b003c00e83cb00de04646628a57022e1acc52986911476164c28781110e061b0c2538a45000a23ac1f2847900ce4ac412982570c7e166c42c885f16ce2bf444f88810b921c5c36f81b7060e07b410189bc80df003c287801d0796045c0888a5b0e060b04115859515da0984359863f08fa015408f8a5300ce1f6c51d82571d0e2adc0db8b73185612745228005170221945b3859b07ca10d2030c00f003a296c37e8a56808f0dcc10d87cc806f29cc23c80fd059641ac80b90a88047074c11a8585086100867358008803f0aac3878bee801f01cc5a7801f001e0084631804700de025a010c01f004213448fe81fa80430294079401f801201dc481800f00c203d400e80bd00422d3c0118c8501620c1c190803708ba007c1558e97165a2fa203bc00f04aa03440078073169e033400f8073169e36ac066800f00c203d463183250eee008422e872f0106444200fc023014a007c03080f50e5601da066cb4f00e6018407a85e101a200dc6d58013019a0aac6318d1f004600841e5845d1d2e2cb46dc8279167103462f08b4f001e2032066c073019a004e4109021081e004a066cdc305e236e427184d70126033421e823d003a111a066c061214e23ba049c52f001101de010806108ba36ac03b408398b2020a03bc81d010501ce00789150011004e0ae84f0801f003c0498c63190624e2007c71501de024c00780770011003e0098093201a26b40078c831325003e0078c63141a018407a803706120e1c3aa90f7103220540048801163202f417b84b30b1a06dc03940c39632093204bc17300450256388813c8027320c0094077897602f2009c4dd09f6025c004801d00c203342c692330e262084009852f1ab5004e22a8ee50509003e0528077064200dc04a8a2b00c203d45a789b1001e03b40688a050936200440c88fb004622f412380210e5e34fc25980c32222385c348858d0026075c27d40d18e2a03bc03080f500ee0c8401b82ab169e26c404a8a2b001e0c5439780d1144e475c46940d1812a003c0768938812b01dc0078b4f13620c5407688ed00c203d463180230e5603ac1b389f3012a347c0108387012e289c1908037008e475c15588c50a962894582828f077e16b435481650cba05a204bcc6301a2008a04acc630046007c04b88bd014a018404a80f4812f003c030807701da28144008321093502566f1802080ef029403b8097145501de052802100ee018407a83870e5e1b6c04a8907222102565a789b100c203d40528021052a01dc5028387001e0c5407688bd11861f8c400879d09360ef41b083df182606640f781b715fe13ac0738e6480ef369c03080f5014a00841c3872f001e2d3c4d8831511da289404a8a270522025c5158e63052a231c45e88bf11863154442879d170e30dc37283c3024601dc24281650541025e6318c84812b003c0768f2f1271003e4cb8c83001d02268388008801f09540078725132d003e4cb8089001e320c5134089932e0cbc0528552801f265c01180eb13e6170c030800f0ffe0a9c7808061020602fc31483df215203a2007c99701d627cc03080f5165a0cb43a18721144a181c19a800e8107018407a803705563f8471d8e7d25e102060c3816e80c3025406a8089012e) (ReplayFast.packedGroup 6 0x16c39680e901ce06b412481a701d61db4059825d078e0dc40dc88bd18aa015404a81dd99c6020a0dcc8ff16960bba0c1c2a90d720ddc16b84c704a2019c12487cd04aa05ae726805481b30aa403585990706048414c8a7506ee0c7c81182d711e609440dc409b86ee408c5778f1305b20b7418e88f2806305bc263816501b212f40548031070604841398144806300c4068816f01b212fc26080d50aee059402d803d0136020c007872d0c9a039c48588bd11763154437816b01d6160437f8b8506221fb44188f79069a122c5fb416b82de036425e80a912220a640b7403182de03640b2805b0136003c041803d01aa1cb432680e9006215143b288bd1176315443783cf00b612fc260800f0106035439680e703860c443f68f79069a122c60d4031897e13042bb872d0c9a03a4073816b0a8e1d9445d886f0306070c188803083071cb40748547079d05ae073850124c6304206cc16500b6026c041803d01aa1cb432685770ff622f4485805b01d20354041800f1c7215142a385770e5a207c43287fb10e20e3c17787eb01b2084c0be8c1081b30bbc417872d0aee0d345fb83d11835026e0b784c701360152023ca75056a48cc389825b04a2163c033808b00ca011c446819509dd026e2cc820102de0126263827e807b16640b780d502ca080404f864d0c96026c02d80e90a8a151c01e80d50e5a15dc073838701b2020c007890b117a22ec3fd8583101221bc260816b041e0844024416b867a2fdc1b2873e81b3016c1c3816901d215142a385410e5a166491980e301a205ac410841d09ea03140c186910ae21d7406c88bd003a20045f74183883a0f1c06885771b6207e42f981b703ba03ac06486bf04ba060c260804882d713bc389858f246608b498b888d04de057c12d82511f0e0bcc03340e385660a4a04dc0d50b3208040b2816f007a0ccc0b582a50546026c89691270be6074c3be80e306f62a340fc80e081370ccc07482b105660c7c139827912f2036c697809a854b016c068864d0c9615dc152839501d212f40548d3f117a200486f80eb0a0a02d404b42a581a20e5c15286a50d4e184c1ca80e7098212fc25c831103ea041c1b28924854b131c3969049097a02a413fc095028905ae06a86410c9619340b2816f007a016c396857701d2039c041800f054a03442278397117a22ec461904918aa20243ce805905720adc27284b90fee07d41b2816b04fe0cf215bc211056d0ae66ae82c4856f070c3d642a581aa059402d816f001e020c02d872d01d20acc15282b18a0a025a01ec03d0666044c15482b10a8205a472682988563016c263800f0106035439680e9028a0a9602d831f05121822151c4c700a90a2606d8288807b0ccc08982a9053200f43894299898e0512149c54102d21c4c919828f8b1e0a3607084ee851313dc054416f8b32027c04c863f012605bc14084d48043024c0108281850a0a042694285833a473400442819cda341c99f826e82df024c3a88b5f21cd01fe03f826e802f339400b859102de163c123842a84ff0f04107829684f7283450586431421080606a80cd0c8201da01ec5910b1e0acc18f8e99221e00f20ecc0d50c8603320adc0c50299032653580d1061203aa04ac5f1019100f62c28094804717c415981d906020bf486a807b02b616142c7888d0022156416c83a1007a008c33e820083b316440ec843080470c742d18023007a4294033868d06fe023a0e8c1d1051109e64bc827f04e509de18e86f484eb223c96740c99ca2032203dc2f500f500063218000813b162404e40098a320022137c5150011043e087800884c7142c00442618a5a002212dc53500110966287800884af144400442558a1a0022088c1110011045e08b800884a7112400442518a660022126c4530011091e2a78008847311540044227889a0022112c88f1dbd01ce039806a802700d400940c9816a032210bc0050c9d085619d8098805b00b403b42098d32034201dc03b00a907f6395865882e317fc0b8407b85f201ea0f9c5fd03e5021618f808483f711d413b4027804e16da012c0250b650196032888a83730c7c0dc409d9042027201cc2c1007107e62c7914083e316142f141ef850222520c9c323032507b68e380bc82a70ca40a941e985320342043c671010d07962c888a4807f161401f41db880601aa0ebcbd101cd075688080d483972e8403b41c987e63d4a0c9c0db032506762898008832b15fc004419383a6443c1818711017210748a082e509e9063e28d800882df1c442c881db0b1e05ba0c6c5890b1603820c3c72f0ebd05060be814082e7036c8a5416f81c20c12007c00f1d6d05a6007869c82cb003c152415f801e323a089c00f02250126007804882bb003c7774159801e1bb20abc00f1575055600786d0828b003c365413d801e103209cc00f0525027e007809e826b003c7af4129801e1bca091c00f119904860079326823f003c90e4119801e1fca081c00f1fcd03fe00792e681fb003c75940f5801e24a2079c00f066103ae00789ba81d3003c51640e7801e240206ec00f0f0503560078a4a81a3003c4e940cd801e2942065c00f0efd02f60078a568153003c5074099801e27f204bc00f1341020e0078a4280ef003c51c407393c634b44f0406f83464bd2030c00f014a001436d8a2d14ae27f402d851f00aa)))) (q (q (ReplayFast.packedGroup 6 0x6663968377056a00841c190230136082c7dd8bc310e220145ad8af90e2e0664532409b856a026a141c9f9155607fe2d589c2834b2a540ff40d7873e00ca057c5850bda035c0d28283015d026e139809a812330c47e38695090e052c04842cb9c6a3c4c7bb41f58fd207d2145c23905150b265d989c8858f089c0048245848a045c3594285858e1362048c09115d50a06518838713bd024e52a838713cd008601080931f0e14dc1bb8227050a1c8a010c0210127024c05282810ea2199c06e832485030294049828109a90b1e0048e6d04dd0a06049828085871f5430d428181820a0414ec29d14e90ade16e81a7056d0b065148a31057f0e9415cc5ab13910ade16e81ad02bd0abe4ef8d47118d0ab657d89da843308644f3402186ee0082152c0a501b90a8e6dc84e305b90a763a78b6501b901ee1598d41221e1f542fc807a852f0df4382428b87e21b72133c24d033904ce00d80d500b6020c0078c030afa478c60d884b0c2e2f0c2a3826707a204ca13ec7110b2a164c41c4255844e18ea122c111047637ec045423b8472164c31a41c5873a1aac0e282c6845f147c074421b8e22164c045835c841f019c12d87508403210c00441838b1a1b0c0c141ff83fe18d20cdc635033607fe1138066837b16145e641af844e06720d4c0b50255060e126863482e7225c58c889f110a22644378b67098e1a543968cfb186215040a58a8b233215dc320859b07162bac24383ed04d21dba0b3c6c514a905967578605051641ba0acc08b04dd03e618f81fe81df17fc07c80ea81031414074404f863e4054042401b81de006c03b80810212013a091c5850bce0b242dc4109828a01b402a410780aa012404c40d384b6019a057c1d30bbd013e04080990eaa060c00d807701d2035431f8083001e048c02781a901a602f406581d90a3e17fc057829d0df2041c141836110d204840b98144815f03a404c8755001e035404181a900ee034c05e80af0bfe147c06586d9053e08bc084836110d20e0c09082bb21860512057c0770bfe02ba084c75500ee0ad40d892e10ed9041e2ff87010db21be4141827d06b60d5c088871117be05c2069c57d0e5a1d540b780dd0bfe02bc0838541032a300c14e88bb10de034c084825b04a21d1c03381af04360062084c7510012439c22081bd08d6187c16186fb04160a0c1af40d384aa022c3a8858901a6439a083c5ff015e041c088808b0b1206f42dc817108f20672083c5ff04de063c12d8251037a11648f58067092e0a7c231404f8036060c0408123001e020c04c80d5021201ac068839703ce15f4396875500ee03a4073863f02b2231c39988bd1176230c2c187fb101221bc015879d0402013c1b0824506ca1d443a6825b04a203740d880670db600640b2820b08c1013e1cb872d1a7a0cf4027820f0476084432283110d0a041c2a284af16e90426035801b00ee060c040812303ce0354041857d001e1d5404c872d01d2039c17088c7070e22f445d88c30b061fec404879d098205643998109067a0cfc027820f0476084432283710622041c3eb8545038e46ba084c3612385013e260833d067e083c11d821109720c443fa88770f8a0a5c33183c1009e059c08442018e6618fc28e84690a421d2c3a880dd06c21b6c19e823b02c9056605e851f02b107e620281568247003c0418081013203543968183003601dc091806b0352077467291870b1212648c38ce50b12022c15d818d015a00c6168803083bb03ac3aa80d1024207040ee4031857633948c380310fa612940ca84131d2105be0b790e4835302a40b4934e824703ac06a8083001e048c0d441dd81a20324582412381aa060c0408099003601dc0fc8083056615f43968123117a300c0ee816882470acc09181dd95b603620d4d30301a102be2c58d1c812309a40484081803607740408097017a01dc3aa863f01261d2c05780dc8103077405e801b00ee03b40d4808083bb076400d80770c7e077208ec5ff02390776757828b22ed060e00d80770c7e060c0ee80811d5e06a414580bd22ee076208ec1b1175204742e041dd830605120e4c08b0159060e05281830132006c03b863f015e076406e84710179060e052805b0c7e006c03b84c700aa01b400780830e161c1c06a818303c215043ad88bd18aa07740e486cf080a2d844bc80d10382054c07541c980da020c20781c914fa03ac62e80d083bb015403681b703ba2d8420286cf0b120fcc0de83e283c30cdc27741dd836e18148d781e10a8205aa0c1c01b00ee162c691416f8e9a0944873416580a621e4331412f815213dc07440f98bce077206ccc450f4a1262040ca67028900f6220819c80631adc045401b8c7e03542cc809f040205940b7803d00620364263806b00b629d40c18081028a017c31f8a75098e1cb42cc80e9063e0ca407c80d101d60ab4157812f00362f6415188bd12162df4041804701510a8e2638c5500aa338c04185f11d7104be26380e901ce02cc1e38371025e22f462a805500920772097c72d19f61a9c0dc408180d60ddc154812f010107e618f8144825f07e409781a7053107e626382550116354402a4183807a01ac2cc809f0c7e29d41bb80d5040205940b7803101b2131c15482d705b21ae40408f13030607e414cc25100cd02063e687d3010107e606882af055a0aa416c82d7098e) (q (ReplayFast.packedGroup 6 0x199c0468cc28093002c02480210976051402a803b1b86021202fc667048a017c036c251058d017e1d582bb21ce0d641ae83a304460044033824d04b60282027c08d01a609ba024c00b00861b6c0108055237613743e78ed7061a0e3402f81db00921cbc1558503144a289c85b81c5009e225a02fc043003e002a027cb190466035a024c9f3138627dc10a838d061a226444b88a3163208cc3ce89d907261cbc69f8d27178e0e645c6849500060a84024401f8cce09141bb8a750f9a096c1288d7a802f010c00586670d5e16340c188e7047618dc11388211f0e330c12d826304b206940cd8221049208741d882dd002202cc73280fb02c1002e0108017021201540a2800b009e008402d80170212003c041814501aa1cb400f81530226077200fc0170086013c06a80d100b6007c45e8c5501de008404c80e900be0ac200fc04f01a2035402d872d01d2005c0218103176a2ecc00780a90a82007a027c043002e00840a280550bfa01b4055803b009d02ae01091bb1842005c010814500aa01b40558503057d02ae00b8021028a015403684ab03fd017e33b8a7504b6094403381b303c6017a024c16d0fea0b3a00fc6770bce20f462181bd1a0e3bc40c485850cee06740c7825b04a202ac0b88122802f005c02d80d50e5a01dc0ae8021003602640248083001e02bc0688103003e016445e88bb0996201443785a1178605e411b82c4815f01540a2816b14fa1504202924b1805007e02d872d00ee010c01080d10206016445e88bb01d61fec43782a902262f0c1bb801f04160d740888f13036a0adc14c40498042005c04c80430092015200bc021002e46ea04dc09b012309e40ca401f856a0ddc19491f515660b5c05d825120bd005e00b801f004202440578021003e005c04888971632140c5148c03144d02be28180ae812327e425592510b560c5c13a89c2802f02442818091003e00844fc872d01b6270c0958017117a2d6c28480571322064c4d54017804227e43968de30ebe27641c1801681b72ecc45e8b5b0a12015c4c889ab016a0152048c021003e036c048812a81b709b44e49217059102be02b8114812339440a2404797ea272a00fc01f008e00842a0812b0a06024204dc97901b606dc7b084f4812327e44fb84ab0b56270c0578383070e026c4ec40478256007c2a080430042011c048850313b2270c1868717112e08cc72b8e3a803f15040108a290256007c51382c1015e0e0c04d8280815f07e41fb401f8256008400f8042804f39340a2401f89ba289413689f31452150402389df012227242d582ab061a15dc35286a70eb21e440a38149003e38ec26087ff100233f45b388091032228c69e83430236015c1b286130422009c16285a0812348cc159828f0e25011e919804706ee2d940888f76811b09440d7404380860374044404381ba21740108091019a026400d80d50b4e1cb4057808301c604bc26e815b117a22ec45f8c5510de22145e18ddd011a0b8461b804315461a6c63c817d07a2071a046c091015e020c00d80cd10ba169c06e80d501c6056c39688bb117a31540108099025e13742be80e702420344015857d008631e40468d5d03bd056e463816e81c7024406a80af01062174396801b0042033403b804300aa137407188bd1176201462a886f1b9a31e46ee83c9104e04de4178fb881c7008442e8091015e015406a85a70e5a4d4446382cd00d502be42e80910b4e04dc07188bd117e200444281990b0a006c0668c3701d602bc58180b51dba048406881b703de00740ad82ec8333008402a40e3826e217404885a701aa037408180e302df13cc035413790ba024406a85a70042033403b8137117e221423680eb05b2015209bc09101aa21742d38103026e01ac071c0e30ec104de04880e9019a217406a89850152169c08182bb059a0a4c3b14103824233ea048c02102de0664081809110ba140c0a2805505a2002e0058136820742dc02b81031391066644b8b19113e2b34048885d02de07ac06e8021118e0664279888f113a14fc11e89e513c6150463c840509ea036c0a2419989e6279a048c16f0042024438b885d062e0454281827505a104561608103807626c2048c89716322264437885d02de07ac01088c7084a04ac04881150206279208ac85d02de0084212812b0122225c58c850302de21740f5802113f227d42eb8199242902460f588971632231c44f8acd110a22644378b671452289413688a725da04542bd809082df05bc42e802102560a7428385031452351c4cb8e5105710a764f9850900da2642141caab072505be0b7885d004204ac14e82828207223c7d886951f8e040c463853f07060c64139898e853b0a742818145050228a451280b51d79040e44788ff0d3e0bbc41786951f8e231c93881031f720e2a14ec85d20b60a0e4fc89fb050627d44ec83870ace09d601d89aa847b21741578275047a2614156423d8682378c4f3416f81ba08f40b780dd047a0a74872423d81ba0b4c0108d3b06ee0ad40da847d00ce08f491987130596163c05942d9816a0512169c3770e990a7612d8b32836b0ddc14e4137836a021434083fd110d002e3028cbd0362470c09b87451666002a168c1eb03fe27e2014c41700510b3e1e1880f077d08d62c685f903a608d421841c78816071c3ee882a859b00841c1809b0241) (ReplayFast.packedGroup 6 0x226444b88a3036a149c5968b190f3a0da46f188c7011a09941de409b800e0914003871711322cb407b8109113e2b3404d8144822b27b410081fc8213464c8fb40f7944e137c47b4041838a140c0e3400789ba001c00181090e2e22645b38b9d112e08cc44f8acd165a04540208a4713ae28c442a89bf180a15d415580db1bfe3b3462e8aa903ee124c29540418e2e22645b38b9d112e08cc58c889f159a03dc51989b30082272a07bcb2d06d204b451389cd01ee036c6ff8b8d055608542a28602825b2cb41b4823d136201044e441158e2e22645b38b9d112e2c6444f8acd13c627044f689a913be27847668171041e1734292836f03dd000e06f8125025e05340c887171132225c58c823302c62e3428480028213079c1108367000e117438b81fd1132225c45181b50a3a2d9c5968b190f3a2e745f483bd077e090423481f7030a04f2031c26116bd001e08a813b024a042409785750e2e227c44b8acd1632018c0038045044d001e09280df0e2e225c58c8b8d113e2b3444c886f05c2079c0708006822b04540228249092101160228628822b079c38b8899165a08845f480b101c30c741598db90e263bac271827d01c209dc056812d022909261b3871703de226428e8b2d09aa134c5f483f109c602c2110c22113c623744f689e10db601c2122c239025d047e052811e847f196c36f823f01dd075e0eb88e48487085c0a1423d965a37fc5c68088801b0e8c006423b8c7e0872080cb2d16321e7411d8be8807b2cb4437810101e2147401e423b8482242c2ec42398a06051a0e4c2bb19ca461c2c4818d00f2072211bc10d00cd089e284814a8273043409c4205821a135209cc26100cd04ce7ad86510ece081409c4005800a04ca0dcc00503710026004827a844300245344061801201820f6c00903d9000e002800280970014025410b800a042a10ec0051915053e002814e842f001458e4215800a33e2108c0050e7900ce0028032841f001444d4207800a0a42101c00921510806004864683ff001446941f98012233a0f7c00518f907ae004859683cb002424741e3800a14fa09cc009027107860028bc283bf00149a841dd800a2c1204fc009013d0746004847e838f002430e41c5801225ca0e1c005190d06f60028ddc836b001465441b3800a3faa0d7c005265506b60048d62834b0024912411f8012047a0cdc00923d104660048118833300145b4419380124c320c8c00925890626002921e830f00249604185800a13a2015c0050055060e002839e82ff00145a5417d800a207a0b8c0051b0105be0028bb282d700145da4163800a1d720b0c005067d056e0048a4c81970024065414d8012275205ec0090179052e00489a2828f00244ff41438012294a09dc009148904be0048a2e824b002452d41238012284208dc0050679045e0028aea822b00241c04109801228ea080c0050e7103ee002861881e3001430b40ef800a1cea071c0091379037e00489ea81bb001460191af11763de42da40db800a19742918c8a81af098433482c6800f00240028a4510960bac3ec8271106a2934912800680e3001438b88971632227c5668063113235dc2ba8b67165a034c451879d00e2050c1c88ca902760b3a038c0050aea212c031808900e20dbc3fc812518f9034e002865f0e76090c2ce40c3801228ec36d8a4d17f6085c1c58c311f8e09a4246817f02961a2205cc233018502be0c185ca815718fc058858d0d5e17c406340a1821a0082048c5f30c362a2c20b87ef01be07440ca408d800a22da044c00505790206004851680db09fc02a4063800a1aac135405f82223624122404f833a08e40ac400580120012024c0a909ee0262021c58d008617e420b8610808b09e40c2897880430654010404383ca05340788cdd20ba08e40c7402184ce09bc08b8010803f30c41c5854100790026052800880333374732806514b9005e431808280170c3476b40098016010c0048017174e017c2c38667017208ec11c86b50c7645b46758e470dd62c1a00bc00b0012010c00c85fd040d0026021800b002e017c33380210566007c183804500c609441138055011a00243898195206e43a4719401f8092010c005801700b6017c035838701d2199c010801f030e230c3ce804504a21d441b08ec7012e02840488054808b0124021800b002e12ec02f82b30042026407486671f0e330c12d808100ce025c8bf8289063e064416b86cd047245b200fc2b30a8205a43898dc30b260a3200cc0430016199c036800b0086199c12290e70de2006400f8b4d0452086c8ff401fa1ce0d6c111820e8033199c12290e7009e063c11182390b51005e02480d10242016c021800b0cce005c00f806b0e5e011418380c9003a006412882270ea20d84044875f040222ea044c5410119006604486671f0e330c12d8067053e0a5c0d68c7705ae00640598711212208e46de8202808b012402d80430016007c035872f00ee005c04185750226034409080210132039c36d814501561d7c1ca88bd118620043ce82f71c76349c06781c3018a03ac2728329008a1fdc0808163059d02ae02480e90042026402a814500b6010c005801f00d61cbc03b8017010615d408980d10242039c33385410ad215142a3808d01563e1c661881904b60f0c033828718ee0782055c8010ff6140417b40a184a2))) (q (q (ReplayFast.packedGroup 6 0x405c03387d30141001e01d8003005e0ad46218069005e010400381a914d60872003c12b0026464c00381ad0a3a029442e800300d200bc0368a6b0e2e226444b886f1632007c316910c80db02d40174041800e000c0178041014e04aa034c02f1ca204aa020c63f015e066a017c12b005e01b40348a6b000e029442e80410e2e225c58c80071dae0e340b18ebf0a06398a036c153005d010625b802f805e001c0528040805f001c1528003056a02fc01b804509aa135c03684790c7e066c80b8949026623cc01785950435001e052800680db02fc00182b5006e135453580c68053032c15a858700be30b4044802f032a18c40c7400b856a161c09840078016000c0658153056a01b433285870052017c003808901661b9c359406d819601b42fe8153056a01cc2c4858b0cf2022c03280ad14ba41541169017195a07ec03f40738bfa15947e2901700ce044405d81bb14b901b604e856501f1002e005803b848a004e01c80028017000c00580392375002e0098003007200ec0368a6b0e2e22645b38b9d11461e7444b82331632227c5668ed7071a05bc0da817f00e6002c2818b0b144a42bc5138c7302921732039c71711322d9c5ce889f159a2cb44d589f513e627dc02e80db037e14ea01dc31f000600e415a812b00da39240428073257500e605f902d09ae043413083f100ce25240d3808b00c9004e009812f02ea08e2014c05f005100d60d18038802705d48dd803b02ea079c36d800b002500a611586f10b2a405c334825480171b6c281806d001623b45128071144d004e0ba81e711c227d44f989c3061a42dc038889713ee2c6405a816b13dd000e0528003002600d479d8003002600a453540358006004c01a8a6a8027004c04381448027000c043801d009a000c043801d002601ec049c31903f1021e0ba80030076021c05a80030076004c186815303a100ee0ba803a8123074418981f88103071428481f88027020409581a100260202043c30d03d10206040800b00050206001801d02ea29aa02bc3191335004e0098029025500d6001845b0e3e18a4101902c8053000c22d827904e634bc72640138006004c18c803b02960acc01b401380760eec09582b300060384058803703aa0c644cd89a51e72263a003c5fd1aad000e0528007000600a40098143024a00d40c88b5722a6051c7e3815b004e020201ac003188a00a6003801302861c5c44b8233163222644378b67024a037c00180c3006a053469f84b312a238ec34881b7005213840914035800e004c00181430e2e22644378125112e2c645b384bb018500ce30d8095012200ca016ced3023500266fb85e700ae019c0608204800f0294001800722a6004c01a8717112e2c640168899165a064c141808709f20022043c0350006001c8a98092806b000c0038585002600b42f584171bbe3b74254915302ad00b600180070bd6021c8a98013004e12ec22e802d0e2e060444b88a304661e7404d80350c7e024a01ac003000e17ac2c2829b0b760ff41f981ab00ce02dc08780ad006a031460b409b83d6082201ac003000e454c98d402d8006001c0a98154804f17ac98a8c4300860412003c0a5000e02c404d809300260394003809b01ee00d40168717004e22641b08d2916ce189c62940f7a412226444b8b2d163208cc0c9818903c648b410c409b8026217400380e50026000c545854116ae06ca003c09b01ee004c0eb80e5020200b432980068203026c04980f78006105c04d858d01ca004c42e81db0e2e226444b8b2d163208cc0e18bc903c9010e05a804281271c5c44c8b2d0125001e009800713cd024e5f4931a800f004c52a8a370126001a079c31d0469039607280130e2e226459681c30212053c32981ac811f1ba432986a280f70c742fc807b235a023c10182d481cb004c001871711322cb40e1851d0976009c0c98d29000640b40b98d5481c70acc89f8712818f147410e409b800602362c6828b027d01ce1238e4c80af16147e2402383a60c74011403381e607c2009c01300da000a009c12b0006454c01982c3012a004c072809102bd00ce00181a10255000e0528002804f1c5c59781888007009c09d8125030e090c0138125030e000c02b8073024a04ec01d803280af009c09281870006015c039c14d02322e940d285ab02b5015e092813b077600ce0718057112e2c64485931502b5009e0198115006604ac0138717112e08cc04682a70a0601ca046c003041a0512044c5fd018d009e001931500661c5c44b8b19044a1504013407393ee183c1184069813a33b2019c00300570ffc5338eaf00c60b8c28e823a800f0d9c38b81fd011a22640038177165a0da45f4865d0799001e1c381b4800704ac04d8007000611740158a33147a278447881008057026c001845d000e00cc5238a0113da275c2ba836705561c5c44c8897114606d45b38b2d101200ac119879d01a6300408d81610282384a019c09b000611740038069006623d407b40338136000c034845d000e137438b8899113e225c5b38b2d159a2c641198b9d06d225d411e808d006501a622e89e311ba2704110871700ba07041278899113e225c0da8073159a2c641198089029201a2001c09b09ba000a019c9c30c1e0aac0c18032820327d410b871703fa226444b88a3036a149c08040f793ee02361b3871703fa) (ReplayFast.packedGroup 6 0x24000800f01aa0764002801701a1002e00480070002001400c80ff0016004a00cc19f002500160528019001e001c000808300b61a5c07480990026006c41f88af116222a462a88731632306498a800480370024000800700264c540ec4019801e001c00080e90106016c34b8013009a12dc0758097052a05b418a80191ad633440548367039201aa00cc0090002001c25b83ff0c7e07644438e75086e03d2009c0090002047a007c00900020332004c001001e041c0078009014a004a001c0010242016c00c808b000500660038361202e2b9c2a0803102b1004e0008013012e003c074801909fe00cc05440198032003c008c4bb196248cc00887d50b1e0984086808b00ca019a00cc001000e01ac02d8013012e003c074801901d6032c18a80ab21450066003800101d201ac02d8013012e003c00c80d1003a133485180a90f9e027a00cc023001d004e0528039000e00040ba80130192034402d806b070e0d9c065800f01562fa457388a9017205a2009c001000e01ac06580e902ea016c076800f05c203f40559046801f029400780550026028c00c400f800e0004009805b0032008400d800f003e00ac04c8025824208bc4ae401f8002016c00980190042003c06a8083005e03ac0e48103240a034200cc00100d60094003800100b601ac1c383670026020c2c38665174a4c5407580d10192044c09481c103ba1ffc34888090059004e00c801300a9006600f8013007203d2009c007000200a404b803501d60c5403b805b0106081c02e80e9003e0ccc0098001000e003404180770aea016c06a801b001e00641c8818b0a8e257409380dd0a4607d200cc001000e016c007801b01aa020c03b8575006e042c00c88af11621514402887305de375c09b80f0806f001c00685250a46087c0fb87f105de151406e40358002079c014809701d205b400f808300ee15d436d8035003a048401b80138026018201bc001000e003402d808301aa006c0078c1f12162574093836d1176230c291821f10de1e743fc80fb0786097c1674035803e00a418e8549032a05140008007003e0ad404180770aea016c00980d50036003c01e8865117630446638cfa8053001c00080e9003e01dc02d8083005203ac01a809900c2147c007801900b2150472680d0806b00040758083008a004c068800f00b100a6000800701d2007c15a805b1222048401b809900c2147c00d800f12b9007e000800d000e01ac012805b070e0d9c04180770aea03a4030801f01d601741038029012e3cb4720816d062a206440b8211100a2cb4233853a8053001c000806b00b600a40b48ead208900a6000800701d6011481681290a3a4cea012c001000e016c00d800f2099007e000805b01d201dc0ba801f01c203d200fc001000e003404b806b070e0344089801d205e428c8f38819102a11a432f852510022c640fb80cf03710066000800700b603540078c90801b00040734007800202f2001c2b50fa62d245a6826e8003029400c800d000e000c15a801f060e000433f845a8003007c00680070aa2001c00e845b0006015c0f98cc503aa000418c899e803f003400f800702a9007e014801f004a1c5c44f8acd110a22644378b2d00060ccc4848a47248a293c52a8167043a03bc55181e1037a08fc0938f7908be07d2014c01f0052009438b88971632077c7dd9261000242d2018c26104a60672014c12b004a217438b8025001a4c5444b8b19035e1504006800309de06346584025800e00947de8025098e003401491bb0e2e225c58c800d000600ac2838007133626745fa898c80570ad467291870b12063404580ad03e600c406c4029800600863328587185a2e9402f8029004206540c7846f202d0096095801f0e2e225c58c8025005628040a89214805700ac006402f836217fc08e85d10d0e03044a44025803e1c5c44f8acd001a000c01289f7140212ac8ef81990b8e15042028e9119c9009600681c90005007e0018cc5001b003400cc00703d90036003800d028900562c682b5034607340cb400d802a00340958003000e48cc65880e30fde018c2c790170031005600182b515620032008cced24661f542c7808b050900360528011003e46ac058800d000e116c00380150395007e00f80070101007e00381450006003415a80d700be405c3e688f30545004e15a80d700be405c3e987cd0042088c11b400d801a00460038144801b04ac052801f000e003400891ab0126005451b8a33147a000451a4011801a001c001802f03a202440088a37146600d451e40118006007c003800d005e024410e871711322d9c5ce84c7165a03bc1b0851d000613740f382b5004200443e982290ae6158431e806f04ae013a006c0130019005610e87170a3a226400a84d2801b46ac26e801f098e079c003800d2412007444c8897043a2d9c58c8b9d002228cc42a80471469004659680ef024e2d9c2ce80d308ce009412584c502f605f2006c003056a0c740068549032a364c00840138026000a00fc007003e1b6c047801f0ca628cc36d80b1000e000c01780a503a202443a48035871a085a00fc0a5003d00be15a831d006a339403e859304fa0bfc2718074803f02c40f38007003e290451b8749012623f4038401f8006001c15a805101ae017c80b806706b2030408690f080270ad402880d700be)) (q (ReplayFast.packedGroup 4 0x21bc18d8189022e0d841b7820b043e1db43f8825d042605e460e40118006001c0068013001e000400a800902ba01dc00580d100b6169c733839711760ce44ae8c97165a0f5422f818906d20dac02988350886120c64d400b800a002c20380168017001400b800b00220152005c0090006004c00280150002001c00b80110132057402d85a7003203ac896800b0706091c01e919680330024001800f000e0054000807700b6169c2368881165a122407440178026001c0008009000601ac02d85a720990056001800101a9004e0018007001200040ec4003800203a400280010006454c013804880070294002862d001e00140008007002601ac02d8077000603ac1c383670096032418a80971ca20152009c08d0009000e05280028017001400081352259000e000805b0026001400580f3002a000c02180548007001414580790116000c03281388027001c000800501e6010c005806b02d2411a005c00f000e0014000863f0ca600fc03b400580260294004800f000e000404180d50d2607640058099000a009402d401380260294000800f0106001406880eb0382032402d81210d2e07fc2f281628027004c2c38605168229bc31f83f3014a003c00380010026161c041805b0d2e41340e7806a801700040058013002e05940754017800e) (ReplayFast.packedGroup 1 0x14a00140008439002d000600080030012001c00680150026003c005805b0b4e01dc0ae801100d60ad4090810312ba325c45d845f165a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  intro h32 h44 h45 h52 h58 h59 h64 h90 h96 h100 h105 h112 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z998,Z4122,Z998,Z998⟩,Z1736,(R u100 Z2687 100)⟩,⟨⟨(R u71 Z312 71),Z3827,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),Z1958,Z2796⟩,⟨⟨(R Z578 u108 108),Z3933,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1372 u123 123),(R u44 Z2233 44),Z2911⟩,⟨⟨(R u1 Z809 1),Z4010,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1531 u96 96),(R u57 Z2503 57),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3632,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1037,(R Z4138 u45 45),Z1037,Z1037⟩,Z1798,Z2727⟩,⟨⟨(R u65 Z396 65),Z3863,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1210 u96 96),(R u71 Z1999 71),Z2817⟩,⟨⟨(R u6 Z642 6),Z3952,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u90 Z1405 90),Z2342,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z872,Z4029,Z872,Z872⟩,Z1571,(R Z2566 u58 58),Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3703,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1073 6),Z4154,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1852,Z2754⟩,⟨⟨(R u90 Z466 90),Z3885,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u121 Z1260 121),(R u57 Z2074 57),Z2843⟩,⟨⟨(R u7 Z688 7),Z3972,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1452,Z2382,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z907,Z4063,Z907,Z907⟩,(R (R u32 Z1611 32) u64 64),(R Z2593 u122 122),Z3437⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3783,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),(R u6 Z1915 6),Z2776⟩,⟨⟨Z516,Z3917,Z516,Z516⟩,Z1322,(R u44 Z2177 44),(R Z2882 u52 52)⟩,⟨⟨Z735,Z3994,Z735,Z735⟩,Z1481,(R Z2433 u112 112),(R Z3235 u64 64)⟩,⟨⟨Z948,Z4083,Z948,Z948⟩,(R u65 Z1685 65),(R Z2644 u123 123),Z3509⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3591,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1003,Z4126,Z1003,Z1003⟩,Z1763,Z2691⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3832,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1168 32),(R u7 Z1968 7),Z2802⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3937,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R u32 Z1380 32),(R u44 Z2242 44),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z826 65),Z4014,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1539 32),(R u121 Z2522 121),Z3318⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3645,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1045,(R Z4142 u112 112),Z1045,Z1045⟩,(R u100 Z1831 100),Z2733⟩,⟨⟨(R u65 Z408 65),Z3873,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1216,(R u71 Z2004 71),Z2823⟩,⟨⟨(R u70 Z661 70),Z3960,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u90 Z1415 90),Z2348,(R u57 Z3110 57)⟩,⟨⟨Z878,Z4034,Z878,Z878⟩,Z1576,Z2571,Z3376⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3721,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1089 70),Z4158,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1883,Z2758⟩,⟨⟨Z484,Z3898,Z484,Z484⟩,(R u90 Z1298 90),(R u44 Z2118 44),Z2847⟩,⟨⟨(R u7 Z704 7),Z3976,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1459,Z2399,Z3204⟩,⟨⟨Z925,(R Z4069 u112 112),Z925,Z925⟩,(R u1 Z1644 1),(R (R Z2616 u52 52) u59 59),Z3481⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3789,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1124 7),(R u6 Z1925 6),Z2782⟩,⟨⟨Z525,(R Z3921 u45 45),Z525,Z525⟩,(R Z1345 u59 59),(R Z2196 u59 59),Z2887⟩,⟨⟨(R u32 Z751 32),(R Z3998 u45 45),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1490,(R u44 Z2442 44),Z3246⟩,⟨⟨Z952,Z4087,Z952,Z952⟩,Z1701,Z2675,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,Z4130,Z1022,Z1022⟩,(R u100 Z1775 100),Z2700⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3839,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1176,(R u7 Z1976 7),Z2806⟩,⟨⟨Z616,Z3942,Z616,Z616⟩,Z1384,Z2317,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z834 65),Z4021,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1544 32),(R u121 Z2529 121),Z3324⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨(R Z1056 u69 69),(R Z4146 u112 112),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1838 100),Z2742⟩,⟨⟨(R Z442 u26 26),Z3877,(R Z442 u26 26),(R Z442 u26 26)⟩,(R Z1237 u26 26),Z2025,Z2834⟩,⟨⟨(R u70 Z670 70),(R Z3964 u112 112),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1426 u96 96),Z2362,(R u57 Z3123 57)⟩,⟨⟨(R u90 Z886 90),(R Z4040 u112 112),(R u90 Z886 90),(R u90 Z886 90)⟩,(R Z1582 u96 96),Z2579,Z3384⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3758,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1097 70),Z4162,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1890,Z2762⟩,⟨⟨Z501,Z3903,Z501,Z501⟩,(R u90 Z1307 90),Z2161,Z2854⟩,⟨⟨(R u71 Z720 71),Z3980,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1466,Z2420,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z931,Z4073,Z931,Z931⟩,(R u1 Z1653 1),Z2623,Z3489⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3805,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),(R u70 Z1941 70),Z2786⟩,⟨⟨Z548,Z3925,Z548,Z548⟩,Z1351,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2899⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4002,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R Z1506 u26 26),(R Z2459 u64 64),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z976 u52 52),(R Z4114 u45 45),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u100 Z1721 100),(R u100 Z2679 100),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1031,(R Z4134 u45 45),Z1031,Z1031⟩,Z1783,Z2722⟩,⟨⟨Z368,Z3859,Z368,Z368⟩,Z1190,(R u71 Z1991 71),Z2812⟩,⟨⟨Z625,Z3946,Z625,Z625⟩,(R u32 Z1394 32),(R (R Z2327 u105 105) u125 125),Z3096⟩,⟨⟨Z845,Z4025,Z845,Z845⟩,Z1549,Z2541,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1065 6),Z4150,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1848 100),(R Z2750 u125 125)⟩,⟨⟨(R u90 Z457 90),Z3881,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u121 (R u90 Z1252 90) 121),(R u100 Z2049 100),Z2838⟩,⟨⟨(R u70 Z677 70),Z3968,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1433,Z2374,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z900,Z4044,Z900,Z900⟩,Z1586,(R Z2588 u122 122),Z3390⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3775,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1103 70),Z4166,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1901 u69 69),Z2767⟩,⟨⟨Z507,Z3909,Z507,Z507⟩,(R (R u90 Z1318 90) u122 122),(R (R Z2168 u105 105) u122 122),Z2858⟩,⟨⟨(R u71 Z727 71),Z3986,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1477 u125 125),Z2425,Z3231⟩,⟨⟨Z939,Z4079,Z939,Z939⟩,(R u65 Z1673 65),Z2633,Z3501⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3817,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1148 71),(R u70 Z1949 70),Z2791⟩,⟨⟨Z567,Z3929,Z567,Z567⟩,Z1360,(R u44 Z2226 44),Z2907⟩,⟨⟨(R u1 Z798 1),Z4006,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,(R u57 Z2496 57),Z3292⟩,⟨⟨Z985,Z4118,Z985,Z985⟩,Z1727,(R u100 Z2683 100),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z999,(R Z4123 u45 45),Z999,Z999⟩,Z1744,Z2688⟩,⟨⟨(R u71 Z313 71),Z3828,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u7 Z1962 7),Z2797⟩,⟨⟨(R Z579 u108 108),Z3934,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1373 u123 123),(R u44 Z2235 44),(R u57 Z2923 57)⟩,⟨⟨Z814,Z4011,Z814,Z814⟩,Z1534,(R u57 Z2505 57),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3633,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1039,(R Z4139 u45 45),Z1039,Z1039⟩,(R u100 Z1826 100),Z2729⟩,⟨⟨(R u65 Z399 65),Z3864,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1213 u96 96),(R u71 Z2000 71),Z2819⟩,⟨⟨(R u6 Z647 6),Z3957,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1409,Z2343,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u90 Z873 90),Z4030,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1572,(R (R Z2567 u52 52) u58 58),Z3372⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3706,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u6 Z1074 6),Z4155,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1874 u5 5) u45 45),Z2755⟩,⟨⟨Z469,Z3886,Z469,Z469⟩,(R u121 Z1261 121),(R u57 Z2078 57),Z2844⟩,⟨⟨(R u7 Z694 7),Z3973,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1454,Z2388,Z3198⟩,⟨⟨Z913,Z4066,Z913,Z913⟩,(R (R u32 Z1612 32) u64 64),Z2594,Z3441⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3784,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),(R u6 Z1918 6),Z2779⟩,⟨⟨Z519,Z3918,Z519,Z519⟩,Z1327,(R u44 Z2179 44),(R Z2883 u64 64)⟩,⟨⟨Z739,Z3995,Z739,Z739⟩,(R u32 Z1483 32),(R u44 Z2436 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z949,Z4084,Z949,Z949⟩,(R Z1687 u105 105),(R Z2645 u123 123),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,Z4127,Z1004,Z1004⟩,(R Z1768 u36 36),(R u100 Z2692 100)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3833,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1170,(R u7 Z1971 7),Z2803⟩,⟨⟨Z610,Z3938,Z610,Z610⟩,(R u32 Z1381 32),Z2304,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z828 65),Z4015,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1540 32),(R u121 Z2523 121),Z3319⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3651,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1048,(R Z4143 u112 112),Z1048,Z1048⟩,(R u100 Z1832 100),Z2736⟩,⟨⟨(R u65 Z411 65),Z3874,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1229 57),Z2005,Z2824⟩,⟨⟨(R u70 Z664 70),(R Z3961 u45 45),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u90 Z1416 90),(R Z2351 u45 45),(R u57 Z3112 57)⟩,⟨⟨(R u90 Z880 90),Z4037,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1578,Z2573,Z3378⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3746,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1091 70),Z4159,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1884,Z2759⟩,⟨⟨Z490,Z3900,Z490,Z490⟩,(R u90 Z1301 90),(R u44 Z2119 44),Z2849⟩,⟨⟨(R u7 Z706 7),Z3977,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1460,Z2401,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z926,Z4070,Z926,Z926⟩,(R u1 Z1647 1),(R (R Z2618 u52 52) u59 59),Z3483⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3792,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),(R u70 Z1935 70),Z2783⟩,⟨⟨Z526,(R Z3922 u45 45),Z526,Z526⟩,(R Z1346 u59 59),Z2214,Z2890⟩,⟨⟨(R u32 Z755 32),(R Z3999 u112 112),(R u32 Z755 32),(R u32 Z755 32)⟩,Z1491,(R u44 Z2446 44),Z3247⟩,⟨⟨Z953,Z4088,Z953,Z953⟩,Z1710,(R u100 Z2676 100),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1025 u5 5),Z4131,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1777 100),Z2704⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3841,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1178 32),(R u7 Z1977 7),Z2807⟩,⟨⟨Z618,Z3943,Z618,Z618⟩,Z1385,(R (R Z2323 u105 105) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4022,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1545,(R u121 Z2531 121),Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3668,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1057,Z4147,Z1057,Z1057⟩,(R u100 Z1841 100),Z2745⟩,⟨⟨(R u90 Z450 90),Z3878,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u121 (R u90 Z1246 90) 121),(R Z2033 u36 36),Z2835⟩,⟨⟨(R u70 Z673 70),Z3965,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,Z2363,Z3158⟩,⟨⟨(R u90 Z889 90),Z4041,(R u90 Z889 90),(R u90 Z889 90)⟩,(R Z1583 u96 96),Z2580,Z3385⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3759,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1099 70),Z4163,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1892,Z2764⟩,⟨⟨Z503,Z3904,Z503,Z503⟩,(R u90 Z1309 90),(R (R (R Z2164 u105 105) u108 108) u122 122),Z2855⟩,⟨⟨(R u71 Z721 71),Z3981,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,Z2421,(R Z3210 u122 122)⟩,⟨⟨Z933,Z4074,Z933,Z933⟩,(R u1 Z1655 1),Z2624,Z3495⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3806,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R u70 Z1944 70),Z2787⟩,⟨⟨Z555,Z3926,Z555,Z555⟩,Z1353,(R (R Z2221 u108 108) u123 123),Z2902⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4003,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u90 Z1512 90),Z2488,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z977 u52 52),(R Z4115 u112 112),(R Z977 u52 52),(R Z977 u52 52)⟩,(R u100 Z1722 100),Z2680,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3617,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R Z4135 u45 45),Z1032,Z1032⟩,Z1784,Z2723⟩,⟨⟨(R u1 Z379 1),Z3860,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1193,(R u71 Z1993 71),Z2813⟩,⟨⟨(R Z627 u69 69),Z3949,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R (R Z2328 u105 105) u125 125),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z849,Z4026,Z849,Z849⟩,Z1550,(R (R Z2562 u52 52) u58 58),Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1067 6),Z4151,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R u100 Z1849 100) u108 108),(R Z2751 u125 125)⟩,⟨⟨(R u90 Z459 90),Z3882,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u121 Z1255 121),(R Z2061 u112 112),Z2839⟩,⟨⟨(R u70 Z679 70),Z3969,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1449,(R Z2377 u112 112),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z902,Z4045,Z902,Z902⟩,(R u32 Z1598 32),(R Z2589 u122 122),Z3415⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3776,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1105,Z4167,Z1105,Z1105⟩,(R u6 Z1909 6),Z2768⟩,⟨⟨Z510,Z3910,Z510,Z510⟩,(R (R u90 Z1319 90) u122 122),(R (R Z2169 u108 108) u122 122),Z2859⟩,⟨⟨(R u71 Z729 71),Z3987,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),Z2427,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z942,Z4080,Z942,Z942⟩,(R u65 Z1676 65),Z2636,Z3505⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3823,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),(R u70 Z1950 70),Z2792⟩,⟨⟨(R Z575 u108 108),Z3930,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1365,(R u44 Z2227 44),Z2908⟩,⟨⟨(R u1 Z800 1),Z4007,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1517,(R u57 Z2497 57),Z3295⟩,⟨⟨Z995,Z4119,Z995,Z995⟩,(R u100 Z1730 100),Z2684,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3579,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1001,(R Z4124 u112 112),Z1001,Z1001⟩,Z1746,(R u100 Z2689 100)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3829,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,(R u7 Z1965 7),Z2800⟩,⟨⟨Z580,Z3935,Z580,Z580⟩,(R Z1374 u123 123),(R u44 Z2236 44),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z821 65),Z4012,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1535 32),(R u121 Z2516 121),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3635,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1041,(R Z4140 u112 112),Z1041,Z1041⟩,(R u100 Z1828 100),Z2730⟩,⟨⟨(R u65 Z402 65),Z3866,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1214 u96 96),(R u71 Z2002 71),Z2820⟩,⟨⟨(R u6 Z648 6),Z3958,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1410,Z2345,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z875,Z4031,Z875,Z875⟩,Z1573,Z2568,Z3373⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3710,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u6 Z1077 6),Z4156,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1880,Z2756⟩,⟨⟨Z474,Z3896,Z474,Z474⟩,(R u90 Z1296 90),(R Z2086 u45 45),Z2845⟩,⟨⟨(R u7 Z695 7),Z3974,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,Z2390,Z3199⟩,⟨⟨Z916,Z4067,Z916,Z916⟩,(R (R u32 Z1613 32) u64 64),Z2613,Z3445⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3786,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R u6 Z1920 6),Z2780⟩,⟨⟨Z521,Z3919,Z521,Z521⟩,Z1336,Z2181,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u32 Z745 32),Z3996,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1484 32),Z2437,(R Z3237 u59 59)⟩,⟨⟨Z950,Z4085,Z950,Z950⟩,Z1693,(R Z2646 u123 123),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1013,Z4128,Z1013,Z1013⟩,(R u100 Z1773 100),(R u100 Z2693 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3835,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1172 32),(R u7 Z1973 7),Z2804⟩,⟨⟨Z612,Z3940,Z612,Z612⟩,(R u32 Z1382 32),Z2306,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z830 65),Z4017,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1541 32),(R u121 Z2525 121),Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3661,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1051 u69 69),(R Z4144 u112 112),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1835 100),Z2738⟩,⟨⟨(R Z417 u105 105),Z3875,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1231 57),Z2011,Z2830⟩,⟨⟨(R u70 Z667 70),(R Z3962 u45 45),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u90 Z1417 90),Z2360,(R u57 Z3116 57)⟩,⟨⟨(R u90 Z882 90),Z4038,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1579,Z2574,Z3380⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3754,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1093 70),Z4160,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1886,Z2760⟩,⟨⟨Z493,Z3901,Z493,Z493⟩,(R u90 Z1303 90),(R u44 Z2128 44),Z2850⟩,⟨⟨(R u71 Z714 71),Z3978,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,(R Z2404 u45 45),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z928,Z4071,Z928,Z928⟩,(R u1 Z1649 1),(R (R Z2619 u52 52) u59 59),Z3486⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3801,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),(R u70 Z1938 70),Z2784⟩,⟨⟨Z527,(R Z3923 u112 112),Z527,Z527⟩,(R Z1347 u59 59),(R (R (R Z2217 u105 105) u108 108) u123 123),Z2893⟩,⟨⟨(R u32 Z758 32),(R Z4000 u112 112),(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1496 32),(R u44 Z2448 44),Z3257⟩,⟨⟨Z956,Z4089,Z956,Z956⟩,(R Z1715 u36 36),Z2677,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1027 u5 5),(R (R Z4132 u45 45) u112 112),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1778 100),Z2713⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3854,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1181 32),(R u7 Z1978 7),Z2808⟩,⟨⟨Z619,Z3944,Z619,Z619⟩,(R u32 Z1392 32),(R (R Z2325 u105 105) u125 125),Z3052⟩,⟨⟨(R u65 Z837 65),(R Z4023 u45 45),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1546,(R u121 Z2532 121),Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1060 6),Z4148,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R u100 Z1846 100) u108 108),(R Z2747 u125 125)⟩,⟨⟨Z451,Z3879,Z451,Z451⟩,(R u121 (R u90 Z1249 90) 121),(R Z2034 u36 36),Z2836⟩,⟨⟨(R u70 Z674 70),Z3966,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1429,Z2365,Z3168⟩,⟨⟨Z894,Z4042,Z894,Z894⟩,(R Z1584 u96 96),Z2583,Z3386⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3762,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1100 70),Z4164,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1895,Z2765⟩,⟨⟨Z504,Z3905,Z504,Z504⟩,(R u90 Z1312 90),(R (R (R Z2166 u105 105) u108 108) u122 122),Z2856⟩,⟨⟨(R u71 Z723 71),Z3982,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1471,Z2422,Z3211⟩,⟨⟨Z935,Z4075,Z935,Z935⟩,(R u1 Z1658 1),Z2626,Z3496⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3809,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),(R u70 Z1946 70),Z2788⟩,⟨⟨Z556,Z3927,Z556,Z556⟩,Z1354,(R (R Z2222 u105 105) u123 123),Z2903⟩,⟨⟨Z792,Z4004,Z792,Z792⟩,(R u90 Z1513 90),(R u57 Z2490 57),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z978,Z4116,Z978,Z978⟩,Z1724,(R u100 Z2681 100),Z3545⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3619,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1034,(R Z4136 u45 45),Z1034,Z1034⟩,Z1786,Z2725⟩,⟨⟨(R u1 Z383 1),Z3861,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1196,(R u71 Z1994 71),Z2814⟩,⟨⟨(R Z628 u69 69),Z3950,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u90 Z1403 90),Z2329,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z858,Z4027,Z858,Z858⟩,Z1552,(R (R Z2563 u52 52) u58 58),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1069 6),Z4152,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R u100 Z1850 100) u108 108),(R Z2752 u125 125)⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,(R u121 Z1257 121),(R u57 Z2067 57),Z2840⟩,⟨⟨Z682,Z3970,Z682,Z682⟩,Z1450,(R Z2379 u112 112),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z903,Z4046,Z903,Z903⟩,(R (R u32 Z1609 32) u64 64),(R Z2591 u122 122),Z3425⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3778,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1110,(R u6 Z1912 6),Z2770⟩,⟨⟨Z512,Z3911,Z512,Z512⟩,(R (R u90 Z1320 90) u122 122),Z2170,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z730 71),Z3988,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1479 u125 125),(R Z2430 u112 112),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z945,(R Z4081 u45 45),Z945,Z945⟩,(R u65 Z1679 65),(R Z2641 u123 123),Z3506⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3825,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),(R u70 Z1951 70),Z2793⟩,⟨⟨(R Z576 u108 108),Z3931,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1370 u123 123),(R u44 Z2229 44),Z2909⟩,⟨⟨(R u1 Z804 1),Z4008,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u90 Z1525 90),(R u57 Z2499 57),Z3301⟩,⟨⟨Z996,Z4120,Z996,Z996⟩,(R u100 Z1731 100),(R u100 Z2685 100),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3589,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1002,Z4125,Z1002,Z1002⟩,Z1760,(R u100 Z2690 100)⟩,⟨⟨Z315,Z3830,Z315,Z315⟩,Z1163,(R u7 Z1967 7),Z2801⟩,⟨⟨Z583,Z3936,Z583,Z583⟩,Z1375,(R u44 Z2239 44),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z824 65),Z4013,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1538 32),(R u121 Z2519 121),Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3644,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1043,(R Z4141 u112 112),Z1043,Z1043⟩,(R u100 Z1829 100),Z2732⟩,⟨⟨(R u65 Z405 65),Z3868,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1215 u96 96),(R u71 Z2003 71),Z2821⟩,⟨⟨(R u6 Z653 6),Z3959,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1411,Z2346,(R u57 Z3106 57)⟩,⟨⟨(R u90 Z876 90),Z4033,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1575,Z2570,Z3375⟩⟩,⟨⟨⟨Z188,Z3719,Z188,Z188⟩,⟨(R u70 Z1086 70),Z4157,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1881,Z2757⟩,⟨⟨Z480,Z3897,Z480,Z480⟩,(R u90 Z1297 90),Z2117,Z2846⟩,⟨⟨(R u7 Z701 7),Z3975,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1457,Z2392,Z3200⟩,⟨⟨Z919,(R Z4068 u45 45),Z919,Z919⟩,Z1640,(R (R Z2615 u52 52) u59 59),Z3446⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3787,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1122 7),(R u6 Z1923 6),Z2781⟩,⟨⟨Z522,Z3920,Z522,Z522⟩,(R Z1344 u59 59),Z2188,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u32 Z749 32),(R Z3997 u45 45),(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1485 32),Z2439,Z3245⟩,⟨⟨Z951,Z4086,Z951,Z951⟩,Z1699,Z2674,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3599,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1019,Z4129,Z1019,Z1019⟩,(R u100 Z1774 100),Z2695⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3837,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1174 32),(R u7 Z1974 7),Z2805⟩,⟨⟨Z613,Z3941,Z613,Z613⟩,Z1383,Z2311,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z832 65),Z4018,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1543 32),(R u121 Z2528 121),Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3663,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1053 u69 69),(R Z4145 u112 112),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1837 100),Z2739⟩,⟨⟨Z421,Z3876,Z421,Z421⟩,(R u57 Z1232 57),Z2019,Z2833⟩,⟨⟨(R u70 Z668 70),(R Z3963 u112 112),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1421,Z2361,(R u57 Z3118 57)⟩,⟨⟨Z884,(R Z4039 u45 45),Z884,Z884⟩,(R Z1581 u96 96),Z2577,Z3382⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3756,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1095 70),Z4161,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1889,Z2761⟩,⟨⟨Z496,Z3902,Z496,Z496⟩,(R u90 Z1306 90),(R Z2142 u58 58),Z2853⟩,⟨⟨(R u71 Z717 71),Z3979,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1465,Z2419,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z929,Z4072,Z929,Z929⟩,(R u1 Z1650 1),(R Z2620 u59 59),Z3488⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3803,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),(R u70 Z1940 70),Z2785⟩,⟨⟨(R u44 Z536 44),(R Z3924 u112 112),(R u44 Z536 44),(R u44 Z536 44)⟩,(R Z1348 u59 59),(R (R (R Z2219 u105 105) u108 108) u123 123),Z2896⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4001,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1497 32),Z2450,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z973 u52 52),Z4113,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u100 Z1720 100),Z2678,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1028 u5 5),(R Z4133 u45 45),(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u100 Z1780 100),Z2721⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3858,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1186,(R u71 Z1988 71),Z2811⟩,⟨⟨Z622,Z3945,Z622,Z622⟩,(R u32 Z1393 32),(R Z2326 u125 125),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z840,(R Z4024 u112 112),Z840,Z840⟩,Z1547,Z2537,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1063 6),Z4149,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R u100 Z1847 100) u108 108),(R Z2748 u125 125)⟩,⟨⟨(R u90 Z453 90),Z3880,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u121 (R u90 Z1251 90) 121),(R u100 Z2043 100),Z2837⟩,⟨⟨(R u70 Z676 70),Z3967,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1430,Z2372,Z3178⟩,⟨⟨Z898,Z4043,Z898,Z898⟩,(R Z1585 u96 96),Z2586,Z3388⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3763,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1102 70),Z4165,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1900 u69 69),Z2766⟩,⟨⟨Z506,Z3906,Z506,Z506⟩,(R (R u90 Z1317 90) u122 122),(R (R (R Z2167 u105 105) u108 108) u122 122),Z2857⟩,⟨⟨(R u71 Z726 71),Z3985,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1476 u125 125),Z2424,Z3225⟩,⟨⟨Z937,Z4076,Z937,Z937⟩,(R u65 Z1670 65),Z2632,Z3500⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3810,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),(R u70 Z1947 70),Z2790⟩,⟨⟨Z561,Z3928,Z561,Z561⟩,Z1356,(R u44 Z2224 44),Z2906⟩,⟨⟨(R u1 Z795 1),Z4005,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u90 Z1514 90),(R u57 Z2493 57),Z3291⟩,⟨⟨Z981,Z4117,Z981,Z981⟩,Z1725,Z2682,Z3546⟩⟩⟩,⟨⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨Z1035,(R Z4137 u45 45),Z1035,Z1035⟩,Z1789,Z2726⟩,⟨⟨(R u1 Z386 1),Z3862,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1202,(R u71 Z1997 71),Z2815⟩,⟨⟨Z633,Z3951,Z633,Z633⟩,(R u90 Z1404 90),Z2341,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R Z866 u26 26),Z4028,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1553,(R (R Z2565 u52 52) u58 58),Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3697,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1071 6),Z4153,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R u100 Z1851 100) u108 108),Z2753⟩,⟨⟨(R u90 Z463 90),Z3884,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u121 Z1258 121),(R u57 Z2072 57),Z2841⟩,⟨⟨Z686,Z3971,Z686,Z686⟩,Z1451,(R Z2381 u112 112),(R Z3182 u64 64)⟩,⟨⟨Z905,Z4047,Z905,Z905⟩,(R (R u32 Z1610 32) u64 64),(R Z2592 u122 122),Z3434⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3780,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1113 7),(R u6 Z1914 6),Z2771⟩,⟨⟨Z513,Z3912,Z513,Z513⟩,(R (R u90 Z1321 90) u122 122),(R u44 Z2175 44),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z732 71),Z3993,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1480 u125 125),(R Z2432 u112 112),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z947,(R Z4082 u112 112),Z947,Z947⟩,(R u65 Z1682 65),(R Z2642 u123 123),Z3508⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3826,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),Z1952,Z2794⟩,⟨⟨(R Z577 u108 108),Z3932,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1371 u123 123),(R u44 Z2230 44),Z2910⟩,⟨⟨(R u1 Z806 1),Z4009,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u90 Z1526 90),(R u57 Z2502 57),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z997,Z4121,Z997,Z997⟩,(R u100 Z1733 100),Z2686,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
