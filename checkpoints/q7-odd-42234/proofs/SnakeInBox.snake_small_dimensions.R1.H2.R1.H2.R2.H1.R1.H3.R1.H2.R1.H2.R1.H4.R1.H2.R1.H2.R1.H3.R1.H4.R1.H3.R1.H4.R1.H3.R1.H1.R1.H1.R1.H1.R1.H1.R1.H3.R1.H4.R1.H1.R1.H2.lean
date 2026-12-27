import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2464130 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3178765) (lf 286725) (lf 286725)) (node (lf 56627600613411) (lf 16912449553) (lf 56627600613411) (lf 56627600613411)) (lf 139100905971869) (lf 69825364451359)) (node (node (lf 1695879) (lf 3522875) (lf 1695879) (lf 1695879)) (node (lf 11879686315) (lf 14227767368) (lf 11879686315) (lf 11879686315)) (lf 15235342531) (lf 136905372803241)) (node (node (lf 101715094462613) (lf 3178861) (lf 101715094462613) (lf 101715094462613)) (lf 1482931) (lf 14027432139) (lf 139104127590605)) (node (node (lf 14966579355) (lf 15704563818) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 696393) (lf 17181909176))) (node (node (node (lf 873787397950718084) (lf 3293461) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920688686960707141640) (lf 138548666662936) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11732696719070832476190) (lf 1859683)) (node (node (lf 1812127763) (lf 3227973) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 139652204838996) (lf 3154468903) (lf 3154468903)) (lf 125908377247941) (lf 13355929156955920744490)) (node (node (lf 120407060603027) (lf 3375481) (lf 120407060603027) (lf 120407060603027)) (lf 103915996995733) (lf 6375989323) (lf 61030076833871)) (node (node (lf 106113677893785) (lf 12482723847) (lf 106113677893785) (lf 106113677893785)) (lf 11584825526706189451290) (lf 12765570287955625000986) (lf 140754468831420))) (node (node (node (lf 1368199) (lf 3309861) (lf 1368199) (lf 1368199)) (node (lf 32438613270563) (lf 105565196386356) (lf 32438613270563) (lf 32438613270563)) (lf 17114325151) (lf 1053967672365564066)) (node (node (lf 46732801187861) (lf 3277139) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 16643981414) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101424440460528091144) (lf 62129722712141)) (node (node (lf 2214830101) (lf 3359103) (lf 2214830101) (lf 2214830101)) (lf 104465954128022) (lf 5436465225) (lf 9372026984762365821102)) (node (node (lf 11476983971) (lf 16107233392) (lf 11476983971) (lf 11476983971)) (lf 35738222026805) (lf 6241869901) (lf 140754602934462))) (node (node (node (lf 1417373) (lf 3522861) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 12483084346) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595480224) (lf 128108474179749)) (node (node (lf 7822230220957885309060) (lf 3228003) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132503030849705) (lf 129206509461699) (lf 110016824868412175078228012)) (node (node (lf 14832607389) (lf 12080685108) (lf 14832607389) (lf 14832607389)) (lf 12953526453) (lf 6241820741) (lf 9445818464107210014928)) (node (node (lf 95119098552483) (lf 589841) (lf 95119098552483) (lf 95119098552483)) (lf 95509714816837451367415836) (lf 139103053766861) (lf 1157563659344281792)))) (node (node (node (node (lf 548883) (lf 3293453) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 92369177608216) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401632412) (lf 140202699612367)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686309) (lf 15704342600) (lf 11879686309) (lf 11879686309)) (lf 55530236715075) (lf 136355080077480)) (node (node (lf 828750302635278472) (lf 3285391) (lf 828750302635278472) (lf 828750302635278472)) (lf 1532083) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 1318945) (lf 16644087928) (lf 1318945) (lf 1318945)) (lf 9150449853405299277976) (lf 991305) (lf 68726792364093))) (node (node (node (lf 303109) (lf 3195163) (lf 303109) (lf 303109)) (node (lf 128104447402149) (lf 105564391079976) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117051) (lf 6778806307)) (node (node (lf 12013707411) (lf 3342663) (lf 12013707411) (lf 12013707411)) (node (lf 7449468967) (lf 131956025983066) (lf 7449468967) (lf 7449468967)) (lf 8412670172895966150788) (lf 131407411962059)) (node (node (lf 120409073901723) (lf 3473785) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571364) (lf 14027448523) (lf 69826438291535)) (node (node (lf 1335331) (lf 589831) (lf 1335331) (lf 1335331)) (lf 103916399648939) (lf 122610379350219) (lf 2089087))) (node (node (node (lf 684626317392527492) (lf 3309863) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 58827831861283) (lf 125356405981236) (lf 58827831861283) (lf 58827831861283)) (lf 11806208975238779568160) (lf 1603340847750594628)) (node (node (lf 117108257235091) (lf 3277145) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695688745) (lf 136355146301546) (lf 62125695688745) (lf 62125695688745)) (lf 58829979623499) (lf 59930565189677)) (node (node (lf 6241361941) (lf 3473791) (lf 6241361941) (lf 6241361941)) (lf 1515577) (lf 7583965257) (lf 62129856946257)) (node (node (lf 15235113123) (lf 16912539772) (lf 15235113123) (lf 15235113123)) (lf 68723570860085) (lf 68725718605853) (lf 141304359002305))) (node (node (node (lf 253969) (lf 3260721) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 138550948364346) (lf 1417261) (lf 1417261)) (lf 4765294659) (lf 1044961022799544484)) (node (node (lf 10268893331) (lf 3391845) (lf 10268893331) (lf 10268893331)) (lf 132504104607917) (lf 1053955576194228418) (lf 132507057873101)) (node (node (lf 4228128799) (lf 12885991488) (lf 4228128799) (lf 4228128799)) (lf 12953526441) (lf 121510330671253) (lf 9445818463007429755056)) (node (node (lf 125905692565667) (lf 14630469649) (lf 125905692565667) (lf 125905692565667)) (lf 139101174472891) (lf 1135028616763703500) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 3244303) (lf 1335429) (lf 1335429)) (node (lf 783718705347707014) (lf 10201137176) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356244527) (lf 1144036915530023070)) (node (node (lf 663569) (lf 3473729) (lf 663569) (lf 663569)) (node (lf 15906218149) (lf 17046683720) (lf 15906218149) (lf 15906218149)) (lf 55531042054213) (lf 61030211084331)) (node (node (lf 50029859676187) (lf 3457393) (lf 50029859676187) (lf 50029859676187)) (lf 12550824083) (lf 15906611405) (lf 69826572574827)) (node (node (lf 2214846489) (lf 17046741118) (lf 2214846489) (lf 2214846489)) (lf 33539064422427) (lf 1549304248150851608) (lf 1711436585126035516))) (node (node (node (lf 1351813) (lf 3522845) (lf 1351813) (lf 1351813)) (node (lf 128104447385737) (lf 125355600674856) (lf 128104447385737) (lf 128104447385737)) (lf 140200686117039) (lf 7181459523)) (node (node (lf 801725406134829203) (lf 3293515) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12819243183) (lf 15301656676) (lf 12819243183) (lf 12819243183)) (lf 56629748359235) (lf 1071986469458690250)) (node (node (lf 981886983952629915) (lf 3219847) (lf 981886983952629915) (lf 981886983952629915)) (lf 846777897163456660) (lf 13893198023) (lf 132507192090799)) (node (node (lf 2886000675) (lf 14630469639) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 122060556427466) (lf 210015244501054))) (node (node (node (lf 630801) (lf 3424553) (lf 630801) (lf 630801)) (node (lf 102816082665643) (lf 136351522422836) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744829) (lf 130307766132963)) (node (node (lf 99516339658901) (lf 3490139) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 138554572243056) (lf 62126769446957) (lf 62126769446957)) (lf 12175328513094859710530) (lf 62129722662989)) (node (node (lf 10537361557) (lf 1105925) (lf 10537361557) (lf 10537361557)) (lf 31339638497305) (lf 5704933443) (lf 1657386792661942320)) (node (node (lf 55528088969251) (lf 10201735192) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977629) (lf 8389369933) (lf 141304224751857))) (node (node (node (lf 385055) (lf 3424565) (lf 385055) (lf 385055)) (node (lf 7315234859) (lf 119859653066816) (lf 7315234859) (lf 7315234859)) (lf 5033746499) (lf 1612349146651181126)) (node (node (lf 10671546515) (lf 3408231) (lf 10671546515) (lf 10671546515)) (lf 8855301943827497320592) (lf 5167996997) (lf 130307900350637)) (node (node (lf 6375596059) (lf 14228168788) (lf 6375596059) (lf 6375596059)) (lf 16711622825) (lf 120960574849172) (lf 203416228479026)) (node (node (lf 125906229469349) (lf 835601) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021037) (lf 1135028616360984732) (lf 3326211)))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1597575) (lf 1597575)) (node (lf 31339370061863) (lf 10201382936) (lf 31339370061863) (lf 31339370061863)) (lf 69823350956063) (lf 761937)) (node (node (lf 1712273) (lf 3424579) (lf 1712273) (lf 1712273)) (node (lf 3288719403) (lf 128657088397396) (lf 3288719403) (lf 3288719403)) (lf 97926681115943859833552900) (lf 61030076801099)) (node (node (lf 10404224882845128286226) (lf 3359091) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608782356) (lf 5436465223) (lf 62129856897071)) (node (node (lf 4362346525) (lf 11274616839) (lf 4362346525) (lf 4362346525)) (lf 32439015923739) (lf 51133398278171) (lf 141304224653501))) (node (node (node (lf 319495) (lf 3359011) (lf 319495) (lf 319495)) (node (lf 8560118005452542083208) (lf 136350717116456) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 17114325179) (lf 15369789635)) (node (node (lf 29139004465171) (lf 3211601) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 138553766936676) (lf 16040452267) (lf 16040452267)) (lf 113263053914246) (lf 1071985919098699946)) (node (node (lf 2214830107) (lf 3441021) (lf 2214830107) (lf 2214830107)) (lf 12416508055) (lf 16040714439) (lf 140203773485231)) (node (node (lf 87650737709102135901454371) (lf 1106022) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 855787295844155546) (lf 120960977551514) (lf 141304358756543))) (node (node (node (lf 630829) (lf 3195179) (lf 630829) (lf 630829)) (node (lf 129205167038635) (lf 12482838586) (lf 129205167038635) (lf 129205167038635)) (lf 141300197695649) (lf 130307497681061)) (node (node (lf 6641530511650192507012) (lf 3408225) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 91882494649641645491191824) (lf 139654889193596) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 120410282221763) (lf 68726792429645)) (node (node (lf 12684894365) (lf 10200743941) (lf 12684894365) (lf 12684894365)) (lf 66524816023593) (lf 12470404363979179180050) (lf 132507192074417)) (node (node (lf 55528894308389) (lf 12080783412) (lf 55528894308389) (lf 55528894308389)) (lf 68723570810925) (lf 105181121517887267174711324) (lf 1157564759124410608))) (node (node (node (lf 1302673) (lf 3227961) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 131954281152576) (lf 4094009381) (lf 4094009381)) (lf 13356277955) (lf 13208364209366475784230)) (node (node (lf 2214797333) (lf 3359083) (lf 2214797333) (lf 2214797333)) (lf 3557187619) (lf 6241755205) (lf 132507057823949)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 1818774) (lf 25233924152)) (node (node (lf 8412526037914533249156) (lf 16107044881) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139101174472885) (lf 6376087583) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3195149) (lf 548869) (lf 548869)) (node (lf 56628003282983) (lf 16912621692) (lf 56628003282983) (lf 56628003282983)) (lf 7084401006900703232156) (lf 14967070927)) (node (node (lf 1433759) (lf 3277117) (lf 1433759) (lf 1433759)) (node (lf 11611234469) (lf 14630469704) (lf 11611234469) (lf 11611234469)) (lf 15235375299) (lf 136355549880548)) (node (node (lf 720660063086346376) (lf 3195245) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550840499) (lf 13758980293) (lf 139104127590573)) (node (node (lf 12819095703) (lf 16107044869) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 991317) (lf 16712007864))) (node (node (node (lf 1089541) (lf 3227927) (lf 1089541) (lf 1089541)) (node (lf 10920724715757726105608) (lf 139648178307096) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 12953575611) (lf 6913040483)) (node (node (lf 5570256915) (lf 3342661) (lf 5570256915) (lf 5570256915)) (node (lf 4228243499) (lf 125358956118106) (lf 4228243499) (lf 4228243499)) (lf 954875284410613892) (lf 13355938164155175485482)) (node (node (lf 120409073885339) (lf 3408249) (lf 120409073885339) (lf 120409073885339)) (lf 99517816152213) (lf 7449731147) (lf 61030076833839)) (node (node (lf 725166411895472272) (lf 12483354682) (lf 725166411895472272) (lf 725166411895472272)) (lf 11584834533905444192282) (lf 12765570287955624935450) (lf 140754468700348))) (node (node (node (lf 1630343) (lf 3162407) (lf 1630343) (lf 1630343)) (node (lf 58827831877675) (lf 12080185396) (lf 58827831877675) (lf 58827831877675)) (lf 9371810785588751483038) (lf 1876069)) (node (node (lf 83418980732527781374738436) (lf 3342675) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1450033) (lf 16912449638) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 62129722712109)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (lf 101167016493206) (lf 7583965263) (lf 1144046262788145326)) (node (node (lf 12013854883) (lf 16643981319) (lf 12013854883) (lf 12013854883)) (lf 68723839311931) (lf 8389369947) (lf 140203706269886))) (node (node (node (lf 1679517) (lf 3178801) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 128655343566906) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933327044768) (lf 130307497435301)) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 129207314800843) (lf 110016824881924623227781164)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416622761) (lf 6241820693) (lf 9445818464107210014896)) (node (node (lf 99517145063587) (lf 1187912) (lf 99517145063587) (lf 99517145063587)) (lf 106115557187765) (lf 139103053766813) (lf 3162371)))) (node (node (node (node (lf 548899) (lf 3326221) (lf 548899) (lf 548899)) (node (lf 11342766243) (lf 98966247473176) (lf 11342766243) (lf 11342766243)) (lf 9298010295745849426076) (lf 140202699612319)) (node (node (lf 139273) (lf 3375425) (lf 139273) (lf 139273)) (node (lf 12685025453) (lf 16107044936) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 136355549880488)) (node (node (lf 828750302635262088) (lf 3375473) (lf 828750302635262088) (lf 828750302635262088)) (lf 1466531) (lf 14832771277) (lf 9298240007367613317292)) (node (node (lf 35736342749213) (lf 16912449541) (lf 35736342749213) (lf 35736342749213)) (lf 1531963) (lf 598041) (lf 208915598770268))) (node (node (node (lf 565253) (lf 3244315) (lf 565253) (lf 565253)) (node (lf 128105521160359) (lf 11274879016) (lf 128105521160359) (lf 128105521160359)) (lf 12953575599) (lf 7181492323)) (node (node (lf 10403111059) (lf 3424585) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 136354072559706) (lf 7449600047) (lf 7449600047)) (lf 1026937276964839556) (lf 131407411962027)) (node (node (lf 120409073868947) (lf 3506553) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163571348) (lf 14027448519) (lf 69826438291503)) (node (node (lf 2617548835) (lf 1105992) (lf 2617548835) (lf 2617548835)) (lf 103916399648923) (lf 122610379350171) (lf 69826438225983))) (node (node (node (lf 756683911430455428) (lf 3326247) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 10994520702001000833058) (lf 12080431156) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 11806208975238779502624) (lf 1603340847750594596)) (node (node (lf 99516339626131) (lf 3359067) (lf 99516339626131) (lf 99516339626131)) (node (lf 62126769446959) (lf 138554169589866) (lf 62126769446959) (lf 62126769446959)) (lf 58829979639883) (lf 68726792478797)) (node (node (lf 6241624093) (lf 3506559) (lf 6241624093) (lf 6241624093)) (lf 35737953542185) (lf 101553901283135817486237712) (lf 1657386792662171728)) (node (node (lf 8338730055520019054755) (lf 17046683655) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723570860077) (lf 6241820749) (lf 141304358969585))) (node (node (node (lf 385041) (lf 3309873) (lf 385041) (lf 385041)) (node (lf 3288703019) (lf 139650460008506) (lf 3288703019) (lf 3288703019)) (lf 5033730115) (lf 1062975421309026468)) (node (node (lf 10671562903) (lf 3424613) (lf 10671562903) (lf 10671562903)) (lf 132504104607913) (lf 1053962173398221003) (lf 132507057873069)) (node (node (lf 6375612447) (lf 589829) (lf 6375612447) (lf 6375612447)) (lf 12953526425) (lf 14765695172) (lf 811091)) (node (node (lf 125906229436579) (lf 14630920282) (lf 125906229436579) (lf 125906229436579)) (lf 103916399665325) (lf 995415378645057692) (lf 3227907)))) (node (node (node (node (lf 1597573) (lf 3260687) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (lf 35738356244511) (lf 778333)) (node (node (lf 1187977) (lf 3506497) (lf 1187977) (lf 1187977)) (node (lf 15906349229) (lf 119860995244116) (lf 15906349229) (lf 15906349229)) (lf 55531042086981) (lf 59930565173323)) (node (node (lf 50031738724379) (lf 3482023) (lf 50031738724379) (lf 50031738724379)) (lf 1482805) (lf 8707854109071898132676) (lf 62129856929839)) (node (node (lf 4362346527) (lf 139271) (lf 4362346527) (lf 4362346527)) (lf 34638576115755) (lf 1794139) (lf 1711436585126035516))) (node (node (node (lf 1613957) (lf 3178785) (lf 1613957) (lf 1613957)) (node (lf 128105521225897) (lf 11275124776) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117023) (lf 7181459491)) (node (node (lf 1220629) (lf 3342667) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (lf 56630151028807) (lf 1071986469458690218)) (node (node (lf 981886983818403986) (lf 3375485) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416606375) (lf 14966972619) (lf 140203907735759)) (node (node (lf 3422871587) (lf 15301640199) (lf 3422871587) (lf 3422871587)) (lf 102816351084699) (lf 999920078253801626) (lf 1720444884026638398))) (node (node (node (lf 368645) (lf 3457321) (lf 368645) (lf 368645)) (node (lf 129204361732267) (lf 138550545711156) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744801) (lf 128108474425541)) (node (node (lf 117108525703317) (lf 3342685) (lf 117108525703317) (lf 117108525703317)) (node (lf 62126769446953) (lf 139654083887216) (lf 62126769446953) (lf 62126769446953)) (lf 113813212455107) (lf 62129722662957)) (node (node (lf 12684861595) (lf 1089543) (lf 12684861595) (lf 12684861595)) (lf 66524279119913) (lf 5704933395) (lf 1657386792527724592)) (node (node (lf 55528894275619) (lf 11274616849) (lf 55528894275619) (lf 55528894275619)) (lf 68723839311925) (lf 8389369885) (lf 141304224751809))) (node (node (node (lf 647199) (lf 3473717) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 125357211287616) (lf 3288703013) (lf 3288703013)) (lf 5570617411) (lf 1612349146651181094)) (node (node (lf 1237139) (lf 3424615) (lf 1237139) (lf 1237139)) (lf 8855301943827363070096) (lf 6241755211) (lf 139104127639757)) (node (node (lf 6375858207) (lf 14630469637) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 120960574849172) (lf 1859763)) (node (node (lf 125906229502117) (lf 1187942) (lf 125906229502117) (lf 125906229502117)) (lf 139100906021021) (lf 1826911) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3195157) (lf 1335443) (lf 1335443)) (node (lf 31339370061861) (lf 128653061865496) (lf 31339370061861) (lf 31339370061861)) (lf 69823216705583) (lf 761889)) (node (node (lf 1204243) (lf 3490115) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 131955623329876) (lf 3288719399) (lf 3288719399)) (lf 117111747289283) (lf 61030076801067)) (node (node (lf 10404368998033204142098) (lf 3391859) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363446580124630417428) (lf 6376005711) (lf 69826572574799)) (node (node (lf 4362346521) (lf 11275395112) (lf 4362346521) (lf 4362346521)) (lf 11584834534455804051498) (lf 51133398212635) (lf 141304224522429))) (node (node (node (lf 581639) (lf 3457315) (lf 581639) (lf 581639)) (node (lf 8560118009301034123400) (lf 138549740404776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866543) (lf 15369789603)) (node (node (lf 46732801122323) (lf 3342673) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 139653278580836) (lf 12819226791) (lf 12819226791)) (lf 44535120453701) (lf 1941613)) (node (node (lf 1946378261) (lf 3473789) (lf 1946378261) (lf 1946378261)) (lf 12819259543) (lf 16040845519) (lf 1144046262788374734)) (node (node (lf 11208532131) (lf 15704342535) (lf 11208532131) (lf 11208532131)) (lf 846779546229620890) (lf 122060489179290) (lf 140203773386943))) (node (node (node (lf 9887797121271134814212) (lf 3244331) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082649251) (lf 116560715481146) (lf 102816082649251) (lf 102816082649251)) (lf 7121298999747529801888) (lf 125909316706469)) (node (node (lf 7822122132367603810436) (lf 3473761) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91882494649641645356941328) (lf 129206375243971) (lf 68726792429613)) (node (node (lf 14832378013) (lf 10201636888) (lf 14832378013) (lf 14832378013)) (lf 66524816023577) (lf 1744981) (lf 141303419347177)) (node (node (lf 55528894341157) (lf 12482723857) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810909) (lf 121510733455565) (lf 1157564759124410560))) (node (node (node (lf 1695889) (lf 3359035) (lf 1695889) (lf 1695889)) (node (lf 7315234853) (lf 136352327729216) (lf 7315234853) (lf 7315234853)) (lf 13624713411) (lf 136905372803301)) (node (node (lf 3825410069) (lf 3391851) (lf 3825410069) (lf 3825410069)) (lf 3557187603) (lf 7315497029) (lf 132507057823917)) (node (node (lf 14966595743) (lf 835589) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 1622166) (lf 141303956185273)) (node (node (lf 8412526040113556504708) (lf 16107315312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139101174472877) (lf 8523604047) (lf 3547567))))) (node (node (node (node (node (lf 548871) (lf 3244301) (lf 548871) (lf 548871)) (node (lf 10846892702916925472774) (lf 17046683665) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 9298023808194401697964) (lf 17114587355)) (node (node (lf 1695903) (lf 3277119) (lf 1695903) (lf 1695903)) (node (lf 12684992683) (lf 15301640264) (lf 12684992683) (lf 12684992683)) (lf 1017924579749298371) (lf 1117024664621449384)) (node (node (lf 828750302635278484) (lf 3309933) (lf 828750302635278484) (lf 828750302635278484)) (lf 12148170915) (lf 14832738507) (lf 9298240007368016167116)) (node (node (lf 14966579351) (lf 16107217008) (lf 14966579351) (lf 14966579351)) (lf 136902151184537) (lf 696345) (lf 140754200363192))) (node (node (node (lf 73733) (lf 3424537) (lf 73733) (lf 73733)) (node (lf 10920724719606218145800) (lf 98967321215016) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691405487) (lf 7181475939)) (node (node (lf 10134659219) (lf 3211591) (lf 10134659219) (lf 10134659219)) (node (lf 7449468971) (lf 14630568026) (lf 7449468971) (lf 7449468971)) (lf 1026932878448541828) (lf 130307900334251)) (node (node (lf 102815008776339) (lf 3424633) (lf 102815008776339) (lf 102815008776339)) (lf 103916265447573) (lf 6375989319) (lf 69826438324303)) (node (node (lf 864779649745649808) (lf 12885426183) (lf 864779649745649808) (lf 864779649745649808)) (lf 105016045559979) (lf 12765561280206010400794) (lf 139104060407996))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827026554915) (lf 116560312827956) (lf 58827026554915) (lf 58827026554915)) (lf 1581121) (lf 59930162520101)) (node (node (lf 86321931657363) (lf 3424597) (lf 86321931657363) (lf 86321931657363)) (node (lf 26941189365801) (lf 17046683750) (lf 26941189365801) (lf 26941189365801)) (lf 43435877294147) (lf 68726792478821)) (node (node (lf 6241394717) (lf 3408255) (lf 6241394717) (lf 6241394717)) (lf 104465954029718) (lf 62127843418185) (lf 1144045712696787118)) (node (node (lf 15235080355) (lf 16644104312) (lf 15235080355) (lf 15235080355)) (lf 33539064504365) (lf 6241869853) (lf 141304359002361))) (node (node (node (lf 1679533) (lf 3211569) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 131953878499386) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602263833815416992) (lf 1062977070778040516)) (node (node (lf 1252017190627065862) (lf 3342691) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 106114751766697) (lf 129207314768067) (lf 132507057873125)) (node (node (lf 1302559) (lf 12483338298) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 5704818709) (lf 8892402629997261095088)) (node (node (lf 125905424130211) (lf 14227767313) (lf 125905424130211) (lf 125905424130211)) (lf 106115557187757) (lf 139103053717709) (lf 3187075)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745435815) (lf 102264782405656) (lf 11745435815) (lf 11745435815)) (lf 9298023808193998979228) (lf 17114587343)) (node (node (lf 270353) (lf 3408193) (lf 270353) (lf 270353)) (node (lf 15906250925) (lf 16643981384) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 1925227)) (node (node (lf 1269787) (lf 3408241) (lf 1269787) (lf 1269787)) (lf 1466515) (lf 14832738501) (lf 1957999)) (node (node (lf 2214846493) (lf 16912523388) (lf 2214846493) (lf 2214846493)) (lf 34638710399003) (lf 991257) (lf 208915598770236))) (node (node (node (lf 1122437) (lf 3277083) (lf 1122437) (lf 1122437)) (node (lf 128104447402121) (lf 116559507521576) (lf 128104447402121) (lf 128104447402121)) (lf 12953575583) (lf 6913024067)) (node (node (lf 12013723795) (lf 3162443) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 138553095848026) (lf 11879702699) (lf 11879702699)) (lf 1630279) (lf 131407411765419)) (node (node (lf 837756402579759250) (lf 3539321) (lf 837756402579759250) (lf 837756402579759250)) (lf 828761849185206420) (lf 14966989007) (lf 140203907735787)) (node (node (lf 2885984291) (lf 14227767303) (lf 2885984291) (lf 2885984291)) (lf 103916399583387) (lf 121510733373595) (lf 210015244632158))) (node (node (node (lf 237585) (lf 3375401) (lf 237585) (lf 237585)) (node (lf 10994736874783114616866) (lf 128654940913716) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 11806208975238511067168) (lf 1603336999258325028)) (node (node (lf 117108525670547) (lf 3391835) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605737) (lf 139653681234026) (lf 35737416605737) (lf 35737416605737)) (lf 58829979607107) (lf 68726792478765)) (node (node (lf 85837127663781805736280084) (lf 3539327) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35737953542169) (lf 114912791199888) (lf 1657386792662171696)) (node (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (lf 68723570860061) (lf 8389369941) (lf 141304358969537))) (node (node (node (lf 647185) (lf 3375413) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 12885491776) (lf 3020251173) (lf 3020251173)) (lf 5570601027) (lf 1062977070777794724)) (node (node (lf 10671562903) (lf 3457381) (lf 10671562903) (lf 10671562903)) (lf 7084346957107568115856) (lf 1679437) (lf 139104127639781)) (node (node (lf 2080595991) (lf 1089608) (lf 2080595991) (lf 2080595991)) (lf 16711688377) (lf 14765695124) (lf 811059)) (node (node (lf 99517413531813) (lf 15301640209) (lf 99517413531813) (lf 99517413531813)) (lf 103916399665309) (lf 1135028616763703452) (lf 3260675)))) (node (node (node (node (lf 1204359) (lf 3293455) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 119856968712216) (lf 26940786663461) (lf 26940786663461)) (lf 69823350956091) (lf 6376104017)) (node (node (lf 1319057) (lf 3522881) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 125358553464916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926090784102505085681668) (lf 59930565173291)) (node (node (lf 50031738740763) (lf 3506545) (lf 50031738740763) (lf 50031738740763)) (lf 33538930286629) (lf 1695823) (lf 69826572574823)) (node (node (lf 35736342732825) (lf 10200743943) (lf 35736342732825) (lf 35736342732825)) (lf 34638576115739) (lf 52233044189259) (lf 1711436585126035516))) (node (node (node (lf 73735) (lf 3211553) (lf 73735) (lf 73735)) (node (lf 6789194545579406164104) (lf 128654135607336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819325103) (lf 106993846205060452603936802)) (node (node (lf 15944596496403) (lf 3391821) (lf 15944596496403) (lf 15944596496403)) (node (lf 11745452199) (lf 131956697071716) (lf 11745452199) (lf 11745452199)) (lf 12027628456416746422278) (lf 1071986469458493610)) (node (node (lf 981886983952621714) (lf 3391869) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416606359) (lf 16040714443) (lf 140203907735727)) (node (node (lf 6644097059) (lf 15301927012) (lf 6644097059) (lf 6644097059)) (lf 855787295844221098) (lf 122060556427418) (lf 1720444884026638398))) (node (node (node (lf 368669) (lf 3522857) (lf 368669) (lf 368669)) (node (lf 102815948431523) (lf 139650057355316) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728441) (lf 128108474425509)) (node (node (lf 117110136316053) (lf 3318163) (lf 117110136316053) (lf 117110136316053)) (node (lf 91880723694654925561987088) (lf 138555109113976) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 120410416455883) (lf 68727060930637)) (node (node (lf 14832345243) (lf 139269) (lf 14832345243) (lf 14832345243)) (lf 66524279119897) (lf 6107586627) (lf 132507192107241)) (node (node (lf 29140078370853) (lf 11275477032) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311917) (lf 68725718556749) (lf 141304224686273))) (node (node (node (lf 647215) (lf 3522869) (lf 647215) (lf 647215)) (node (lf 4094042157) (lf 12885737536) (lf 4094042157) (lf 4094042157)) (lf 6644392003) (lf 1612345298024710182)) (node (node (lf 1302679) (lf 3457383) (lf 1302679) (lf 1302679)) (lf 1466419) (lf 7315497035) (lf 139104127639725)) (node (node (lf 10805829787) (lf 14630821978) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 14966907031) (lf 1851570)) (node (node (lf 6641602578041397330052) (lf 15704342545) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557138605) (lf 6376087631) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 3227925) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 131951596797976) (lf 26940786647049) (lf 26940786647049)) (lf 69823216705567) (lf 663585)) (node (node (lf 1812111379) (lf 3178821) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 136353669906516) (lf 4228259887) (lf 4228259887)) (lf 125907840311491) (lf 13355938164705535475786)) (node (node (lf 120407194837147) (lf 3424627) (lf 120407194837147) (lf 120407194837147)) (lf 11363464594523139899412) (lf 7449747535) (lf 69826572574767)) (node (node (lf 87045020344130017658339344) (lf 12080021511) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11584834534455804051482) (lf 50033349713947) (lf 139104127525053))) (node (node (node (lf 1122439) (lf 3178789) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034107016) (lf 139649252048936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866527) (lf 15772442819)) (node (node (lf 29139004497941) (lf 3162451) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 15704342630) (lf 16040452263) (lf 16040452263)) (lf 4899528773) (lf 62129722712165)) (node (node (lf 4093878299) (lf 3506557) (lf 4093878299) (lf 4093878299)) (lf 12013854871) (lf 8781650092566125297862) (lf 1144046262788374702)) (node (node (lf 11476967587) (lf 15704580202) (lf 11476967587) (lf 11476967587)) (lf 855786745484361882) (lf 1810525) (lf 140754603065566))) (node (node (node (lf 1679505) (lf 3260715) (lf 1679505) (lf 1679505)) (node (lf 129204361715875) (lf 119859250413626) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595545776) (lf 130307766132933)) (node (node (lf 7822230218758660702340) (lf 3490145) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 106114751783085) (lf 129207314784459) (lf 110016382146554406048989228)) (node (node (lf 12684861589) (lf 11274616837) (lf 12684861589) (lf 12684861589)) (lf 66524279021593) (lf 5704933397) (lf 141303419314385)) (node (node (lf 88253503491431971867082756) (lf 12885426193) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 95507501207548606221221916) (lf 139103053766869) (lf 1157564759124345024))) (node (node (node (lf 1302663) (lf 3391803) (lf 1302663) (lf 1302663)) (node (lf 7315365933) (lf 138551351017536) (lf 7315365933) (lf 7315365933)) (lf 15235326147) (lf 132506789388457)) (node (node (lf 84626873552489231146975240) (lf 3441003) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 3959840803) (lf 7315628109) (lf 139104396091597)) (node (node (lf 10671579287) (lf 1089638) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 14899789974) (lf 17181909224)) (node (node (lf 8412526040113757855876) (lf 16643981329) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 139101174472861) (lf 8523603999) (lf 3383707))))) (node (node (node (node (node (lf 286739) (lf 3260685) (lf 286739) (lf 286739)) (node (lf 10847144907794593103878) (lf 17046839422) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9298023808194401697948) (lf 14967070879)) (node (node (lf 1695919) (lf 3309887) (lf 1695919) (lf 1695919)) (node (lf 15906218155) (lf 835656) (lf 15906218155) (lf 15906218155)) (lf 1613893) (lf 131957033566376)) (node (node (lf 828746454143238280) (lf 3342701) (lf 828746454143238280) (lf 828746454143238280)) (lf 12148170899) (lf 15906480331) (lf 9298240007368016167084)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 5704851481) (lf 2072701))) (node (node (node (lf 172037) (lf 3162395) (lf 172037) (lf 172037)) (node (lf 10920724719606218129416) (lf 102265856147496) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691405471) (lf 6778806339)) (node (node (lf 10403094675) (lf 3227975) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 128657491050586) (lf 4228243495) (lf 4228243495)) (lf 1026937276495052932) (lf 130307900137643)) (node (node (lf 120407194820755) (lf 3449251) (lf 120407194820755) (lf 120407194820755)) (lf 103915996881045) (lf 7449862223) (lf 69826438324271)) (node (node (lf 864779649745617040) (lf 12886007872) (lf 864779649745617040) (lf 864779649745617040)) (lf 105016045559963) (lf 12765570287405265141786) (lf 1153060608667254972))) (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 119858847760436) (lf 58827831894059) (lf 58827831894059)) (lf 11806208975238779568176) (lf 55531981545509)) (node (node (lf 99516071190675) (lf 3178841) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416622121) (lf 131957099724906) (lf 35737416622121) (lf 35737416622121)) (lf 58829040083011) (lf 59930565189709)) (node (node (lf 4093878293) (lf 3441023) (lf 4093878293) (lf 4093878293)) (lf 104465551376534) (lf 7583965261) (lf 1974385)) (node (node (lf 12013887651) (lf 16912449543) (lf 12013887651) (lf 12013887651)) (lf 33539064504349) (lf 68725718605909) (lf 141304359002353))) (node (node (node (lf 918828892453732484) (lf 3244337) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944578930204834) (lf 136351925076026) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1597507) (lf 1062977070778040484)) (node (node (lf 10268893331) (lf 3375461) (lf 10268893331) (lf 10268893331)) (lf 132503030833321) (lf 981897982156300482) (lf 139104396091627)) (node (node (lf 2214846491) (lf 12885426181) (lf 2214846491) (lf 2214846491)) (lf 16711622837) (lf 12544200348022960848916) (lf 9445818464107209818288)) (node (node (lf 99517413499043) (lf 14228267092) (lf 99517413499043) (lf 99517413499043)) (lf 106115557187741) (lf 139103053717661) (lf 3195139)))) (node (node (node (node (lf 1204357) (lf 3211535) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 105563317338136) (lf 11745419427) (lf 11745419427)) (lf 1564735) (lf 17114587295)) (node (node (lf 401425) (lf 3440961) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 16912449608) (lf 12684992677) (lf 12684992677)) (lf 55530505183301) (lf 61030211084363)) (node (node (lf 32437673631771) (lf 3441009) (lf 32437673631771) (lf 32437673631771)) (lf 12550824099) (lf 15906480325) (lf 62129856929895)) (node (node (lf 35736342749209) (lf 17046683653) (lf 35736342749209) (lf 35736342749209)) (lf 33539064487963) (lf 8120770585) (lf 208915598639164))) (node (node (node (lf 1220741) (lf 3391773) (lf 1220741) (lf 1220741)) (node (lf 128105521160357) (lf 119858042454056) (lf 128105521160357) (lf 128105521160357)) (lf 17114341567) (lf 6913024035)) (node (node (lf 12013756563) (lf 3195211) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 139652607492186) (lf 11879702695) (lf 11879702695)) (lf 43435608825923) (lf 129207851638955)) (node (node (lf 981871590655615122) (lf 3187075) (lf 981871590655615122) (lf 981871590655615122)) (lf 846776247694688404) (lf 16040730831) (lf 132507192090831)) (node (node (lf 6644080675) (lf 14228185172) (lf 6644080675) (lf 6644080675)) (lf 105015911276699) (lf 122610245001371) (lf 210015244632126))) (node (node (node (lf 368657) (lf 3408169) (lf 368657) (lf 368657)) (node (lf 10994736881380318609451) (lf 131953475846196) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 11806208974138999439392) (lf 1603340847750348836)) (node (node (lf 117110136283283) (lf 3440987) (lf 117110136283283) (lf 117110136283283)) (node (lf 62125695672361) (lf 136355548954736) (lf 62125695672361) (lf 62125695672361)) (lf 12175256455500821782594) (lf 68727060930661)) (node (node (lf 10805813403) (lf 57349) (lf 10805813403) (lf 10805813403)) (lf 66524816023605) (lf 6107603027) (lf 13577312605488510795824)) (node (node (lf 29139809902627) (lf 10200743953) (lf 29139809902627) (lf 29139809902627)) (lf 35738221977645) (lf 6241820701) (lf 141304358904001))) (node (node (node (lf 253959) (lf 3391797) (lf 253959) (lf 253959)) (node (lf 4094009387) (lf 116561118134336) (lf 4094009387) (lf 4094009387)) (lf 6644342851) (lf 61029808365607)) (node (node (lf 1253527) (lf 3359079) (lf 1253527) (lf 1253527)) (lf 8855234388183685070992) (lf 5436448843) (lf 130307900350669)) (node (node (lf 4228112411) (lf 14227767301) (lf 4228112411) (lf 4228112411)) (lf 12416524441) (lf 14295793812) (lf 679987)) (node (node (lf 125905692598437) (lf 15302008932) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021045) (lf 1135028616763637916) (lf 3293443)))) (node (node (node (node (lf 1335431) (lf 3326223) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 125354526933016) (lf 31338833174565) (lf 31338833174565)) (lf 69823350956079) (lf 778321)) (node (node (lf 1450129) (lf 3547567) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 14227914836) (lf 1433647) (lf 1433647)) (lf 97926681079912863791333380) (lf 59930564976683)) (node (node (lf 50031738707987) (lf 3539313) (lf 50031738707987) (lf 50031738707987)) (lf 11363464596172608782372) (lf 5436465227) (lf 62129856897103)) (node (node (lf 2214830105) (lf 10201653272) (lf 2214830105) (lf 2214830105)) (lf 34638576050203) (lf 52233044189211) (lf 141304224653533))) (node (node (node (lf 188423) (lf 3277089) (lf 188423) (lf 188423)) (node (lf 8560118009301034123428) (lf 131952670539816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819325087) (lf 15772459235)) (node (node (lf 29138736029715) (lf 3178833) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819226795) (lf 136354743648356) (lf 12819226795) (lf 12819226795)) (lf 13893165251) (lf 1062978719843958954)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (lf 12819308695) (lf 14966972615) (lf 140203773485263)) (node (node (lf 6644129827) (lf 835591) (lf 6644129827) (lf 6644129827)) (lf 855787295844221082) (lf 999920078253801626) (lf 1720444884026638398))) (node (node (node (lf 630813) (lf 3162411) (lf 630813) (lf 630813)) (node (lf 129204227498147) (lf 105565599039546) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728433) (lf 130307497681093)) (node (node (lf 117110136348821) (lf 3375457) (lf 117110136348821) (lf 117110136348821)) (node (lf 91882494582086001678942224) (lf 139654620758136) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 129206509478091) (lf 68727060930605)) (node (node (lf 10805813397) (lf 1089553) (lf 10805813397) (lf 10805813397)) (lf 35737953443865) (lf 6107586579) (lf 141303419363561)) (node (node (lf 55528357437477) (lf 12080021521) (lf 55528357437477) (lf 55528357437477)) (lf 68723839311901) (lf 68725718556701) (lf 141303956250817))) (node (node (node (lf 9961593105864873607174) (lf 3211577) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 128655746220096) (lf 7315267629) (lf 7315267629)) (lf 97322144410151951708749891) (lf 1612349146650951718)) (node (node (lf 1253401) (lf 3539303) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 7315529805) (lf 139104396091621)) (node (node (lf 10805829783) (lf 15301640197) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 1818822) (lf 2039929)) (node (node (lf 8412490009117514285188) (lf 15704662122) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557138589) (lf 8523604059) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 3277077) (lf 1597603) (lf 1597603)) (node (lf 10920724719606218145828) (lf 136349643374616) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11732417495893935505438) (lf 1585318752055590944)) (node (node (lf 5570207763) (lf 3195205) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 138552693194836) (lf 7449485359) (lf 7449485359)) (lf 125908377182403) (lf 13355938164705535475754)) (node (node (lf 102814874558611) (lf 3252619) (lf 102814874558611) (lf 102814874558611)) (lf 11363464596172608667668) (lf 5302214727) (lf 69826438324327)) (node (node (lf 106113677910169) (lf 12080701492) (lf 106113677910169) (lf 106113677910169)) (lf 11584834534455803985946) (lf 12765570287955625001034) (lf 140754468831452))) (node (node (node (lf 1237127) (lf 3227941) (lf 1237127) (lf 1237127)) (node (lf 1400875) (lf 102266661453876) (lf 1400875) (lf 1400875)) (lf 17114325167) (lf 15772442787)) (node (node (lf 46732801155093) (lf 3227987) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 16107044966) (lf 16040583343) (lf 16040583343)) (lf 5436416071) (lf 68727060930667)) (node (node (lf 6241361947) (lf 3539325) (lf 6241361947) (lf 6241361947)) (lf 104465954128038) (lf 1712209) (lf 1080995317913600174)) (node (node (lf 15235063971) (lf 16107044871) (lf 15235063971) (lf 15235063971)) (lf 1548349) (lf 6241869909) (lf 140754603065534))) (node (node (node (lf 1417349) (lf 3309867) (lf 1417349) (lf 1417349)) (node (lf 129205167055019) (lf 125356808634426) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545760) (lf 130307766132901)) (node (node (lf 7822230220957683957892) (lf 3514795) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751783081) (lf 120410416439491) (lf 110016824881924623630434348)) (node (node (lf 14832345237) (lf 11275378728) (lf 14832345237) (lf 14832345237)) (lf 11511308769138242289688) (lf 51132995624981) (lf 141303419314353)) (node (node (lf 88255274378863047984037892) (lf 12886089792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95509714830349899919622172) (lf 121510733455517) (lf 1157564758855909568))) (node (node (node (lf 1433735) (lf 3440955) (lf 1433735) (lf 1433735)) (node (lf 90673421238059478307651620) (lf 139650862661696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13624729795) (lf 136904835899561)) (node (node (lf 88520954929301) (lf 3457387) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 100344827939109294114947140) (lf 139104396091565)) (node (node (lf 12819095707) (lf 15704342533) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 14899789974) (lf 140754200363192)) (node (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 139100905971885) (lf 69825364451407) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p2464130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd2657c4150f5d32b635e8c489023204403b4cab922623d43384ca98dee310a653c7c917f5237646f88dc994b1afc3c54b2996521a7a651c6cf0c9132862de878e993f0db42314c9d87921e3a64dc34f0ef12be6340877c8ffb23bc3fe89330f1520ce0068af9106524963bc86cf124932665cf878e992f2d0c4994c958e9625064a08c939286242a648c303076d323e5f5878e991b1e2c644cbeb0f5931c64928778973f2e7c49c4c6f98e232246374c8b97062362644c0950126321e077837302113216387862b0ce12cc631f8b3099070c241da4c818f8a2eda63fc6bb0f41314e2568c5298ef02cc63b4c7d819e0cba63dc67118f312b456f4c77890e15ba63ac1d9167931ce21787be98e327fc2c489e298df278c2c589d08d571aac1de4c6d8e1a1eb23fbc8f30fee251c3d64c6b8e861ac2634c6bb0c91319e05f831a98cb251c631c92711e53186077810898bf0f041ce49198ffa24643b84c5d803600743204c5b877e1e3a62cc2d30449315e0e4877498ab0b4c3a64c538e1a19c2628c9fb189f1c443d64c4d8bba16c261ec6250d7a30f2625cb1d0c9530f63888c3d0f593126312864a988f13a42dd4c45882a2e02621c7c70f4131063e3879e987f19043ba4895929a11243fdc7fb112930f64a087fd11ce192a61dc71f0ce130e65728c28986f08543a64ae595ca23aa61ac36706020ca2619c5490e9530c62a48752985f1c7c3394c2d891e1922615c5cd0f15124e31286c709261922614c6c50f19309e3128c258d7a19223f3c9310fcd308e0cd844e960b2c1403b4c2184f209cc2274c1f8d461a7c27a84ce983b02f418c4c1b869e0bdc1e0831695cf17cc2da48019002016a492cae712492bfe24886488fcb1f9457f4c198d8a1e2a60bc3d30f1d305605f831898271244608c64915ce23aa607c243049216842cf8113022e13342648afa8f6710543d948ad925e22b2203c47b0a0612a2202c40700c210125c2c7d5181a2dec37e8b84981b1e8c3d085e717592dee1fe8b7a98170da419f4c098a0e139a603c50d0945300e5ff87010e06300a602cbff0dfe1bf4601cb0d00ce30061fe87a297ff1e7c3d083fb16192ff60bb818308c12c362f18b0c97f710bc3e04bf992521de2437c20b06851fd643787f517ef248c3bc4bf58f461e842f18af497e70dfc3c04bf186921e025f7cbeb0f152fb61a4878297d72dac4994be99686239a20fc077083e2216409890911092f9e0f8867d0ccd2f9631b87748a3b146c28e4be385be116a40bc30307c60ca23f9c0770fe6205a5f0c3c907392f7e3b986b297bb04ac2dd4bdb92f62f244bb4bd986ce1e0a5ebc5f30f612f5623c84b897a71be40334bd187f21e8a42ac7fb10a92f3e39487ac90a3249c4284bcd96d6239a5e5cbc70f1d2f26015802912a12eb637e8bac978f2b944384bc58e2a2f0e31186709783188c33a4bbf8c461c543394b9588462e525dec30908720eda46bc7ad16d6235a5ddc2bb01112ee633d877c976f0d9c3c04bb59762223228ec51d0f592ece1bc878096f32de43bc4bb1926e21ba5d7cba30f5923a649b88e8975b1bfc0334b6d8ef21c545b64bab96a21eba5d4cba30f612e9e38f8678974b1fdc4924827925e209a5d1c9410ffa2e864908778973f1fdc4928778973b1ec429387ae973701dc08d880f105324c44144b998d9e2cf25cbc86d0ffa25043d84b9586120d025c9c9410ffa242c3a64b918942019a5c7c30106ce0d02429c3c30f1d1fe63fc8852971b1dc4436894312312e2e30184e30b752e263818066970f0e0c3bf4b858bca1e7a5c1c93712692e062fb87b096ff0c041b0834096fb13942dd48758ff621d25bdc3fb00cd2de6491893710de0c6a5bbc30106c60d0a5bac7d30f012dce1be878296e319345b7c8ed10e52db63d7892116d7250c4a04b69968624825b3c925124e243a5b2c6050afd2d8e2e1878e96c312cc33849518c461932011c95100460c341858020908f247c4234b5f86da1dfa5aec39b10f71ff443d4b5b8f921e7a5acc2f716af00a4013831a96ab0db43c04b538dda1e825a8c927128d229e48f88a6969f18ac3b84b4d895a19c25a5c30106ce0d0a5a4c7c907f21e825a3c82d10bb242442e4b4585ee0f2418b4b43928623ba5a0c50d00cd2cfe248864c967b188c3254b3b82c217bc28285110d6d2ce61fa80668a0f14142834b378532092a59ac8ad125e2272599c6690cce143c37d8066964f14e45934b3184c21ae2597c6250d7a1a7a596c6250d8a1a72595c6250d8a2bb434e8b29926623e64a188f8964f0afc044484d91de250c42645078a0e1e7a592c3ab0b692c8e12883b8964318ec3ba4b1f8e661f1c3de4b1d91d224dc4914b1b922623d258cc317162f07343354b15887a183c3e14b1382c20eda588c12b0b6923b63fc88ec961f19ac332867f03e92c362f0806696170fcc57a4b098d661ae4149850700cd2c1e26e8066960b203c581c05b0fd31fa44014b018e1e19ca57fc7e300192bf631e84e50d6d2bee006805b0fc624bc4004af9925e1f8a57bc8ad125e22da57ac6f50de6019a579c4e315e318242d84aef8d9e2bb61e9878c95d7003403b87e71262203a574c80f00ed2b9e3c58ae58fee24e2571c7710ef224644a1892095c311f423d86b095bf03bc2bd4add81aa15ba56dc02f014e0544096807900cd) (ReplayFast.packedGroup 6 0x2352466c96d11a1232e4b088cc9187256c46548c192fa230a45fc979118122264af88be81132594444403d805a00f2025c02d009501260168048804b022c01a8024803300640444017802e022200ac015011100864e08020920726bc01048e5934e0082471c9c9004123864e2802091bf273401048d5937a0082468c9ab004123364cf80209197265c01048c393720082460c9b5004122fe4cd80209113268c010407f80fe008203ec07d0041010e021802080830104010403d807a0082040c081004100fe01f802080b7222402d400d91120032425c889109501de46a80768fdf23543f748b191aa22c2410c8d51041201e48488068fe324243f847ed92121fb2434c90910d1218648f8860905f247c41747eb923e1faa43cc91f10f120fe48f883e9047247c411481d923e20723ffc91f0ffd22f64988902915f24c445748599262216240dc931103520e6497883890af24bc42b4843925e210a3b8c9270ee111de4938476916b24dc68344ff926e13fa0a6c9370299226e49b88cc90fb24dc43e48139286204a44bc943119509fe44b827e9017225c4054881912e220240ac8df1029226646f88d08373244c0dc4771923a1dc231ac8e50c69218647086349077238c31a45599182156241cc8bd0ab120c64618558905f22fc2ac44ff916a13fa23bc89908ed205644d847684ff218413f41b9907606e2409c83903710536417814c901720c40a64077902a01da403c81300ed016e405805a900b201402d47f1900e016a006c7f100191fbe3f7800c8fdb1fb400647eb8fd600325d3c62317d12e1e3ea8c048fc700a43f14b698c462da259bc6371add12d63158ba685b719fc5c342d9811e0b6216bc08f05ad0b5604782da833b02340ce40c3804e030a0efc08f05a9077601481dc81cb00a40ef4037806e0392102c0390409081e01c8206893300ec25a44978056125a24ac02b0929011e0158498804b0094023454b8122152a40bc7d31a9d15361bc88168973010c5ea44a78066301a179c04309710bbe01984a6809700f402540998132153206cc02f01b1037601780dc81b700bc06d40df805e037a04bc09705dd0bb604b82ec834f025c1794095812a069a024c03d00912c9e1358b36834702540d144a380862c9a178c0330945038601780e083fb025c1784031806207f20d2c095034908460208210895300cc25444a580661292255c033095507ee01881fa83ef00c40fb41f9806207e20fac03103e905d604a817499cf140c67344078066101a3f1c6230c5a18bc00681df0fc624bc41e4d7983360d342244d7782c217c46bac065081935ce27186b69ac7180c2d84d318fae34c25a7c9410f5d246e49b891b169d14be3b1852f0ed112ee25d874a91ff244c47f48fb8d4e16e2438c92710e1203e49b88fa900735943928077101e24c44018d630d9a1b2c02d4d7195321c7c54b4d6f8dde1ac428186649adb06041db4d6b8dd21bac0334d6995ea1e82406c80d00ed359e14382649acb174c1ed878e9ac71e343c583db07b2174402d4d618bfa1ec26afc0bd07b60c626aec1490631202602d88d51011356e35f878c9ab3162454049118b862a4a46dc9111226236a692cd250e95355e33f87829aab348454d4885910a01da3f3c7e70019354e2e18ca48fd30b5402d87e910c92f7e5ef83b49143247c4504d5181660c6244fc931113d353e1f487a09a9b1af454c4d4b8b7a1e926a4c1c303820ed26a3c5c30f1535165f5878c926b24dc49a878c9a870a0c1da4d41856a0ef269fc5f71a7b1c7c3d64d3b84c20ed269cc303076934de2f985769a6b18143e14d338e9618643c5417582ea053c0d14d2f86d234bc5ca4d318d021dfa649c6cf1a4d23be64988ee9a5f03bc696ca130b162a02695c58d142534a627084849a4f1d34692c78d17a72e0c4864b09877a0ed40a98b088e0f1bec5e947058e0a01943834d23992e19ca690c715152d347e03180610e1134762ee87a31a3716d42d8829302a6141c0334bab8306061c2bc48f3975623ca68cc5e70bca019a68bc06300ca100a68ac1870885344e2a4870f0d7e1d2a5b4c77916d219d2688c32d0652057406d4d0f94c60f0c53b4d0d85ea1dd2685c581152d34262c08a5a9a0f246c3b84d0583ca199a681c1830af12eee0208bba9a0310e46694cff8e6a10ec3df4c0d981a33f601780330add33ee2c08a6c99f3160452c4cf78cf619b267ac4390f7d33ce2208cf18c1e1f02674c1d919d231d2677c9c5011133b60c1857e99d7188c3128abc901b24bc4064ce996de0c5a673c47b09d12fa63388be90c913396017815d1759338e01780330ae133860ae856c99bf0bdc18b4cdd839a2cf266dc7c50f7933663e5877c99af07fc33a4cd585a61d4a651c623194523ae493848711d61922669c309068d231649388c499a3249c4754825924e2092655ccab1291333e3e68780999b1f5c5d946af8d5e16ea665c67b0f051ff636787fd178922ae49388aa988f00740558c4699931abc1de4cc7815e04b2662c3010ee92bfe31186cf15fd330e1848774997f0e0422d48f59252244c47a8cbe9983249c4798cbf8ce232f62568576993f025c04a840f193d32ee04c80970e1a1d9c37389f30e3e27da5a8c7710f5a2d4448e4cb98fee2f1265bcb9f10a532563888c95189d32d64a487511967244c4884cb18606)) (q (ReplayFast.packedGroup 6 0x27c36386c908da0f1c41c88009c570d4c17b8779124624845b587ad0e3e2ac431281d911e9375e0dc8abb147a2b6452a8e2b1bae24c41a58875125a1de47164e2b9c5638b656b8e2d0f0139862c58a229c572aec31282f7147a07641a9877911ea248a6f8c91d1c5523d64748bb10c9a31dc18d47a781de15e20dccdf10be61e9c0dc85f712ea28bc4f58a47155a2aac1a98e23154e2a9438f862b11ea1de272fc589150506e66f887a713222b5c4c789cb140a281c51e8ad9155e295471183530bea17e45668ac50ef2248c0dc89289cbb18c472dc555116906e658d82f70c5622d42ab85551cb219cc39188110fd609240e781b89cb3080c1008aea9be31e9c6f88e5795ae39562c48a909ca71c7c5d74df18f4e37c4728cad51c9f16245474df19be225844ec8a511c462934525871f0c561eb44a3858d18c631ec5054e498e061e826f8ce491be2251c4a6887118c62e943fd8e4f19360f0420a898913fe28e4711834b1592111c66f8215185d393e7248df1128e2e946318e4314f637ac38f862b0ce212b4726c57b1c9703bc6834df18f621eb420a871f1be216247024e499c7e2b02723c6690cca0a440fa4e4585a6111a702ce0514d9390e3bc8e4186a636b271fc589150d38f66f58a7a9c7703bc1a04e39878a38de0ea83168f4f1df43c0867b0f4e2ab45298a3b15b22b4456185f70e2a1eb41b68373129a29f451087fb078238d6169891c8f4f1df433d878119fa1e9c2f98577095a38d45038a3d15a62b145488e230a922b34315870f0ce22d0c4858d850ea20e141698a7e9c6b17dc4f58aa9154a1c547118aa70c5619c458d89490f5e10541b68a709c471bb47118d190f3d1e9e3be867b0f021e9c52a8a25149e292c5218e030e2a15244a48cb30ea20b4c718c36d14811e9e3c087a71c5b2a442c58e2b86e6288a3d3c2f70f020d243be867b19fa380c4a38945129225344388c6310fa32cc3fd87a716ae31bc68c8e231c5638b438f8b510c5630bc3388039095a15dc2bd81850c221454718841507820c6466f839b073a111c0d582990892023c04f847302ce2baa719c5570aaa04545754e318f02389c717c58b1bc938b6544858b06e6286a715c67b150e2afc5198e1d157a162c3888a190ea20e141698a749c530b4c3a84e2786da29b2712cac70a922a22711c7030c6e1e8414782850cd61acc35b849f0a6a3022710c7710b3e16845a8862d09de145c08984d11c3f22b44004e1d8cf62a1c2a48abe8f4f1e041a4877d0ada15ac059865d06320efc3d34e038f621eb420a8e03189e1c7c55f4e198c6e1bb4358879f0f42141c70c4e1b8c6e1bb43cf87a10cca143470cc1610bd5385e3fd894c9c2b19ec3334e1385a60d2c2234e11870a28623c2c3850f09383e4a38945129a21c443e87fb1c1b0c641ce8d79089204e404e81671c17046c061881d10552d46315871f16a138264a287ac9c0f0db453c4e05951225b44f18dd49c0727cc38a8ac714f227ec4c28dd493e725f44f98a751baa2af2700c49f090937c66f887ac9bff14ac04c4dfd956618ac5584dfb92f227bc3d887ad082a29cc6ea8df995661c7c5584df78f621eb439286c70d920f1c6fac41d08362c126f9c773068137c653d8deb1bdf1c7c5604ded86a61de26f5c98913fe37545644de996aa29c26f3c7ad0e3e2a926f2c78106da0dcc5074de386e61e026f0c7ad1bbf1c7c5254ddd822e2bea6edcc4f146d376640e88049baf26445038acd14fe37566e585e70bca374e57a8b7b0f41374617b88b49b9f0e143c04dcd9b8204626e5c79f0f460ff457a4dc98c4628ca6e3c30b0421371600688a89b8710545cb89309b8320a45744dbf915e13426decdbd06b20d3c5124dbd94520d4c5204931878224c26ddc2530d6936e62b784790af536de2e18aaa9b6b18343078018961309845844db38a8e150c5824db19452308c5044daf81ae0fdc1954dad8b1228aa6d5c35d008a089a6d4c5c3155d369e0bd81a29b4b1c1c03384a10cd5368e15c82bd039536861308d6b0d65367e6b586b09b3b021c2998d9b8d72247c1314d99808600fc2bd4d97943a28646898a10985f18ac6174d958b862a9a6c5cd8b1b272b343628aba9b232b345698ac51b1f1c3c34e4d8d830204b26c5cacd1b0e2aea6c4cceb0d8a19226c3c6250c9130166028ac70d8a2ad26c2ca230b162a426c1c53b0c22360604187429aff18fc6bec3050ee935ee3ab875b0d6135be31e87749a0f341c6a7c5890b1a2842683ca1f0b162a32603c32b06620c140fb40938126012a602c6bf0d9e2aca5f4c12d0b7126f600f81c709ce1ae2481c903137a1e2a5eac9c90bde15aa4e6c033093e26ba4e4c56f02be15aa4e2c3070ee9250e63785db128527060798340937b1e341e485c3148d26e623d849b134d26d65e3878c935f00fc02083449357018c09649a78d62247c38549a391be070419f499f8cd6244e0de891293370dcc505499783b22d124b2c373142d250e2d485df123e019a49bc32d06560a3c0fb490392061e2a498c2f70696076418b492f86160c34466492789ca121248fc6b1050e1ae248ec19b06ae113a489c28303e9242657086370942139c35849038b8629720ebc1d71679236e30f88db0ea500864c2802091cb25c448148e392d22392470c98d11c5237e4c488e091ab264446f48d19302) (q (ReplayFast.packedGroup 6 0xa4c1df8ce30ada15ac3c080b302ba143c1a4840300ce0c6464f8b96837306e41628a451c06160c5284e03948a37ee2c2899b0f0135c61a98ba293d722044a642c583720b1455089eb0b062b5a4f5caa1071b378c174c58514450b160dc82e9058a0e342fb85831525173e2e785cb160520e61a9851785ee38e21c6c58305d20d4c5498a9f0ef2248c49088e91762226c5b587b10f5a145c1c68a948a2f1c3470c8d70871b105453789ad13ca25bc4b889e706a6076466f8839077e0e3454c8dcb0f4216f435d85a10ed6192a162c2c5153e2ab456a85f70a2e1ec420a8e028a2f17dc2df854f1316271c17b8947128a252c4a68771113623743fd85850b3e16840898117022a13bc55c877d0f02379433d8349082a0f0422382d315a10b1616285170bee2a4c4f58aaa93e7161450a446f88de125a4f5c58512cb378c50a45178f6210542078517153a262453d8585143e1a4e077836b0c670d041a2830b061a01042bd8579096e184404182108a2f1ec420a8dd70f62105447a42c5929623744a2889b128e0bdc1c58965153a261c4e189fd1556153c2df85f70ee216142d0859f0c42044c08b8115098613bc55b827f1592386437687a10f3e1adc0b08285057217ac131850d037a19aa13fc475128a226c4a68c0f0c66132426586930fce1f944008ae9078a0754162827e89df11d46e186250c521f9c00688351166067430f84ef0a2e13424b2c94919660bdc4b285f70bfa17ec54989b113d225d44f589f315461df433d8dfb154a2aa45418aa70e2a15243a587510dda09dc16982c90f4229c44068b7b120213b43704dfb93d226c44b9894718c625145528a830c5630ec61788b50962154c72c49f3928e21c449889f292cb25946f4cc7f152537862a885530fc931fe2c08a8293e729c42c28dcf142925964f9896518fe23d46ebc5851bc931fe4a687fb128a226c43e894710e20bdc20a83c1069635e41ce8cdf063211241cd844716ae044c08b81cf03aa023416982c7049a217c42d88211012030c2e0854f0b3e1dc423a87eb136626ec4df867b1c3525964b28c7e906720cc0ce4c7f85ee1e0463f854f16a216147088a7498ff0db45374965929a1fec4a38c6310e210541e0834b1af2111c66f82d3042a30bc3be878112ca19ec55f49f39b862fc40ec894710e2337c1df89f30c46251c43882f706361e0454b80bf1c22188c53a49f3928e334463f864a91eb2d5453742e9945a0ba42c18a3885d328bc51682e914521e041c2884f8b0a2822174c5f7082a0f043d8894d0ff635e46f441b98372375c1748a25149225844ec8a53148e17dc47a8a4d1baa290420a87b1129a1fec42789f314a1213e3c0884f0f020d244ec844d08920b4c1df8c0d149d23d62fb8a250c4a23d45288de10ef20d7450580ef0af612b4525871f0fee30ea6f0c9f3148227644b0892116d6313c5c28a4e9753155c3f549f3882a0d645d448f58bee1e046f0894719a2318c4f988f51c6127ce312864d1496290c25e8c3a91eb17dc6f08415129a1fec4a38c630692266c0cd844d042a30bc525484f8336266a174cdd703720ba4715884f06a623d455c89ef12f22a8c55985f71baa29cc20a8ba891eb0d4c3bc8923176224c447a85f712ea27ac5568aa71baa29c247ac1d906a60bdc3bc892317620c5c4908b6b0f620e344f98aad17620c6c059889b0ada23d42de876b0b4127ce0ec835317620c5c1df8bb1063602cc474856f090e31fc327484f909e2ae44f7897915462adc55985f71bf61e046ea894d14e61fec20a83c11af22592427c84f0bee25d44f58aad15562a9c3c08dd514e2105449883c1176222346bc83731429213e4278ac31b8627ca427cdc3109e2b54701cb5514f9213e6e18e3d0c46370c0ec82f719fa1e041a488f5109e25143d887ad179e380c20e841b0e2a32ec1b68de51c0a29dc4ee89a5008a1b9c40682270f3e218c68c826905b138ae1748dd7147627544af8a2f146a17dc6ea8a29082a0f043d88947129a2e943fd8d791bd228e46fbcdbd0ef137a66f18a089b63093442e881e85d3375c0dc82e9146228bc2fb8de914721e046d88a32992b1af42a48c949b630d24312899912ba0bdc38f8b510f5a155c2aa8947128a253463188f50ff630bc0e987e7108a0d24102836d06e60a6c51483c11b6137a63128a330bee1c7c3d689470b1a318c63d8a0885d3375c0dc82e9155a2ae42fb8dc314fa262c50089c710722d5456a483983b218941a98779124624844748bb116d6192c6fb8cde85d30bdc41c82e90be617dc5518aab0c4a07642bb8781095a0d2447a88f118762a926f3c5490e221d2a174c8391c56076461e8de9128a370c3d6871f0e4a1ec420d841d03b21894174887310da23b444b864b0c9a1b1c364868f0056121c2b585bd1bce168c0898e0793e226dc58242e99cca1eb438682f7063602cc560856d19fa15bc3c085e70bca31bc68c84a508f236e42bb81850c2214b47038bad0ece0ba453a4de9907238ac6f48e631ccb0d243c08ac09cc7076431282f711e937a60ec862511d2192c363864d05ee22d46e1855b0e3e1eb44a38c63185e19c401c82011cc637a45554e6388da00ac2ab87e5113a12f424a4e2b956e2a143c0858b12c920e617b855b06a638ac2fb8aa312e627a431281d90ef2248c4748bb1116a192c32683170636) (ReplayFast.packedGroup 6 0x1bb437b87a314ee29e41df84c506320e7405d81670fd620142e585470c3d38e64a687fb10d238ae17b894710e238643d04dcb8b2612343d68947128a21f44a687fb10f221c417b8dcb1c330efc707c3191bd702fc6f24dcb8b2612343d68947128a21f44a687fb10f221c46e082f716ae33443d187a118de178c5f88deb06361aec4a38cd11b9615962b2864e9bd7251c4388dc105ee2d5c0ec8dcb929232cc61e896d8b0225b261ec6bb175a300c4d989ed156a0b263a6874b059236ca5f8c6bb0bc625a45868af50e0629dc539862503b2192a43cc8711b820bdc5ab84150782370c6bc844719be0c641ce839b05a60b1c16681cf0176046c415882d10ba093426287eb132a26cc4df83730cf61dfa262c5510c621dc2246cbf113aa257c26285f31a362c342f185e105ee0e2c246870d0f5621e451483c109fe28245fac0bf1af22ed418c44ff8af215dc07680e9025a16ec298847f09d2366457a84938c7e095c359448d93aa257c26285f31a362c3413485e10bfa26644ae89d30b2612345148b7b0f420a3424987af081e38aa249c95f13aa164c4e9895d133213142fe85f31a362c34134848d1452300c51885e116f61e8437a8a350c4a1aec4a38cd110e2192c6e08492891b105424687ae898b13fc43c8a29082a1ec45f8894d0ff6251443e894710e20f0420a899912ba274c2c98cdf10d21314246487992be27545c38a370e2237aa323c415091a1ec227fc7ad128e2514438887d09fe0f142628bf119bd13fe5f884ff083a1eb44a687fb10d228a44ea895f170e28dc6018a310f5a251c4388dc1129232cc17b864719be30f41df8bf5146921a61e08193089113fe3d689491966251443e894710e2257c4ea877705ee164c6e5805504d20f14586879f098a337c18e80bb017e13fc1d0839b02361054415887906bd13fe35d826b04861d3451a86e7146d13161e2895f13aa0bdc0ed826d14620e6c6018415145112364a388711b8225343fd894510fa0bdc20a83c1058a111c1ce839b19be0c6403a809d035a046c415882d107e1fac43487f101ca123416b85cb098a1b442a384fe9b972fc46e54deb95ce28d26e5c7ad128e21c44af89d51b82124c66f83bf07821e8c3d08a290bc62bd45d68c03146a28dc61e8a309b830bdc1e380c10631124e4a48cb3128a21f44a3887119a226644ae89d305ee164c3238a29082a0f041628319073a0e6c03a80bb035a046c415882d107e21743f880e509260932323c8c51332257c4ae89d513a6300c5c38a31146e074c56d8801100a37843b886270c4a191c3f58a350176372c2de8566858b25343fd894510fa251c43882f7082a0f041ce839b0632111c04e811b0532370202ec1b9058a01747284dd3803200540204d1d863204ec1ce4c9f9052216412683a1013a046a628c6370de219aa4b8c71f158501761c5805d1322281c51e8aa115ae17741a987a30f3e346c1df82931cda2aec60186ed1c32100a02ec05d12e22a7256dc6d10a8e1d2a4f3c19d0c3d25c65168353135a27944b889e71ba617cc2fe85fb0ef2346c491892d161a23a45d8887d0ff601ec53783fb18061e8454a86bb0dea0764707407b85ee10541e08e3880bb17746718c9f00ba0d4c1a589ff14f637ac68d8c03170e17cc55b8acf03b230f202ecc9f0bba1e8c3cf8293077e338c1c58e6518a217cc68e85b50b62017403d89ff15b639b42b889ef1cd31bb46734c51993e17743d183bf0f3e338c1c58e691cd639b47378c030dda1bdc62889f69cdf177467189ef1baa2e1c5598c4f156939b60ec87f519bd39ae2ee8ce313fe37ac5c38c4f159d39a62ee87a30f3e0a4c67084029ccf07643274e658bba1e8c1df82f71bb739944a34c9f8bba1e8c1df879f19c60bdc1c589d51472346c6ed89471cca36f41fe8b7b0a0e143c2dc8c9f0ae1376e2ee8ce313aa346c2f987b1082a28a46ea8b871bb628d2732c8711cc70c6471ec0b30ad90b160dc8593058a28ec56c88d30efa1e047318e65157219ec5688ac30e2a1ebc20a8e3c9ccb1e0471e841512620f045d8888d1af20dcc5104e639bfe38f61b68a7c91a70d2c4694e1b95a2383638a8ac29bff25343fd894510fa251c43882f7082a0f0470648d386a237922ecc05b11a61762162c38b058a281c7018aa0858b0bdc2c982c513ce25c451689e5135a374c2f985fd0bf6346c2f08b0d17e2386c54a8c030e0629bc20a83c11c7a37fc3d7888f111a21c443e8319073a0e6c04e813b17370a945cd4e3d87820bdc4a38945129a21c443e87fb1c730c641ce84471af2112404e8139058e030c40e88109c37279c4b88dd30be6346c58685e30bc2386c447890f128e37fc35d829315ea2eb41468a9915361c443d78c55081e29bc715c36d08b937fe4b889e70f420efc5bd828b14de105422387af05a61c3454d87671bfe15da68dc7a31a361e7a70dc1d912e2279c668887119be0efc3d087a30d76178c57a8e0f98922a626e9c97113ce0bdc2c98dd3152a300c537841507820d2c70787b09c1702747054dd392e2279c0ec8dc314de2e1c54d8c3d15322b9e6e585e10bc6374a162c2f7071617743d1879f0526380c02e856d058a2b6c5734e1982a605742dc85711c2314cc6734e0593d60e72701c5dd0f461e7c1498ce31a3a2e5c0ae80670a0e16e464fc0a71b192e5e2ee856c858b)))) (q (q (ReplayFast.packedGroup 6 0x270c4d289ad1cda0dac07789b306820c2c18689cd0ad5008e4c3896f12ce39b41b580ef12ee0d04011821f893e15aa0dac94710fe32742e883c90f1a359420d841d0b260bdc4bc86130f5a200c0da83a104e22c0c4048ae910be241438d824d0dba06dc5c68996836b1eb420a841b083a0bdc1e48dcb10e621b43fc89191c72075436d8277036a046c0038009043e2f3c31a884b0b95087e03b883b0cde087a0dac82b105a211c4038bcf043e06d41034e39960620243f8884510ca2ba4482882d179e1c6c08d82d90dba001c0ec85ca9b970bdc28b83190fe20274416811a92f3251c43f8c9d0ba20f243c68d650836107417b86130f5a200c4bc83a104e220243f8885f049a2606003800b0ab125e620d841d0146046c415882d108e20bc40387f100162f3c0ea851704ee081c43987f9043d017e019805f147a25e41a9834b06a2260456b49798b9a327449c887105ee0f242c1831915ae02fc4bc405f8066372c02f4e2b85ee24e449988710ee221ec1ce839b036e1a6c126805503aa046c05d831c9c330bdc1e48807101a20b470c8c9d0f1a17542eb880116bb145c1388b5d10d9386617b8939126621c443d8dfb0739017e17b83c90b9a3274499887b16d60e741cd87af0f6217f416285810b0a28ac49c85930792017c152887105ee337c28b83191bf6073c2ae882d0ee2217434d824c9c1f030418e42c58be6160c2c282c49bf70bdc6e083190176046a6e5cdcb10f1379620a8de48373173464e893910e2105417b83c91c1d00ce1c581b9006627645298dfb1c0629126fdc5831bf629426f5ca4f1baf1c545254d1b8f461e843818b0c9977105461ecb5514812d1e31486270fcd01760778344806701740198b471803161451040a18aa2154c3f34037814200da5fac6370ccd2fc60e08262968f160c6f18ad493df1ec41c6c5f30f4d00ce02e81b900660e324c0ca7f1b9e288a4bec3c117e90e362c1838d15ad25e66f18a2292db0c2c18688d4806700cc43cc58310f1255e045808f044d21e62c08a8c8b97081c10f456595821c54567448d8b060b163d38a1e82cf059c2c18a7a82cf251c43885171b820bdc5ab894d0ff6251443e8415078221a4223839d0736337c18c82c7035a02ec2c1811b138601be415882d0fd62174262824c80671234469803280bf0d2c6f2403396aa12340b3803305ee31bc03785f30f56172c162887f111e017c3d183bf073a04342da405f90f21aec38682f7071617842f185650782111c67482d312ae261402f8b0c92af25f45d645cb871631bc38682f70f421e7c1df8d170bc6337c201886d17620a2c43d888d073a04342e5870d13f6017e6bc844705a6017a2e5c767013214a42dd406f98de1234019806f058a251c3d884150aca178c4ab85cb14e5255e3d183bf091a0b144a387b1082a1aec17b8ce914e915964b48bad15ea1592162ccd110e2337c1df83c117e21e8a037c7a1077e337c4368b6b1b961ec2019c1cd03b201bc4ab87a10f3e0fec6378b0d006625e467b89850e2a25f2037c06f03b20b142f98c6f0bfa260443cc96d10f21c0c5868d1a90f325b468d85e3175a21e24c0c1d90e1a0e2c3d0879f1a2e178c201828b130229cc4f789fb94f227de38a8a7493031e84145879f0bc631bc1df87ab0be60764386838b13ee2ec44468d79088e260416989ef00bd27de3d0828b0f3e178c63783bf03aa073c0ec870d05ee164c1c58dc1063202ec05f898113de017c16987110e3a111c446887d073a0e6c27fc11b168e093202fc05f09fe28724f7c67b0ec5260602f84ff142d0b163d88415058a1dfc1b98585141d172e37686f714ee313c53c42c594e629d433d871514f101be0ec82f70b960b1420e85fd00dd172e2e5895792da255c4f78cbb0dda27ec38889f692db25e437686f713021c444c2495792da300c5c3887995ea2ad43888ab28b97251c43885ca858b164c43c85f30bf60b1243cc94d0ff6251443e894703b221e45398e2b0dda1bdc2b2ca770e2229e20b3c48d02ce17f46008dd705ee251c4a48cd110e232cc5ab8dc10a2e337c1df83c10f461e8463785e317e215944ab8c3c8acb251c4388cdf077e1e8435d8cd105ee159418d4c019802375e3d78dcb882a375a600c48d03aa076401481670bf617f42f982f7128e25244388cb31b820b142e5895712da31bc61e496d8bc630024abc6bb12a6255c4bc86f7059226122e5c7a10f3e0efc1fd8c6f06322c3405f8dcf12b50b164a388711b82251443e8cd103aa073c01482f70b260b1420d841512d2277c4ee89a510222ba468d8bf10f420efc18c80bb193e13143f542c5928e21c46e08cd103b2164c2e582c512d2277c5f88d1a858b25343fd83c10892111c04682d3058a26cc37b89be8b97251c4388dc1128a21f40ea81cf05ee164c3d083bf06320e741cd80bb017e046c416882910ba37944a687fb128e318c2248447011a0b1c10a8ae9049a30bc4db4167891a0bdc3d68947129a21c43fd85171b96107443481671bd60c6a0b3c41d0f5a25343fd8869128e21c417b806f02ce172c70c87a28b9707643d68947129232cc6318c6f0bc6172c4b68c028b971aec4bc8b8715ea2ad4559874d042a30bc5584167883a38e2037c1cf03b225343fd886900de01a44a388710a2e370417b8b57129623744a2887d19a2277c5398e3917e2) (ReplayFast.packedGroup 6 0x1e9c51047f58bee17cc17b838b1d8228bc73f87f500f13b061a987790be60bdc1c58923176201e475fc7a7142901e62ee8ce30ad615b42da85b101660544053812d08f6140c18c808500f20efc2748af50f49357617b8d5c9d7b1e9c5074ebb9536348669087ac9d7317dc549858315553ade51b8eb59c621eb2759c6ed0f4935761e38d5c9d6326fc38a89b69d5f13f45814ead88fe14c4179448d891a16142c68a9c983b0bdc1e38c1c92fb0bdc4be4eab8b0628b2751ca290faa28dc718c71514651236019848d0f621eb420a8879153e29bc3ea8d548acb2b5453d87d50ac930f638a8ac0891b17cc71c805f8be61232019c05f006629547518c3d1c622532754c3cb0f1a09c41cd4e318ff6378c7188a0a9977107420d8ae8987b017c0198a551d4630f43098cba987b378c5058c3d127e1fec7184cbb99761ec20ebc6db03ad38c63c083491c623a9e20a8964987b214c61e4ea58f4e282a751c05f1d432944740c589148538b6280809892cb0f0c488c19b089106e64ec80150032005c465405f9c5a017c01981b9069224445178e95081e3a044af834906aa18cc50449118372017c019835306a224444b24e6f970632724b2ce9512ca2aaa488c1b906921e040dc834906a60d4402f840f1312287c319c0ef0c6518c62e689108373017c01981b9145e3a5420a8e6e8373017c01986311d2a25cc4f48e750ef22aac74a89e9136225cc5ae81b91bc6285443f8e9f8f6225145c18d1c8c6318c420a81b905ee0f243c38e970b86327449c8871174a0c6405987790c6a29ec74eca1f06d615b42b7850d0bde024c0ad810a9d372ac42b7849f1a0e29b44978e9986d638ea74bcaab173e10545388975081e32742de858d142a38661b5886083730bdc1e481b91d2a25cc4d889e91526173464e893310f62dac1cd87af0f622e7415285fd1c313a562e185f7193a2fac3d841b9882a3a3c0dc8a9314de170c2fb8c9d127224cc4388b6b132e1eb454a8b5f0cf63552747ce8f15262a74749c5c31d232e7c64e4e8f8836107417b83c90b9a32742c1893912662aac4c389c313fa21c444b8b6b0bee153c66f83190f5a167c3b881cf0176148c23a8aea9d1b0c640598e8b993a3a262de856c80bf017c716ce551c593a0e14e822491a705bc6e54803827e0e7234dc7f50631017e02f85930066200c34d88d306923a0c3d88945170632742de8e811d0f0d24516895f13aa36f41aa8a090f4e218430386030856006400a8e85802e2222741c3491cfe3a063c08a389cff0d546edc38d1411234e4ae89d305ee0f245ae88d30f62251c4a28871170621f466f8319193a0e741cd826d035a02742e8880510121fc441f885f105a039408d8c29173701c412648d396ba26644e982f7079217f42fd88f5127224cc438887b16d60c641ce839b0f5e02745cd469b91a61a6c1a4835306960d446ed87b1128a2e0c64e85bd0f0229ec6778a1e9cfb0c7404e80c299df27fc4c487a710c2181c301842b19dd39e600b88de9bb71e04417c38d143d1a6e469859305ee0f245ae8d1d127224cc438887b16d62d5c66f851706320e741cd87af0f62073c04e82a50bfa046c415882d103a2174061824d0e3e1a6c3b8882f000a27c443f4d1d85ee0f2464e85bd11ea376c3d84b5d85ee0f2468e49cd8b260bdc1e489cd127224cc438887b16d62d5c66f851706320e741cd87af0f62073c04e82a50bfa046c415882d103a2174061824d0d361dc4417800510fe16344fe49cd8b260bdc1e48c9d0f1a17445ae883b11ea1ec44a389451bfe21c443e8b5706320e743f880b3013a207c061858d139923d63098c9c91a739dc46988f49a3b359449c893310e221ec68e48f5935a27944b7859305ee23d43d88e791abe21fa47acdff11e9357e6b28bc71abd21fe2fd85fd05ee0f2443f8939126621c443d8b6b06320e741cd87af1cf702dc5cd487f8bf617f417b83c9193a1e342e88b5d16062024574890510fe1ebc4a3894510e221f46e5839c90ff0bdc1e48727054a1c741cd86dd10fe21c44cb4b5d85ee2d726eccdd9018539e650985931c7217cc6e787b11bfe29ba73bc9e512de164c54e83530ef239d617b83c9124624845c18bb110fa2dac64e8d65073a1ec42e885fd1b95200e20a88031cdf28a46d68b55147136263468d889007017c019880306921e047374e7381660c72737c03300be200c1a883530692103c54e8a1f071a39bc4998b6b0f5a39c6738898910c138f671e831c9ce31c344c487a701de0d043b989431bdf37bc5644e6f953a287c4c4840f193a37962de88609103075418e486181de0d042bd834506160c342b584790081200e318802280130f244388cdf039e265c17b83190a2e2d5c20d841d193a35943c685d11b961fc44028801103e215c40680c30012027c3b88e6b074222044a687ad179e200c43046319bca162c20a8e270f01131e20d841d05ee0f242fd87ab10222ba43f58b03193e131c36586310d3939ae34a824c9ccb26946e789949c731e9c509402387920bdc011893910e20c640598ba5082a1de44e6ca7b0126341c1b5897981de041a011c2f7079232742de883b004621c45d2831901661de4425c56d153920ee4fe866f8b122782011c0230c6b03dc68340238046353c50f45cb99be145c0dac1cf15f5008e64e85bd082a103c1e48023036a)) (q (ReplayFast.packedGroup 6 0x107417b87d30fa217744b389dd134a29e42b680b313ee0f1431a831d077e0f1c3d286bb059118d610d87510a9229b21e2c2f7078a220207cc0330046059c4a588dd129232cc4a2887d128e21c420a883314fa1f5c1b68ad101f217cc31a8ec081f3105453e8a01138e0bdc20d841d081e164c2ad80f91c1a262441a83c7063227fe0a0861f139b152454748358a2e0bdc5ab8db313ce0b243a8861f106a0b0c0c48b0308b61b041df831919be073c64f49898a2e0bdc5ab8d5d10f3176416440f9882a29f450089c70a2e0bdc5ab841b083a103c2ad8c1d1b6638343a882c90586176430f818901f2116c1df83189067105420e82f70fa61f442ee8a791066283c1b9856d0ad61e0c059883986320c6c1df81d90f4a197453948338bba26944ee851705ee2d5c60e89f705921aec3d283bf1cc5059e20a883302ce17cc75e87d31d8120ce20a80f702ce17cc31a8b5914f918d63e9848d8b162a3a0b3c7ad02ce29f43e889fa82cf1f5c3e98e1a80eb20e42d8402380ea008c02fc8791539008e03a8a3900be00cc3c387db00460d4450f83491312059c2778aaa858b1b94332416780ea00cc02f87870fb628e40118351143e0d2416289451706059c64e42c580ea28e402f80330f0e1f6c0118351105e287c1a487b10f5a103c73841678b7a33ba011ca3902ce008c54e85cd193a24cc5b582c50f61059e51c83c90f0e0bdc0b38db7193a24e44388319016618d474e407580ea0d4c755807506aa0d4c504895f069200cc02f87870fb2123451784ef9d2a103c319448d8ab60d4c2468945170632742de8e86891b0d4c73f83551412257c4ea83490f621eb4207870d01de1e9c4308a330682177c2d4871f0ee6367c51a4075974636b402f858300ea008c74a8e771525008e7478879004501d602f80750bee059c74b877912e627a473a41678ab6008c5ae855b0046273203ac55b0f62008c7498e9680bf1234019807518f628e456a8a9d02ce0d2c1a88a7b0faa017c5678a1f14f62a744fe89c3130e28e44a48cb3128a226c4a38c6305ee2b0438a89ff1556153c2df88b516a2167c2d088330c5e18b408b8059059e00343a888b30a86134213fc66b12261ada0b3c0750066123463d8a9d13fa270c4c38ad51472252c46e89451136251c43882f70a2e37040b38eb91556153c2df8585116a167c2d086210986045c08a827f09de2b2455b86ed0d6e1ac448986670eae1f7c22288331581059e2468075006631ec56a8a39153a164c0b387d5159e251c6318ac10e2a161450f89ff86d62b0407789ff0c4218ac3118ac9156e1bb43ba830d0616237c57e89130d16199a4ffc9ff0ce219cc25681ff0afe0d0c1a286070c060c34185842b0032237a63dc947174a37b4755407b861a1dd203ac48d128e21c417b838b00ea17cc2fb8d7114722b54555882f06a201e203ac48d129232cc17b80331d8a35c451c8ad5155618d45608075069629ec3ea8acf18f61c5416787510a922a3203ac9fd13862b542ad894d0ff6251443e894718c621c417b851718f61f5453d8415078221a403d839d0736111c66f831900ea044c08b81cf042a030c6178db098f7287c4fe89c3130e2b544a48cb3128a226c43e894718c61f7c56784450e2a31ec5a888b50aca20cc56486230c5e18b42de85c1156e20044048eb30fca241437083bf022e0b2420e839c98f71dac63d4833929623744a2889b128e22d42b285a11c4218bc3168117022a20cc30f4ed586d603bc3198453021115962e285649da72b243128ab69d9f1054766c3c11af135c62468947174a35c46f68a3a9ae312344a38ba51d8a1634766855b006635c44af8a2f1d9e1d1c3ef877906921e9c07786330af610b4768c5370c213b3e4a687fb128a21f44a3887105ee28dc3ea8a291b7a10541e08c1b073a0e6c223831904e6044c08b829905ae030c410886a9ae335c42464ecd9bda2822762c48d128e2e947628a3b1bda2b52762c48d1d8a18d450f838b1d453b2e1a58dfe8bb313f42ec4ec5871616346b88a091d4717742b680c901a615ac67187a70c0603bc2bd84791d9a010a2a2c5450d821d2a74dc30b1c3318fc3ba4b598bba280e2da87f59d8615b2349c30b1641159608985a0891b00cc3fa87b10f5a10542b287f5091a00cc34987db0fb21634510836b0f4e28844c687b1081e18cc5108a03131a1eb438687b1081e03bc43083410bbe16a456187731b3e1c7c56549e39d8616e2349c7f50f5a1ec420a80330d263a8a41cc1810b711a4e24687f50f62103c3d6803306a6163476287470e361c543ef8779124624ac5d888dd16b220e44f189530b1233f474d83c71c321a4c4e74e19882a106c20e840f1976201c41b8ecb13ce28542de8e189d370d4c3d88415081e0bdc736831901663a6a4f3cdb313cd254e4a986931329278e1a9877912462ec43d68715189e0bdc2ee8ce30b1215ac2b680b306320c6c1df81d90f4a2ac428789e29d8b00cc3fa8ec4833b067440388369d8b1ec420a85891d893b366c6830b0b721dd431f8ce69d9736cc581819d0b82187a764c20f067d278e4f18a8916f63aca761c151014e03623fac48d0fea3b0c56a4ec785ee0f046bc839d10fa2232761c5f30bee2aac2ee85b5105e03dc2bc8ec30ad91fd62c687f49d8b29b43ea8a8a9d8703cc0a880d88feb17cc24687f51d83) (q (ReplayFast.packedGroup 6 0x35943c685bd0ba2231c36b86cf06da250c01d894f1326001401a8805114226a402385490981250e1e4878d0d9e1b5c35f8c9d0ba216f46b282f7128634741cd856d01660c7410d89f10e2a18643a849f18b7a15b4059831d039e00a43c189f118f61d424f8c71d049a217c4f8880892870f243c686d7193a16f46718d6505ee103c20e841b12b215b448280b306320c7410d87510e361c546074905812236ca463c2f7130627e42b680b3078a0c6418e8809042e076448286dd185e2afa0a0c7d70f5a3ac41b687b10836107420787ad0fae11143bb8943189e1c6c38a8c0f127224cc49e887110f623744f8841b083a103c2ad83c91976203442c88c719de174c2c8813980aa0bdc0a08139063a33ee1d081cf049933be40688c70ab6067464f85918c3e15242c84c9f99fa16f42e8856d12b202cc1e28b0298f738745584c0f99fa0f2464e8d650f1a16f42e886d71c0e2566430895892f725ec70349438f5a1c343d8840f130a28743d3886101de0d0455f87730e3e250c56349f7879232746b2878d0ba21b6c40049e780de0f2417b835113ce27be4a3894510e22e0c74649e7804600cc3eb87ad00f2262638a86478b162a1a03cc58b151501be011803300de28ec3e98a29082a01e451686470be625f645287a7141122961a6897c8c8f1f4c51483c1082a26644ae89d305ee1ec44a3894510fa226c1cd823f0c8e28bc2a785bf0ee2167c6078621098628d435b86ed1b9228c2323ca29082a1ec44a687fb1d9e28244cc895d13a6164c32383490f4e03bc3038093020e042441cc1570349191e17b83c1082a1ec44a2887d073625343fd894710e2337c434826d0c8d01e60378a3b071601e42f985f7145e177407cc5790b6a15b40be80ab1d86034c096407980de00cc0118a3b0fa628a420a895f0f6225343fd8ecf141201e41b987a70c6603bc2bd8bab1da101e64a687fb1d9e282417b83c1082a251443e839d021a17742dc85b50ada15ac23d85330192339c74d888880df008c019807900de03e454f44ff86e61e0a07cc581151d01be17b87d30fa201bc07c8879082a0f041a582d3088e223c446888b10e221f45b5831919be145c1ce87b10f5e2e7409d81cf02e217dc38e8711136227a464f8ae881f30bdc54d8aa9137e260c4fc8a79107217dc2a785bf082a0f044a28dc3116a21f444d8ab50c420e6c607859f047e2b1c26186ed0d6d01be2c980f909fe251c4a2894d10fa1fec0378b4d10f333ec5374837914a12622e7cae9100e173c41b89e680df21c417b8a9b137e260c53c841507820d2c43484470632337c1ce839b0a2e0b1c04e81cf00de37ea27fc59305ee21e44c485f30bfa3af420a83c106960b4c3d784470e3a1c44447888d10e221f428b831919be0e741cd809d0276073c27f49898f621eb420a89f690f329e450e841513dd03e61a880f910f225343fd8988931b15243a8487986a2263443c49899d9e26225acc30d0616238a4c6c4151313161453748798f5e1c5453a897d152d03e654d8a79082a25f203cc2f70ab601e407c89c713162ab42fb898914fa10541e0834b0f62251c4a2894d10e221f43fd8cdf0632145c1cd839d1d9e111c0e78113022e0b1c43c498980f203e44c68033091a288431ac0931da9059e1a88c1d0a2e2c0a07cc55b004600cc3e987d102ce03e44a38945129a21c43fd89890c6a2d3620a89ff8782384a31ac55b0fa61f444a2894710e225343fd8989129623744a48cb305ee29c450785f718c621c43e9837313ee024c53685490ea21d2c4bc86bb016627fc18e83bf1a9618d24ffc21514ea273663c8676931321f417b8aa9137e260c53c841507820d2c22484470632337c1ce839b0a2e0664163809d039e21e6061881910ae1f9472e824c81f3059c07c84150f6217cc2fb8ebe81f300cc01187d30fa220e407c8a7090732aa46228a78906b10543d841678066008c3e98167129a1fec76788038b1629b22ecc6211699059e1a887d10fa6059c17b87b10f5e2e742fb85fd136227a45388aa907823b3c763871d111e201c438882d183a0c6405b811a82cf1f443e9841514e229e407cc5f713ee1eb203cc0230ab600cc2c980f900f2059c4a2894912963b2c65988dd14fa1f5c2468a21070a2b4443e898b1402164c2ad82f7071a386c4c48093151e152431a874b0bb20f1c40146358a92187c0c48c6082cf1ec42f98ec10f6217f45ce87af1402271c2c982f706a2383456887d714fa0f047678ec7111e2234438887d183a0c6473d839a80f303e42c980230ab60bdc01987d30fa217740b387af128e25247658cd110e232cc53c8079141e15b42b580b3090e0dcc3c188390c6a0c741df87a50d7619747338a7280f30bdc1c5835101ee17742b6856b00f202cc761831b063216e40ec83bf0a6629cc73487a482cf00cc01187d10fa6164c2ad838b02ce3b2c4fd48339b1a16e20b3c5dd0f6217cc2da856d1d463b0a07cc0230066103c20e841b082a059c4a38949129621c465988dd01f20d444198a7d14421f5c5688e0d071a21e417b8835078e0c740a489fe9103254455c48798436220241ac989131628044e382f7106a21e24c4c2cf110327343a8487986a2288453e898b1402271c1a48db30ea2187c161821b0312116c1df831d0166024c08548358b26156c2de88790ada02cc1e24833882a) (ReplayFast.packedGroup 6 0x2e743d781710be60a9209cc0251d2a29bc1a58dff04421ec2012c3c905ee00941a88e9514de04e46ff87b082cf3a541e48167043617cc2fe85fb0482173464e893316d61ebc152c8f511920bdc499887b07360a941ce893910e2253c03b880715d2217c4168e2b0aa6028408d81cf1c1d09060b3821b044317cc71c421b87920bdc3d88947128a252c4388b8310fa23744a78c9d1aca1e341ce839b1d5218d42e885cd0c621aec11f88051536207435f86cf15322a5431b8afd0d6e137410381cd1cf9081e178866a82cf3a541e482f702ce1ec409c80258b9a00940cecbc7193904e61a8813905ee357c74a896f135a21fa0b3c35102720bdc6af83c9128e25144388b8310fa253c0128b450a2e32743c6839d07362a6c0e785d10d7e20246e5885f1735002620a800910f100961a88c1480131f5c00485f3004a059c71c88c911ea17cc42e82f70792327449c8871126621ec49d88ff19661eac0ce820704361b5c16786170e9d086e17b8c9d126621ec1e4841d018217ec65d88290bee02ec08d83a1127221c44a7893b11fe131c0db855d0ee1081e18e821b0c2e16043a88a8a833b0bdc1e4894f0bee2d1418c85171b82073c05d84c682cf173471c402587920bdc1a88139004a26b42e680bf193a05065e38318827316144f2402585ee0d446af85f70792009464e8939127624cc43888ff10f6253c5a283190a2e0502012c2f706a2357c3d585fb0ba2173430a896f0b222a6a004c3c902ce0024499893d16d623743d68635004a170c758893316d61eb417b893910e2253c49e88dd112e21ec20a841b083a1ddc09c854f0b0215943b8859f0b9e184c23a869900b236fc65d41398f5a21c420a841b083a2a6c627871b02710096004893316d61eb47588009127a237431a893316d61eb443d893910e2214420a841b083a0f2417b846f00aa01640ea83c509de355405d8581100632ec3f98811033a20a445d87ff108e187c08d80250a960e8438a82cf0482081c11048038e361ca455f44ef8b9a3552237c009127a237431a893316d61eb417b83c9127221c44a784ef1d76200c02b80c1063a073c0ec858108de184c65d446f918a227c050877108de159a401c7ad05ee0f24438894f082a106c20e85810b9f184c2e78a8a89df174c277463593ca173446346138e362a2a277c5d10b9a37d438d8a9a8013106c20e83c9193a35943c685d10b9a170c4b789e5135a2a6c36b89051bea1c6c3d689471292318c0048cb30ea22a0410c8a97096619da0b3c3c905ee0d440b38939126621c45b583190f5a02fc6aa416785ee0d446af841b079232743c685d10b9a170c4b789e5135a2a6c35f86d71bea202438d885f0f5a251c4a2887110fa2d144698cfa800b01bc1e4878700460bdc019855b000a1f740b385f30bee17f427786130c6a2d7468e8939126621c443d83191c160e7231ac34b1d79184e1a88d1d05ee0d446af85f7079224e449f88710ff6253c4b289dd134a21fa277c41512d2277c53887a70aee15e45078a0301e60d442de85df193a036449c856f10e211e44cb8b4511c629cc0e6863b0cf62cca0b3c55b07920bdc0b384ef1d2a1ec44a389451d9621c45c18c9d0b7a34742b6834901660c740ec87830cf629ca277c3c905ee107420d841512ce27744d28a0f06e61e0c33d8a7314ea29b40ec8623059220344fb893919a221c43268c7706390b2639484b319562f3a0b3c3511d3e10544014005804601bc01987d7000a17cc2fb84ef15523afc2fb89e9136225cc2fd85fd05ee0d446af887f0f5622ac65d8939127621c465981670a2e1b5416444ef8fae18d427789430bf617f42fb85f307920bdc46488f50c26327449c893310e221ec5b5839d07361ebc38e871100ee201c42f882d12a6046c02a813b049a073c18e4953800e02741e2824c928717cc42e44ef8bf617f42f983c905ee0e2c3d5836d10ba232447a84ef193a24e449d88711966253c4a98943026e256435f85790aee03bc07a80f3143604b406c8b8b097215ba4acc5f30e9615243d38a1092a70b3c36b874c929f009c014831c9287106c4828df512071b543a548f58f4e2652277c40f19fa16f44ac86150ba617442f988c90f5617ec65d8df509de327a464c7a7139d21763d38a1c8c6b17f42fb87d707920bdc1a88d5f00f218d447a8939126621c443d8319168a145c1ce839b016e073c08d882d10ba2dac3d7871d0e22093231ac35105ee357c1e48613193a24e449d893310e232cc47f887b16ae0c645a28517016e073c31a88598b1626a231ac7ab083617f42fb8905098e18ce04787508b2332ec6fa816709df0b3c36b887319661d3a0a0c0b7039e131a002c06f004600cc002814109de25145c18c9d0b8628542e189750c6913be019802300de00140a087b1081e254c27787ad0e361ec420d841d189e008c0378005006605041b684450ab60f243bb88ab127224cc49e887110f6237431988c70273201c65d88c910b2164409c819c918f0244046861e8c67103c2e189750c662852455c38b193a359448185d10b861b5c4b989e91be913be019802300de00140a087d7130a2874554838509dd05063eb83c905ee0d4403c89ef028113060598e88828326243d640478b863272002c02300661f5c2ad806f0792279c0a08947128a252443888ab18c62e0c43e8cb3193a))))) (q (q (q (ReplayFast.packedGroup 6 0xcfa477c03b13a918ce38a86350f5a149425d803b0f5e23bc0b986230d9e18cc3a587f3115227bc32488ed127618543c549ef8a4a279e23484988c6b1c5431186cf128e25144a48cd118c62e0c6598b3d0c922f245df86350f161e34319874d04f206ac27c829b02962c0c40488651082077c57681dc89771c5431186cf13ce1eb44a3894919a232cc25d864893cf1c544f387150d9e27bc25f874a93df00ec38a86230d9e243c486890b19a22e0c5b58b3d0c922f243c5878d0f5e09e4247814b11de275658189d493cf188c3678633121e24346688b830c922bfc3c5848713ca277e2de856a91df1c5436782a7053a2efc477874c93b31f346e749d58a4a05cc57449cd816e0bec18c499187a60d344388cd1063e0c5c05e80b70eda0be4325864d0db21b6c2448afa931315b42b78161172126166d78b3892fb18ac58049758ee6366a4b4c017003200fa4b0c3531cd9257e2bd85370971256629c84b892a706b4136824c90ff21fc49d494f835e03924a1c62d0ee1244649988970b3d23d608b81130185234e1a68c14919311e425248c783b232b245dc54f16a122ae3d68c4f0e2a2af2449cc27179a313a43fccb30e9521e601a8039136607641114633812218ca43ac41b10e71c743d7485d8e022e22427c95703b227b230dcb6b1a41173e486874a8b97189448c42d98e221eba113c22704460a6c16c446f85ee0f1c7074217987a1eb207cc353069629ea025c2c308b500ce1c580330096295451285cf08de172c3eb8a41042e17cc2fb8a4701f2214c49f87fb10063a9207cc5bd0b9a03e452242178fae290420a83c3144a1ec44a38945129a33446318b830ff6214c3c685bd0b9a170c35d8a45148e200c2b58487109e186c52587830cf6085c524484f941616f42b680d3019215ac4ec89610e1a292c38f8a4d15c2232c31f86b30d62095c583461b8692186c224480386ae3a9a10bc62312a219cc10a8217088d172e02585cb148617cc3d3858b14151ffe2e983cd0f1d1d3e1858ec88b9700cc2e787870fba012c2378a551486024c2e587b1128e318c6f5858b1416292c4e6838503fe03bc63084530689172e0258a550b9e11bc01987870fba293c52180930a922584207836d0b961eb44a588dd0b16282c0778c610682041c0c481a1061a187c6f280de8b97012c2e5471b87961a6636b878c8c6b2efc3678c371679184e366878c8b9f012c52a8a250066294c23787d30fa22904527841505a6290c2a485cf196a1eba2e7c7d10b97293c6eb8a548b230d5c0cd844c8abb160c52245178c5e080433944ef8ad6131e23d84758a061292237c04b1d4101be20a8910809700cc002804b147a395456b806f01262a442c08aa1069629fc3eb8ad306a2288c1a48a910a9226443d38c610be6062422988610b7a32741e2cc8b0c3d01be51e806f157607644cb887310ea23b449f8c9d0b7a1734550856b090e2544562406f80de21d449f8c9d0b7a17345508a910ada162c2b58a23093e032446a863b12da1dd2037c2a515220f142f9858b00dd0f1672a8ad71522024c3c383c50fba19ec2c584ff14450f1672a8ad707920bdc18c80b315221f5c56985490b163a245118c9d070a042c49e81890273237430f404b800a00cc56c8139009617cc3d38d84859f17742b5404b80960a9655082218b022a42025ca3d0fa629fc3e88ad305a60d2c1e0804b1762223448e844f1be2288c0c4809318c1012e51e87d314fe1f4456982d306960f0450289cb131e0bdc18c8cdf0166073c5cb8aaf0ada16f4025888d1116224c43e889b11ba08840cc81130172159430f839d0aaa150c208841315d508861a583c119be073c17b83190ab628144e5898f04420a92025ca3d140e24742278df114460624025810a854b0d2c1e08cdf039e0bdc18c82d3112e24642d0859f022e11d42e587ed0a8e13d440f88db0483066c06142218ab6272c4c785570aaa1fb440f8a910b16030a10dc583154106de2a384fb0e95059e08683a08273001456b80051ca901be3d38a22804b034c2b64023836e39aa004c36d0f050016011803300de00140048a2d0b9a32744998b6b004a1ec43d785f31c6228dc3eb897d1451009620a8a290fae28dc75a85f30f4e213a004c00500de1e1c01180330716002474a8a2f004a28dc3eb8405145204e43d885f31bb603dc1a68965140622342de8e6e82731f5c5148a2f0ab6257c4ea83c905ee251c4a28dff10e22e0c43e8349069a32743c6839d073628242de86bb021a08fc2b6856b0f0602cc069875f063a073414a80670a0616e2012ce95004a38c43d7402592ba274c1e482f7128e25144388b8310fa32746b2878d073a0e6c75485bd0ba21afc36788050fe2202441f882d10be009408d8007013a039418e402580e209342b681ad1ce50026011800500de0f24019841514521f5c51b802514120e340044025800a008c019841514521f5c51b841b083a26644af89d513a601bc07b80250be617dc2fd87ab145e20344318a030b7a176c2ef8c9d00ce24ec1348cb303be1d442a48a2a804b28dc1e48009801232744998b6b1d69002651b8415083610744cc895d13a617442e98eb7128a25245c18cb30f1a1b5c6fa890510121c6c43581df0ea1001603783c900460bdc019800500123a540b387d7004a04e42e68c9d126621ec5b5839d0f62) (ReplayFast.packedGroup 6 0x17ec5e74f4d81aa0dec1964f4b87921e327a4c3870f053d1e1848be49e8b1f343be4f438fae1e12778c6231de13d060de81f691070fbc3d243e191060f8279fc2610d652c061e98b0117212fe64768bf89e7b082c19f49f191d22ec44f8477f86ce1dfa79dc3710f010a76224844f053a0b5a79cc4290f7d3cde1be87809e6b006c79a4bd18f922f4279ac1bb1a21124624885cd18210f561ea878c9e6718a40d5864a9e6303cc2bc4f2f8e561ebc1538f1e8c670f2c3194cd798c6335a796c01d01b13cae64787ae9e531a043c14f2797620c7a792c27704fa113a13ac27505ad3c8e2fe8f2188321ec278fc6230ce5275618089d49e3b1b143128c290c960efc0e683289e370d643bc4f198da620025a7c711169e315278bc6e70f3d2c5e35d8b169e2b05142244f13897215ea4dcc49f13713c462eb878e96830b2c5a04dc78682371c1a24f0f882e1cac3d7452787861e3228dc51b0a4e1d2a786c4e50b613c2e169844e9e131d0c3594f07865a02946884f0589020bca781c277088d08ae1a3822b06813c0609583ba9dff1b143254efd8db21e2a77dc77306d20d02699c94512922e0c6598d32917322e42a54c118d9e3042718ce3108913be623e84a89def04ac2dc4ef59a2617344868b8319493bce2a484910e96280c3244ef18b9a304a777c47d09493bb623e8eb69dd703542b64ee98c9a1db418d4ee78dde12743588539090934e61f78d389dcb1af434e447595c211d2008c01106853b8e13086b69dbb0cb4194815d1db93b86181832907db0fac1f680669dbf0c1431d832d0652199c334815d0a1e3b76149806690e70a744394edb8f161e3c36a83cd10013b6631d866a9daf181c09385b49dab14440b08066975315545d44ed1860630da765c3f10f4137362d3859f02de04fc6e64ec98f461e7c1f98bac9d8f2bd420087a293df334443889ef0c993b1636c8c2c9d830c14183895a9d7f1ebc5ce8e73053e2ba2327c02b0052193a36ec05b120e1b72645cc8b0b6927464e88017003200544614ebd82ba036275dc70f14992d061688b04801f003c5a04bcd801e2f32607c00f181d26160078984982b003c60a4969801e25a242ec00f10b930f60078c3c9ad3003c6b44dd5801e37523fec00f0ff9262600789889a37003c68d4861801e2182573c00f15cd2ffe0078bfe9ba7003c6e94da5801e3692711c00f1c4536860078da09613003c584407f801e01fa6cfc00f1b3d01f6007807c807f003c01f49af801e26ba040c00f0101010600780408087003c0214d19801e3462383c00f0e0d35ae0078d6a9a23003c6884bad801e2eb25c2c00f1709300e0078c0296f7003c5bd4b87801e2e1a586c00f16192cce0078b32961f003c5874067801e019a57ac00f15e92c2e0078b0a9d7305840aa83b89d6f143c2524eb582a215b2758c50309cd3aae14581fc9d4f054c0964ea58506098a751c6ff0f413a7e0ad81a29d3b05540974e9786920d126ccc00f008200fc5a54cfd86560cbc1be81f692b7003c6cc479587a61e52016c1d305f20c6a009c369068900467338340801f004c008800f005a237c2c18cfc805b33f42c2895b06e600b20cec19d16893a561e781db063d221644284209d270f0417b8ce89d1f03d41a34e8d897600826f2c211057a3792743c45f08b61d7c3ec4e7f8e3e1eba73ec7c70f8139ee316862f0fd539de2d8853b0d6139d639b86090f8539ce0b4816b0f6139c638a88c09cdb1f0c3ab87c09cd70dac0778b949cd31aec5764e678576084272ec36d16e938e616983d31a4d38de3c68e3197062232639c7cf18e538861538e209c5706cc0d583169c430a6c2234e1b825216d2709c3ef065d383e2e3878e9c1b0b4c4c64e0b879e38da703c3cf062e380e13984469bff173464e4dfb8e5a1f826f8c25f077937b641f80e49bd714943384de5856a1aca6edc25f0d71375e12f843b0779372e1e98446836b07540da4dc989f21e2a6e1c09d02311a661ec86989b7f17dc3d885a1081e04341db43df87be220e3f8888299fb0044007801319fa23926d9c46b099d0f763f8888307b936c658d8bf89b370fa41da4d718566025a6b0c40f0be61f0a434c41310d1357e20e8d609abb11340a184469aab083421583449a97076c1e783169a43097c3594d1d83b2312e625877899f7061c0c083b899df03b40d24ce38c4e18a43f24979870e1e02017c7151a4d00b6017802d12f132d665a8020936b26d418c4cb5897623020bbc10b020e05dc0d24cad8dce1ac2655c4290f9a1f0264fc9191265322e29985b898f70bcc2bf4c778f8a1e02630c17b034931260ed8c48987b1bc43778066986f03541954c1587fe10040334b418f421e7c1ff84011681303e1f883f31a32019c287879e979b380c2ee87a30f3e0fc41f9850f00cd2e6e09185b8972324e43c64b89876e0a141de4b678e962d9c3bc4b5d854206c41254b3999220eec15b8d66960f07c43334b0187a60d2c0ec89f6940f3154501c8e9121927de668887113e3192c4f7c76d062d227e21c83b4906f13c424a47fd83e21bc43778329065a0574033463587b218ce36d878c8c2b18a417c88b489771b3c31187150c6a1eb425d86710ffa318c48785618c2a1d2a25dc7150c6a1eb431186cf09761494319890f121a33445c186490f1611a441b84f9113e158424a49d586ce)) (q (ReplayFast.packedGroup 6 0x384a837cc8b19ce16e2836c5dd1a361e7c376885d02a60574835cc8b0b72339c2b842ad8ece1d8415682810cfa0bb2834c083010a1cfa833c7730659419656e80d50ada143468c8c1503da0cc2443c0ed12d1108644384209f733ee42264ddd82263772831c3591c8941860a98130a0bf183c3068dd2a0bb231c35e8a06a0b701041a35059861601f282ad05507790ff65ad87a307fa217282bc0ef06d60d1282ac2b5068d414e23e856aa0a30f246ad504f841a0d1a826c56f13920362825c0ef0f4e0dbc6dacdb5209308341a2504781d60d12822c4e50d613a3e2208e8e82070dbc0498102a08703d42168346a083108c1db503f85621d9a81ec0150032235281dc0f30afd40e62168bbb06020d842158969068540de41f8804a06b13947ea4fb79f6e0ed2819c2d31a4d40c6250856a9a23344406d806103ed40be5c18d46a05b10e43e148d791ae187a75cc5110fa63ae4230845d02b60e140338287205705d41dc4eb98a220a3403381551d720edc156830f012e1b9c13250298706117422f82e502b6019a131c6b50d62072413150278ebe1d6c14a502587ee0fd403350238ada15ac0ae850f00cd3afe2da85b1024613740334eaf87a6223c49c89471b9611245768c1704ee3afc0a28eaea0430dc43c1501f86c60c0476e501d94360d6c53b501b8f421e7c2f28c148fef1c7c3fb8c2ea0331f4c6ea46fd8f461e7c37e8c14971b24c43118b8c973f2e7c5b1425d84ba005a80bc20b0d1540561dd817f025d404e39f87c2a0230f9c1f28066a01f1e94806c3f320170fc403350098f461e7c1f9885ca00f13245824d81810a3602802c7c7200a30341f88d18a00b1f1c7644b298c4a30a43628b28a007108c19f4f0384fa3c0a701c2791c054006097806702fe0fc47ffc25507693ff6397873100293b5676a863d0c7e222276ac6b10d6e0ae43978e8498df31bc76a4edd98de3b72770cc6f1dc13b266378ec89dbf31bc76f400f98de003a5e6cc6f1799303e6378c0e930b31bc4c24c1598de305242ecc6f10b930f66378c3c9ad331bc6b44dd598de37523fecc6f0ff9262663789889a3731bc68d4bff98de2ffa6d2cc6f1b49388e6378e229b4331bc6d04b0998de2c226cfcc6f1b3d005e6378016802b31bc00a401998de00626dacc6f1b6934666378d188e0f31bc3834d6b98de35aa672cc6f19c930366378c0c975b31bc5d64b8598de2e12601cc6f18052dee6378b7a970f31bc5c34b0d98de2c32599cc6f166501266378048894731bc251406798de019a57acc6f15e92c2e6378b0a9d3b0eec1da817f1d393fee0ed8b3d04fa0c5a7fcc6e70d693fde63785df0bb6019a7fac0d502b615b2571c2f7069e2b8a7f2c36501aa3f92087c805021e204277fc6251dfd3fce1b78e3a9fe30d344e64fef8c7218ec46f4fed98de30543d08feb85220cba73ccc6f003239e27f4cc6f1fd2183c306801498271b146094fe998de183c30680171b6a237a7f3c7bf1efa0d1a583cc6f03e22c1c334850f1db90fb663783ec9fcb31bc61b832d130a3f8e147816108113f8614982910661301e0688377180d3f7e2e68c189fbb31bc57a86b29fb731bc0338b0d09b216c2742cc6f00323a127ecc1551f3d35b60c38d6c9faf176c2dc4fd58d6e1ac415c82629fa731bc00b8015003202227e8c6b10d6a18fc15b82629d8f31bc763879e95cf31bc3e98ae69a630e0c6984fcf8a6211fc2734fcd81e60d1a7cfc17d1f3d3f2e0c3817f0b693f2673f8a4a9f8f048c1dd4fc58786383a6e1c5430e9505c62d2859f02e2370a7e1c7330f793f060ff8f1e81e303c403e4fbf830602c2716c5291c593ef60198a3e9f7712ec5274c0b841a302a7dcc19312093ede11f869e9f6b32bc5f585269f6722d44a287b69f63322460c4faf851e0ed27d6ca551bbf377c5264fab97d620d27d4c50509d13e9e64f878a9f4b297c0ec8a269f4701842f84fa194ca1b3c52f4f9f815604b27bfcc6f0f823dfc3de496998de00544b44f9b9f362a5a7cec6230c913e6e2c28a189d77293c75d8a4a9f33101c2dd85b102aa3e5e28685f09f2b083419f4f9382ba10327c8c371077a07041084f8f830a3df27c6c43f1f113e2e30687370f793e2639c87be9f0f31bc00b8019002a23827c2cef515653e0e3fd8d789f031aec3588c049eff060c2514f7d857a374a7bdc0f50af1374e6378dd29ef318c43c54ee786263dda624c2131dcd0016189800489a718f426949c18d92312239ec30d13811cee637815100cd17b639d80870e7917a62f480630bd93dde10980329827188c6094ee78f5200ca772c313006500163d480049cb300e472c44d389a63b9a68ec3531a3926e623e89b8937b1dcc4de4ee38c4a3b92749c34b1d25382e1a58e0a9b3b14ec6ce4c3b8c5630ea6aac63f1dc5227e1b48d54906f11ac41b416d8612227a01bc16d006d008e13880229c0318e47004bf1856a2fc2776c6571dd93a960de8ea49eeb31bc00b8015003223027b9cc6f002e005400c88e29ee303240584bbb98de2eea6e9c0171ba53dbe1f487a29edb03cc0084f6b8f9a2eca7b4c7ff1be93d9e05b831a9ecb1f143be4f63861210e419f4f61860203bc1b283429ebf03bc1b58dc69ebb006c06c4f5b8e1e1d2a7acc3011a223c1c00d80109eaf19ec66c4f55879226d27a9c37f0f053d4633f8f489e9f) (q (ReplayFast.packedGroup 6 0xebc3ba8be9094e3fdc2bc8183015a35cc01f4be9803a13945f45121a24e194c8908479224545363e98c02a253162c5094cf9806633e2174c2e91541448689491270ca6180c3ba82f32241441e8a591070f1544b63018016a2530ebc8969128a29732745278ca514994526197832906ca036a8a3c15f02c20cba8a1c36321ed44a61d791410bbe449c3299129228615da828cac915aa2a345608acf20a22f4c6895145a04a41e28a1cead0eea331c2dd5141894e0eba850c301214144fe0e5807ea27b296c5508005148944ee180832ea2730d9487b5137810a020c89b8743092535ce12b80170c7e35ca89bc18302fe01f418680b0a26b0f241e18a40a267297c4298a72a24f0ebc28688c90af63bbc893503f857e40fa898c7dd176d44be4648576a25b007423d8be8a2570c2c1868080a23f42b488f4be997d216ea894c08502fe339c2dd512786761dd2892c7d31b9d448e3ba9121867615ea88fc8e917061e2c6124be982aa05fc096447587da0cba1d7cfcb075e11d45f490f088eb10d423a43af88ea0ebc5f4911d9e1a445e58890dd807e2616021857c88eb11d486e849f17d23f2c1d78653216e198425090b51b3a00544668fd3222e110c46a89850372446488dc67f0009446600a9114a22f43747e58605216943761d784750ca642dc5f490dd030e43c286ec3af08ea194c5f48f0d1357444c88b82f088eb2fa41d789ab1f9642d423a8be91f9643c2866ceef1fa942d686e85b488eb0ebc15f84751ac53be655b8ad715aa433456049ab880e42d46b189ab0b62367429d8ef900ca3f424d5c407135616e288bc0651fa9358e15f8dbb1fa10ebe1d790f51ac544562c488dea21f319473f50f9962243e42d85103802a14cc77b50f58ca6330a828ca6715922b54567905114a131f68128307860e31f24c2c30106c226141944ef5959a2b645508a9115a63bd456250c394d6430c56c50e7953a2b248878ad49ac7358c8818be921ea439a886ca6715ae312451c50e7a206358c5f4842b21ce4432889c50308f60bc2873c57921ce15da888ca610e2a2992886c969097215fa861cacd15a6414452a4ea1a04a0cba6b1d103075e194c6b18443010e339c75087a50b723c4e0a9807b02593a868818d6308862fa415882b7075e1984750849f094201fc2b680cf019a101414a80669d43440c6b18443075e3a8433d867f0576430c5a591009d4344346b183af1d42432c56a4ea1a206110c0438ce705620aec330840f1e263a840778343061a16e409690b1029e0412887ca8d15823bd45674ea1809208d40198ea114ae299c1a7910e9e270cdc789510fa1f600cc750877912c626844ed8a57174a3aba886c3af2217194c6624f0786023c1c1a1510998ca30ea883ca630d7e2992882cacd0d7e2b4a6b1c6051ac5440e0428ce72169317e17b8c5ea20342bc87d90ff000a296c5318a5914c23bd453250ff949e292c5218a4d1dea291287dc03314d5358e1d7865317d21dd42da85b1015e43e21d7cd6317d241bc09583af21f543f63ed87670d0543ee3ba847d12b543e6673847b010137f656c8dfd15a543de180832c9f4b3e9451f50f5885643c2879c589150943c630190ef803200544ad50ed8fae2d52875c57921d315dc4b490e781e612dc02150e58ada42c483750e3951243862c58a1aa17b42f441a497192e22b2a86fc37b0655142628480989ac7358c837817f21bb42c42b650db8b724366095895a996b190466148e191c2235465a88be9357006400a89ab0951435e55d8aa1159a2a4456c8ad30c4a124286acea70f49434e0a987a49ac72fa46b150b1814e42c26b1c4070b72358c2bd80ab067600fc23e8774984b2ae45658c2515a14346602878ca19f2aec5508a9115b22b146c98ef0a19b12ec56750cb8b062a7a864cd8b15b1431e2c18a94a18b018c03284089ac711e41774be997d2358c7e590ba97d3358c7e58be9002d430e21583370fba1e02860ce7f217b385c40150b98b162882856cc0521722ae25f4cbe90c7e42da5f4c08317d2006c856906e97d3358c00f8be9217a18ec33090c1002e04a40c385b719ce137417850c1861e0aec85fc25b039542f65f48d63080e16c40c390bb886a005a85ccacb0d7a2b4285bc2bf056e1aca5f4c01f05e2018c2818be9216b061c0bf85b697d3006c5f450b3806629ac52f8a6109762992858c151025942be0198a68a15b3ad40964c279572309c5684be185ee2f82613cc271595037e083810902ae037a855c62b0ce542a65308a7514963b3450c50a794ca29e452788a5143942963fb8a96a1472dec3d250a1a04a427e1b083288b67007c00d85b3025a018c178509d8b9a2a5284dc377186d426610d8ad6a12f160c54b509586fa0ca26feca91159a2b146c58a031a25365e6cb8a1a99d733ac6fe509395b22b2c3fb8ac2a12318ec6614d639916358c29885af0aed423e1728294a11b1e943cf83e90fbd422e5688ad91596224c55c508986063b0a843c12302ba0eea746ce8d117d421628886b0a107019c26e8d9ea1030c0c35986e91ad63f1e1f68fc6a0ff060c0be83bca0fb177c2b6507b80c60194205422383b20d2c1114db19b623c7a83cc1f106ea0cc283bc57b0af214dc782507584061c8e3918672a07b005c81e507385be10ac231507188ba11841b581a29d470ffc7514e138606) (ReplayFast.packedGroup 6 0x3a8453d885317fa24fc3fd8803105d3a8663e8ea1060a237a5fecfab10a501be2ef806f17fa369e019916497fb3b04750406f8b7a01bc019913514d2248c5c18d7a80df16f4760832f065a0efc1a48779124624b45c187fb0f1e29a456c8a7d1fca01bc5104233a026004c28680af0ca60ebc5fe84a70bbe15a47fb87d90d162b0456b8acf0e2a2b5453385bd17d629ec17291450466414414286b70b5231ee756857697d7214c5f58cae97fb404c00985bd015e19841d784a70d16177c2b48ff70fb246c41728233077e393c3c78939174a1de4683834920ae1cf480b4233846611741c081a31b4e02145fe8c7aa363450c89a892312422e0c5b58d7b14d22b645618ad114fa1c5465751358ef2341c1a480ef0f4e318408250e586a62eba809c3af1a6938161b58da717f534d66b98d350a720bca6bdc78f1a1f44d48728a3e8b671e3c3c58d0f0d7e29944298a7884bb385c6574013802616cc057825d0f4a0efc6bd8a6715922b0456b871f00be12848378c1516f604345288a7b05ee3812789c581153935ee00985b3015e09743cf87a51af612848378c1516f6054c7cf87df0cfa36f47894e05882a38146574f13a1f600cc3bc8a6314c224a438f8b1b175e30ec2f984ad0afd35ee32991130b7201d478945b3815e004c12e879f0f4a194c6bd867d202612842d949fb906a27ec3d64d7b8f3e1e9433086530d161d5c6bd86b322260a146d2815d172d16ce5bd87de84bb004c057892f0cfa0974284c03322ca299a12ec01304ba02bc497867d075e198428491a70b6545265318acb14ee28d44018a1a8b670bc42d985f30c060bcc8a4803321f6299c5318a2714c228fc1a98e52a293018c18085b706c243142bd80f3229116de1808e3b1eb116ce1788063222616cc2db8f9f198e15fc1a382f3010e0842080c33f02020d1a8d6ca59082a29b28aec7b1235a45728d7cdd312d20d128d6c71f1d0946ae2bc91a98a6e0bca8d3ceeb1a0d469635f874c925f0ebc3458e4b125d46262c78a22925f08ac185830d222a24ba82cca65000a293a7fec0ab007d3a1e53485cd14b53a16530841514e9142612e8508935706140be85b68a130214673807484bb02bc329825d1cee128400991890cfa19847438509135642840198e851fa645dc03d807e935741643ed89aa9d0b1cc47fe8fd31d0a3b9c0dc51a3802a446446650598e1a1cc47fe8f731fa640f47428e79195e0d645d14e87815e194c82c877493570ab4359425d815e4624329911313561ac435b872f00ea0972119ce870466118273bc4e31ced468612982dd85ba0a528c6c25d15e5462600980af0ca60ebc80984a10ada45bc2718ead231216d42bd8fd7066a45c28c4d1892161405e80b8040a27f0c041b18328a027444c17889ab0d621adc7ba80630036463404287429efb02148c486070b6925b64b6830b061a022400288ca95e71acc7be913f0e85004e0578653075e004c3d28c4115e6404c789919f8b6a16e43048ce695e71814579519d87362d960b7811a95e72bcc00987a50b6a054c7cf8b64a3371d4413b874aa333284c5168e3514dd464e53a8f0b146546461d0839d05460932009c0130c1616d40be808516cb0bcc5b250138c16020c0429012a1cb0f4c52b4013a32243941d791930fc218140095197861a46561b489ae80272bcc3e18f7d0e721a2c4b48012a32718143e05191a1ca1cb41d78d34a1cb439430291130b61077681b81dca31f18fc8bc518d825a097429d85b69eeb1ac415c86b69d1b00547c38f75002e3a3481e4ca3802a3e1c7ba8017117e328c010518b83c2072a8c4c0830e86049a8c3ca65193a293a82cc30d20b146163678f4aa30707b41945181897629e285ad0b520de45642b6517f88c211741bb8e9ea2fb0f241d0517b8af645e6052895aa2ef18fc12e86b2a2db45bc2b64127823a049c8b68066a2eb3e7c2be51739b7a2eba58ecb1d12a145c62bd877501e618fc01f516f8b6245642dc516d892601f28b5c341067e00fc1078968a2d341bc5cb9159830242c2057d15f075e02ba7ebc6030c0e15ec39e89690e9e256a057c4c7094a0bbc0318fd71b1a3e7c0c080af0d12180c8279158a2cf287c2c28a9ca2cb162452c50c995762b3456c90c915ca30628b1ca5f14c63e94312864ca2c3297c20a8a72a2bf131c252850d0b614576531841514ed456e0ec8a52a2b3005409650b58b6242d40428ce6a2af44cc3c78c191a1d45568aa87150e222af28aacabf0e3e2b1a0fcc30303f1454e33d84a4a2a3096435b512788fa330a1d7c3af21ea449a8a0c67d094944de73f86cb0e4e25ea0fcc30f03f144ae2bb86032243005c87850eb8c0a35cc25187bc9ae718142bb4475860611d25f4d0b704b21acc35b84e30e851eee58683f11a350ebe1d7850d224e194c3309121216e1eec5f490eb040e15a47fb867f0cf642dc89b8cc50eea35cc4b6912b061a022400281b897d3007c5f48d9d030e0062875c3af2242449c32990b722823fdc87581871ae643c2891c5a90d6214ec3a150eb8f7644848938653075e129c2b485dd1fee42dc66291230cfa44dc6b990eaa247103c01989631342276c5348a67144e29ac51f83530ef224845d28b6b1d5e1ebc52b870d085a124c87547bba242449c32983af224616a43dd86b0a29f299c64e8a50a24744848938653216e)))) (q (q (ReplayFast.packedGroup 6 0x45bc2f9867d0c06006419990991356299c56a8a9d14f617345fe49ab8d0a251c5d2913b1bed1a168ae87ac86670b8c230845b0eae0b0419991ca895318943888ef2880f29140ec8a2c87cb1e9424d900a85bb0f9412882dc85df0834160425ba24e0402104c52d0a761d9a0fcc0751cee3dd400c4101a02e26ac1d7820904b6040458885b121f22c9487a84070ada330c8458ebc8203096c10481f9202e0ebc7088ef70b720eac080879f0ef61dd44ad81c5067d040680b825b041238442dc83ab02463bdc0fc89ab075e1a1417791cb0eea071408084a900ca1034460c7cd16a904062b681011d7922fe3e58cfe85df405c12d82091c2216e41d583bf0be6121c17791cb19d647648aa87ad128e25146688b8321a23092177c209202e26ac0fc825b1c2216e40918ef70cf6454c1778065081a1f5c6e787428d0b181434288be84b708240fc9017075e1e9412d90f923a20c3c7ff425b8c0a096a3a1c0d90ad9096e70880750e86096c45fce111dee43d447047439c2201d4342825b861e096a354cd3d14691a1633d8cb4841307e480b83af0d0a082458885b10b6a3afc8e78b2502520eb414787430f861aa43ba47438a06454c27187430c7e46323a1c50322a6138c03f87430d66194c47042098d0a405c1d78bf904120fcc1f880670a06436a104c3af202e2fe410486850c0a0ebc80b8bf9117e303c1d7901717f214cc5798b1d0ee922fe1d7901717f2194c73b8b1d17c91a1680b83af119a1e9488b86050d0a0ebc80b88cd117e2304607cef711c124be35b83b30ee923062d783b70622238245fc685075e405c466865318d616bc1db87598622256a342c3af202e2334104c1f90cf6405c2638ef7117e1a0444488c1090e26ac46581d912a2239c5b5808100fe00fc020915f0be601d48a9806500c60ebc49741f98d0a1a0c1d79017041207e45fc85f30eb12fe66aa85af0ebd2bce3b985af19911d663ac914100c601942818ef700ea237c020803f00fe020474b877912422dac497c92f0ee60d1a497d1bb210631b481e48cd861e34ea3acc6890d0b07e41049017075e194c3308e770eb219f4579892f0a06181449785af0ebe39dc2f98b1d077a096412f806702ba23343429102963b0c441d4807f1e112bce58e86050be646c42d783b70622233646f802111aa3a5c8e647598cc2194c0fc8209202e26ac1d78af30eb2233458ec30f04c235240e548cd8c0a17cc58e85af076e0c4488a88cc963b3bdc03a86b11daa237c46588d50e1a4392579c65303f2082480b83af125e140c8898309125e16bc1de825919c2019a497c5b9075a1ada3acc65303f208244d59017075e39dc30291b10b5e1d643afc30f1a851d662f98e708d0b061405841f98412405c1d78487162216c42da8ebf239e140c271812904b21d7c46481f922821d641da830f11be01fc74b86848eb309640948b11164a0a3c6b98af30c7e2382342cbf9194507e63af89ab0412405c75f82590b6a04a42d884e3075e121c342892f076a2f7c0fc8759052924be5888b2507ca0a3c497863f1612368c00b492f91be232c45f88c1111237dc0ec8b1c8ebf405c1048ebf04b22c441d7875f076a0c3c86e475f8412405c5928be48413362c72991b9202e0ebc8cf8e110b7201d449791d505de1e9460783ad0eae1d7c8968209058124be80b919f1c2201d4729830f075e096c6c591d5228201948dc892f1356405c8cf8e110b72048c03a85f31ca60ebc24383bf075a103417591d923a6180c00b820905821c343ab8baf0692118c82b81a2a3b32aec5668c3915b1467e8dc915ea11707140804d8ba02e0ebc4d591b91ca624bc8cf8e1100ea42346c5422f84160cfc11781ca9b1717cc18784872116362c86883bf04b70ed412d912c9b1724e44998cd116d6362c8ebd1550f59467e18785b10b6a101c091801b0eea15b40e2810101b124be72991b9202e0ebc8cf8129125e47542638af1002e1cd412d820905c20b028ead1b90d11474e5648ad518722ada8e8c5b10b6a140c09180669ca7405c1d790f90be6384477b88df1182234474b86051ca6235274bc03f00823a5a738c775062239c28e7d0171d7e0fc43d24e7191be232c01088d5111239c487251cd9ce22eba5c9cc4f0e222e4a644d1551911456e8ad8a3a9d433a8454d51c5901e1a7a8d3c3d31ab53c2e5638a771e1628d26a1c261077926ae80b83af060647144d5850d0ad23fdc1f68d4308e926ae8e2856d019e405c8d391cd06060ebc263915f0c0626aa8e6c3032397194c3ba51c986060f8c84d51c7894211d28d3d1a7238b46e417751c38e1e31528e0c5cd153130e661c8d88a37f3cbc58249ab971e0d9c4d5916aa37b325c6ad50bfa17e005a8ddc72d210546e687a9016a36f355404091b18d623dd43a15017a362004c80b51b58976297a8d9d179002146c600982eea28b0c2c4ad513594b2442e2c58a0ca02745bc8378ce712db021485840138026404c329867f221625b43ba50f785e615ea635cf751cee31aa80bc4c7094a14348b64fe5956228cc53a893114953eae180836721ee1dd40df893696e3188c0ec8b7112613a862e68ad0998f0cbc194837f01b501be2dc8075198d004e009806f0bba129a119c583227902be3fd89fe80df404c009850d0b7a02bc33082330cfa129c2b4806f14ce28e456b8ad50066) (q (ReplayFast.packedGroup 6 0x23544e48c3c96b30c2c8cb8b58962f2ec45c18f4b162e2d12721ce4f1c9a063c74b9165173a17cc8eb8267128a15ac5c185bd22952e763d38d06831f2e740c78da78c6e33126c5c0d71b152e76726867d221a393433e8da691a30f2417b839a8b1f080c741418f9c86063c56b8a910cfa3a9c1b29188831f390c33e818f15aa2a3c75383650b1e28820c7ce431c9a19f44688a8d14ce2b04564871f147227f44c38ea7198a0d241b083651fde29ec50f809b195e0f0c20a8947129a318c3fd83af185e112425984b1031e3962468c67d11a21de41a48ea691a33af449687fb12422dac4918b830cfa234455e8b9d1d4f0c045eeccc50c7218ec32a91b320cd2e761a4836106ca29d47428a19195e0f0c2938449032a3c0c5ce8bdc91a324845b5892916363a9c66286390c76234407990769d7b24845b58929163629845318ea78e3e30ec3d684ad0be6204c6624e978cba004a721ce4d0cfa43ec8868fbd1c8600cc4948b1b14c2289c53183530e3e30ec5d78d37895a34da73cca3314963b9c5304e71a022267a729c8fb077539360808651198537f68aa87ae9ae317cc5678ad71592313c4a48cb31ae133266598d1297d3130c407869c933f0c2482047bb9fee16d20faca8f0b9a2a02080c01303ea267c31b866b16461eec65a88d502022c3475983f300ce137477b91b6820318dc1478be902023aca65ac6370cfa1d5c48986b28f771eec3cf499f998633240fa908d161a0fc468d87df08461dcc65a899e9b4710dc85d4d9186223c02591c88303e62c320facf4703e9235627284850d620a6629c91b083eb07d41c58b2315ae2b6414c8a550606330c31c863b0caa23546c889230ef20d2410d80cf065936465628acd0c5644145698b83101e32946c885bd09863bda14ccacd158a2b4c387862b220a263c5028d8d1706203c6528d5b234e1a646c8869f029613cc404885f10d62d744be8b1b18c624a448787790e9a0d4c14c81de9b1b23c448686710e9612fc5484bef97de1eba6c5cff70ae12c8e0fa8013198618e431d8b230be6475c4a48cb31ae2099c83b91790add261631c84ab130935c65608a8d159e2b546898ac89ab312b46424d3b8b7a130c2d84b1d82562c445c483b70b763fdc0b085050be1267e31d86390ee62226255905a8b5f108c64141f5802619f466485af1ae218dc67c8d21207a04a421b875f03e916be66486371a4233e469d85af0c0e350a0fac66b12262c740fa45af9a76332431b867d002616bc33581eb0c0e18dc6908cf90032468a2d7c6371a4233e44cf8afd0d661adc38685af1112061c18483bc911317cc00b8015037243944444d3b999219f40098d3b1ab235c61818be49ab318dc67c8d211a8619ac094891315fa35640fa84370ebd356614781e907760c4446f4d43802a39e269dccc90c6e004c69d866b03e63afc7fb82669a77332431b867d0026267c67c8afd05e615da690c7311a4133fe7d781f499f3138c39786b09993332472b461387b2184a664ccc90be619f400986030c0e33e4670875899f333e45608ac90fee07fc1848cc31fde3f3421a801499f338fc68385b70e3e39ac8b94ce195ba341a664ccc3164718e431d8b23102740ec607420197123fda0e7c1cf05f208044094cb582560eda651c0651f45303e255857e97ff32441dd82b704c92fae255877497bb39cc89b4b239d5a2f740214b1d851e0ee2255c6390c7600fa1d7cac118762b2202ec019025216ea009c3af00ba143400984aa9067474c178ca7b07a62942009d0f5002611ec178805d08f220ca4d5cad714ce2fac53d48338b7605548ba45ad8a922a02080d15104b216b4271810117122c741dc43af80ba0bc428683af225d16de2c48a88875f194c24f8cc3202d0cce14286b685e326ac30386030c0a0ccc419805d0b5616a428683af09560bc4329867f239600648d88bff161a16dc6628b2297ff0c246628ca2935701742ee8605106616a428685bd090e2ffc4648eef181e3dd46fe8ceb0be626aa5ffc05d1fee180c2d583af2396127c25c9017181e0404188807e964b1f4c5ff4b2399f244f24d5d1d7223e2512419c33300ba16a42f9850d0b7a0ebc243867b0d02454c4648eef095615a42ee88330c0e44ac6dc87751eea330c7d590c9066a1e043eb89aa90671f2c419475984ce017a2dbc3f116450cce19984791c990eae2d58ff706122e22199c05d075e405c28682f10b563fdc080875917110406187825507790176080801d08f611f4199805d0b6104b609690b11d4e018467e43338f4a16e403a877507563a9a02ec60500b9096e6b887be80bb096c199810108f611f40fc805d075e31b485a85b70956018c0378b250d0d12a685684a915a116de330867f19460d9c2db4ca38cfe4402636c6030c0e0062607c60722551d0629d874097f3300454f4b2586e23e52254cacb151e2a7c2548ab88667040423d825b00ba007419949ab8d0a00cc4a38cd122c520ce304860b0f7e1cd400c43338cf645b4255806310650176080847b0b62040423d801d04b601742dc807521a9099e2c18d5880bb18141d7810104b611ec23e81f90b7200746c6805d00c642d4255414f85d60da422d405d88f601d424f814f0be61a2c30180191dea439c8aa8baf0692341c106805c829f127c330801f003a11ec2dc8d8d00c2099c0a780751d4e) (ReplayFast.packedGroup 6 0x2e6a5acc0af16b243ca3aac75f0eaa04a467c4b318c7e0984598830f1b421acc27180610d763f6c59e8607039a2eec85f4d8b89ca314c09185df0b712d662c48b5899c33fdc2b58013098e2e6c6b54c659ca631925acc75918b62c5c5478b5914b233845218d8b128e25145d28b830ef22e747a58d07069e181c35d80ef14da33e444f90f09b171ec420791ad173a0da468386030c0e46bc106905699c32a1c3118ce1128e1ec420791ad06ea0c046c54ce199a231a46704b59962e2a3c543875918b62d645219099124624845c18dc916d618d46b2908ca133290c3bc8d0706920d3c0778b9514d942364b589e1100226a45e787ad0f621cac207880d083229b418483691b1738ec6834b599ca63fdc63286e916b131967fb8ebd1f8e019c1d88d8b18ca004a845c1d323213da63198f6895cb27045728634a10707b489f4f9f9f3e3ab42be4e538dd6394a0f0c2591b22078446f505b8c6a200267cc63f19f2416c00b5035803e18f481a505b8e6245da629c63d09ca12146298d9e98b717cc5ce403d83da316c0f0807f007907860f082570529022631e84e5123d020652c885314d900f6044807d010200f40208853046a0dd47b94d5589ba3552828c4dd02be019a7dfc40f07792c761888b1d1f7e0052822cfc709ba1ada7e3c3031f8e019a7e0c49323161c347e04e5387d60b9c12c81ed0529319618183ed1ca52e1e5c38a7a875f2b04564871f13fa261c60787ad18ca0eba820cb0911be18f4822503d82560c4458e8b8b077a40ce303825f00292c2631f830f1611407e6a08210a02f0c4458e500b86020d8419f4fff884a109c6a14fef886e10d46a143d58326187a0ebc1d715ca0f527edcff71d7d3f3606b856c9f47163450c4e43a022108c7214f7d9cd628fa7a0cd6f12b53c762c68a0c9c870c247214f158b1a283a788c08d011e113228cc5190ce13bf660a87a4916f22dc2a54ebd87da0c0c721c3b7076a048c72143d58db60f52493c63d124d3a0e2fd85fd15d22c0c2e983d70f1d39de101872b1e3d393627e86489c8709640334e25925a1fec4918b8307ae3c543c74dc9970623a436c8dc91f39387e01d80390ce9144e26e85129b1b0f6c7884d718ba23bf2634c48718d2004a69dc2831e8132d62908db2981f1eb44a2880f1706251c6688fb11dfe36246148b2d09f209e40a5851f1c3e36ca601c8e917063c725f4c75b16b3004c2b54b17815e1a22421c8a309291ff638f88f1128a30ec69b87ac8cbf203c5c18c191a762cb22a2d0390681136680f90c5227d063e1ac835b14110406530871f14c5039e0678570815f395c0c78e970202393407386370dda19ac32f8ac1159e1c5405781e503de3f5458684dd0f3e428c3ef40af94ce28e40578545006502be5338acf14f61ff4657841509b225340578a508cbf3a5c07381011d0515161fc81f3161a3aca26cc28f0dda18dc0f58c1509ba3f52073ce4d0202063c74b859322aa2c5c5608acf14ce2b2431580e7088a13641098a8d0a92197c4a389451292318c4078cb3075e30bc2a28751233612c4259829b03be218c42188ad040a133c12486a28cbf0da4601844515922b043158acf22aa475c3d785f3081e1cf47f7877516b2197c35d87970e9616c45f4890c8cbf19ac0f78b0d1fb6018c85144d9962e063c073865f1c9a4432073cb17159239345338101159e2b048aa8a7b082a32bc4a3894512922534631887d19661fec1d78c2f03fe303c528830101ce07c48a18cc516422ddc31c917881cf29ec567818f1d2e28e4169874d0ea21aec29f87fd077e3054223844b0bc2144c1a483570312136476a8a1f03d60c9c08280e711bd303e4fe89c3130e0bdc62f83c113fe0e6c15081b10486081454688470a8a12cc087465f86020d841fc83290cbe07cc58687a4962f063c74b89af859e099a4d1cac71c4a1d2a3fec7df1a35176651a8c5514ed08be47f894882033e8c0c786f702022e1c33e8e97045e00cc4b189a113b6299c5308a3f144e29645318dbd1bee1c7c3158923125224845d78bb1163617cc2fe85fb1876145c83a8ae9095a12c481d8c0f0fce19ac17d81cd1232027c18d422f8dee18dc3358cb50f3e346c1478b0c831f3e8c726818f045e2b1456b8ebd159a18ac569870f15b244148618b831b1917562eb85d5100108be74b85d91ae208bc18083630ff908be7218d710bb218dc560818f159e1c547268a6715aa3a5c528822f06920da453d8caf162e2512117ce4314a2176431b8e4d14ce2b540c78e97045e25145c18f4b229e1aec2de88d518d639dc26e8f7d1a8642dc3a7873d135d08be6b885d90c6e390c560818f159e1c547268a671d2e1ebc65787ad081e29ec2f9873d1f9a2d644d1822f23293f3631b84e511aa3c34753c5bb02aa30f26b8c5d90c6e390c7268a67000a331452845d99c862b040c78acf0e2a2b547268ac91d4e35c482881f106020d8c19483bf237a1762753c18f1c862b547268a67000a294451c8acf15921afc56087151f5e3a9c53d4faf878640ca721ce431f473314784d0771e0718e431d8f0181e6256a3fec1f10c6e1ff43354ee781ce00fa76ac3010cd60cb431c863b236515862b0878a8bb333142ec88129d4f0d8475345258cbe1bbc76e451b8a3614944878c631875390e721818f1d7b3a5c741c6370eea0c2c186895b04ce))) (q (ReplayFast.packedGroup 6 0x32d26d9c4f11b653ac623d8eb098df0a4c637515785ee173464f8c9ca2a70234047844ea2971bb45fa51418e323884339513b8e2e2ba289bc4170e561ed2899c09d232144be64f8d7a9d9f29b45218ecf142143f631b86ed0cca43f433350a7a14e2992896cab1152e449e55f8abd1de62a1a4f5c415195e27ac62f511f8906190288cca771de629b2853ca79082a429a779c6bd1de5445e14591158ed214bc04c4beb81e62faa884c1f1227e115c11e51058492307a881c1f1227d3b7e0f58edea1fb444c87ccf751d4a1ada87ac6390cc92c5e58b8a94a1d7029c0a880daa1cb297c5138a3f14ae417453150a7a14e2a6a86ec3671eb1430e74b86509c2f29cc52f8a4915762a5450b8415114931f670b8ece964b2c342f185e106e22c945bd82e518fa119421681a2969f1af45a7503b959a1af462a8a0316791bf63e88ea3161a1bf2328c67f06ce19446624faf952e3bd62c08a86999328947d78a4090cb21940ef44a999923bd475084a909764272786cf0d0b621dd4756863f0afe40ec01f4cc9a15a3bd4254878b218624ec55a8a8519922aca86dcad10e2a2b6286ac5110e1535f631d8d7c9dab45543878acc8ca319543288ed4a1931c7c7da50c39dea12ec58b8ef115150a26144828b065d21fe43f878aa17f29ac8da8a64a1770c0481c916aa16b264449c50a3a14615e2858c3671afe0c047d58775002218f48bc50a38aee3ab47ec4df995121c7c5484c539bf22aea380c70118a53f662d88fd90b75426647c890a99270b2c38c8c9283d31c0c0f4866aa11b29945138c5514ad421629a84e8a107066c50d506b83e2450a820c43f0f8539360a9806689f313e47265027961a3ffe3cd90829fbf29e41e08a4e988f02ac62385bb0a0a16d27edc28315f93a9e2728f0d1d4e40d2628c1ef18a1363e3158d8e9c371f0415f8e1a9f8303d44b44f8782f2060c0844f71a2661e2c3c78fa10d9e0f0c53c4887910e15e279ec37503c60cc2793c4dd2109116e172845a9daf1cb43728637216e1acc752866a8dff2c3437f8eca9cdb143c2b541e787d6079a734c353132d340e3028d02840316ac1004c7b98f616c2729d1c11595393e21f87be9c3711047c34d039cda43ac3028d029b23455c743909d23821b142938fdf14dd2e7601e8605173907e631e84e503f11abe55c8b3f153d07d609586af1b21020654781f50101382686e80e90af1371658d8cb30e323c7c14d874c9b7745bc2b84d8b98f230ea6aacdc50931225644a8e7e9a872bd42f18d2b96161e8a67cc5831a55339612c8d9099c3256c07980b099bb178480687a098fb2c343cb82e508b9319635e91d70fee2e4c4a381ff0586334466e823498bb37447044c5b98c630ba629c5e10f3d303e147828b04692fa657a87a49737160c54d48fb824623ec7e34b8786021e9c7b08e3b0c06181c5dd4b599fc23fda0e5c58d143902be13081ca807b00f4057868282af055c0ac832a962f2a6c25d8a9e807b00f472b49af813e030a46fc4ad17811d763748d5483cf09540f390268eb307fc6d84755861e0eea39dc2b7076d156617b89188a2717746068f170f3e2eb4672815320d5049e793892280bf35ac3988dba807b00f402f87590bba2e7409391690ad5124e62e83110ee90c1642b8b5c824f17745f48ec880bf00f405786e7002615641828ac1156e2a34311805f024e299c39d8755128e25144a68c6310fa1fec2898a510b022a745c287a514f6345c3cf8571082a317c3ab815d021a019c6298ecf0926237c50f9179061a3dc2289c6e700263bf4763875d0a251d5609387548e77177478941278dce004c39d81270a261d743cf41278dce1cec807405f860a00f4093805e8eab299c41a8b868e772c342d485ab07e209648a8877307751566182803d151a17cc0938f12860b0c1401e43af86d22cc439e9194860b1b9c00989ae824f1b9c00985dd0b6a16c43d28f0d0f3e15c426e87570e76049c1f890b083c3193427d86de807b02bc2c98c5b007a078455b83af15a9078605790f31c9e38fc2c98c5b007a0c140f0894719a2318c2db8d89097a30ea0a2c14505390c164b589e115121c7c3d68c0f221107863d6871f0b6d00f65ac81e114ce2c5c5468c5b15aa2b040578ab70c460b244fe89c3130e1d642ad868d0b2600f45cd8947128a33446318b8310fa1d546348ec50c661ffc40487f110be1564528857101ce035c8b78c5309ba019c6b588df04ae18fc1828fc08ab320b417b8be111a21dc4051811b0ab201c4005824c97371ec441a840f14f60da44308d0696630c2c79e475591d22e0c7628f68807b299c2de8ff70bb6177c5fe86eb05ce29ec0098755128e25146318b8318a6453c0f68c7d00791d5637587ad0f621c34207849306d21cf446f863d09ca367a0f0c75916b22b040578ab70c4633844a38c6319a231a46c581e1207a237c3aa8b9a83c32c5c057875916b22b54670894517062b0455b8623128e318c6688c691b160784598872f0e62350c0c38e1a96632c5c057875916b22b54670894517062b0455b8623128e318c6688c691b1607845468b3111be04ac76b8ef71716446426e80991ffe0b846328a7b21fa39a452841e18b7a3fdc3c786eb05ce0efc0f04ce196b21d6462d80af0f5a1ec4386840f173604ac1888b8919c12e6e584904111be1bac6b584e51fee) (q (ReplayFast.packedGroup 6 0x2a5c5378a99142628b45408a9f148a0d5c0cd83d3112a103c41e833b025603cc0708f90907b2a7c1e989ad13ca25bc54a8c0103b242d219dc6390c7623920dcc92f037229d453e8a6d14ee17346098a730c7218ec4718c651e6106e64978bf90676292c5218a4d0b9a304c52486390c76232c0dc8f30867718842e68585182e286450d8939107a1c7c63186390c7619c446184ad102507d6497801506762bc46238bf916ee0c246b781f512de27944d68a6f152a284c5168a81148a101c4728357132240f42078eae83eb0c246b78b7703ea16144614c658c0e180c1848f7301c2238a0dcc6070c060c240dc80e11195230e30386030612274407088c283eb0c246b78cc316ee3c346bb81f50b0a230a623c92f1b4503a64ad80e90af52bc63e88af098031e3c3c68e530d8a42725bbc30f1c312c8e2bc8b0d86e23e54890492f802a22961b88f28907b284450d8c13142d1e662418a810b0a2842241c58122510cee31b8d1b0dca444c690892f0b7616e463684a6866f1c1c33242b7907a0392096c5811515005615b8093025a1f7400a8bb705d30cdc19d42b7825a1f7479d412d825a024c15b8015214617cc19b82e906ce120c254c6870f05120e1b390c30f050ba617484a9214e45548eb8949196600cc19cca591c1a289a19bcb8701de0dcc75c80de825b0dc400a82b72146181c2f991211aae1e041068ceb066e455419c91d7128e318c33884ad0af603cc0778799204e0c04783877503c6190409684830b711e66024833722aa0ce470b90a718ca45a454c44a98066295a15bc01509520adc858868709fe0cee0199134856f0dc400a84a92146180c2f991210f06083415b833b1afe0c045bb8d6f01e6463219dce1705d2429c452879906762a5a452c33b14e91e6619d8e851432292c4528a6086771c5431187ad128e33446318c690ce212b4493857b22e20cec7eb42b781de41242bd82b7057e3ab478286b88953428c3018da70c6e1bb487e877523623a5c18585a90cd62c3c1478eb2834f16ec7d485b4802b300400a81a709272c5c67590d71f0a12a48aa9126834f3c2466140159802005424981a6867333ac896433796462a82160ca6f223229e20d3d123002a30042f68c47066e069c5628a7f15762b4c51e8acd1daa417481d8a55039a43720e4cabd149a2b1c5038a34834f455489084350c0617cc661830919d61a1c782877d0f0615ec586833921c61eb44a2880f0f321e941f881a7058207247cc47998d761e647db4337998615dc240895b039215e4184868718f61df43c1879b066e0ed2623ccc3002a30041b88f95224215dc256848112b62cc42078c47152e2a848d18a98988f311c59151218c06181c8904f95861210d47ca4c47a2aa33ac2bb84ad0902256c598840f188e45a489391a3a21e30ea8b4c5811511311e5588ab311e630ea586cb0d0b561e6c12883ba964733ac5628abb15a62a448b48acc802b330c31d86390ee62c8c600895b0256311c3018607002a350c070c12b1b4603cc21a80b1076e05740704d4386e2355a623c5770af2311c29885ba98033d1c6008d43162d30067a38c010f0e330c31e863f11c240f40958b8b086a10dc746519f851e00c2819c293081921be077886e9803467c6a18c011b470c243d380ef06e638ec3018da30021350e6618af10ee6350c09591a317160eec81981f49a8718fc31e895a95e3350c57851a38f36403426e8ef6a33f0c2466183711ade18fc8c6873d025603cc21b8b8b232f2eec1a1518d807e01041a151238f4e03bc66186031e0a15ea88fc46308ba42560ac81a2893b1274332414182821e3a814d0290f39420e0f890949e1729dc8418f0aa10310e45984f859f0a2ad27ccc3ad0b72447c3ba4f8595622ae47c28a8499cb0c9c1dd475d860618fc1308ce521021cbc00b812907761d741f64d9986fa3ca2672c73104be420247dc3ef11f633946cc48fb961a220c37988fa962f2c5c54b4f279e4e019a635c4e518d623547ba91231f313f1e3778fc6964746341f7830306ce430c76f8329164621740918b38a31b18dc3768b23231719ac00986669a03374c4b48d00a3132e241324e758a9239d28c0c309067d39d65a087509a3719ec162460b8c16337621e87c08e031f1468d87012019281e5038c7485970b2c3a64af199ba1e7a02ec4e500b918263048e7509c61cdc57885bb194643541d886b4a2fb328c86a46ff8fa21bfc7644f9186120d047c88346a2eb1ec43d6840f0e1a2c2258bcb17154145ce8c08a72858b18dc162516b86fa355a8b1c1ff13a941261b790489f1310c47c44019802a00648b151698e1e3bca8b1c01711c944263878a98a1e31f445dc50bb8826317a836c6d303b62cf276dc71b1db53f5e7eb85768267006c0994eb980363ae2832c60721e11e763ce8816980f0fdc603502386f6419276ac7471da9400663790229c4741b471148fb91f6019a58ec12b16393db61b09108964b1f4c5924133a00204ca75cc30d1ed938161b090ba97ff0c0c5ff445988b23812746c0191d191e763ce8eb89fdb01947f64c0780c2301a59cc303167131261898c48a02715a480950758c5641d2081c10302093d5617b8f54a2bf177c0124b8786ca2e1a02fc06100bd073e31781cea2bb0bdc8be50238526408a839c36920e5368631f8da083d318ec0f44cb589e2) (ReplayFast.packedGroup 6 0x3ce5e683b681b3299452f8bc514c1010e79d87d30f8a1dec02180ef0f4e2b7c4af853713920b3c6308611190e2eac116834480c70c3c3b440439e76010c2b58f7f1ffe3462021cf3b0ef6018c18080431a321e6c8c140439e761f143e9867f0ef6257c07980f5008615dc180856d01ae036460a81fba306019a06cc3010a1e126c0098883231a184459880871a29010e46484790972010c2f2850f010e2cc4441844280c7257c33f80f301b215dc46480630bca1d0a06cc67f098e278c4af80f5090e3cec3bd87d30f8a3e642f98d830c22021c06c856d0bca1e5c2528eef15c2330c6c281fb142e28744498a1a83f71a144a687fb03f6162c76741fb8b16296206cc0f3009203640318061094a3bbc0fe801f03f608d419e877493c72e5c2ee89e292bf257c2bc4f998d023e163e8877c9eff15bc82680a5003a3dce2bc91a90af53c663688f189edf1aec7ce4453990e114c71d4f6783e6019a5e6c311179912ce0ec86cf13ed085625884b315d5077659e874d1e6609cc10a81dc8b7f18c455685bf153d36d63dc8db48083031c0208f609eb718342bb4591959e2b044be8ac8858f0b1c20885909eb30d5417d8f669eab3d440498f3181ae0dfc7fa810a9dc30c0c1958ee101ae0a440334f0d9d5a1ac2783cf7f0aed3bf63028a5c937b29747a58a4692d3299c7aa8a50807f15dc2bd860d0c1e02b401f89690e7226f2779c73705e53b6e31b8c3d0cd607cc0f58fd50a0a019a76ccfdb206900f6302803d1d2e15ac00c4eaf9daa2b12746c5891515394e146829308c1386611f85ec8f8310e43e0435d94520d745074e179272318c6424e058e6a393a663d147198d37ee62a8a26834f04a40d346fb8df61d926fcca75150e383451945d58e36175476d4ddb8f8637ec3e04dd382360e826d9c1f10cd9368e6ae8fb886f707c41bd83289b230b44361874c88c71ce4820440b966607bc033415988ba118c8089025052605642054d7587822582501ca03186116b62d68a9a9a07340c2dd4d7384ca05b2107c43f041e0c2c1a3483390662b52427c9d7109e274a177c2e105dd308e5068c2314ad351655c8bc31585325e64b8bc09a6b10fc82740a98152256a68dcacb15a2363c5614d11a0262e5a681c53108fe069a680d06902fe1f0a672c1eb1db133565688a4f0792299259ac837166a36ca65fcefd182a3faa655c9311471323e3e48dd496cb2d941d04c6d8a923d6a635c85d00ce1e94147866698cb03541984c47887e4122600cab914a6347451d4bf995a22b2c7718ab8979b0c3c4ad4b87833e32fa5accac9156e1b1456a4b258ef6004c5e68704964706642244b1d860611d41f58283077518163028577214610e466184811a692c36505858b14852c161a58a0895e31524563cabf19aa28ca4e8ccd1173126163878d2492ff3bac06a837f16b20dfc56e80130f0524be26386b5098e3bb435c49279fca2982472ceed0025191e3238a188b9f23a42a485ce91c7344449b415782ae0692470c6251de5232e8cc8a9a80fb020c03e83111079230e64787ac911334ec1dd483da3120ef2375c2590dd61aca3cec0631ae91da612a83ba8e1707d458e422f8d3a08bc3d747018fa63dba37ec6f50f491abe21e843b1a01182e6fc8a868c130dc47ca42c1858228822f8cabf158e17b6315869e8aeb0efc251cd450f61124e52f8a6114d6299425d8a6885d318dc12c8c3d0d6d0b0650c8a1d0976285a106d17314e907268488309198618e444441b980ba04a480b875f00f90176041808500b9006600a8605214632ac00c87cb1a061df200cc0150c0a428c1068019205a330c891870d0c42124c0dc8bf90946182429a90ad05d243fc2d882c11aee07241e9816d047e2ca2251cf051ae5124e00a8605214610e41b88b2316623e5407a90e885d33e1454a420d8c0a1f1466d87c10c16128c2bb4019802a181485190910e02181421c8cc3202e261200ac01505d2006400a820d1cba124a106c015229a006410690a30c0e180c1b6823b1d724404702833b8c723312174c7d705c7373c3cc407b949629545298fbb1491006600a8ae7041a428c303860306da01ec17487d71b9e0064171842b223d006600c858513a10ba6746842b0e7a1d3c4708d6f0c7a1394635917d00de01fe03180610e1501ee00a836d041a428c30386031b4e18dc3ba807b06160ba42f88e97067601fc21584e5124e15d42f645f1801200522f6c345056a0af435c453d99121e2a285c97f137627d458244ab92ee26cc4f68b0485d3005411dc3831aad083600a8423041a08ec184836d1c76460439e8b95198612ac0e2918d042235bc15782b5077a05d423187d7092508ee3e9879d1edd083600a836d172a03d4211873d23020c2471d8b0d1f2a2cc46e9919509be12dc2dd85b102462c942f8850b0a1a144429e89270bda1f5c17586810ed103860778373232e38ea040c2e1041a08ea00ac01505d21bf407090a30be60d9c6cc883d118633ac5c38f59039a020434290ce8103251c4a28cd117063644357808091870d9c665483d802a366439dcda721611bfe3408f48867700cc7e942e9802a2294070809305d107d639d83ba837f18f42728c6d0e62376a070c92f01c206e618187751b460d9c75c8f59037e463431c8fab1a7643ac67240e1854a311c0fa80150dfe24bc1848cc30372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f445aa87d1176e34b43e88de3167e144c7c2868121e22e343c08c0d1efd3a760198a269a5b1f446f18b3f1d3a34b2633c1ff0fed03ae00b80eb085a371a59fc55b167e1e625b7cb6b18892cfe3e88de28a27144c7e687d1167e2edc7d54b3f8a263f343e88de31fd63e147ff90f11fea1a047f6876f0ed60d440ec9017167e2dbc63350179f9a1f446f18d2ca02b17dc5494fff9506153c5404ff59546153c54a4fed945e153c5164feb9426153c50a4fcd8fa22d543e890f11bc62edc7bf8e9d0f0230364af8335181a1dd468b8eee9f93162c50c4b8d952a296c5168a97148a2e3453745138fa2144c00c4e9d8fa23a746064fab948e153c5224f9394e2105452e40b18162256a79cc7bf030e1ef265aca6b05ee29524cdc7cd1e7122c635e8c55121a203c597823f121e2e9478d89170ff641745288a3f1162103c18482d3076a0efc48e8a0b133638ea458c6bd18aa41744858b6b1f911486290824b10be22c403b8601196933ce15a82108de73e2c7c68cf3002d081e379820685db0bb43b240cb8196256a70ac7d305b52d4e31b86e51c290ac622f84650562025a103c6370dda2d4c3cf816100ce0a3c7c982069f3738344a08cae8de71bcc3cf85070a1a09fa7a0c36f208d3b965358d431dc93bde18983118c6e2ddc5f28e470622127c4ad47318e5e1cc400b45198e2e14643a54eed8fce122c5814ed18d6614d435b4ec986d22e526f8c4351be13a7680687d10bca3b2273ac3850f05077683686d303b936ee2c08d5595162a3c54284bb150d16b600c85e9018e16b45228581148516b63cc85ad003217a476887c50fa216f41c38d571aaa08842fb8c7e9aab00641108c7f1aaa1ec48eb840f22ea0c246dd4d55825a153c4a2889b0b3e251c6318581135225ac5428a870c462f1430a87710a3e11c417d8d548b5b00642f48ed10f8a1f4474e85bd135a27944b78a6f15262a6c55085f71a5a0e1c54085ad1aae2a5454b86230e2a0b2446b87ad032606644a48cb315b639d2770c739060d3b464bc87989d3b00642f487d305c5396e80887d3205132362fb8c8c9c27177c00c40cd819a256a6ecd011076d36ee39e8f408887110c561475584c21d5269cc5c3122324446a34cfd8c5a396a67cc4330862005a4d5c9ab15a933b6333866503e612840334cc799f2459a148c29103ed32fe2fb8a9099232aec2fb8aa297ff193c4bb4427884e005a5b9c18719d92ce63888ace83f70dd46d7902503f5047608e85b896232a742e38aaa937b42b488385c3137923ee7e887c28d4b45bc84485b88cc70d9471d46598b1229b22f8c56f0a1a05842f7400f801e3bb466245d983a6001c0168317028e3762183c60f0c1a005a155cff71b750a1e3d682ab0f6108a62a485c310fd058e1b88a34826b110400b40e7a2122a6a04ac135012a058a068c37916e9031e073830707de031c06880db01ce1764052801b21d60a1c1818367169642c4194822916e5039e18180e701b6034400d877517ca0a1c0559076850f0c0c1f783bb17fe018403282870bd6220a2ecc0db01a2006c18183ef19fa019403085eb197d0c1e06880cf03fa3eaa0dec3670655039e06883ef019e0c1c0f98d190ad9036e068801d003600647688b111dee039c47d8e1081a303443e880c706060fbc0de88830cc617641b3832b01b643ac68f83bb0d4a330a2ecc659037a220c37683ef0606420c33186bb01a21f443e287d3018e43ac1dd8c91047e103c7cd85d914fe2b4c5668a3d1daa17b484c91c28bb345543d789451292203c65985ed0bb217c232cc303037a220c70986590ee9198e0de88831672217406b8e130cc615ca59ccb39037a034444187d1198e39b43844cc79f9a2bd259cc1bd11060fbc0328ee0837b0344063830307de1e5c7688e9d037a34641418fea837b331c0de828312b62ce469c8fdb8c721dd259cc95b01b6019c1958cfd0a1a1dec87a40d187de1e8c59c80d11da3177400c4b3987de1e843d185111fb60c0c00d8d391ad2019c59c80a71fd934e6030815f19f903461f787a10f4614447ed83031d3a0a1c68c8067198e057c0de8cfc818f0c0c1f7837f1da20ca4195801901a2031c69c828300ce3fd43d085110f4534e618183ef1a713fd63e9830307de0dfc1948f5302ae08c40494d39a02a34e2770c3671dc13fae1b383289fcb2dac44b8dbe9fb70c0c1f787a10f462d4c42e870302aa451c0f58bfe9f131f34678cf891f16005c2198cf09faf1b3c6a34fd39ea6055c7b0822d01253eee1ff87a09a9b2a1435e8a8887bf353454a431b8d961e2a13ec31b062e051c13e83de99a7108c6694b7f96fe00ca13fc6ed0c6e09fa0cac19505392e3617b8b8c802f005c8774c418dee31027dcc7810f061a043ee4fa98ade14342b64b0786022c1a677c40f22c5042e1bf8f3101aa25fc083810b0fa633ba0abc37f0602321c71d817902ad3e6626587210d390cce63781610c7a0cca7c9cc6f02c218f433583338a1a11ec19980669d9f127c2b88c6f0cd535f64f48605140927164e28d7d1962256c24f8edb043d36a6303857692ff3cc44bf8add1dd614342f74b9193ee2e426c9c0610bdd2eae56c85f71559278e6d48ad891c724dc05288e29113055444447919b262b623b4caa3155a1b14553474387861e42221cad921b61eb219ecb891f260eda0fec0432041) (ReplayFast.packedGroup 6 0xc2c09740cf819e256a08fc11f12b50496092895a818b03144ad40c98192256a053c0a712b504be186895a8137026c4ad401d803a04ba00dc01b025d110e180866301de3d8421f905f0af108d602482348883250461944058dda025472842339756110a0d0cbcd17c902566a1809482b31eb44fd9110812b068437286ed187a02541198158834330f40ac836d139219743c141598dda0254095863702b2330c857415982b200bc37286bb03422a6c54b8a9315021c5411441a18dca024c3768095034230f210bc021143906860d080f70f3106860d08581142106866f187dd0342321a0acc09502560a9461e815914aa3bdc10b4335949629d470e879517a62b1a06ec30719ba005a056cbd31861025637988c10dda00bc05685e9025630f431b8cc30eea3a6c202830d12b60cd4723877b01be037404a8083088203d46e343358cba11e43c183350af5128e49c885118b1071e6198c5514d902b60178c3d0dde18dc3ba89c912be127c056895b007e071c7e78ef30d7108ce3ee877d02b319744e4412b86020d9c2928782805f369c01740bfa1b62b0a017c6050dda1b940958c3d0dde005405f8b9b0eee331c84b821b21961ddc3ec86bb02b2128c207802f070208ca251c7150f5e2fbc4a28e8717063d2c2ae41598e2a343c3c68d2512662dac30b87ac805f1aec0d0815908be0b0c1df802e817f457c6a740158c0a1b9409580bf15a62b3c5328a4f002a001433f83f4817f1814376812b0de230f405f915f00322a7456a8ad714ce2b048868a510e2a17341e489ab11863cac1c085f3081e1cf471d8ea720ae070c4ad40bf82561bc461e80bf1fee128c8b68ead09a502fe30286ed02561bc435d8019153a2b5456b8a67158244345288a1f0e2a173405f83c911863cac4b485f3081e0d2475385758e7a2cc44ad44d3a0fa3a6c8bd41218242256a251c4e5093e0aaa10bcee514a904ae095870b003104ae372812b0be61aec68d870b09462b3c54e8c2b12662dac302821715ad128e37286ef187a1bc4269812b0be61bb430287d91a361c2c2c181230c0a1aec54d8a45154215d4251840f0d4e1e3430d89328d4f048c1df83d3077229bc12f8d2f0b72025c0ad8460894718145508a4509460f4c7218a6e8aeb1aec27286a7179a0ef41dd840f0ae91c2e61e81230de21c2a68dc6ed187a048c3788ad50b062a7c385cff70b7213943538bcd0776421c4c4412b987a048c095875502c216d2095cc3d02462df45e686f10dda4474095895b18de057c38544d3987a048c37884d30d4e16ec61e81230dde0fb418181f51ada34465c5801689a718dc7e390448257447427185bb02aa04ac03384d312b53236288845f08ba056c146806699132f4428887a097e71dcc1a181c5002104b606a8bd106ee406c7f08d1881bf03bc1b980931d72055c06f4021804204b454d40438126042c5f940219796008456e8a4e80432f2c6f1837301de1e9c56f89c90a6e0bcc0108ccf1b6a31840498c8680432f2c4e48de30f4e0dcc3c1802118c21f7464380430125008656980ef06e61e0c5ba8b950042446c5324c6d81aa44e25e5c0ef12bd114e2638452964f004c4dc8eb692eb170c646445393723adc35842998bde141428886b105322e32010cad113b22b4c229830b061a0084184830b0ee61a1c4ec80ef0f4e2b7c4af889f0be641946c1847f0ad63e044ba85bd0a79114e6f18687070a03bc229822d06852bee2d0859f027611ac57d4b0b81de0dcc1848093164d0fc65e583f1161634643cf4bcb8f46179c6b44b27868204240838f8701a60692451c0db0bba2e5c0698be88acb2f2c18b43f583fa2cd20e4c89d1146215c40687e500b62c9c2fc85570ac9029600c878301b6181433d8e970ad616f40528acd15b22b145488ad30d7e152476a887e814b00643c18e970ad616f42b780db0c0a1e0433d87dd07ea029485185f322423dfc215905703fe07248839092839319ec64440a588462e5405281c887eb00643c18e970ad63fdc06d86050f0219ec3ee83f503e630d25a7c7050d0d22ae06a81768e0b006406d8705169e004c30280db215a22ac2b585bd0f1624e449d893318c632cc5b58d11159a2b4c5628c6d1521344685691551aaa268c6198abf178b34f469b8c3a969f036c3028b349157036c8568ceb11552cd63be878307061f72455cab901b6181456c855b0b262d3c5688ac312e22b2c4558893128e25144a48c63101e32cc28c8b34969f036c5688ac30c0a2b644b88acb0ab6164c2f9851b0aee12b45e28ba711e2318c407890f166b346c3a58549166905e6232845d02f23a7a06dc0db00310c9e0ae828f064e100a06dc0db1a220b3a06dc5dd01b615ac5cb906f1d860dcc66188e50f05280e16986bd1406231a15cd0091a321c0c76540ab861210e43e087bf0a7641a439f8fe7057205b41de83f3015604ba582ca891c1a28d2259c34b15de0f4c2598938841b083453e4a49949a29045278b4f14910b061608a22941734b45078b05141534b66968351069a28a2696ca4106ae2892606c60d1f852cfe35f822892b31cdc39c8016840f350c28986370dda2cfc00c8da7040e1f145c686ed0c6e3ab413f89590d612e362bb857b030a360c30885330d612cfe5f28b3f0ad63dfc4e480c71db52cfe24f895f015a45123a0d05f0e811f4626590068a27)) (q (ReplayFast.packedGroup 6 0x10dc21a8d79002e22346458b831941281e761833c80f301e410b49899c2e32920f9c32f03e626242b7832b093e3b02197c32d065e0cc214fc74b0ea609cc14f87e893f7030c003913293df3af43ae84dd0dd2176c2dc81f921b106f618081bc87ff18e4767432f8ee63b3c76041e99a320ffc0f440d98c7603620f4c5e71a3221740f981e9065e1dcc76089df893e19aa0f4cd1903e6179c42e85690cd607a406c46d78b0a085a36aca3505a62a245828c310e2e1c6436a86d70a1505460a8817c922f1c6489d48fb9e72393c00b48ef8602300c4788945185e33bc73f48bf91d22e0c324878b090e277a437c3731bc643b43c187cb0d02024c0bb88bf10de29fc00288fa917f2c2c7de486f87aa2bb449c8c6310de2acc5588d8b157521be5808b0b1d391dfe22782c30ecd18061eb85d319310f563bf878707aa180241cc50d1ddd0aa633a82a90ce11bfe1b28c368b0f38c43c740dd8f9622fc60680dc87ab0f545e5891687ab23bc60283d50dfe041e3d3837301de024c084810702f620e21eac9ef07aa3dfc2c3886e93df23bc6028d990126055c48b495b86e60d9c7bf49418f062f641b98f7e91df1e1c4778b5921da3012477c5890efd1d163668d3d1cfe23bc61d452f8ec614bc3a249178b160f5247dcb0b001d221636686c5095521be54c86c515291dfe54486c5150910b6215842d002d151618085448ca340e426946018b122d620bbc0d51e6205da1eaca1b0d8a285a0bec3d502fa006a1eacffd02fa007219cc09f04810b3e5e787291bd507763008f20820335fc067400f94b234240ee800e80bf127c00ac12f0ee9003e52b8015001e0404049897f2269003e180810100be144c5f280db07aa29ac3e2877f001e194200ac10114ae024c513805f147e0d2c1678a6505a600543028a5d067229a43e28de30d263dfc24f82028673295c6878b63127e1fec61188d5089d005652b8101144e0b3c53282d3147e0d2c530805f14d61c5400a833914d21f7448b8d0f1bc61fec61142cf80be19ec3c183732269080e780895e83bb44d4167805e8203350c02f40e1960e41ac76f80d98c72033a02fc05f01b2296479d87cd01c2442a06cc05f01b21f2c6f1913481b3036452b8a61144e017c10180d914ca298402f87810de6221206cc8c100bf03642898a6100be29748768101144e05661b88fb8820329a453585f714ae297c0eb81011fa644d2080c21314d2170c52b8a5f13b6268451f8fa51a1e35ec580834b0aca24e449986d90ede0bec17c887113de225c0ee831e80bf1d2452f80d90a2629a45308a6b0c46017c53181010d8a05642b584870c922e9c4738b6b095a15dc2f98d3c82b31b1431185bd0f163ec449c85f31981017e3a480d902b218f4272916d1c263fdc6cf805f0e6244847bd41599d36198c78085790c060bca06cca6b0e92298452f8623217e29a40ac8a5d01b617740fe856b10de45b42438fa509ca193433188e7095a2d0c06c415994c242fc5348e5d14d605644a38c6301b212b456f9134910b298c387836721c90b3e167867b1e850b3e532838514c227641678a6b14b2024c38a8549224a1e0c534888514ba17dc2e188d711ab06246434885814a428c01e80950c6e16a42d9d0f923150b3e53089d9070a34c46ab90bf224a29a2070c3871e5222141678a5d14d2170c07089390b6503861678a6914ae29846688f5114be3e840708a3f1f3a2964243858115ba296a2d9cd7b0f1616cc7b881f10d7618dc451c67f0ccd22160fe87499a122962167c38714c2181400c87491f72457c06d88a30bba0b3c5cb916d15ea0c9c009914b098d1d26302830d1a6229a47a890be802b00541eaca5d14c2299438a844502b20f544a440158eee036c00a85dd07c307e41acc12f17c90cfe3e28de282b317dc0ac40e194c2190c5348fa114ca2bbc49c8cd11f3a121c49d8cb3217e296457f8a5b14d230cc689870d14c6162c506856b139217bc03285110a0a1ac447d87730c1a183c07043298bf617d477e8a6a8407297c532821305a60ca41f08a3f040629a47d08dfb1a4e243c1df8cd1174a2e6478d81cd186a299a101ca3f060229941698213088a258c4d087c514ce3c6c1ac8db1125224b40ff820319661fec84687510da6368c2078941067d0f86532821314be281c7d08a690f8a299c78d892907ab32cc19c43298c0a29743d48a6514be188c4b189db13421c5c38c88d514ce3c6c495892d11ba1fec44283bf06520f441e98d1d1e3229a435d8749101a1e942de85f907a90ca653287170e32235452f8623147e26844ed8a650f52299c78d892d0ff622141df892b11ba248c5c183590e1a0b4c3028a5d088a258c3f08fd70652312c35d86d10da61d243d283e10b7a050c6ae8d610c3d0ca618089a113b61ea478d892d0ff622141df81cd065225061b28f1c910b0d641699063089e05a444248d58e1e298c1098a5f0f8a29a425990b1147d21be85880da88bb10bc1b4845c8fb337248df477b869e326239ecb470c9619240e98eec8e172ac45438ac309222a5a377c54915a107760138afa80b301640ee40ab8c0a02aa01fc605007d146631185188d4f181446a4663825e45c230dc55b0f31185e0c08d008bd32d3c5ce430b8c563e62092c30b10dd01f6092807c8abb396c3804525861237c2269c3010cc50c3657380da825f) (q (ReplayFast.packedGroup 6 0x188c6778a928983142c5d889310f520c4c1c58e9d17060bdc60b85bd09822ec41e486810b2f1e0c2b683491aa1142e5c18aed05ee21f420a8ea9182e13f41f08be1027e2ec42858b5710122d144688841035a3124072450b89820d241a5850b199628c2285c4c106923ca2260cb83182e21f420a8be1027e2bb427e88d105ee3aa41f08bb10792142c013809d10122014400884110be207441384c10c8a2bbc2cb8cdf069a030c7e2855f023601c401188b48b2f06b42cb80e48c8b2a6c46982168b2f305c09f841506260e2c1099059234e27fc4a9888b00e21c745b5811b0b2e1eca260cb8315da305c27e887d082a2f8409f82f71d520f841e48bb111a21304285c319063a0d2c1a68029035a085c4048aef18450f865d88b8307920bdc66089e50c8a27f41f089dd12aa2bb460b850b0d7616f44fc8aef234e27b44fa856d0c6e02cc18c831d0696073445189d292ab011c6be450b87c2277432289fd17621e1c3d4850b02b2274a285c41500da01ac0348051011a013402783c912620d2c4f68b45039a2d4c285889512f50f8632289fd17620f843eb8955168a34c44e981d9177227b21f0cb8313f20f245b18f4b0f1e356c4f486bb0d9e16f44fa83e113d925564aa8a051a6200124aac9d91a62273c1a889d28c8b2ec41e482f719ba02cc18c8355139e0d3c4ee8051009a01ac036804f00d23354255831d03a607341a48e6913a61ddc66089e51326255443e8b831e961e3c61486bb07aa1b3c32285bd13f222d41758d0113d216645d48d0990b64642680c1f9173a0324105823699df166445a4cdd9706330474589e499ab1ddc66089e517622e0c1e482f7071633544f48f4b0f1e1aec2de8b9d0ada336e059831d039a462c3368637202533562e18e6e99832e0c6ff494f8c8a253a645c3011ec2399c71d46f18c0a088445286050442322c55d8ad30e0a006454885dd15b21b3c2a48cc10ee604bc27286f09983181464582210032176c3828d6f094a15bc302822119161c1400c8e9b152203247304ca583da0c041968ca19ade033a645c6051916350c1104a3d844228f41a98ad6992315a40f94c8b8c0a395a63ec3c723213186180909e986f3b9c05843338ada15bc19984a4984721040724b198ee60bd458c4c058b1212525e7cd2b0f3d2eae4f1878f15b104760b0815d023a13940584ba7819215ba5cdc01f0c7e2c123a2c6cb0e8923ce73b872b082e23ca5cbc4bb15592d3e6488b4f0bee2eac25d8aa4969f17dc5544b478066003a4d3c9a71fad27465e68774934f274449c46f18b7a176c43f870d134d0f962b6856b01a62bd41f242ab81aa07ca110c0931b0a08845508de309fe2f2c1b98adf190e03bc3d389c91d5a05ec5f9853718c20bcc21686110fae2e5400f9057055622ac34386f11bc92d0e1e48140964b03242b64b0782fe006a582c6b30d6e14d42734aff955a29c451786cf1c7129361da8437086a005a455c22115a62a44526893b19662b3407388ab15b22bc635f8c32949b36145668ad3044222ac56c86bf1542039c5268a3d152230cc4878cd115e22aec60c88c70b7a3bac52a4af181ce2b4c11088ab15b22b3435f8a4d147a2bc41c2837f14fe38e452a4af184422b3456988ab15b202946a98aae949b08844558ad915422b34562862b15a61afc5488d13121a22fc7a88aba91572a846c288ab03fa28f2455d1250426024c41ccbcb0f4e321c4e48c60815b1afc05646d5819e0caa352c56d107215ba073d15500f23abc35288ef01ce3d92352c07922aa3abc07386d51e8a1a9236ac0e709fe01e438790e28d4b2af457f86d50d4a0e1c52646d581ce3d4c75d46a580f22af435f86d522aa3abc30288ab182e24ec6598af10d492bfe03c870f1432162c3524a4d81ce1e0a455cd950b861c3c552470b98fa3112073d15501cd1b5653c8a770e1e29d2352ca5d151505e668c8c6f051a05e2073c6a501ce1c3466d87c50923393c183433594e2170c53e40ad815a3292092c37f02ed039e8aa88ef00f22974073867f01263abc302812509222af455286bf0b86162c19a8d0b0e162862248c0930e1e29dc6ca858b14361b54526870b09211b5651a82d3182e0f4c1a5893b127e32cc3fd844f0332064c36a470b86fe3d54455412580f229748aa8125158a27647e444918b022a62092ced50e1e29744ec90e081cf01e434385e919d62974477858b0e161c3c76a8ab314360e1c6ca84911822039c24381250f011c2e8aa88ef14ba162c6758ac515622a9450c83870e16170c3c08c11090e04962b7812501de1e9c6da80c894bb2a1c3878a88943b0364329c6530add23be5618ad10e1e2b2a352ceaf15a50fae1b388ee80df181474d806f061229746b785dd1fee176c86c8ad104b2390c1dd8a1d07d601ea037c06f0b7a17747fb86a51d362bee78091ab0cc51a96568860515a635bc272808906021c3466a88c30be63f642bc406f80422bcc6b784e500de1a9483e4af38ad63a6c1014a5d861235bc52e4ae793de1d742078bd7223929766618e9b223a436429285b91916005c7e58af294b71c447714a1d99861e1c30287dd14f2085c010877314ba287452d4a5d80320c4c0108ec30ade11f452e863f21b129763be87810ca62c9252dc773003215b41e985bd1fee305c5c4893f081e3e0a50ec3d306261e1c761833d081e) (ReplayFast.packedGroup 6 0x2e0c7a5827b07921e3c27e83e10052202442f8805107e1fc4416887d05ee039461491910146046c038816f1115008e5d882f707920c740138cdf01360f8443e8b831e961e3c27e81490046190c04f80810fe21b74416881f01f60d5445a869507360e840b7809d0b92046a07dc2f7008e027c1f0809b17060f243c78f4b09fa2ec418e80270046190c0a4808103f21b72040cbb105ee0f2418e8b830f1e158c5d882f707920c7443e8b831e9609c41d0809d1d5205bc3c7814919be02041aa80c31032209c5b1811a81032ec417b83c9063a21f45c18f4b04e20e8404e8ea90f1e052466f806f008e2b5c54e84150102030c40d887718920d7a040c13f17063d2c35d8023008e1b34564863705ee21f4754806f15ae105453d841b17620f2418e827107420274086816f013e02cc66f834907c203dc1a880491472059c33e81e50cca0204560849f116a18bc316812f0b2e02c428a80f1002d027e5d882f707920c745c1878f029216f47a580b319be011c1f0887d0abe027c2e382711d520e840b78599023620ac40e80fa8b8f027c2af81490b7a13f405980270fe2207c07dc0c306aa212a011cbb105ee0f2418e8b830f1e05240138cdf0046157c04f85c701f6030a2e3cb8307921e3c7a584fd00de0f8443e82f71032207c41387f10c6a09c47548abb074210742cc811a80472ec417b83c9063a2e0c3c781491e9613f40138cdf008e0f8445a802306aa02dc4e18ab719c6416a011c2f7116a2e0c7a583d50d1a2ec41e4831d0f1e052427e8027013601bc1f0887d0b8e26cc55d86dd04e23aa41d08ab1013a18bc31687ed0fde20b440f885f0046172670780c28b8f2e0c1e4878f02923d2c27e802707c221f417b86350c2a1fc4404882d103e217c4fd91910b8e191209fc09b07922ec417b831d17061e1c3c785bd016615b4750409b87c221f45d88b8307920bdc7a5878f1ab61a6427e809b0ab604fc2e485d519be0c7401387f11012207c42f80fb13f5175609f887d17060f240378d5b0d321e3c7a584fd07c21724014880910be1ecc2cc8841013616f45d882f7116a253c1098c49147a398a09fc06f06263ddc2ea871d17063d2c36783c90f1e1a646ad887d027d17561c58b83008e3d2c35d86cf07921e3c2de809b0ab62ec417b8aab156e2e7466d884a81372e0c1f0804711a6261c0378a9d0baa215c4138d8d15ae026c1e4878f1e9621f45d882f71892228c18e855f0176191445a80230739234e04d8b8300de3d2c36786990792356c3c7887d0e3a234c5508c49027f228c09f915d0f6606b46f6885a914700a45c18f4b0d9e0f243c784fd0d32356c1f0887d05ee1fc440484c1105a210442f88b501ca1ecc05188a291a71c740148b831e961b3c1e4878f09fa1a646ad83e110fa2ec417b8d8d0baa2024413885710821ecc322831906a6039400388a3835a4672322cb831b1a0f243c78f4b10fa0bdc2af80bb116a046c0b786448e3b2e0c1e4806f0f1e3d2c27e86991ab60f8443e8bb105ee337c18e8355004e05243f88809100a20b440f885f13f6157c05d88b50c8a008c4e58e7b1589008e20d841d0046374a322c8d117c21c74011409b97060f24023806f0f1e3d2c27e86991ab60f8443e8bb105ee164c70785c916222a844b789ad0fe22024402881f10be312404d8cdf063a0d544fd409b97060f243c785c91e9613f41f0887d05ee026c322488b92a623423d9c3c905ee0e748ae82a312a5191626088b48b2f270c4c38aea8a1718dc39686b283f3246c56041678cfa0bac1b4823c813716645d481ad22b901be5c183c916c61e1c3028b8307921e3c2df80471b6e16f40378349069e0d5419a8a15085e2182037c60517060f243c78bb105ee0c6405987871d1216fa023c06f01362e0c7a583d502ce21f428583c90f1e16f412681f90d9e011c55144c184f640dc4a7424d8f961cb43df840f11a208fc497856a80df059c0378b8307921e1c5d54167813601bc3028abb0de22ec447483c905ee2b1400c86230ad631a42cb409b80de2e0c6a182210c0a026c33d816703f3011c554416797060f240378d4304421e3c2de87870c0a16fc10f812f1ab62f946ca409b80de350c110860517622e0c1e4878319b20d2403c8f4b0f1e2d146ad86bb039a2fd46ca406f80de13041f0887d17060f243c382f71aca3d2c3c786bb09fa16f404d864303f20734014827b19ee2d4c4048841000a084c69880e5066a06b40b3906e83f301bc04d867b07922ec45f68cde81372e0c1e4878f0b7a3d2c27e86bb1aca2d8c03787470a1613041f08bb105ee0f54346809b14e62a8c4bb87d70dba09ec18e80b30ae2004c5af409b97063d2c1ea868d07921e3c27e8d6516c601bc28584c107c218d404d897314e220243f887d710be207c0fc81d91a6228ba0fcc55b10fa2ec41e482f719be0c744fd835115f228ba04dcb831e960f541e4878f0b7a142c5d882f71c7a2e0c7a586bb07921e3c2de81f90c6a1a3427e8d6516c60f8443e82f70052074c40487f110be20b48c88e9b0136046c038841d049a2342037c50b17060f243228643230a43445b1806f15511c76038811a8c8b19143c387a9000a19fc59a464597060f243c78b630b7a3d2c35d850b154643440fc8af28a1700645c186311939130643e8b8305ee105460b8be10a1633042608a970032)))) (q (q (ReplayFast.packedGroup 6 0xd4026841e8de3013401a87d88a4300d4026852080b3013402c4699809a3c6234ac04d006a3bb22ecc04d0bb106d602680350369085601a804d042909f6026827c8cf300d46d14677809a1fa2337c035009a2d02333c04d006a3da21eec04d07b9197e02680351d05191601a804d1bb9043e0268035021d185601a804d1b99175601a8ba88b9f00d40268990814300d405045c9806a37822e3c035009a32ea2b1c04d006a37d22afc0351209003601a800c8a2b00d43f644c1806a1f9a255c035009a38ca251c0350fd5119601a87e487ef00d40268ae887c300d40268810870f013401a880c86ab00d402687f2865b00d4026880680ef00d40268076856301343f842a5809a202202dc04d00b50a7e026880484e701345814225809a2002111c04d1cb1088601a87e283f30f54638408b9d82022a0cfc19f01da04120f2c17d0af500ee1fc82b100763eea045c041065501b61fc8be91d66301a01dc465051a0ac201cc3d51a8d00d64db808b00da00e401d80350c4218ac31189bb136602540f286770e1a01ac4e58715177226fa035c7bf0f7a42dc1834035811601b401c80351c3e23c447b88e910aa07944d981f904422664035887904460d444d28785132908860458371011601b43c041f9811626740368bb683cb23dc42a808b00da00e401a877d0f0219ec33f8349137e266462c836d134906965fd8e05060d05de0f8913f06ea19f40f882eb047a3b7c1fb8b330c72419c020804880db01b4045c9c30b1226a2036c039006a022c4d98177139606940f289bf09762efc4e388f70fa621544d28223133207f403689ac83cb06940bb808b1366144c3eb89a5007200d401d8bc111ee21541118159133106960bb89cb011626cc01c803b133a06944df87d7134a079438f89bb1782272c58d894903f2268441a8c450be6428c4d841f986062ddc3ba863d03f226c42fb87b1081e3c045c741f980322b9c86c80cf0bb62c747fb41e58a26271c3118039007619e44788b1b129232bc3d787ad001e103c2f985f71362006432f89ef137506960bb89cb011626cc01c84bb0e2a2efc4e38b1b0fa6031c4a489a5195e26820bbc08b136600e401d86050f8a1f2c4d889c7137e325c7eb408f8a6e36d4179408b807200d46a189990116267404789cb0c0a1f143e587cd1362271c4df89a50b860d2c2518c16811f022c6a1803900761ea40bb89c7011e1f5c01989bf001e1c5433b8b1b12921eb42f985f7136200642bb8c7b1d5a16f42ef8ff713120ba44dd408f933a1ea44cc8039007626941a5808f137e19ec019800f034a12d44dd8095058a2d4c48986370d6e11ec0d041a58cf626744d289c711e22e0c60b85bd0b9a26b44a0821f2122080a047c039006a00ec38a808e82ef022c4ce8d43133200e401a803b0a261f4c4df89a50e2a0d2c047c677109a3162045c08b10b22652045cd431352024c0858581135901b62c089a880d701ac4df89b3007200d44cc822310f231d41a889a50d9e265489289c680d726cc01c80350d022664111887906a226943eb8e6480d318ec31c8ba680a3144c54685130faa3754789404f9552144c555404d8cde27f404589d306e205dc33789fd0116274c047806d00d601a4028804d009e06943c181fd0cfe1a045008fb913c212ac4fc87a90d9e35f46188bd31a8d06964f2858113c105de33789fd0116274c1c18177199e28120bbc1771402022c4e9866f13fa0e0c0d28d3113f1069633789fd00d201ac027806d009a01444bd808b13a612ec6ab89ec82ef022c4e9866f13fa0e0c5ba41678e1e2d9a0a4c537085904fe0f8809081f71afc4c240ad8612400a048c30107f2427a045c83b13c2022c2c089e4811b03d44af408b81f6084c049808b1402449441c408b8426024c07d808b00321e9c6438adf0a6e037c0bd88c10c21022e04589f901f60dcc109809313c2023c046809115be2f2c3d38c8701de3ab42b589c90be614dc0bd8bf30b7a069446d80eb015a1aec7ba89f481f727842c589ce8117022c87689dc8117084c047808d088a03ec4eb808b06920d5c4e7809302ee279400c89e9027e383c49f87fb0896103c269413f86ae273c1a48213077e30d464580e383763d82045c0fb13ae084c04591531e220efc1e1840f13b60c0c61a89d50376084404382b51499022e07d888f10a220944eb808f011602344ab8225039a07fc180836716960cb407180b301fa3d844e740fb84260c4c1a583d322a6223c428884f01f627d41e9834b22a6223c4288b53039a255a07dc3d30696454c447885100d201ac036804d00a203ec35d88850cf6255c0e68f090ccd03ee1e9834b1c6e454a051c87303bd027e56c89711a8901be067856c804f2b14152806f11562b4c11083f503fa19fc56c8abb15221b3c31180270de215ac5938c690e1a173a013c06f15a6088415283f51522152433f8abb0c4607f456c86cf11561a34109898f1396281455789e31fae269c1148c11117e24cc38c8717091e1224486889718620204222858b004d0206139829f03be218c456880d09a204442fc85a280df2294110402794460e1c7dc4023862601bc019809f0426008c01483e110fa2e0c1e482f716c63d2c3c7827b09fa1fc4260882d116a02040138007035a2d9204fcb830ffd02065c183c90f1e008c43e88d117c206b42cc80278046) (ReplayFast.packedGroup 6 0x1b4e25b8d28833f0e042b7819f0da611e456f46d39dce2c1412980171b3a15e233cc6370c7a18fc06487e5174d15762ee915f22da2fa426e8b7a824f049c3bc43eb8eda0be417d864d001a210a099c5e71759018e2f28d190bba4034099806284af179468c85dd04ae2e6a1a9c35307d51166152886a87d707645bc424d909612620e4c70f1b1e17b456d874d039220da092c7851c51010e1f58aad0aba2a9c1268aa90e022a8c0928a2f08b229c402180e720ba3204523455d80860fac55687c50de5116602183eb155a1f145aa43eb87d6010c7c48a71024a28bc3808aa3049a2aa42598a4721620fae1268aa90e022a8c3678125145e2a9c073862507d629c462a890d170622fc7bc43eb87d6291c7b5804287d709340738aa715521c0455186cf00861e1c0928a2f0626231c57f88e711da1f3447c893b165e26f46ad8f79023a08fc21483bf1b9e16f43fa83b8849b049451787011546144c556855d148e116453883eb024a28bc2ae8a4708b229c43808aa30a262ab402187cb0e5a1efc1268439001d09361a581d9132e067443685bd0c6221ec126455d80861f2c5db404f82a61492021c1250086003c027803288c317442e9804c808719e40218aa908b31f5c6e7881687d71da4580404f804e1ddc021804f155a1c0455283eb154e049485843eb8e020fac5514043804e1c04551885900861f4c22c800f17660494019404388c22a4c53880430aba19e640b8461152604945854043824a28bc1ab834b142a010c523455d804e3e4c0078125145e29c41698701154625cc552871511e632bc4a4894d19661fec62a87510da619e222cc77708b111862ad8461155a27cc01381250e022a8c6f18aa509762aa43eb80de88c3156c0928585142a449406f4125950611842ae8a151e921a045548aa50e022a8c092802709761e52092c55d142a3d243408aa90e022a8c5528623150625e409285bd0f8a2ab436788a31866243c475856a9147157450a8f490d021c044bc87c5024a16f438680e7111715ac2b6895f08a626e48c74125824a25e440b4125824a144c3eb87cb02b1049663f8a93024a1e560fe8aac824b2a94554870115461b3c0928a4718fe2a4c25d80270f9a29c43ca8939127633446598f9d090e2a0c554870115461b3c3c38d131866162c553870d142a15ac5ea87eb21aa1414358863f0c7a2e9a092cc7f15261c04551837d15063cdc0fe8d990f062ab45548aa50976009c3e6858b142a049456e80d51dd608c428685ef02c20cc242ccb9715491c063808de888bf11fc22f47098cfe3d240248f6c8e0321644458a710fa61f3401387d70e1219fc38088a5001e228c0028a46914b18dc0d0821f093e0a640af856e8e0321644458a710fae1f4c3e68aad154a2a0c0138aa710761c02451c37f102d1c264458a71150639d4384488b888a205c083cd43020d221631d87ec90f3244c67f42af8c7218ec3838657019a047c2b88c6f076d08e60f8867f06fa08e411e82af1d5630d242ccde3102f2a0c384c58b14291c065538aa901ce2bc22aec58b150511862c08a9288bf12dc8d844599556096e40b87010a22108c2ae4097812e1f243d187a1085e1f24646851108b22adc42e870302b611841b4825a88b3190c68f870908b2394a04bc7c90f461e846b486f502b6025c7c58cf8812f117c2308f8d06d2025a200c15f08020caa428c3e1108e0812427cb7b211d213612382430e79212e45383e09077243c4858c6316d62f12408c3bd056a20f2406c8011a86202431c849f198a3dfa404c12f1e020042403c37f019218e4587437f86fe0aaa402ccfb0c212006400849f12b520064ad869304051fce78385788fe306640c9873c8fdf179468c879b222d11062208d3e8fdb18e47738bf285db021c39982ec8fd701946c945b38c6e00bc2d947e59dde17942b647bb83c6450a37cc3010dfd00963cb802515e918662508b7a8b2b092432245618be617dc6268aaa830b12840c242db9ea201247b682da8a3703541b281f281c319f41b180e0887f3d9c8504135887e04d2279c20b181d133e193866a85b32d6c3d085e516f5086600f81f68007000c0a5c62b0e2a146c3d68947128a318c40786710a3e363a001c7151a66313c00188ff101e24ec486856080070a6c16c817307c2211c1aa88b307ee1c546c785ed000624e449d8c63174a32cc61787790e9a06c410c820480071e343c5814b04de13cc2ca82730006133a16cc7150f5e2fbc4a48cb30c321d2a14dc62b0e2a0a6c4a482d910e60a8c3f291a485371c546598b1b0e9a0a6c617443781ce1faa100c6390c7601020d3c08706d210b45f141858df219b2042d1211a0615da03ac0750252020c8908d031b5101d6042805d09ca18f403a8ff704b245441498cfa823b0f543c54085825202143dd8bcd086e2e22042c085179a061c0c28201023a01d2042cbcd010a069c0c38201025241bc2b547eb96722b223f4cad518522ada08ec129076e2e2426e875f023a019a03ed091034201f23f3c0ef188e3fa2078c0f101611f968e2890c8fc7169c2d185d50b8a0a7a3ecc3d116451f462f28d1916f639223d9c67f1aa902062328224809b0e1c1124035806a01340404597809a165a36ec04d0db91d1602687448f0b00d40268916839300d402681c88e7b013401a87d08e3b013401a873c883f)) (q (ReplayFast.packedGroup 6 0x3b9c1b2845a8e03035486f46ef8c72277a354c3090d4f2fac1a346798f4a2f7c12c8d1886bb1cb43e3835d0f7d19de17d84a28cab1f243e883fd8f920ff2329c547120506963e781a48c3b05b4816825f060d018e2f380628c33054c00d45cf83fe3a3a2e5c0c9019e0e221f2c3e50191067e0cf83bc884f203c3514173a0ea18ac1678e7f1a7a05cc20f4425884a109a2bec6d904e515a60ba814e8a67188c16786f0862b192c18a878c836f1d340db86768a47067c1da40438086397c555443d8f8e38141838e7d163e04d2057c30f015d108603b84208553188c5e082a910a10c7e10f856d0ad6032406984a10c7631aa071cc17178e0f4c2b2819d063e1dbc17c85a10b3e230c09d852301c50e966c7830b039313340e44133826638147f48e7c826734641458133026a08261048b1e86bb10f421d80170e661b9c58f85330d6a0e943d0418f831e0d720b4c44702d2113a1bfc4d314890cfe7d78647067e29d41bf8a4b1ea228cc1a58abf0c0a2a9456185c3182e0f4c49c893b127e21c465987fb232618745438ac71c1a1aec0738637012a2c643ba456780ee21aa2aec75d2239125e2c4860a86b31aa45194313804e1e1c18984970066003c3d8840f0612123a071cc171266225c3d88419050e0f4c07183e1105217542d083590ab9123e503856d091e15ba2aec1410a9b0bec08c44978f0e0562247c50d0bde0554589431b8ba20c6a19ac7cb0de503fe07f8a6d01260a645378839066903fe53680ff0d023d2419ac58b141d03fe53a89670f0e29e42a68a7f0c0a010c19a80ff14e6125c7eb86230d9e30440ec893b126632cc44b8a6d0a9208a4618848f0912344c38c8717006903fe2a68a7f053229bc18980ff020e3dfa07fc605008629e414c8a6f14da025453b80e7167d0256250849f0c0a025431b877501fe00fa2a6c7870f521f747178a6c8a3b0984466879d173506561e9893910e23fc41a68cd118ea188c49f87fb0c92173c762848903b6074c2328863032a0892284cb07077503b607686cf150a3834518449794f229cc4d38a748533186c14c89d901de0dcc2ad8de301be2b7c04787a686770cec4044299853243b43c3855b0b0216140ac80df1421123618487ad17ca377a0eec5f70a9e17343c38c1707a624e449988c3118a2dac44b87b1050e07742cf85a11b7e103c291810d0f3a0e1c1fb8b89113a20a4457806706b204dc2b381190b0211ac27882fb092e172c268447b8bee2dac44b87b1050e3d3c2d0816f083d0fd611d80328533009c3c38299070245ac6dd438186ce0c045ec8bdd0d0d0a661c087870c36378c14c87dc87031e1c013861b1ea236ea1acc09d02760462172c99b0f9a0db43e080ad172a14ec7c74299806639ac00741a38c3215aa071c1dd050e0fda017ca8f070200bc0d0408d8a3a0e1c45b407fa1b2149468840138e0a0fd40ac8e9b01c6080c009808d09362324800807f0346069c89540e38ad63dfc2ed830103f500be07182e51e921a0405f8ad1158600bc55c8ad904af1e9c56f85f3095a32e2071c0e305320c2412b429985ca42ba12bc3730f4e2b7c0778e3b046714dc1a181871775038e1b9802f0602035463680e3126d00be017867b09fe06862468a20805f2a3c1c0802f0012068431c863b20ee45e432941a185ca00bc56881a1012a08cc24f84a1002603fc5c6423395a200bc1728cc3034202542b589c90cd60a6476c835883432b0c54782e515b22b2c41d8de706da00543498cc50d76029412b402f95a22a3c1728ad914fa1f743be867f158602fc51d8f9b1c1a29a4485883b16d62b2c1198637034200bc00986a688b741ac00841bb8376084222bc43916110b9617287cb08ae1ccc39a83071c35115e17287cb181a23ea172ca8f05ca42e2228c6050d7642b422887370e72005c183808d0aee15ac7bf8ead1e0a1fac6bf8cb11fa9114685686bb0c0a222c22b845088a7039c386860511161fac86a845308af14342828f7f0ade1ac46bf863d019d114e073870d0c0a11465ea8eef08a50b9617289d914f90b9654782e50703160454f42e595860b9454784450dde041c565862b01ce2b44302804313162ae4856874b121e243448a8cd118c6203c46e8bf9165e309459e848704da15ac2de83810be60c1c30f82970fe10e066ac857685cb0b941c086a50c7a18fc06443818702114c0468958870318145ea856b00ca141486a86b11eea1cdc183888685cb11140834257893e087c3f58b0e8137332404d890d01d9071e31c847b0cc906f6851854d0caa32c20cfc15302f905461df83c3037a003c21c8bbd02a22e3a076c1c7186628aa036d0191baa03b40cf87971a0e408c036419f81da0fe480c87a51a32067c1418d07046f0ddc632419f81da0fe43d28d19191e2e140cf87731d821acc35b8d8108f614d400b91a1064615ba0cfc0ed07f2406484d8d0681db40645c280ed1a0d03fe7e782f30a721ac2076cdd5191e4064012867901fe34642f285dd0f36067c0768508833f09648a88b051f9e1384402857681ff375401287a508a2115443040ed870219e46ea901901da1e942b5856d08ae2dec24d84a10a06032435b90f903821a0c11b40ed870219e42ae8c8f1baa34642f282570f360b940cf856901921b4c07680170c2242dc7ba845b1f9e03fc2be40ed81da2e1c0c3845f0af9) (q (ReplayFast.packedGroup 6 0x1f2c019414b8a2600bc07f837312b6121c0b1814b0c8d058e50b858b1509052e289802f0022343c0078c3916e23a7419a816281bf1c5412e40db81ce18140218a7714f21afc06d40dd8ade019403f880681b729b41148a7881572f3435589d0810b09641da83b90ee62f348a88afd08fe079203fc5111cd901d63588ae109b6272403340318ad62f5428885050d61006e2738eb10a0a15c2008c3090022006c03a80311ade3a6c03f40318036036c18480110eea02ac018836d06e60d9c0428a070d4902160188367003602ac1b9830900221dd421a80851d861a92055c03110020042018c0310612006c00887750f061e04472856b0ade27247fb80ab01ba12047828537101217a43d381e71eb90376008801b00ea44ac2bb8435075502ae31d87ed101900c600d83710f0619fc34085e880370c24018843900360dc43049081068202ac41e817d018f01840a98d72815702ac01884390612006c1b88341002242046b78ffd22f22ef42f8856c815700c40558010803700c4008801b01571f141f880aa8037006c06f803108720b9418487eb018e05840a889d5171e05f480f40c788720c240b68bbd02aa05f467983468037037c01880dd08720b94008830900c61fac0a580c702a22ef430b8155003505460b0840c818f00c421c830913aa031c5c7414b919a18fc1308b3a81bf00c421c82e50612186c06f814b08ae23343af826112b2054c83f8b8f206614720a5c01100620c2406f8d6f0c3610e41728b2517ca42c424740df80220c2406f87750296414c780414b80620044184861b08720b945c7834106e6123a06fc03101ba10e418480df068e083c6a48f9102a6185c00d40df8062186c21c82e500220c240638f6313aa0dcc503856c818f07040cf8d48815f209c112403181be00bc00881fd01be00bc01880af0a261a1c27f86d700220c243ba80c70c8211f47bf40af81be00bc008803104b6041c406403186122c8400880df005e07f40a880110612037c017806304b6031c0138043071600c42fb814b14ea2ac40e28a32806302bc8cf86fd006107160178513157e039c4588abc8297054406f802f04b6031c2898027062625140e288e9233e02bc0a58a73145229e452088c714ed052e0a880df005e031c01380430a260c4c0e2919f015e0dfc4a288e9129232cc407889b035200442ad8203144a28dc518895d0e2a41b451a86bd1dc6052c0b484410392224a057c63f015d07164a48cb3128a203c008830900c6031c3d281c50dea18fc01880ae86ff0c241f983a702fa0d1a189d17523ad080e0a880df005e031c101863f0eaa467c057420381be00bc12d80c70a26009c18491d7128a25244a6880f19661fec0e283bf04060ef42078a491af20d2c722821684070c2462b41c599d6004418480630a261e9468f850882a30c240e2877481bf037c0a88f4704050b462828bd484070db45ca80ad08460c2410187750c723ff44084203838235241de907f07ce006a0a8c0df21da037c1b68b950f0e010c0138b4f0b86038c1ea853c81c70c246b78b771e01037e06f878701c61f743be81590d0d038e06f802700860044071886f0bee010c01383d5205e25143d68c5302a2286c2c5860a82a3010c2e18027183224cc5b58d3d0c8d038e1848d6f198618fc101801101c6330c31f83091ade2e9c7bf40e381be330c00883091ade040435240df9e8e037c3c38027008617dc8eb85c30fba378c89880e281bf010c2e1867b09fe2f6406f80e3928a2e0c5868c1701fd037e33d8bd9004e010c2fb801109fe0c4c24640118eee1db4017829905a20044537836d07be330a008c4450eda00bc0a880270eee0b4414c8a2d12de006402185bf202a0044522834b182e24cc49f8b6b112e1fec07184b3039a101c54d8b53152900463b6815105a244c41b3877706122f645db80df0cf61d6c3ab801108b6238a0a8c76d005e0a6400c82d105ca10e42df8a6f01ba2a6c3ca893f0ff612cc522837f02a2232a259c29914de28b425983d3152a041c8cc47958532305c3c7815114891dde168876d005e0a64516877705ca29bc3ca80dd15351e5600c82991532010c35f8d53127632cc8e18a968eef0b443bb84450b591dde3b6802f004e0a6454c801914de0db4056901503fe42923b6c2d104b616b606f879887bf2ddc31e880885a30f7c2d6861b00320b4436bccc316ee18f457d461b8f8a2f3c05543df805e0a6469783df06e203747dc43df805e0a646a18a9515361b3c00c85bf0f1624e46318b17005e0a646a18a95152e188c1b88a971ec607fc30486730e1a0c1c81642d19a86144c073825b0086009c2fb861b152a29bc4b78a9b15322a5c1ef8d3d08821fdc5c98893128e25144a48dc505a2334444d880f19663ccc1d2461b804e144c0738ef50dae160430d876984ae2a1239bc19308321122284c51301ce036c18487a50d76142411f869f1345142628483b48157144c3e280aa8e27003c533455f804e2b5a040c4cd099202021f2c3e50ad914d635b86b30a6a2932165c34f1a950a56173829482d31c4c165414783b234741a98317028e1a62092c2d32282113c0b481990abe0492008c30106863cd4008471984e622e238bc7171b85196e37286370d661ac471682ac88b718fc79f41b1985e002e10281b10016307a06cc0d90cb6471a100c63b0402) (ReplayFast.packedGroup 6 0x2b541a0834706921d6201ec0c5016100be00487e10f7d009e31e80891e4d00860c381830b764144058401986b6288a009c25f086a0bba008c009130e299c564811702260202007cadd0a1a1c047a6902307da3f8a004c013001e004400c8213038a002200cc047001e00441bc8021012a2ecc0688783003203540858fa9012608c481282368033004c00780471412006416040218b16023a00cc67f05b5004e87680468023011c0078ccd008e003c06880110026011c4ec809a8027003c02380130e120e02009cde30023120c047400f808e003c30280111a6204aa008c00f0022008400490a3002616cc2d4803c8027003c00886050032428c8908047061a04ac00980ef113d00860078019008e00242f480a51d2e0e147bf40098012011a007c021008e1e64007823b13b2009a007c021008e1e641c28b750b7e00bc06d8a45152e004400780dd1f122c5c698803281bb2a54008800f004624341e4808f008e2a641ea8d130f262a6c49c8d3119a231d4516402781b60084008913c8043010c04780470022003c04a80270bee0db472e90ed0f0600bc2e1802114962afc011854911b2162c30f8a19031203bc56f87a7021214dc049822d085a3d043084021808e397487680950022003c01083f5011e162c1604021804e011c72e802f21da010c0778adf0f4e2f2c0108f731d5a360c5ea8715003e12044ba80dd1f01036e14c802f008e1f4c2ad82e2811f011c008800f011e2a0414c802f0a260c3454580431ffe036c0138cbf01be290c54387150066317470a81e681bf011c0478a810532034401740db811e1e644ec8046813700bc14c8b16812b2304023408f808e23044b58047004e023c666837901a22a2c3c1802f150e355438a823b145602543d68947128a25246318cb30a2e194c04d80430b86226c5c18011001e1c6c3ff829f16c617542d0838f19fa191204dc04706f207cc06b8783143a27140524095808e17cc2fb81bd0085023e0238a43011e1f4c3eb80950f06004400787b30009025602384451c4d023e008800f1486011c3c083830009011e023855b0b5a011c0738d43012a008404780271dea1c542c08768812b011c14c802f06e231dc11c407989221ef2023c047152e025403c804701ce036c008800f149629d419f83c1013628640cd834d01da037c54340eda3262ed4493409b81ce13fc0478686812b011c0738011004e3a1404a84ff020e0dcc0768686812b036c5258011001e42a44468023005e07f40cf4079808e039c55f404781ce036c008800f008e01e404a86050086023c04d8a79042e293c7ef8983153607f46a1802f08a22ad40ca8b628137025403c80470136037e04786050086039c0fe8d43005e11442298228813701e404a8799011f0dc40778adf0f4e023c3c0409580f20dc406d80e70022003c01380ed1536291453780190e2a010c3858a13020e095c54a407981b60044007803301b6025403c404781ce036c008800f1502037c0178d0f0136011c1b88fb9148629b4545896b150a181402182f700462bbc3118c93134e1b3c2e1912f11e2243449d89331822074c0ed85190baa23fc43d889709560e94684404781b6037c04d8011005e039c85980e701b629b45458095008d026e06d8011001e350c083809b0065037e07380db0022003c0fe8157020e026c5218a6d151628ac06f802682af07f407381570d0e3d920a5c64503c9039e28980e702b2052a0abc0db025700445a340e799b21a040a540db9fa604ac008800f02ae0df410380e7040633ac382804304721e642ad81fd005e114406d85c30e8624e449d893319a232cc47f889717fe365c4d1869f04860924123858b150e2a2c54283a51f3909766a68a8a847303b43cc42079b32055a101c157009208e20f6c605008504ae0958fd30f3104ae7e9812b03fa081c858412b976e04ac3ee81ed01da052a0f6c37d029504ae1b387cb040600443c1812b0d0e07b40f1825b0ade15b4263850d21aa433212dc323194104ae3028011025618dc33090f905a215aa101c011040630d406b86050022431419084091ade3b741428b9b019d080e1978331218a0cca0f3c623150907963f185c10b4503fe34f884d0d3903b60fe8fb881bf037c5a6409b941601e607f814b008e01e204ac14b0692282c08384a8808f024c2d6883903ca1f145868011001e00bc1e18f7f0296011c446890d0136025422980ec8137004400780e701361afc78541e58296079207fc14b148203fc01787c51bc61e640f2c7810efa2004343415786ce024c0ab814b0f321e0c0e2c687143a33120cfc14b01262afc54381c503ca067c52541e5946629d4008800f07820d2c71a919311aa28620e2c14b157e0044007888f111a22444388cb31bf2039c0e28a4b124e008c0838207005d07165438093033f055c7e4414b829619ec008800f1eae1e0c1b380328297144c017829901260044007814b14de28b400c8a81152a18c4429893910e224c452281572251052e2898093029625fc32385130126052c4bf8011033e1e043e58027038a22343fe873b229107160138011001e00bc4748b83038a45848d6862317923b1433381c98bf60b220e2c027012625fc01790b10022003c1ea8ceb117e29cc5188a1721822aca0cfc367029700440a58fbd0f961e041b98b0c82970044007814b0f02))))) (q (q (q (ReplayFast.packedGroup 6 0x8b6032884e84570d94645402b80561a520dac029036908a62158c0a84033b0410042178c7a1b4a107c3091499082e1b0854484130fe4644420798de3232101c2bd0e8104b63e4812c80c70c3c03141fd8b6e03720fbd1650e2507ce80e80dc83cf162407641dd9b5a03ca0e2ce81069e19620e0c6850f5a1c3465641bf8b76010a0dec0ef06de0d0a0dcc0ef209100f6773803c801300246f7419f8012172a099c009026506560048560812f002404b418980121f9a0c1c0091cad0606004859682ff0024769417d801226aa0b6c0090b210596004896882c300246ed415980122d620abc0091fdd04d600482f082570024873411980123be208bc009229d042e004910c81f3002407c4109801220ba083c009071103ce0048a3881db00244c340e7801229ea06fc0090fbd03760048ac881b7002456740d180121f6a063c00915a902be00487e0814f002454640a580122a7204dc00914a101be0048a1e80d70024345405d80122b02028c0090d05013e0048ab6808300243444027913e10ac5bf40218012006c56a8a9d0abe1734663802114ce0e345fe402180122a7400d8cc715aa17342af844500421e9c01389451706305c3c78a51077e0c0c6b686110a6e2b7a013c009008617dc1c584450f62103c18484d303ba2942010c00915aa2a742e6801b0abe0084178878f12662dac3d385f3224206fc8ba87b104be43645e68fbe80430c0c3ae8021037e43640208c3680431d7418180210aba1cc4651804e8043014402e911d004e0084651815116fa03ca02ec63f08b63684130830f0dd6048c1dd8c6f1d7d008688e8027194605445be8bcd00410146181855d0eba328c01385bb09ba3af41f68020804f048c01390d880432e2c0fa8b7d0042005a027c1b90252017401040479e460a1c1c340318b86294a00dc06f008e006c035805100621d1c027408381262fda027c68d0106013c1334083842618140218083131629a455c8ac314a60bdc1e08623069e1a6c3bc8923125a23a45d8887d116a33f43fd8ffb1836153c2ab81d30baa119442d88671032464414e819b11e9020e22286050086343c2e185890ef6290a023c00900de299c023802e80df006c396902d00260c1a027cd7f0c0a0d8c1808d6f1e0204040588341065605fc830401b8012013c0358051088a00c439686050086026c043808322ee02943e185f300de097c5ef86b30d6a0efc3b9863d0986139c6eb80650f3a043405381f70036419c2df83490b46233c44c8ba5127a1de43c78ad480df0024052803100d6014403780af09a6341a057c009088a02bc5288a53147e36f465b40af801211140578d7b127221c45d28df7156e32ac53340af80122b545348ab91aea28ea037c0090c0a010c018806b00a201bc2e18ad514d22ae451d8d7514a501be03586050b7e16f404d8087009e1cb40419177060235bc03740a58012026c043804f0e5a020c8bb8605087642dc6b1863d1d62139c2828501207e1ee42bc856b1dce331a04dc72d060e1f0c04d81350012013c028844500621cb4298852b0d121ad43b2828105d9026e1838576812b02bc08c4093970618140218d0f16c5013e6b5802f01260024027804714cd024e077857b04ce1e9c069860d020612e40ad857280fb034c6dc404f9ad61cb4816861d009e0c1a028c00900a2069453d406b8e5a0d743e386e71e2e310c03e83fb00d62dea03ec7c71e2e01f4373835d0e5a18140b0840305160a141048fdd0c7a30247fc407d8dce1f1c1ae872d1d461e847638c1500d71efc2828fd0801f003c7754051834a1962018c0510c6e1cb437286b10c0a01ac3e3802f00fa021c758803104cd01f639686e500fa18dc35880930c0a0c1c3e180951d623b5a04ac72d0dca18dc358853115bd024e58a845b04be005c183809280a3002431b872d0dca1ac43028a8d1c5a01442c08a9d006224242988f5a80a301f4372872d0f8e0144156409389c214c4773857e80fb1b94285404780121cb46398a7b0de603bc2bd87a7060e18343dc87e715823c1475684d314723dd452886bb0dca3a4c55b402f8012341a00ec02f08720c243028047010601f41a3820f056a0ed41de8c3f02a6007203ec0091c95011e18486050872011c03e8c570125023e004883280fb20f404a8522808f00bc21c83090c0a0d1c03e820b107a011c30b8c3f018e0072023c30700123b24184843906820dbc1b18349005e0e2c3028043205a1c34399801702ca011c1ea8d4712722e943bc82f1011d011e55c80471585023e004860500861ea456a8ac9156e2d645608a7b1b6e287c3c68b29033624ec2c388ff05460c2c210407d80120c2421c834106920d1c0ff802f0c0a010c1088ceb0382352404783bd077e0604816870d00fa2b245608d230fd101f66758779124624a45c18b1b0ce600e4561402f88720c2404d8347014a35240b682b50422026c1848439068e02946a4816d056a359c132806500c20a0403e802f177901f61848439068e0844115840b0c7201f400b8733205a14b43b240a5861210e404d8347014a070415a83ad107900be7648617005e005c29d85390afd02961848439077a026c052809b02a618140438083003a43da062cd35014b0c1c2bc409ba1223c0431c8cc2812b20f4132806102f9024e83f808f876a18641de408985f60202023c0090e1a) (ReplayFast.packedGroup 6 0x91602e80c7048a05dc04d8023128a39fc2078f031df509163d480330ee60e041bf421f83461ea406386650942087c0198ec119da0d846d7421f80ba03b40bb8231013604dc0118273128a39fc7a785c683d30e0c00241bd8c7634120d4c06f0b16029a0d1c639093e19920b6c58b00dd052e0028011009e1aec0a583e905721e943ea829b0bee475c4a38c6302da07fc21186a88297052c0028011009e1aec0d187a482971c4c0028011009e03741bd805d053617dc68c826903d2026c2de80ed0c561c7c5c280db0d82313c4a2887d1136203c0a588b50d2e132c0de835d078e158a002c01101ba0dec0d4824500ba00241c8894510fa18ac0378109000a032438941958f4a40c480640c9998603bc83b4005818e039c02780ed0d76105406481e91a320a6c04d826907820654002839b0d8207bc11f80db052a19f43f740c9809e087c2b6812f164203220d4c01106f6037407686bb0d9a1b2c1cc87890b86174c14f881d107e09142ad80dd009e01bc28d809b00ba18ac1c88947128a21c43b880230e2626bc18e8319039a03e418486ef01ca06a406482db186d0e6606e80e70022013c122806f0a36026c60b893316d601741c8c1091a79036633e80d8871f039c1ab80e101e503660f88be701b219b21c4c71305ee038404d438585b602c21bdc02f05ea03bc83b877486430074389424b84960292045c71305ee026c1b582f507f202441bd81eb0642022a1c1ce6b005d0e061b080e11922339419d437f86c236bc818843e86fb0024461437989860b92141c42305920af48088e7100ce0ed414182550dde0b6a1b9cfdb05b50dc61b2879886df147c61d436da21e30ba1b3c5f711750d7e1d186a3021a130c0df4351848e0d3e124818086970a1c137801686870d241a88e3b00dd0cfe3d0879f05322dea008c24b002109ae07680a10b9221dc112858506be3702125c581014d08562c2806e8023190c0ac826b014a2e1400841bd9136203c0de859d0b32052a0dec89b10fa0e8434b824903c906563db8fb3128a155443e839d0b2a0e6a038c42d20e100463218159014a0cfc35d8011053601c4044c56d012a02242b5409585ca456402140899c22339c4b682e280e30a6c3d283bf11064034038806f0536190c2b584c705ca09bc25c8ade80e3039c2af80f70112106420b8071012a251a038c29b01ba01740388d3c812b026c1a6887118c63fc407680a700ba002478f8bc31c560852044c09b069a066c06e855f112a0172038c5f3032a0b8c2818ec30ae50046321815901ba0cfc36486c700220d0c04a855f0bee039c20b87b5128a226c4a687fb101e251c6318713014a03b4122806f0612092c04d807101f203cc02e8f1f03fe06f2038c8710c4a00043ec82b1053e20b42ea808900e1092e18483ef0dfd091607b802e811302243b8407180e21a8c12285d503ca15343b840958686190c0ac80110e260cfc2af85f701ce037436486c70c4a03b435d834b09961eb44a3894510e2203c35180950b7a17143d2888305620a941df809b103e217c125800705f206b418b831d069a030a04ac0dd0bee1eb44a2889b099601cc076859f0b460d3c2ab819901290d3e2fb88d70a82029a1a5c34300221c4c19f855f0bee039c321815901ba1b2436386bd0d76017469e894d0ff60d2c2fb8d3d01da013446b894718c60d3c053404d8332064c026434f897e2f0a1a5c0e701da16f42e287a511060a9413983bf013621ac1fb841903261cdc22580f905ad0d0e19f80090abd004619f855f01ce0d0c19f855f01ce10541c585f70c86056406e86c90d8e189407686bb10fa226c1a7834b0d2e0d7400885bd0b361e941df839e86970cfc2af80e7082a17dc07680dd0d8e1b241a787b5128e203c44d887d0c4a1a8c0a582490b8a07941cc83910696029a1a7c89b10fa17dc39287270d221a3c1a785c504e60fdc08a85a70ede0e8a008c5a100223eca1aec76f0b3a0e8a0a5c6a30b3e09242aa814a869f1c94393868f0b460454089804c86971b1c364829f04e618941cd839d0d2e091c12481150c8a17541fb8489095e11da1a1c94518890cfe3218159087a09aa008c71305fa0042135c0dd01b61af4027418b81ba1afc06d416b882604541cf839d088e112413582490ede0bfc0c5816b0102169a19ac62b1c421c8a199c62b0e422d82198cae1042d0cbe521858901350c8e2a78c9f1c1d0b563a684f70ea10aee7b082bb09a500a601487528147028c16a405380aa014a03ac63d00e90c8600f822a86270d8c652400185f20002001c6bf00050b663e482d8840318e410042098f920822174c06105d10c3e2c985ee861b164c30842f18b2617aa177c59309d50bb62c984e68263164c09840438b72010a172c5b100850b8e2da804285b7436402141218242010a168c4df00850b262ed8042857b177c02142af8bc6010a151c5ab0085048e0918042825304a4021429b8bba010a14cc5e100850a1e3038042850b138c021426f8c06010a0f3c4d5008503ee272804280b3137402140358d7e1c3c2a4874b121a203c59f81ed03060a6c4858b6b0f5a17f47a781e70bda03ec137846110fd00a6014803480a7014c02c42818e1e1102000c0010bb1098631e845e84af193c38e423b9ae2199a0bcc79702f108e63b982ae81d70dac07542379802031a118c67d0815)) (q (ReplayFast.packedGroup 6 0xa5419780dd14060976079813f0351093614a81c5012a401419781ed0ab61de4491892911d2226c4078cb317b643cc01782bf19d607f44e085890cb22a2c12e8a87049a192c0b482e783a60e9215fc3f116ee00941f28d190bce17943cd8259010a0afc3578217174d0b861e8869884d71b4461641038f621eb4207870d0cf102560c182e1052a025413580e70136013c389810306920d340378adf01de1e9c02e84ad0a6e0c346228623030e251c66b834482070a5404d871305ee039c1e0802f15be03bc3d38537061a05ec08180b306322dbc436426b84d60a541708095038a162452c8ba318890256170829b0ada15ac263809485c3032401742dd8c7a136c35842d180b2010c0cfc19f02521cc200ac571093e195c00a42bf898e3bbc35b42a389de0b92150c56b063e128432e900e82bb05740a982990ae10a5614a8c150bca3bac01742998086384417142038406060a14ac6f9005d0a4e2fb8684847b133c2b840518092014411e427198ce0172135c65901cd09963c88aed15b109562fb8bae824f19ac0e6812684a317e41fb424d950e2a1412e8f9c815302a461f422d80ce34642b6815d0f4908ae3b783950b4105263d3886102922b7a101cb810536080c1158b7b0f621ebc2f982e500b24552115c7b1170217cc14d82e31bfa3ad45f4420385361ea406f8bd703df1e7c3d1829305ca0b8c2838e4c83d30a1417241df8cfa36ca0e3c00501ba157c02e80091a7a18ac8558c3b059e1a742f685fd054211c412641a78ee618fc31e86d4833f048c0cf8da105b5067e07d863d0d61064e2ea89430945062e6b285d3078902e60768387030202e4112418983a614820bec8e917060c52051c5fd0bf61eac3a8919b10e6159c051417780b20b920b6c01d14d1031616d82e2802304bc0cf91b2800b0314008804f000a157c12586bb005e04cc09f806b0345052e3358cc303de34643d283270ae104fe0c487a680f31f24653842f00f2080c82b40c5800a157c0d280050abe0044125837b0d76031201ecadd093e3b0456e8eeb0a1a0c3c8a3815503d600f2062c1ed009e043c00e813f0cfa068c0de812f1e02031209fc0c70b86039c38983c301e6046c04d80f90aca073437780a702da04ce56f91a90f4d046e28d802e821f1f1c62081331951002e1b28edf0455001600287a906f6004402780dd0d760174004814b03d2002c087811b018e03440c5867d027e0b843b182bf03721e6209fc0a50f52002406e805d009e07a408d80c702ee19f42e680d10a5e0b9c132813f077e3cac20783091fe61e620bbc04f0cfa06f209fc13f1e56103c641413f809e440c09a411b8c561ea411180df0cfa06f408d85f3069634f41708945101e04fc0bb82af05321e6c03381ef04a20a520bbc7a50086403426181c70a021a8c5e68765047e0afc1de413f85460b6c3d28639093a403208dc67d037a046c09182db0c72071c33282310a1a0b9208dc67d05c606fc1578299038e13a484280670a520b9c37d410f8d760044027837b000a052c0f4800b01ba01743158009021e0fa43d282af0532019c0f782dd045a0d2c11f82550236103c1d88e7f037e251426184268237046c3b98373076d046e3ba866b0766444c0df410f8022013c1bd8005029607a4005830908460da41a08f9516623c0c07a8f01069620f400b82d1024612dc1728f970909002e3898011009e0dec002814b03d2084c06e805d0c5600243d480a501da002c0738caf082a251c4a2894d098a1dc443e87fb0aa604fc3c3817707360e7408d824704e2092436084c10946043c42285fb040a1fda0bbc3bf0782440c04d411b8aa60e6c1ce824704e209242e484a310c6240441582d70dc6112c02b8193023504fe06385cd02f9002e3898011009e0dec002814b03d2037402e862b0012029400580c7031617340bb809b022e455c1e4893b0aa615444618f2b11fe17f42fd841b043d002e052805d0d761114109862b067e1f5406d86c30d82002c2a9855103be34f44a3894510e2318c43e880f027e026c13582490d46069c20e841b06de087a0d3c35f073609bc143834b077e10b40d381b91d3e1e9210fc355030222cc88241df8c5617cc2fe85fb03be39fc4a2887d101e0d441af41df8bf617f4222862b01da103c20d85c70ac60e1c1aa8181115e218c454824903be307c47e880f10e2318c486898d093212d40ff81ab201611bc04d400b8c561dc445a8b5111fa251c47885f30bfa17ec73f88750b8e01dc4578849001632f425a41e981ba01741b380a48297017400280a501ba0dec008804f02961c4c0f483670612330c84886391e06202416d821f05c609bc1a5815720a9087e8488cc30c720b6c1848f0301620914192821f1aed09161848cc321220dcc0fa834b10263ab40df4223a0121e8410fc299201907a6222814b0e2603cc06e805d000a0dec008804f08460c240f4821f0fee013c0ff86a6843f02942a88553088a1c4c07685fd0bf6088c10f841f06d9087e052855301da17ec2a885fd044617cc735806f0612108c0538045185e15e42bb88f71e0612b442a8cb12346026c1a1858e83d318ac5a88771116a17f42fd894711e239fc83a841e829700143d48011009e00cc1b8830116420cea002c7a90022013c06e86bb000a052c063818b0d9a1b2c0f48713048a087c33e8cc50065) (q (ReplayFast.packedGroup 6 0x1f245a48375040e10c4219801708520fe4200815f0ee641e479e8d1f1b3a25643de4129801a2d245e8812d02f102a600681070f9233c4054865500f21e62054c129001a041c03c879900e300343e4842f0f7e41a465380790a761cfc15982d91a3e01c45bd8c6f0a1e15cc7ae8f2d015104a60068129020d04c60068ca70f9210bc3df853b026241a439f81b905be41cc84a845c82630034094c7c90de5041e0838e54824f152424a4089805e022414d82a0820f099c0838e8c824b39047be4107805e01b48aa8107128e318c2c48a89150e356456f412193022142087c2bb03763d82086c00d0846366a083c38d0f5901b6036800c8147152405140ff869603fa081c0fb037d03fe0f482e30252005a074c29b054500ee0068377007503966278a5b0be60de206fc5f504a1025657b854a801b003404a824a810b1a4c1848cc30c723c0c16d8085018a0d2c21a9054810b02143cd82448193032415d834a81933d8407781ff11be15fa05cc8e1014d02560068266810b402411182af10b9018e2ff851f0b3d017e22682750891010e0d98204807f1de44918bb111d20e1c0a388511e660b8471540258cde1a643a6401582420b8a006c015001a010c08780250dda18dc01f8774804b0054053800d0086043c06d81ed052a026c073800501ba017c38983c100ba18ac3878c33121a21f440780850616363c2f68025099a13241238243049206642e281130172053202fc015019206a2021c0150abe0a5404d80e7001a010c3768e230c6e037c031871305ee0f0420a805f188a251443e839b047e1adc3598ed10eae068c33284a105d9017e031800d008618dc376829b1d66017c11e4063801a3d1c021c0150abe0a5404d80e7000a0374031871305ee105402e8009195e18ac4f5822f128e1dc408684c30b3a0a6c0214063802a157c06e8005001a0ae406f86f700ba002431580631a7e251c4a28c63101e1a742618095002a01743158295001a19c4256830915be380459081071011025600682b901be1bdc33e81a3026600ba031c0ff0019005600a8658807f04bc24f81a3029601aa00ac063052a025419781c5001a005437686370ef2248c5d8877522ca0f0458c849f094200fc7798f0c802b018c14a8095065e071400680e50e8e1de44918bb122ca0bdc1e08c1b0d36073405981ed0d260054377812f1e0202c430b81310bce434a00ac7031a320052072c095001a039474687c7188232a46068d190bca0a3c14580990dde1d9c1798735060e005c5b98e7c81cb003437b8e8c80c7003414a8095038a040c14a800d038a02540729005065e07b42c48a8715162a2464d89291636065464285e500c612b40178f5b01d20bbc70040e5a00a0e2c19785890d7625ac5438a8b1512326c52e862b02ce248c4948547101e32cc58d8d9101ca25f2081d005065e0494081806b0621049631b86ed0f4a0efc80684a10ae202cc09341038c6e1bb40f68d190bca09641748c511da2127c17640e58d76217434f813716ba215c11240958cb2040c04a80e51caa0a540e28ba1001a17dc5b58c45052618dc0e08ead15be3c72072c10301ca003404a86f7052a0714321829b0f4a0efc68b8779124624a44968125176221f458d87fb152229ac87d8cb5158a306c43482130cfa15ac0e6914b02ba0a645668067021a0cd4199826907420f840d68dec824b0a54081829b001a025437b87a51a2e24845b581250be60a1c1a586850e6218dc35982530459049617182e502a63e7a081ce55052a00340e28095024a1de44908b6b0dee17dc3d887ad0356103c3868637020645d435986eb201a0fcc1d48162835738fc0928d3f03f9058e6d28b370cfa21e209fc2f90ced049600680950dee03fe14d819481cb0a541974095852a071400686430ab6060c06f8e230572025420a80ff05ee0f046248203128e25144a6887110fa1fec60d83191c0e163462f839b0fb206b4072809d1082208406140ff852a3a0204aca6314ca1c4412a8baf053617cc0f74075869a03cc09f806e804b03b400280dd0e1e03fa006c095001a1bcc01787a715be04cc0128ee109023ab448f8074810b045485d400d801a013c02e8295012a0cbc07380850e260014749825c801b021414a8095065e07b42ad8787038a0afc5398a5f15620bdc1e0831d0d1a006c55a87790d36248c494892d176221f467e8cb316361fec60d8869024a00347018c2104f609b4208819b0e2e0e84196881f11e900363108c1b01660f044bb8775025e00347f88a1701de36e2006c1af0442003426082d3120e1e143a682d50dc1049643483c112ee2b8c8a0855702c6175409283e104f61c5a0b1c1ab02c619d2092c4c108ca049415b431d852a025415f8ab1038a2acc21e8ab50ef224a458d8c8502c712b456f8162857f0afc32c431585ee1754322885b18fa0a7a15fc295038a02543bc892311d22f6c18a82bf0c4638fa18ac08503ed0b2e2c48498857f0cbc1e0896105ee07b42ad8bb1116a0b2c60d83190aae15540e985d50a2a207c126877910ce02cc1e0892b125a23743fd8869053a112420883e10a8617d4744861e849b066419c4085812a09341f88b77005e009404282bf097211e43068e08857f03a42bb8ee115c102161f8802516ee15ac5d389c91a321e6c10b86af0109093612680a7012a401406d804f01ce) (ReplayFast.packedGroup 6 0xb3c797808b0ab601ec00990db175e17f419682550ce642bc10981210139004e00681830ef2248c01184bb092639ac0e540079c7e0034018808b0ef2248c4748b8317b6001c56c8a5514fe008c60b826514d616f42e1803b05c60d2c006892315b2008c2928a6a800f00343bc892116d624a458d8923170623a4311800714a629040748f230c0214ca003c00d0e8e004c53e80070ef224845b5892916363cbc31182cf1e460e1c43183f7117a0f8449687fb12462ec4474805500ae0f440cc829d03b231d44a883170dbe04fc2348c3a800f1de44908b6b12522c6c7978623059e3c8c1fb881b125a1fec4918bb111d2156c00383cf03b63fec74a89f105f6090479240078ef224845b5892916363cbc31182cf1e460fdc40d89231762156c2c6802b000e030c016402b801a28843bc892116d624a458d8f2f0c460b3c1fb881b07c224ac491855b00561dbc4d7835318f20aa2015c27311d222d417d813f04ae00ac56f84f5095a2052009c0450ab6004a022c77912462e0c6b24013801a1de44918b830c4623a40748dc900b622cc152885f053e20744908b6b12522c6c299822500463cbc167889b176217f47918baf0f6234f453b8a570e1a103c0b7824f22ea0c240228095024628a401d8013076e2e240a880fe808b00340118a57061222d4086813f0076119c19e8ce080630114056803102161de4491802314d616347358a2282171de449180230c4623a45c180e917b624845b589291636226c5d8808b0ab637241678f2f1aca14cc14f82a500b60ac411285fd103a211c453885f11661ec469e824f02de042c04a8123130208145b484730595048e2aa85c309a2168a04ac76f06a602544d7410b8ef2248c4748bdb0c462e0c07480231b9224845b5892916360b3c7978d650a6617f414f88a7108e111445a813f08ce0434085821300862da425684b113ce3e7433183d482170bd404587b1081e042c091803b1bb204a616486e905a1048e1ea8d1d06b104362e1847a82170bd474c8f1c812b07640e789511eb211b42324031808a02b43118779124623a45c18bdb125623744908b6b12522c6c44d84450e8e29546e482cf021600c43ff85d3147e306408e878f077e04f40a180950076267a04ac5d30bee15542d1861f09a2162404a410b94aa02b43bc892311d22f6c4908b830c46011422288b505ea00c43ff85d3147e04743c783bf1fca041e01d83b703ea10941a58285037d00c652a86230ef2248c4748b8301d224845b58929163614cc2fe8d5f175e28fc7d6800d1b920f7464c85bd0062030607f803b0a4902b60228bf71496008c5308e6b1f450116006808b14a62b6402280c1001a2b0c1b480ad172a07fc6d880e312e103060068a69001a2b0c3bc892116d6188c4948b1b059e3cbc6af832d12460274109880f0e8e156c07a868d0182260415484ad15be0682060c555018103d60068ac3059e0f84423835511662b2c4b88d3f036102760068ac30ef2248c47486231ba229a41b484230aea3e540568b9503fe03d46d880170e1a25c410b84871ede2b82022c00d15b22b0c3bc8929163624845b58f2f0c460b3c3fc892311362ec44748a53131611143a3808b0ab628ec8ad8237006642bc44086bb09f609f4022809d007639c416482d0813b00344c5844509f609f417d876f0bee2e0430a846b013a0faa02fc77912422dac4948b1b1e5e248c6e4862311d22e0c074892d0ff6041c73984191c4a116402f41078c460b3c797853300ee0f5c4358145193103a636d878d04f2192a060c00d176223a4311898b06aa0f84483813f116a3fec2ea81d303c22cf204fc5d510cd01160068acb158631d4363895113161fe458d809f08d201141f5409d801a29a4222898b008a027413e40b9801a24842ac816c81531d8471686b0808b00344c58445027e219c7358a21008a36ac13b8226813b015c27d84fd09ea1934774876b0c52189c0b885a510560274251409782fe020448c409187b2076c4fb40899de2029a042ce6b00dd020600682f7064101e61ed85d70182050201dc1231ad6067a006c00d01d200ea038c5550aae1304255808101be0792036c7990f4e2b7c077836b04663a6201dc089001a01c401d809106c207ac19d403b80e200ec044800d00da1f2432a83fd012e02945bd85070a1a09fc03c821480db01c401d808901b6157c0368437000a037404285f70152313a042c03b0112021408540a9928a203c0858309021a08fc2f6805c80e300ec00680b9020e04a403c8071015104a60068ca70f9210bc3df853b01123e3464780eb0151014e3118053036e1922083c03b001a0fe404b4089801a0224074cb850117099c1254089826202e401d855f00da10dc06e800501b6003402e8089014a041c73580a70e26022c14080e8820f00ec10a40e98c560724619890f121a242c2628771101e2dac2a988751abe087a044c03b017201b402e855f01ba001406d80a705020a6c04440b98076036c027855f00da10dc06e80e901720292074c03b0abe01b406e803b009e036c0538c950be617dc074406d807601b412540a9842a029201dc129001a041c054820917a21f240f6812d05e2056c01d8798825b02a4006810716922f4468c828d07f21f243f983070c1e10c48bf4129801a041c054820917a207b41ba812905e2003408380a917a2)))) (q (q (ReplayFast.packedGroup 6 0x93430f8547024d011e03b80db00ba1a3407381ed012a3f5c499887b127632cc49c8c630d9e170c0768623192614640238713009b3e2c67a86af1dc2038a014c001009e026c01280db000e022c02e80950d9e07b47eb8939012224cc44b893b11fe32cc66880ed0ab637145cc8f9d03a600a406e8035074900a60f680950b861b3c7eb893919a224ec6598933112e11143118dc517323e7463a8c630a321a34053854904d61224014404785ee3e9c2ea84ab1a1100960008095000e07b42e1804f0116006c0bf811d127224fc3fd805d19a2006c002809b18ea07b404a85c301023e9c2aa85570e8e03b42ad8091167a074c2ea846510ce20640d280e7026a26d4126829c800f00040578007013a0092016c0950046105441a888d1d9a0422012c001012a04d4073855f0136013c045855b00ba00941c5802d000a0374004808f15da2e445728b2b165224e449981d318c62dac79785211a7900b604a813501ce026c01689451706305c2de85c3018100b63a380e70abe02547a78f23005a2c045768b9101e624e449f81db18c61fec797838710c60b5c14e8dcb0336103c03783091fe500b6073855f012a03b401685f30bee04a401d82e3037e0af407d828500ce2f340ab8b88805b1b6436d86bb1e463d3c89b87ad008e01341fb870d044a00b40c5893f0a7e1fec3bf402d8c6a35c46b28272804b026c04a8713004a1b1401640078002001c0574073812a008c4a287b1081e0eba01ec07303221c6430f40078002013c045800700b90036006803c824300341874119801a124a010c00d0041044600681a0803b003400e408f801a023a05fc00d017d043600682c08217003410640e5801a3552071c00d02c103460068158818f003458b40c3801a136205ec00d194502de006812a815f003408c40ad801a41ea04fc00d1595027600680d0812b00340634085801a29f203dc00d14a501de00680ae80e30034510405b801a2a7a02bc00d15a101560068ac280a7003456c4045801a2a3a021c00d081100fe0068ab88073003451d4031801a29a2003c00d0abe026c06380ed0c46001c00280dd00122b940168031127224ec4998cd118c623fc5b58d890c962cb42f68f2f03121eb2018c97515ca188c6b88c191aca16f4152827310be00c42f985fb0bfa0b941fb84c3045e2cb41538c5b11f900c669e87f7128a2d748e2402d8c460bdc01183c919d223c44a28b91059e30bc7978d5f03a62142003c00d0abe188c222809b018e156c34680250716001c2fb802d205e351c4ba8945127224cc49f87290e561ec466880910c9619240e9803f007200c201fc00d018e351c499889701da13c42458d3903ca155c0b781808063003406380ed053e1754086402d801a157c2fb838b0d1a188c22280c701da00b449c8933127e318c5b582cf1e5e1ec40188039883e003406383db0b860634088880b017a0212018c5f716d61ec444b86d90db6170c02d802b11660fdc0b7812308f500b600680c70d76170c3c783bf08460c24735899f119a0ed40ba825f029e08441a390431e021cc41988016804b0034311809b018e03b438982f700460f244788945059e3cbc6af83e100ee0fdc40e885f004a00b43c68165172224e449989530ee221ec8ae813b135d00b61e482f70db600ac6b285d3126605042b2887b0276422a012c00d018e026c38983c901da0094015878d02ca2e4449c80b703b6334412b402b8db615f2012c3c905ee174c05e8140800300048794013801a351c55c4007825200ec7384001801a001c0f680011586170c4928abf003607e2000c00d000e0cbc0f6808b0ab600940098031000202bc3794001804a004c003832f011600342ad81ed00621a343bc892311d22b448368bdb10fa2ec4311802d00ae00ac53482f7183a22d467e8001062900c60068779124623a4568906d17b624a4659880f1136188c8568c2715963714625858905cd00ae3bc8929163600aa016c00d088a1de449188e915a241b45ed8929163632cc31181ed0ab600e4346803105ee22d42ab803f0a8e1b446e2802c807f1de449182f719fa188c45a88e920da21f414f83151142074c602864c807300345688bdb163632cc31190ad11de371468e80530ce500c6006802b14d100b668e825710ca1d4a015ccf1005611540718b94802700943bc8923000e07b400981ed0ef2248c5c189291636170c7eb91870f1e0efc015c3090c3a1c344ac85cf1e3d0096006800700361d1c311832f03da1de44918929125a23a45d88b1b0ff62f6c0098acb017227043b7802514fa00ac1e88199066a0c5c22781d903a6027c16b402b801a07b43bc8623003602e449188e91596270449687fb12522c6c407889b176205b41e08c1b066a074c03885d506161b1c14f4025834a001a009cb830071001e0068007030601ec3bc892312422e0c4078b6b00262b0c55f80230d9e24947eb84930f1a16f41df80e5157a03fc043825f041d004e00680070ef2248c4748bdb125a1fec4908b6b12522c6c659807b0306188c1678f2f00260834791838707c2211c01590db15a22ebc56d8673004a17cc01f83d10f4e010c71a82c080572e0c31a8d650de1004e006800703061de44908b6b12522c6c7978623059e01ec222801321b62ebc3d785fd00560e2c20f402b801a001c3bc8929163624845b581830c46) (q (ReplayFast.packedGroup 6 0x29d40648a72804700044748bdb17060d8c18081fb045213b4164834b02ee0f5467580170f1a2ac455d8ab3079a0f2c1678046802f00045c188e918062af456680e90071005600083630602295c52f81fb0452300c164834b02ee298a003c00106c60c046b787751d3604040d38f01062602c40a9804280070464530896314d6297c3a3805e8003000402e801501b60254003800300ee1bcc0344001808a000c1978017000e071400080331936024c491401780060054003832f010a07143bc89230046295c00e80770de5000e00a8183000602bc02e800701ce026c00a802900ae1c4a001c003005d001e025800700b607b41a48027002a0144052854f00ea005c4428025016d01d6013821480a3012c02d8027012a017400a80db014e00d406e863717ca1a4c097849f00a2005c0174051802a01ac723404b804e025402d805d002a001c06d809b009e188c367817d121a009c04d804f002a036c0f6809500ba269c0ec80f3039a1b3c0038349002e029c025805080b7009c02e8015015e005401380db0abe1c5404d8095088a01d43898023189224344a280a70f5a028c3d7402583da009c04a85c3085e005c82b8e991ebe0ad40e184630e7237942f9805b0d71001e003802500e5016e26186bb1221012e1618c30800f001c0f68027004a02942a780950b86005402e80db013603b4389811705ee008c1e4819d00b6455c49c893300f224342c280bb0c5a18ac317887b00de064c260885b002e03cc0ea81b52322194c08a8784804b00940258033000d012e0138095002a001c0f685c301361c4c02d80b3033a0734011890d004a017406d80a7006a03745f28637085e04bc24f86ef07fe15c433486bb187a01ac618815b06d2012a03ac015004e015e06d8057012901a606e8035014d016e17b8b42800f00bc013855f002a036c02e87150136025407b80070e26008c4a281090f59001e0138095002a036c02e800700af029c01a8f4701b900ce7a3801c804f00bc00a802700b601ec720877912522c6c0008057006610bc1b5888500aa3d7c82b874f03fe25f404f84051bc9016e735802700660cbc0f685c31c82162402d4033804e00cc0928e6b002a060c0138033088a416473c871516da2ebc20783290bfa3d7c14b841e80b73a4452c40278006005e217904b075d000e02280170306009c00a858903fa2a1c0018a8a804f0054077826715be04cc03e8c3d04c1005e00a81830b12039200ac015002e0cbc01381c501f201d40734027834a005e00b809b002a022c017855f069203dc07787a715be042429b8027061a05ec0c3810510c238ec1a28df301a60c240e18ead024209c4032807f1faa0372013c7a715be14dc2af80f7021202541a4834b004e03e407380f31f2a12e42b587130b7a2ff2013c0ef1cd6009c389403997061ffc6af8532802f022c0178015038a0d2407787a71cd6052456f8537085a38ec097807d00720d2c075801702420bac0568b868073071444f80271c8228fa00ac02f002a006c01c80dd00ba18ac04a8097026a0014197808103da009419189b5014a02cc2b7849f026500e601c8111012e020a01cc015012e0cbc00d81ed003a03bc0348083010a027c02a803100720f0431582f71e3602e434d854f016602ac02d4083802a006c00e808280d301a401240ab9b7204ca034c67d00d2099a054c249074216743504097834a0052039ce6b0f31005600a824b002a099a023c5631cfd00b62c1805a802b009404b80950136157c00a80330e2600b409a8309012a00445f285f70b860df2016c097004a026c00a80330abe1c4c02e809b01da025406080dd000a0024315802d128e25146318b83101e42ac3098047060a1a7a016c713012a25d40128e7f081e031200ac55f002a039c0148713013a039c02e855f012a00b406e8005001218ac5768975127624cc47f8b6b0d3a34f426185f3061206fc8488372805b19f437282c5034612840544029812a008c4a2802c802b157c0148014808f359418d8046802b1c4c04a8023128a357c02e8f4f07920e242ad801501ba00143158d3d1a7e39fc7a5840f083624e4084835510e21dc41d789cd08ce20c200ac67d0c6e1b9416281bd0346128403982310be617dc15e8014812f009404b80cd0156014c52a8a7f21f60f4c64c85c3002102ae04b8033019a037c0128779013a24845b580ab002224845b585f7092e1eb2008c3091986424431c8f0300220e12055c65b0e1a1eb43d785f30bee103c01d81030155037e01286430e8e28fc0188d0f14ae258c5308a271e36326449189291242174c2e88bb1126a2c6c5b58f0f0e8a298c36e86371a1a382a066ce55012e00cc22281f701821de44908b6b12522c6c0fe858903ba05cc54340c5818a08e466140c59cd6108c1848cc30d260a0c31c8f03018a1fd46698d41069503067a3802481532f3433e86370dca02a411881bd0e62047c06680f0812f0094048c67d00d300bc56f813308f201a2022c5890089023e2c6807080d301a44e48336808f184c11240298612108c1b4867d1cd615d47ca8b3117ca068c6b3870707ce40ac0a740258002013c00381ed012a009406d8fd7127a237449d8cb31272334449986cf0b86026c076808b0ab6024401480e7026a27dc0e9804701ba020404b8d8702d226d42ab855508ca130440c889d01be) (ReplayFast.packedGroup 6 0x2c04480a48017000c016803b0012039c003801b003a1c4c1e1855b000a07b402e80dd0b861e2c49d88ff061624fc3fd8933112e21ec49c882519a2013c00580f3002a3bfc0378d8903a20d5c0cd82c7123a121c0b583e1043a208c45085d50b1615bc41b80b30b4a00dc07e400b8012016c007802e80130694003c02d0006157c0038017000a00244ba4007800e002c009802b004e001c0058013004a0042009c0030016039c38980170025002e001800b0abe017400f80530032037400280090c56000c0168055014a17346158bef1276103c47f8fb6803f000c005855f00ba1c4c00b80dd000a0024001803b005a18ac05285cd18562fbc49d893311fe2dac34f8f4f04920e4c2e380a11f4d005e0188006801700a4003c02f005a000c00380550016039c027855f002e170c2fb80410042017c019806d001e14340348121111201c200bc02d0006002c073804f002e005405280210b9a0e3402040178006001c005804f00ba000c01680e70092029401080a7000a3bc2003c003007600b400580e70e26004c2af84150786017402786230042001c07981d711e600540378803217a066c1ab888f111a161c6688b8309f2197a009c003005a157c00280091f69002e009800b00e5004e04580170e8e00fc00180f30abe0174009801500dd004e001802d0076013c38985f70b86188c00f89750f5a230c36d86d9128e25141df83cd19a2318c44d8083053e39dc28b8671039a17540318951097a004a00fc003005a1c4c2fb85c30e521cac00f858b0025007e001802d00761cac394804f0bee170c3118d47205e24e4499894519a2225c6af87b1167a08ac00f83e08027000c016803b009e1b6c36c8043128a252c5c188dd0ffe00f40094043805a00ec36c86db1abe1ec4046823b0ac624f40cb8138807f00b4001804f002e170c2af85f7007e0106001802d0abe03740048fb0807f016c03d86e900ca01041758045045200fc39784d70d6a3a940254017800600b42af8017008602942e68047128a2e0c00c811c808f014c00c8003005a015402e80dd000a002408e8e7f1276103c47f8e190769010e00b800b80ea014c211899f0ad2002a00bc003005a01740278047002e02942e6804301ba047449c893b1266318c47f8b6b1826071a021c06700b6010c040803f085a01fc3a78078808f00b40018017014a013c02e80a71de2034402d8229007e010e3978046802f005c02d807b059208a41a5803f03ce0b9201dc00301d900b60018094804f015466190910c723c0c16d80b100fa1c1c016802700b20912016c085094e0a62015c6e50c6e348401d802d01fe0d2c0df850500d10096028867d010e0614383806100e1007e0e885d51231004e01583f68017014c2d78d3b0105000e01780570006007c035800a8007010c00f80770006004c012804d0039009600f802480030e3c000408781b20002042c1df0001003600680008107318400040818ca2000203fc20b000101f6065800080f707ec000407991c6000203ad1c9000101c623a800080db2b74000406987da0002033c3610001018606b800080bf0354000405b8602000202cc32500010156181800080a70f8c000405183e20002020c3750001007e00f801b003a000a016c001013a0c0c31b803b1a42015429a834b0d5a06fa00fc02d003d004e00080570025007e1338057003e000406a80030ada2b74286812108ea12940308218803f099c00080570086027406a800100060c0c2b6856f057a0b24252847500ce007c148828900824452024c00101aa1be43dd83ed02520b242b8829909360b6a021ce6b0005006600083e30606041a001c02f004600e402980570f320004001803900ae0d2400c81f120d6440c06186ef01ae012406784f300850066001803900ae014400c810b06b6043202bc26700020c0401c800e804f202431c80268033006453f40518072014402940558d621acc02c828501320ab2029c0010006063c15d84d31a2a1e9a028c03900060144042835b04ce00040388301001d014613380010072038400083010006001c1ea800f1e2a07cc1ad8a1914464324506400f801e0002025cbf10469011e043826f050a06fc0f480bd02aa35ac1314045800207ec775850d15b900fe0008fc1041500e6000802f01de19443d385370af500ce7758000800700bc001802388860002005c00b0001000e019821b000600c401180330ef224845b586850be61e9c3cc40338002046c00140318c6e009a014c00106c20c04014402d80020804013402380460004180806c8047000c011802e805336bc21f82c906fd009e6628000804700041bb82aa8007000c01680030046086a012c583018d008e00190c700061d243bc892311d22f6c84b877912462e0c319892116d624a458d80388007000c02a8053007e188c3bc892912422c6c5b58f2f00460054047402380a600c43bc892116d6357c4948b1b1246203c10980f5000e00041b1877912422dac029830103f636bc114802304aa2e0438680bf081e35ac16e83ae80470b241a581768007000c00bc02f002b0004009c10f18d9000e109877912462e0c00984450006149c00383d4802700043bc892311d22f6c4908b6b12522c6c5c18363060200540fb8b9f077e44fc195802307aa33ac00b8012804700040f1825a802b000400a80231e2a))) (q (ReplayFast.packedGroup 2 0x1c0f685c300ba006c06e862b000a0074048871301e61d0c1e1893b126624fc47f887b112e1fec1858965058e24740b583e1059a003c3b780a90ba9003e01d8003001e0044266873d0226202c1d080b5069d00462d283970d41003e00182ff05fa0e540c084cd0b49002e001802d000e006c002805d009e) (q (ReplayFast.packedGroup 1 0x17403b80350de60372003c03501b90016000800301b50006003800100461e62000c003000e002c0f6800d00de000c016803b0012039c0cd800b0002) (ReplayFast.packedGroup 0 0x2d000a000c053805d000e00c4000802d000a000c05380af0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464130 : (runProg 6 (evenMask 217) (s2464130,get4 s2464130 0) p2464130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h52 h58 h59 h61 h64 h91 h100 h105 h107 h112 h115 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464130 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z902,Z4011,Z902,Z902⟩,Z1526,Z2398⟩,⟨⟨(R u71 Z310 71),Z3596,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1086 70),(R Z4102 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1682 65),Z2691⟩,⟨⟨Z556,Z3810,Z556,Z556⟩,(R u121 (R u91 Z1246 91) 121),(R u70 Z1935 70),Z2796⟩,⟨⟨(R u71 Z727 71),Z3930,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,(R u48 (R u44 Z2234 44) 48),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3418,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z974 u52 52),Z4030,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1560 u27 27),Z2488⟩,⟨⟨(R u1 Z379 1),Z3635,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z4122,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1736,(R Z2725 u61 61)⟩,⟨⟨Z613,Z3858,Z613,Z613⟩,Z1301,(R u7 Z1973 7),Z2818⟩,⟨⟨Z777,Z3951,Z777,Z777⟩,(R Z1453 u61 61),(R Z2299 u61 61),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3495,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1009,Z4050,Z1009,Z1009⟩,(R u91 Z1579 91),(R Z2537 u115 115)⟩,⟨⟨Z440,Z3703,Z440,Z440⟩,⟨Z1158,(R Z4155 u115 115),Z1158,Z1158⟩,(R Z1822 u52 52),Z2756⟩,⟨⟨(R u6 Z644 6),Z3880,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u91 Z1371 91) u123 123),(R u48 Z2016 48),Z2856⟩,⟨⟨(R u65 Z830 65),Z3972,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1482,(R u48 Z2331 48),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3534,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,(R Z4084 u115 115),Z1048,Z1048⟩,Z1637,Z2583⟩,⟨⟨Z473,Z3769,Z473,Z473⟩,Z1196,Z1890,Z2778⟩,⟨⟨(R u70 Z679 70),Z3908,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1402 91),(R u44 Z2128 44),Z2906⟩,⟨⟨Z872,(R Z3991 u100 100),Z872,Z872⟩,Z1506,Z2363,(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3378,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z4015,Z925,Z925⟩,Z1531,Z2422⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3613,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1095 70),(R Z4108 u100 100),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1696,(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R Z578 u108 108),Z3823,(R Z578 u108 108),(R Z578 u108 108)⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1944 70),Z2802⟩,⟨⟨Z739,Z3934,Z739,Z739⟩,Z1427,(R u48 (R u44 Z2240 44) 48),Z3178⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3443,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z981,Z4035,Z981,Z981⟩,Z1564,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z402 65),Z3651,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1129 7),Z4136,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1744,Z2738⟩,⟨⟨Z622,Z3862,Z622,Z622⟩,(R Z1317 u122 122),(R u71 Z1988 71),Z2823⟩,⟨⟨Z792,(R Z3955 u100 100),Z792,Z792⟩,Z1459,Z2304,Z3211⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3505,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1022,Z4056,Z1022,Z1022⟩,(R Z1610 u64 64),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z451,Z3729,Z451,Z451⟩,⟨Z1170,Z4159,Z1170,Z1170⟩,Z1860,Z2760⟩,⟨⟨(R u6 Z651 6),Z3884,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1375,(R u48 Z2028 48),Z2862⟩,⟨⟨(R u65 Z837 65),Z3976,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1488,Z2339,Z3294⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3548,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1057,Z4088,Z1057,Z1057⟩,(R u1 Z1644 1),(R Z2591 u122 122)⟩,⟨⟨(R u107 Z504 107),Z3776,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1204,(R Z1901 u69 69),Z2782⟩,⟨⟨(R u7 Z694 7),Z3914,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1406 91),Z2161,Z2911⟩,⟨⟨Z878,Z3997,Z878,Z878⟩,Z1511,(R Z2376 u112 112),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3385,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z947 u115 115),(R Z4020 u100 100),(R Z947 u115 115),(R Z947 u115 115)⟩,Z1536,(R Z2432 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3617,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1102 70),(R Z4112 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1707,Z2704⟩,⟨⟨Z584,Z3829,Z584,Z584⟩,(R u121 Z1261 121),(R u70 Z1951 70),Z2808⟩,⟨⟨(R u48 Z746 48),Z3938,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1436,(R u44 (R Z2247 u43 43) 44),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3458,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z993,Z4041,Z993,Z993⟩,Z1569,(R u57 Z2505 57)⟩,⟨⟨(R Z417 u105 105),Z3668,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1144 71),(R Z4147 u115 115),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1749,(R Z2747 u125 125)⟩,⟨⟨(R Z630 u69 69),Z3868,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1321 u122 122),(R u71 Z1997 71),Z2836⟩,⟨⟨(R u1 Z804 1),Z3961,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,(R (R Z2323 u105 105) u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3510,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1032,Z4060,Z1032,Z1032⟩,Z1617,Z2568⟩,⟨⟨Z459,Z3739,Z459,Z459⟩,⟨Z1178,Z4163,Z1178,Z1178⟩,(R Z1875 u5 5),Z2765⟩,⟨⟨(R u70 Z664 70),Z3896,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1389,(R u57 Z2072 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z849,Z3980,Z849,Z849⟩,Z1493,(R u48 Z2343 48),Z3301⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3566,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1067 6),Z4093,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1653 1),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u107 Z513 107),Z3786,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1213,(R u6 Z1912 6),Z2786⟩,⟨⟨(R u7 Z701 7),Z3918,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1410 91),(R (R Z2168 u105 105) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z886,(R Z4003 u115 115),Z886,Z886⟩,Z1516,(R Z2381 u112 112),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z956,(R Z4026 u115 115),Z956,Z956⟩,Z1544,(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3625,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1113 7),Z4118,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1718,Z2712⟩,⟨⟨(R Z601 u5 5),Z3833,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1292 u58 58),(R u7 Z1965 7),Z2813⟩,⟨⟨(R u48 Z755 48),Z3945,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1445,Z2283,Z3199⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3477,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1001,Z4045,Z1001,Z1001⟩,(R u91 Z1573 91),(R u121 Z2522 121)⟩,⟨⟨Z427,Z3690,Z427,Z427⟩,⟨(R u71 Z1152 71),Z4151,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R (R Z1795 u100 100) u115 115),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3876,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1356 91),(R u71 Z2003 71),Z2847⟩,⟨⟨Z814,(R Z3968 u115 115),Z814,Z814⟩,(R Z1478 u125 125),(R (R Z2327 u105 105) u125 125),Z3247⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3519,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1039,(R Z4078 u100 100),Z1039,Z1039⟩,Z1632,Z2574⟩,⟨⟨Z468,Z3759,Z468,Z468⟩,⟨Z1187,Z4167,Z1187,Z1187⟩,Z1883,Z2770⟩,⟨⟨(R u70 Z673 70),Z3903,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1393,(R Z2086 u43 43),Z2892⟩,⟨⟨Z860,Z3984,Z860,Z860⟩,Z1499,Z2354,(R Z3311 u112 112)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3583,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),Z4098,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1670 65),(R Z2620 u59 59)⟩,⟨⟨(R u44 Z540 44),Z3801,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u57 Z1225 57),(R u6 Z1923 6),Z2791⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z895,Z4007,Z895,Z895⟩,Z1520,(R u48 Z2386 48),Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3373,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z905,Z4012,Z905,Z905⟩,Z1528,(R u107 Z2419 107)⟩,⟨⟨(R u71 Z311 71),Z3602,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1089 70),(R Z4104 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1685 65),(R (R Z2694 u100 100) u115 115)⟩,⟨⟨(R Z575 u108 108),Z3811,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u121 Z1249 121),(R u70 Z1938 70),Z2797⟩,⟨⟨(R u71 Z729 71),Z3931,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,(R u48 (R u44 Z2235 44) 48),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨Z35,Z3425,Z35,Z35⟩,⟨(R Z975 u52 52),Z4031,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u91 Z1561 91),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z386 1),Z3641,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1124 7),Z4133,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1741 u100 100),(R Z2726 u61 61)⟩,⟨⟨Z616,Z3859,Z616,Z616⟩,Z1303,(R u7 Z1974 7),Z2819⟩,⟨⟨(R Z787 u112 112),Z3952,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1454 u61 61),(R Z2300 u61 61),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3498,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1013,(R Z4051 u100 100),Z1013,Z1013⟩,Z1584,Z2541⟩,⟨⟨Z443,Z3706,Z443,Z443⟩,⟨Z1163,(R Z4156 u115 115),Z1163,Z1163⟩,Z1852,Z2757⟩,⟨⟨(R u6 Z647 6),Z3881,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R u91 Z1372 91) u123 123),(R u48 Z2019 48),(R Z2857 u115 115)⟩,⟨⟨(R u65 Z832 65),Z3973,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1485,(R u48 Z2332 48),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3545,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4085,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1638,Z2586⟩,⟨⟨Z474,Z3773,Z474,Z474⟩,Z1198,Z1892,Z2779⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,(R u91 Z1403 91),(R u44 Z2130 44),Z2907⟩,⟨⟨Z873,(R Z3992 u100 100),Z873,Z873⟩,Z1508,Z2365,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3380,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z926 91),Z4016,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1532,Z2424⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3614,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1097 70),(R Z4109 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,(R (R Z2698 u100 100) u115 115)⟩,⟨⟨(R Z579 u108 108),Z3826,(R Z579 u108 108),(R Z579 u108 108)⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1946 70),Z2805⟩,⟨⟨Z742,Z3935,Z742,Z742⟩,Z1428,(R u48 (R u44 Z2241 44) 48),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3445,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z986,(R Z4036 u100 100),Z986,Z986⟩,(R u91 Z1565 91),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z405 65),Z3654,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),Z4137,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1745 u100 100),Z2739⟩,⟨⟨Z625,Z3863,Z625,Z625⟩,(R Z1318 u122 122),(R u71 Z1991 71),Z2824⟩,⟨⟨(R u1 Z795 1),(R Z3956 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1460,Z2306,Z3231⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3506,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1025 u5 5),(R Z4057 u115 115),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1611 u64 64),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z453,Z3733,Z453,Z453⟩,⟨Z1172,Z4160,Z1172,Z1172⟩,Z1866,Z2761⟩,⟨⟨(R u6 Z653 6),Z3885,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1386,Z2034,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z840,Z3977,Z840,Z840⟩,Z1490,(R u48 Z2340 48),Z3295⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3550,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1060 6),Z4089,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1647 1),(R Z2592 u122 122)⟩,⟨⟨(R u91 Z506 91),Z3778,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1207,(R Z1902 u69 69),Z2783⟩,⟨⟨(R u7 Z695 7),(R Z3915 u100 100),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1407 91),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u57 Z2926 57)⟩,⟨⟨Z880,Z3998,Z880,Z880⟩,Z1512,(R Z2377 u112 112),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3386,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z4021,Z951,Z951⟩,Z1537,(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3618,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1103 70),Z4114,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1710,Z2706⟩,⟨⟨Z590,Z3830,Z590,Z590⟩,Z1269,Z1952,Z2810⟩,⟨⟨(R u48 Z749 48),Z3939,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1439,Z2276,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3469,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z995,(R Z4042 u115 115),Z995,Z995⟩,Z1570,(R u57 Z2506 57)⟩,⟨⟨Z421,Z3670,Z421,Z421⟩,⟨(R u71 Z1146 71),Z4148,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1752,(R Z2748 u125 125)⟩,⟨⟨(R Z631 u69 69),Z3873,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1350 91),(R u71 Z1999 71),Z2840⟩,⟨⟨(R u1 Z806 1),Z3965,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1471,(R Z2324 u105 105),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3512,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1034,Z4061,Z1034,Z1034⟩,Z1623,Z2570⟩,⟨⟨Z460,Z3749,Z460,Z460⟩,⟨Z1181,Z4164,Z1181,Z1181⟩,Z1879,Z2766⟩,⟨⟨(R u70 Z667 70),Z3897,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1390,(R u57 Z2074 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z854,Z3981,Z854,Z854⟩,Z1494,(R u48 Z2345 48),Z3303⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3568,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1069 6),Z4095,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1655 1),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z3787,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,Z1215,(R u6 Z1914 6),Z2787⟩,⟨⟨(R u7 Z706 7),Z3921,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1411 91),(R (R Z2169 u108 108) u122 122),(R u121 Z2943 121)⟩,⟨⟨Z889,(R Z4004 u115 115),Z889,Z889⟩,Z1517,Z2382,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,Z4027,Z962,Z962⟩,Z1549,(R u48 (R u44 Z2448 44) 48)⟩,⟨⟨Z368,Z3629,Z368,Z368⟩,⟨(R u7 Z1116 7),Z4119,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1724,Z2713⟩,⟨⟨(R Z602 u5 5),Z3835,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1293 u58 58),(R u7 Z1967 7),Z2814⟩,⟨⟨(R u48 Z758 48),Z3946,(R u48 Z758 48),(R u48 Z758 48)⟩,(R Z1450 u61 61),Z2285,Z3200⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3483,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1002,Z4046,Z1002,Z1002⟩,Z1575,(R u121 Z2523 121)⟩,⟨⟨Z431,Z3696,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4152,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1800,Z2753⟩,⟨⟨(R u6 Z638 6),Z3877,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1360 91),(R u71 Z2004 71),(R Z2853 u115 115)⟩,⟨⟨(R u65 Z821 65),Z3969,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1479 u125 125),(R (R Z2328 u105 105) u125 125),Z3257⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3521,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1041,Z4079,Z1041,Z1041⟩,Z1634,Z2577⟩,⟨⟨Z469,Z3761,Z469,Z469⟩,Z1189,Z1884,Z2771⟩,⟨⟨(R u70 Z674 70),Z3904,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1394,Z2117,Z2896⟩,⟨⟨Z863,Z3987,Z863,Z863⟩,Z1500,Z2360,(R Z3313 u112 112)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3589,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1076 6),Z4099,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1673 65),Z2684⟩,⟨⟨(R u44 Z543 44),Z3803,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u57 Z1226 57),(R u6 Z1924 6),Z2792⟩,⟨⟨(R u71 Z721 71),(R Z3927 u115 115),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3096⟩,⟨⟨Z896,Z4008,Z896,Z896⟩,Z1522,(R u48 Z2390 48),Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3375,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z919 u27 27),Z4013,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1529,(R u107 Z2420 107)⟩,⟨⟨(R u71 Z312 71),Z3610,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1091 70),(R Z4106 u100 100),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1687 u105 105),(R Z2695 u115 115)⟩,⟨⟨(R Z576 u108 108),Z3816,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u121 Z1251 121),(R u70 Z1940 70),Z2800⟩,⟨⟨(R u71 Z730 71),Z3932,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1420,(R u48 (R u44 Z2236 44) 48),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3434,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z976 u52 52),Z4032,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1562,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z396 65),Z3644,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1126 7),(R Z4134 u115 115),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1742 u100 100),Z2733⟩,⟨⟨Z618,Z3860,Z618,Z618⟩,Z1307,(R u7 Z1976 7),Z2820⟩,⟨⟨(R Z789 u112 112),Z3953,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1456,(R Z2301 u61 61),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z161,Z3500,Z161,Z161⟩,⟨Z1017,Z4052,Z1017,Z1017⟩,Z1587,Z2548⟩,⟨⟨Z448,Z3710,Z448,Z448⟩,⟨Z1164,(R Z4157 u115 115),Z1164,Z1164⟩,Z1853,Z2758⟩,⟨⟨(R u6 Z648 6),Z3882,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u91 Z1373 91) u123 123),Z2023,(R Z2858 u115 115)⟩,⟨⟨(R u65 Z834 65),Z3974,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1486,(R u48 Z2333 48),Z3291⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3546,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4086,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1639,(R Z2588 u122 122)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3774,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,Z1200,Z1895,Z2780⟩,⟨⟨Z686,Z3912,Z686,Z686⟩,(R u91 Z1404 91),(R u44 Z2132 44),Z2908⟩,⟨⟨Z875,Z3993,Z875,Z875⟩,Z1509,Z2372,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3382,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u91 Z929 91),Z4018,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1533,(R u107 Z2425 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3615,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1099 70),(R Z4110 u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,Z2700⟩,⟨⟨Z580,Z3827,Z580,Z580⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1949 70),Z2806⟩,⟨⟨(R u48 Z743 48),Z3936,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1431,(R u48 (R u44 Z2242 44) 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3446,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z987,Z4037,Z987,Z987⟩,(R u91 Z1566 91),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z408 65),Z3661,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1139 71),Z4138,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1746,Z2742⟩,⟨⟨(R Z627 u69 69),Z3864,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1319 u122 122),(R u71 Z1993 71),Z2834⟩,⟨⟨(R u1 Z798 1),Z3957,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1462,Z2311,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3508,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1027 u5 5),Z4058,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1612 u64 64),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z454,Z3735,Z454,Z454⟩,⟨Z1174,Z4161,Z1174,Z1174⟩,Z1869,Z2762⟩,⟨⟨Z656,Z3886,Z656,Z656⟩,Z1387,(R (R Z2059 u100 100) u112 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z845,Z3978,Z845,Z845⟩,Z1491,(R u48 Z2341 48),Z3297⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3563,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1063 6),(R Z4090 u100 100),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1649 1),(R Z2593 u122 122)⟩,⟨⟨(R u107 Z507 107),Z3780,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1210,Z1905,Z2784⟩,⟨⟨(R u7 Z697 7),(R Z3916 u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1408 91),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u57 Z2927 57)⟩,⟨⟨Z882,Z4001,Z882,Z882⟩,Z1513,(R Z2378 u112 112),Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3388,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,Z4023,Z952,Z952⟩,Z1538,(R u48 Z2437 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3619,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1105,Z4116,Z1105,Z1105⟩,Z1715,Z2707⟩,⟨⟨Z596,Z3831,Z596,Z596⟩,Z1280,Z1958,Z2811⟩,⟨⟨Z751,Z3943,Z751,Z751⟩,Z1440,Z2278,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3470,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z998,Z4043,Z998,Z998⟩,(R u91 Z1571 91),Z2511⟩,⟨⟨Z422,Z3672,Z422,Z422⟩,⟨(R u71 Z1148 71),Z4149,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1768 u43 43),(R Z2750 u125 125)⟩,⟨⟨(R Z632 u69 69),Z3874,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u91 Z1351 91),(R u71 Z2000 71),Z2841⟩,⟨⟨(R u1 Z808 1),Z3966,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1476 u125 125),(R (R Z2325 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3515,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1035,Z4062,Z1035,Z1035⟩,Z1626,Z2571⟩,⟨⟨Z463,Z3756,Z463,Z463⟩,⟨Z1184,Z4165,Z1184,Z1184⟩,Z1880,Z2767⟩,⟨⟨(R u70 Z668 70),Z3899,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1391,(R u57 Z2081 57),Z2886⟩,⟨⟨Z856,Z3982,Z856,Z856⟩,Z1496,Z2346,Z3305⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3570,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1071 6),(R Z4096 u115 115),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1659 1),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z3789,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,Z1216,(R u6 Z1915 6),Z2788⟩,⟨⟨(R u71 Z714 71),Z3922,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R u107 Z2214 107),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z892,Z4005,Z892,Z892⟩,Z1518,(R u48 Z2384 48),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3415,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z963,Z4028,Z963,Z963⟩,Z1550,(R u48 (R u44 Z2453 44) 48)⟩,⟨⟨(R u1 Z373 1),Z3632,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4120,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1725,(R Z2721 u61 61)⟩,⟨⟨Z610,Z3837,Z610,Z610⟩,(R Z1294 u58 58),(R u7 Z1968 7),Z2815⟩,⟨⟨Z760,Z3947,Z760,Z760⟩,(R Z1451 u61 61),Z2294,Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3488,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1003,Z4047,Z1003,Z1003⟩,Z1576,(R u121 Z2531 121)⟩,⟨⟨Z433,Z3697,Z433,Z433⟩,⟨(R u71 Z1155 71),(R Z4153 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u44 Z1801 44),Z2754⟩,⟨⟨(R u6 Z641 6),Z3878,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1362 91),Z2005,(R Z2854 u115 115)⟩,⟨⟨(R u65 Z824 65),Z3970,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1480 u125 125),Z2329,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3522,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1043,Z4081,Z1043,Z1043⟩,Z1635,Z2579⟩,⟨⟨Z471,Z3762,Z471,Z471⟩,Z1191,Z1886,Z2776⟩,⟨⟨(R u70 Z676 70),Z3905,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1395,(R u44 Z2121 44),Z2902⟩,⟨⟨Z866,Z3989,Z866,Z866⟩,Z1502,Z2361,(R Z3314 u112 112)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3591,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1077 6),Z4100,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1676 65),Z2686⟩,⟨⟨Z548,Z3805,Z548,Z548⟩,(R u57 Z1234 57),(R u6 Z1925 6),Z2793⟩,⟨⟨(R u71 Z723 71),(R Z3928 u115 115),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,(R (R (R u107 Z2221 107) u108 108) u123 123),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z897,Z4009,Z897,Z897⟩,Z1523,(R u48 Z2392 48),Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3376,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z924 u27 27),Z4014,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1530,(R u107 Z2421 107)⟩,⟨⟨(R u71 Z313 71),Z3611,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1093 70),(R (R Z4107 u100 100) u115 115),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1693,(R (R Z2696 u100 100) u115 115)⟩,⟨⟨(R Z577 u108 108),Z3817,(R Z577 u108 108),(R Z577 u108 108)⟩,(R u121 Z1252 121),(R u70 Z1941 70),Z2801⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,(R u44 Z2238 44),Z3158⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3441,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z977 u52 52),Z4034,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1563,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z399 65),Z3645,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1127 7),Z4135,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1743 u100 100),Z2736⟩,⟨⟨Z619,Z3861,Z619,Z619⟩,Z1312,(R u7 Z1978 7),Z2821⟩,⟨⟨(R Z790 u112 112),Z3954,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1457,(R Z2302 u61 61),(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z163,Z3501,Z163,Z163⟩,⟨Z1019,Z4054,Z1019,Z1019⟩,(R Z1609 u64 64),Z2551⟩,⟨⟨Z450,Z3725,Z450,Z450⟩,⟨Z1168,Z4158,Z1168,Z1168⟩,Z1858,Z2759⟩,⟨⟨(R u6 Z650 6),Z3883,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u91 Z1374 91) u123 123),(R u48 Z2025 48),Z2859⟩,⟨⟨(R u65 Z835 65),Z3975,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1487,Z2335,Z3292⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3547,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1055 u69 69),Z4087,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1640,(R Z2589 u122 122)⟩,⟨⟨(R u91 Z503 91),Z3775,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1202,(R Z1900 u69 69),Z2781⟩,⟨⟨(R u7 Z688 7),Z3913,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1405 91),(R Z2142 u58 58),Z2909⟩,⟨⟨Z876,Z3994,Z876,Z876⟩,Z1510,Z2374,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3384,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z935 91),Z4019,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1534,(R u107 Z2427 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3616,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),(R Z4111 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1705,Z2703⟩,⟨⟨Z583,Z3828,Z583,Z583⟩,(R u121 Z1260 121),(R u70 Z1950 70),Z2807⟩,⟨⟨Z745,Z3937,Z745,Z745⟩,Z1434,(R u44 Z2243 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3452,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z992,Z4039,Z992,Z992⟩,(R u91 Z1567 91),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z411 65),Z3663,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),Z4139,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1747,Z2745⟩,⟨⟨(R Z628 u69 69),Z3866,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1320 u122 122),(R u71 Z1994 71),Z2835⟩,⟨⟨(R u1 Z802 1),Z3958,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1466,Z2317,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3509,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1028 u5 5),Z4059,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1613 u64 64),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z457,Z3737,Z457,Z457⟩,⟨Z1176,Z4162,Z1176,Z1176⟩,(R Z1874 u5 5),Z2764⟩,⟨⟨(R u70 Z661 70),Z3895,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1388,(R u57 Z2070 57),(R Z2883 u64 64)⟩,⟨⟨Z847,Z3979,Z847,Z847⟩,Z1492,(R u48 Z2342 48),Z3299⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3564,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1065 6),Z4091,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1650 1),Z2607⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z3784,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,Z1212,(R u6 Z1909 6),Z2785⟩,⟨⟨(R u7 Z700 7),Z3917,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1409 91),(R (R (R Z2167 u105 105) u108 108) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z884,Z4002,Z884,Z884⟩,Z1514,(R Z2379 u112 112),Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z953,Z4025,Z953,Z953⟩,Z1543,(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3620,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,(R Z4117 u115 115),Z1110,Z1110⟩,Z1716,Z2710⟩,⟨⟨Z599,Z3832,Z599,Z599⟩,(R Z1291 u58 58),(R u7 Z1962 7),Z2812⟩,⟨⟨(R u48 Z752 48),Z3944,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1442,Z2280,Z3198⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3472,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z999,Z4044,Z999,Z999⟩,(R u91 Z1572 91),(R u121 Z2519 121)⟩,⟨⟨Z424,Z3689,Z424,Z424⟩,⟨(R u71 Z1150 71),Z4150,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u107 Z1783 107),(R Z2751 u125 125)⟩,⟨⟨Z633,Z3875,Z633,Z633⟩,(R u91 Z1354 91),(R u71 Z2002 71),Z2846⟩,⟨⟨(R u1 Z811 1),(R Z3967 u115 115),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1477 u125 125),(R Z2326 u125 125),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3517,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1037,Z4077,Z1037,Z1037⟩,Z1628,Z2573⟩,⟨⟨Z466,Z3758,Z466,Z466⟩,⟨Z1186,Z4166,Z1186,Z1186⟩,Z1881,Z2768⟩,⟨⟨(R u70 Z670 70),Z3901,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1392,(R u57 Z2083 57),Z2890⟩,⟨⟨Z858,Z3983,Z858,Z858⟩,Z1497,Z2348,Z3308⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3582,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z4097,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1661,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z527,Z3792,Z527,Z527⟩,(R u57 Z1223 57),(R u6 Z1921 6),Z2790⟩,⟨⟨(R u71 Z717 71),Z3925,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3052⟩,⟨⟨Z894,Z4006,Z894,Z894⟩,Z1519,(R u48 Z2385 48),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3417,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z973 u52 52),Z4029,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1555 u27 27),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u1 Z377 1),Z3633,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1120 7),Z4121,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1727,(R Z2722 u61 61)⟩,⟨⟨Z612,Z3854,Z612,Z612⟩,(R Z1295 u58 58),(R u7 Z1971 7),Z2817⟩,⟨⟨Z771,Z3948,Z771,Z771⟩,(R Z1452 u61 61),(R Z2297 u61 61),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3491,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1004,Z4049,Z1004,Z1004⟩,(R u91 Z1578 91),(R u121 Z2532 121)⟩,⟨⟨Z437,Z3701,Z437,Z437⟩,⟨(R u71 Z1156 71),(R Z4154 u115 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u44 Z1804 44),Z2755⟩,⟨⟨(R u6 Z642 6),Z3879,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u91 Z1370 91) u123 123),Z2011,(R Z2855 u115 115)⟩,⟨⟨(R u65 Z828 65),Z3971,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1481,(R u48 Z2330 48),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3524,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1045,Z4083,Z1045,Z1045⟩,Z1636,Z2580⟩,⟨⟨Z472,Z3763,Z472,Z472⟩,Z1194,Z1889,Z2777⟩,⟨⟨(R u70 Z677 70),Z3906,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1400 u27 27),Z2124,Z2903⟩,⟨⟨Z868,Z3990,Z868,Z868⟩,Z1505,Z2362,(R Z3315 u112 112)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3593,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1079,Z4101,Z1079,Z1079⟩,(R u65 Z1679 65),Z2688⟩,⟨⟨Z554,Z3806,Z554,Z554⟩,(R u57 Z1235 57),Z1926,Z2794⟩,⟨⟨(R u71 Z726 71),Z3929,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z898,Z4010,Z898,Z898⟩,Z1525,Z2396,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464130 ok2464130)
