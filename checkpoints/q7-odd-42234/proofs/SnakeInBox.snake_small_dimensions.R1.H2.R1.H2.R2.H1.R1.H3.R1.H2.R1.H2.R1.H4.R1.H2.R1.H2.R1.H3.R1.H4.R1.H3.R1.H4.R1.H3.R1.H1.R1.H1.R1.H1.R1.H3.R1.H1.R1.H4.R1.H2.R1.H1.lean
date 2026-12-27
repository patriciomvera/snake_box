import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2113616 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 169328817643540) (lf 52232909938719) (lf 3195211)) (node (lf 118207768879251) (lf 4228341815) (lf 131407411962027) (lf 1245208)) (node (lf 6509830173) (lf 1663051) (lf 1859763) (lf 1753174)) (node (lf 129204361732267) (lf 14564368581) (lf 3178765) (lf 129204361732267))) (node (node (lf 1679533) (lf 105015642742935) (lf 9371954918371161129118) (lf 3408225)) (node (lf 7969714099905612644488) (lf 1144019321196298398) (lf 13429734148749316948012) (lf 116560312827956)) (node (lf 1351717) (lf 15906480331) (lf 136904768684216) (lf 139653010145376)) (node (lf 7315365933) (lf 123709622509781) (lf 3375385) (lf 7315365933))) (node (node (lf 10403111059) (lf 1116994424628740248) (lf 1876069) (lf 3342703)) (node (lf 981886983952629915) (lf 55531042086981) (lf 69826572574827) (lf 128655075131446)) (node (lf 810742502202319010) (lf 13893198023) (lf 141304358887615) (lf 810742502202319010)) (node (lf 11879702699) (lf 9150593986187843240088) (lf 3309867) (lf 11879702699))) (node (node (lf 117110136283283) (lf 4094124085) (lf 128108474212521) (lf 3309947)) (node (lf 2214846487) (lf 14362984647) (lf 1144046262788145326) (lf 119860189937736)) (node (lf 1333091880732491784) (lf 1008921229322191048) (lf 3162371) (lf 1333091880732491784)) (node (lf 132503030833321) (lf 1843405) (lf 3375425) (lf 132503030833321)))) (node (node (node (lf 40134926082057) (lf 103916265447573) (lf 140202833862871) (lf 3424597)) (node (lf 118208171532435) (lf 8523341879) (lf 1071986469458690218) (lf 139648178307096)) (node (lf 123156108132504) (lf 129207314784459) (lf 3080313) (lf 139652339056726)) (node (lf 129204361715875) (lf 1761367) (lf 3293453) (lf 129204361715875))) (node (node (lf 1433759) (lf 855784546461073558) (lf 193520556818512) (lf 3514795)) (node (lf 1269787) (lf 175926021685296) (lf 15906726117) (lf 125356405981236)) (node (lf 55528894341157) (lf 1941709) (lf 1040443) (lf 136354743648356)) (node (lf 15906218155) (lf 136904298930391) (lf 3244315) (lf 15906218155))) (node (node (lf 14161240211) (lf 11584834534455803985946) (lf 195719848296484) (lf 3482023)) (node (lf 4093878293) (lf 125907840344261) (lf 69826572574767) (lf 109963645616186)) (node (lf 30239724216359) (lf 16040714439) (lf 140754603065534) (lf 30239724216359)) (node (lf 12819226795) (lf 1558297154224209946) (lf 3473717) (lf 12819226795))) (node (node (lf 954848893111279762) (lf 4094074925) (lf 136904835670185) (lf 3473791)) (node (lf 12819112095) (lf 1477224663142154248) (lf 1657386792662171696) (lf 139651399532616)) (node (lf 128105521225897) (lf 14295916691) (lf 3227907) (lf 128105521225897)) (node (lf 12550840499) (lf 1008926177527169180) (lf 3547567) (lf 12550840499)))) (node (node (node (lf 110512261243017) (lf 846776247694688404) (lf 122610245099727) (lf 3359063)) (node (lf 963857191877664914) (lf 105015911309471) (lf 1941613) (lf 119858042454056)) (node (lf 11208532131) (lf 5436448843) (lf 3080313) (lf 128657491050586)) (node (lf 1053937981860438178) (lf 122610110882003) (lf 3244303) (lf 1053937981860438178))) (node (node (lf 1204243) (lf 101717107875993) (lf 1585320401457250336) (lf 3424613)) (node (lf 102814874558611) (lf 4765294659) (lf 15906726061) (lf 139650057355316)) (node (lf 125905424130211) (lf 5302214727) (lf 1702429935492874298) (lf 2031736)) (node (lf 15906349229) (lf 136903762026697) (lf 3211559) (lf 15906349229))) (node (node (lf 46732801122323) (lf 105015911276699) (lf 1062977070778040484) (lf 3424633)) (node (lf 10805813397) (lf 125358554316997) (lf 132507192090799) (lf 123157785346106)) (node (lf 100616656707747) (lf 62128917192783) (lf 17249067249) (lf 100616656707747)) (node (lf 16040583343) (lf 14698504347) (lf 3408183) (lf 16040583343))) (node (node (lf 47830836387863) (lf 103916399665309) (lf 1117024664621220008) (lf 100065759117336)) (node (lf 14966579355) (lf 128107668906183) (lf 132507192107185) (lf 125358553464916)) (node (lf 8560081976655523119240) (lf 981902380739747986) (lf 3449251) (lf 8560081976655523119240)) (node (lf 12282388643) (lf 69825498701915) (lf 3162439) (lf 12282388643)))) (node (node (node (lf 630829) (lf 170428463505430) (lf 140202699612319) (lf 3539287)) (node (lf 1261025489527685140) (lf 140200551833775) (lf 59930565189709) (lf 139649252048936)) (node (lf 11476983971) (lf 7315497029) (lf 136904835801273) (lf 125359358771296)) (node (lf 3288703013) (lf 999917878962176150) (lf 3227925) (lf 3288703013))) (node (node (lf 10134659219) (lf 136901614280873) (lf 15772459235) (lf 3391851)) (node (lf 120409073901723) (lf 55531042021443) (lf 15906676941) (lf 119858981978166)) (node (lf 99517413531813) (lf 14027448523) (lf 17181802684) (lf 139653681234026)) (node (lf 7449485359) (lf 136904298930329) (lf 3457321) (lf 7449485359))) (node (node (lf 46732801187861) (lf 855787295844155546) (lf 132506789388489) (lf 3539321)) (node (lf 1286293) (lf 47834057990211) (lf 140203773485231) (lf 131953878499386)) (node (lf 100067236446375) (lf 62128917192777) (lf 17249018097) (lf 100067236446375)) (node (lf 7583703085) (lf 1794261) (lf 3391803) (lf 7583703085))) (node (node (lf 47832446984211) (lf 12685058221) (lf 131407546245291) (lf 117657945423896)) (node (lf 8191210140627843104918) (lf 8560226109437932765320) (lf 9445818464107209818288) (lf 136353669906516)) (node (lf 10994520702001000833058) (lf 186922681532436) (lf 3383707) (lf 10994520702001000833058)) (node (lf 6863008549520194945170) (lf 53332690001951) (lf 3408201) (lf 6863008549520194945170))))) (node (node (node (node (lf 1335443) (lf 169328347742228) (lf 69825364418591) (lf 3211601)) (node (lf 100615985504407) (lf 4228341791) (lf 131407411765419) (lf 128653061865496)) (node (lf 6509830169) (lf 12175256455500821782594) (lf 1728691) (lf 128657222615126)) (node (lf 102815948431523) (lf 14564368533) (lf 3195149) (lf 102815948431523))) (node (node (lf 13691617436) (lf 855785096552530086) (lf 9371954918370892693662) (lf 3440993)) (node (lf 7969822190145161576596) (lf 1144019320927797406) (lf 16175177963) (lf 117659824472116)) (node (lf 55528894275619) (lf 14027432133) (lf 1153058409375531192) (lf 1867876)) (node (lf 11879686315) (lf 119311441764553) (lf 3490073) (lf 11879686315))) (node (node (lf 12013723795) (lf 1116994424628641944) (lf 59930162274341) (lf 3408241)) (node (lf 981886983818403986) (lf 11953868503918762827842) (lf 62129856929871) (lf 131953610063926)) (node (lf 1026915284316102818) (lf 14966972619) (lf 141304358756543) (lf 1026915284316102818)) (node (lf 12819243183) (lf 9150593986187843141784) (lf 3178801) (lf 12819243183))) (node (node (lf 99516339658901) (lf 4094124077) (lf 136905372803273) (lf 3416479)) (node (lf 6375612447) (lf 1646665) (lf 1974385) (lf 123158724870216)) (node (lf 128105521160359) (lf 1080978823360118984) (lf 3187075) (lf 128105521160359)) (node (lf 97318457409704) (lf 1843357) (lf 3408193) (lf 97318457409704)))) (node (node (node (lf 145138219417609) (lf 846777897163571364) (lf 123710025162911) (lf 3473749)) (node (lf 118209782145171) (lf 8523341871) (lf 1071986469458493610) (lf 98967321215016)) (node (lf 123156108116120) (lf 129207314800843) (lf 3080313) (lf 123159932829786)) (node (lf 129205167055019) (lf 188022797295686) (lf 3326221) (lf 129205167055019))) (node (node (lf 1695903) (lf 101717107974313) (lf 1585320401457250336) (lf 3539297)) (node (lf 10404224882845128286226) (lf 175926021685280) (lf 130307900350669) (lf 1474612)) (node (lf 10773348923201055662114) (lf 1695823) (lf 876635) (lf 139653278580836)) (node (lf 12685025453) (lf 136903762043081) (lf 3277083) (lf 12685025453))) (node (node (lf 7748434236364146507923) (lf 105016045559979) (lf 1603340847750348836) (lf 3252619)) (node (lf 10537361557) (lf 125908377215173) (lf 13503584176538449985582) (lf 116560715481146)) (node (lf 30239724199971) (lf 16040845519) (lf 140754602934462) (lf 30239724199971)) (node (lf 16040452267) (lf 14967070923) (lf 3506485) (lf 16040452267))) (node (node (lf 954862087519248530) (lf 4094074909) (lf 1117024664621449416) (lf 3506559)) (node (lf 14966595743) (lf 1477224663142137864) (lf 1657386792661942320) (lf 117661971955796)) (node (lf 128105521160329) (lf 14698602707) (lf 3260675) (lf 128105521160329)) (node (lf 12148170915) (lf 1826911) (lf 3178821) (lf 12148170915)))) (node (node (node (lf 11275534473) (lf 846777897163456660) (lf 140202699612375) (lf 3408215)) (node (lf 963870386419851410) (lf 140200551866551) (lf 62129722712165) (lf 125355600674856)) (node (lf 11476967587) (lf 5167996997) (lf 141303956185305) (lf 131956025983066)) (node (lf 1053944579064430763) (lf 119311441649815) (lf 3260687) (lf 1053944579064430763))) (node (node (lf 1543675923) (lf 136901614297257) (lf 193520556703776) (lf 3457381)) (node (lf 120409073885339) (lf 5033730115) (lf 16175177957) (lf 102266795671606)) (node (lf 99517413499043) (lf 6375989319) (lf 2105581) (lf 2080894)) (node (lf 8707709976289488486564) (lf 119311307448473) (lf 3227943) (lf 8707709976289488486564))) (node (node (lf 29139004497941) (lf 105015911211163) (lf 1062975421309026468) (lf 3449251)) (node (lf 12684894365) (lf 1630279) (lf 140203907735759) (lf 125356808634426)) (node (lf 100617059377319) (lf 53331750395977) (lf 17249067233) (lf 100617059377319)) (node (lf 1450033) (lf 122610245001371) (lf 3424567) (lf 1450033))) (node (node (lf 47832447000599) (lf 12685107381) (lf 1925227) (lf 102264782405656)) (node (lf 12819095703) (lf 119310502125705) (lf 141303419363561) (lf 1736788)) (node (lf 8560118009301034123400) (lf 1744981) (lf 3482023) (lf 8560118009301034123400)) (node (lf 12282388627) (lf 53332690034719) (lf 3211591) (lf 12282388627)))) (node (node (node (lf 147339658756124) (lf 170427993604118) (lf 140202699579599) (lf 3391835)) (node (lf 1261025489527685128) (lf 140200551833759) (lf 59930565189677) (lf 100067638165556)) (node (lf 15235080355) (lf 14027432139) (lf 140754200363224) (lf 1835104)) (node (lf 4094042157) (lf 972895731106496662) (lf 3277077) (lf 4094042157))) (node (node (lf 10403094675) (lf 136901614280857) (lf 15369789603) (lf 3309933)) (node (lf 120409073868947) (lf 46734412161093) (lf 15906676909) (lf 123157516910646)) (node (lf 125905692598437) (lf 14027448519) (lf 2089087) (lf 139654083887216)) (node (lf 4228243495) (lf 136903761928345) (lf 3522857) (lf 4228243495))) (node (node (lf 10182836931263069331474) (lf 846779546229620890) (lf 132506789388457) (lf 3187075)) (node (lf 1548445) (lf 1468216364308684866) (lf 1144046262788374734) (lf 136351925076026)) (node (lf 100067236438178) (lf 12396716465226540220488) (lf 17249018081) (lf 100067236438178)) (node (lf 7583703081) (lf 1794253) (lf 3195197) (lf 7583703081))) (node (node (lf 47832447049751) (lf 12685058205) (lf 130307900334283) (lf 119856968712216)) (node (lf 1318945) (lf 8560262138234951729288) (lf 9445818464106941382832) (lf 139652204838996)) (node (lf 10994736874783114616866) (lf 186922681532436) (lf 3178761) (lf 10994736874783114616866)) (node (lf 1482805) (lf 69825498701903) (lf 3424585) (lf 1482805))))) (node (node (node (node (lf 1327250) (lf 1387141674136010772) (lf 140202833862875) (lf 3375445)) (node (lf 118208171548823) (lf 4228309039) (lf 129207851638955) (lf 131951596797976)) (node (lf 88521290514584) (lf 12175328513094859710530) (lf 15168323762) (lf 131955757547606)) (node (lf 129204227498147) (lf 14295802005) (lf 3244301) (lf 129204227498147))) (node (node (lf 385055) (lf 855785096552530070) (lf 1843297) (lf 3473761)) (node (lf 7969822186296669536392) (lf 4228259873) (lf 132507057873101) (lf 119858847760436)) (node (lf 29140078370853) (lf 1712333) (lf 1040491) (lf 128658162139236)) (node (lf 11611234469) (lf 136903762043093) (lf 3522841) (lf 11611234469))) (node (node (lf 14161207443) (lf 1116994424494424216) (lf 195720318328900) (lf 3441009)) (node (lf 1286173) (lf 11953940561512800755778) (lf 62129856929839) (lf 136351656640566)) (node (lf 1026919682631073957) (lf 16040714443) (lf 140203773386943) (lf 1026919682631073957)) (node (lf 16040468655) (lf 9150593986187708924056) (lf 3391797) (lf 16040468655))) (node (node (lf 117110136316053) (lf 4094124061) (lf 136905372803241) (lf 3383707)) (node (lf 6375596055) (lf 44535120453701) (lf 62129856946257) (lf 1638472)) (node (lf 101716705222821) (lf 1080987069898670284) (lf 3195139) (lf 101716705222821)) (node (lf 131953275027628) (lf 1745101) (lf 3440961) (lf 131953275027628)))) (node (node (node (lf 145140366901257) (lf 846777897163571348) (lf 140202833862863) (lf 3490133)) (node (lf 118209782210711) (lf 8523341855) (lf 1062978719843958954) (lf 102265856147496)) (node (lf 2617548835) (lf 119860593524939) (lf 3080313) (lf 125358956118106)) (node (lf 129205167022243) (lf 188022797295638) (lf 3162383) (lf 129205167022243))) (node (node (lf 1695919) (lf 101717107974297) (lf 193520556818464) (lf 3375461)) (node (lf 10404368998033204142098) (lf 175926021586976) (lf 130307900350637) (lf 128654940913716)) (node (lf 95119098552483) (lf 5436465227) (lf 876603) (lf 1917034)) (node (lf 12684992677) (lf 119311441666201) (lf 3326235) (lf 12684992677))) (node (node (lf 1220629) (lf 105016045559963) (lf 128108474179749) (lf 3375481)) (node (lf 12684861595) (lf 116561924391109) (lf 140203907735787) (lf 117660227125306)) (node (lf 1324083581899038754) (lf 8781650092566125297862) (lf 140203706269886) (lf 1324083581899038754)) (node (lf 12819226791) (lf 14967070875) (lf 3522869) (lf 12819226791))) (node (node (lf 954862087519273109) (lf 11658617006051033448476) (lf 1117024664621449384) (lf 3539327)) (node (lf 10671579287) (lf 128106595147973) (lf 1657386792527724592) (lf 119860995244116)) (node (lf 6789194545579406164104) (lf 14430134419) (lf 3350935) (lf 6789194545579406164104)) (node (lf 12148170899) (lf 53332690034775) (lf 3227973) (lf 12148170899)))) (node (node (node (lf 13423018121) (lf 1499191) (lf 122610245099679) (lf 3424599)) (node (lf 1253401) (lf 140200551866543) (lf 62129722712141) (lf 1376296)) (node (lf 12013838499) (lf 5436448837) (lf 141303956185273) (lf 136354072559706)) (node (lf 1417261) (lf 122609976631447) (lf 3326223) (lf 1417261))) (node (node (lf 1812111379) (lf 136901614297241) (lf 15101272273) (lf 3506533)) (node (lf 102815008776339) (lf 1613893) (lf 16175177933) (lf 109963377180726)) (node (lf 125905692565667) (lf 7449731143) (lf 2105533) (lf 131957099724906)) (node (lf 1433647) (lf 136903762026649) (lf 3375401) (lf 1433647))) (node (node (lf 46731190542357) (lf 855787295844221098) (lf 1062977070777794724) (lf 3473785)) (node (lf 1319069) (lf 47833655337027) (lf 140203907735727) (lf 1523770)) (node (lf 100617059360931) (lf 62127843418185) (lf 141304358969585) (lf 100617059360931)) (node (lf 7583703087) (lf 999919527894007962) (lf 3506487) (lf 7583703087))) (node (node (lf 30238650327059) (lf 12685107373) (lf 7449976939) (lf 109961363914776)) (node (lf 14966579351) (lf 119311039013061) (lf 9445818464107210014928) (lf 128657088397396)) (node (lf 8560118009301034107016) (lf 22817710148) (lf 3514795) (lf 8560118009301034107016)) (node (lf 12550824099) (lf 53332690001999) (lf 3342663) (lf 12550824099)))) (node (node (node (lf 1417373) (lf 105015777091735) (lf 140202699579551) (lf 3318163)) (node (lf 1261025489527668744) (lf 860289795624386718) (lf 62129722662989) (lf 102266661453876)) (node (lf 12013887651) (lf 13758980293) (lf 140754200363192) (lf 128657893703776)) (node (lf 4094009381) (lf 999917878962077846) (lf 3211543) (lf 4094009381))) (node (node (lf 12013707411) (lf 136901614182553) (lf 15772442787) (lf 3342701)) (node (lf 837756402579759250) (lf 55530505183301) (lf 8855504637150434525356) (lf 125356540198966)) (node (lf 125906229469349) (lf 14966989007) (lf 1720444884026638398) (lf 139654620758136)) (node (lf 7449468967) (lf 9150593986187843240136) (lf 3162411) (lf 7449468967))) (node (node (lf 99516071190675) (lf 855786745484361882) (lf 136904835899593) (lf 3219847)) (node (lf 1302559) (lf 118211393167559) (lf 1144046262788374702) (lf 139650460008506)) (node (lf 1384489) (lf 132506252353743) (lf 17248952545) (lf 1384489)) (node (lf 11216124826914795126824) (lf 1794205) (lf 3277117) (lf 11216124826914795126824))) (node (node (lf 10256632915856673923090) (lf 851282596235411612) (lf 130307900334251) (lf 123155503644696)) (node (lf 6509830175) (lf 8560262142083443769480) (lf 9445818463007429755056) (lf 119861129461846)) (node (lf 96218878664867) (lf 14295916741) (lf 3211529) (lf 96218878664867)) (node (lf 33538661720085) (lf 69825498701855) (lf 3457353) (lf 33538661720085))))) (node (node (node (node (lf 1122313) (lf 101716973740197) (lf 123710025162959) (lf 3391829)) (node (lf 118209782161559) (lf 4228309023) (lf 1071986469458690250) (lf 136349643374616)) (node (lf 123156108132508) (lf 129206509478091) (lf 2039929) (lf 136353804124246)) (node (lf 129205167038635) (lf 972894631594852500) (lf 3260685) (lf 129205167038635))) (node (node (lf 148439304618014) (lf 828762948696850582) (lf 53332689952801) (lf 3490145)) (node (lf 7969822190145161576584) (lf 4094042145) (lf 132507057873069) (lf 123157382692916)) (node (lf 55528894308389) (lf 1679557) (lf 1040475) (lf 131956697071716)) (node (lf 12684992683) (lf 119311441764505) (lf 3162395) (lf 12684992683))) (node (node (lf 12013756563) (lf 1531963) (lf 195720318328868) (lf 3457393)) (node (lf 2214830101) (lf 117111747322053) (lf 69826572574799) (lf 139650191573046)) (node (lf 1368103) (lf 14966972615) (lf 140754603065566) (lf 1368103)) (node (lf 11745452199) (lf 1794139) (lf 3424565) (lf 11745452199))) (node (node (lf 810733705035423890) (lf 33539064504349) (lf 132506789159081) (lf 3441023)) (node (lf 10805829783) (lf 1477224663142154308) (lf 1657386792662171728) (lf 128656283091016)) (node (lf 128105521160357) (lf 14430150867) (lf 3219847) (lf 128105521160357)) (node (lf 12282405043) (lf 1745053) (lf 3522881) (lf 12282405043)))) (node (node (node (lf 145140367032329) (lf 828761849185206420) (lf 140202833862815) (lf 3539285)) (node (lf 819742003801809042) (lf 105015911309487) (lf 1071985919098699946) (lf 116559507521576)) (node (lf 2885984291) (lf 128656686547147) (lf 3080313) (lf 1785946)) (node (lf 837765199746654370) (lf 188022327394326) (lf 3211535) (lf 837765199746654370))) (node (node (lf 13825851550) (lf 136901614297269) (lf 1585320401457250336) (lf 3391845)) (node (lf 120407194837147) (lf 175925887369248) (lf 15906726093) (lf 131953475846196)) (node (lf 99517145063587) (lf 5436465223) (lf 745531) (lf 1966192)) (node (lf 15906218149) (lf 136903762043033) (lf 3227941) (lf 15906218149))) (node (node (lf 29138736029715) (lf 103916399583387) (lf 1062977070778040516) (lf 3408249)) (node (lf 1286299) (lf 125358017413317) (lf 132507192090831) (lf 119859250413626)) (node (lf 96218610196643) (lf 1712209) (lf 17249067257) (lf 96218610196643)) (node (lf 16040452263) (lf 14698569931) (lf 3359031) (lf 16040452263))) (node (node (lf 1237015) (lf 103916399665325) (lf 1080992018976014504) (lf 98966247473176)) (node (lf 12819095707) (lf 128107132035271) (lf 132507192107241) (lf 123159530176596)) (node (lf 8560118009301034123428) (lf 14698569875) (lf 3416479) (lf 8560118009301034123428)) (node (lf 12550856883) (lf 53332690034767) (lf 3342661) (lf 12550856883)))) (node (node (node (lf 13423149193) (lf 170428463505446) (lf 140202699612367) (lf 3490135)) (node (lf 18143619768341) (lf 140200551866527) (lf 62129722712109) (lf 128654135607336)) (node (lf 15235063971) (lf 7315529805) (lf 141303956054201) (lf 139652607492186)) (node (lf 3288703019) (lf 999917878962176198) (lf 3178773) (lf 3288703019))) (node (node (lf 1812127763) (lf 101716973658265) (lf 9445746397715736690848) (lf 3539301)) (node (lf 120407194820755) (lf 46734412128323) (lf 16175177901) (lf 116560447045686)) (node (lf 125906229436579) (lf 7449862223) (lf 1941693) (lf 136355146301546)) (node (lf 3288719403) (lf 136904298930377) (lf 3424553) (lf 3288719403))) (node (node (lf 46732801155093) (lf 855787295844221082) (lf 136905372803301) (lf 3506553)) (node (lf 12684861589) (lf 47834058006599) (lf 140203773485263) (lf 128655343566906)) (node (lf 95668787273890) (lf 62128917192781) (lf 141304358969569) (lf 95668787273890)) (node (lf 3288703017) (lf 1843419) (lf 3522871) (lf 3288703017))) (node (node (lf 47830836371475) (lf 12685107357) (lf 13355938164705535279146) (lf 116558433779736)) (node (lf 14966841503) (lf 7969930299079227113608) (lf 9445818464107210014896) (lf 131955623329876)) (node (lf 1400875) (lf 22817710100) (lf 3547567) (lf 1400875)) (node (lf 12550824083) (lf 69825498701911) (lf 3375433) (lf 12550824083)))) (node (node (node (lf 1679517) (lf 105015642841239) (lf 8265145767599913156766) (lf 3375457)) (node (lf 6789122479188201341064) (lf 1144019321196298414) (lf 62129722662957) (lf 109963242962996)) (node (lf 8338730055520019054755) (lf 1679563) (lf 140754200232120) (lf 131956428636256)) (node (lf 7315234853) (lf 999917328870719638) (lf 3326231) (lf 7315234853))) (node (node (lf 14161191059) (lf 833265998702641304) (lf 128658163130530) (lf 3285391)) (node (lf 981871590655615122) (lf 55531042054213) (lf 1957999) (lf 1490998)) (node (lf 125906229502117) (lf 16040730831) (lf 141304358887647) (lf 125906229502117)) (node (lf 7449600047) (lf 8265118743802991411352) (lf 3244331) (lf 7449600047))) (node (node (lf 117108257235091) (lf 1548349) (lf 136904835899561) (lf 3277179)) (node (lf 2214846491) (lf 13826064583) (lf 1080995317913600174) (lf 116561655005256)) (node (lf 1333091880732508196) (lf 132505178579145) (lf 1157564758855909600) (lf 1333091880732508196)) (node (lf 97318524526761) (lf 1843413) (lf 3350935) (lf 97318524526761))) (node (node (lf 10256777031044749778962) (lf 1564735) (lf 131407411962059) (lf 125354526933016)) (node (lf 2214830105) (lf 8560262142083443753096) (lf 1859795) (lf 123159664394326)) (node (lf 102816082665643) (lf 14295916693) (lf 3227913) (lf 102816082665643)) (node (lf 169328817643556) (lf 69825364451415) (lf 3162443) (lf 169328817643556))))))
set_option maxRecDepth 524288 in
private def p2113616 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14dc25a83e901b20844439c12110c20afc373852d0d9121ae2aa841d01e61fcc3df886690d31fcc2aa841306d6152c2a387d309aa00bc077864987aa0f6c18746338fe615543df863308260dac2a5854709aa00bc07988668c671fcc2aa87b30c9218cc3f987891106179c25988728c931fcc2aa84a3099a179c2a4887704961fb424546338fe6155432483a510d218ca324c7f30aaa192424885e710d2220a324c7f30aaa1924434c86b09aa0a542a446498aaa1efc32447f388361e0a324c6490d231b2c29786ec8c931fcc15f88630dc118ce2aa87bf1106179c25984a30922146c23284ef0a8e104c3f888750d2221a409384470c6619243058261110b1b2c3b986c890eb1b4c13088748f7f0eac3df488390ee135426984cd0aaa220c209836b07b6152c408c02f01de2042441c0db0aaa21dc26984d511060084017841d0a9603a407982ef0f2a0fa2441c0db03f609f2440c127057e218243fc45708a921ee29587248f571eac1ba48778aaa151c2a484090836107443b851d0a360ebc1d5887b04660a740e1887d89ee13ec25a836090f707ec43c823e90ef15542a4854708361074204841308ae118c232886f10ee21e614c802e90ef097c14e81c309f21244251887590d221ce392852b0e1921a6434869090e3209437246918d2214ac34b486f864a0d82435c02f0f1221aa436c29b10d710742a54869824e1724415486785be0e7a432c52d0da9163632d858c90c714ac37345c98b9207fa430c3750f5e112242fc49f088d217608182aa90b7076c2764859879e1412304c6530c1118c6329863090af12141ea45fb8ca617ea2ebc5e90bad2156242825c90a70dac282485183ce1412427c1ef0a09213602082568c8f1924323484b86b20b9a424c1e90a09211e1b38396908b0afc306c60d06e91f86039881d05121f8410c437180060dc22c8c591004d210e1ac8841820610ca313c6290c4d20fe05d8810907b124c223483b80de086241cc1e904ad20de11a80a68f2310f43c84835892214e2417c04d105d20ce13f84e9106312fc2a4482f856a0e1a416c6510a0920ae093844690530ebc3ec4571904e15c4284482786b210a22e9c6530ba5209609381ff0b921e5a411c087014d1f8630b86290ba91946001843e8c0f1f84303461f809a1fda308c1030a1a10b42b8c5710ca115e60398103071a18442bc861f085915be02b83770c0e15bc31081030859208602b881f86ee1eae3d58200903b01cc1c6481b83b613a240cc359102f0fb4214481585a60be23fbc7f70a11204e11c851c8eff14443bf844690230c3c1ea45e78aa214e22bbc5770bcd203e1398210901b0d64273480b86b213b2332c0730b9f0a0410c45b185720dd224cc499058211122d0c5cf0cca168207fc4930889014e07f80530131159600085b10cba1592404c1010b07160c0134807833a06641574805850e01ec10c480381fa0a1c156480180ae0de23ffc1030ffb098415547fb84c207fa2b1c4930ac516062c0801a8ff3015c1bb4563857e11122b0c5630ac11fde32b857506ed1fd602b82008fe711143d7837488230dac20845ff8cb617fa168c31d05a11fc629c83e70f811fbe021808e8fdb0c7c18647eb86521fa61f180228fcf0c9c16647e5864e0b423f1c4bb0edd1f862b7862108591f7e0a882268bfb19242fe47dd87da10b23edc1ad00451f6611d851e8faf08ec28e47d5875e14823e9c4cd0f19185632986148fa3199430845db8cba176a2cac4390a0915b6013856d0b291f3e28084888f8b1f141bd47cd8c0e198c31047cb817609722ddc5770b7516de32985b68f8312d43e047c983de0a4c12b47b38a921ecc2a547c7839a00ba3e2c609086615c62b886228f8708bc28f45e38bc6171633185c48c5f198c31747c1896e008a2dac7450b69168e31485a28f7f118c28d45e18b9e19942f045a78cb6169a3dec5e50ae2194428547bb88d21e9a2dcc27304ad15ce2b985b88823104418583d48f7312ec01142ef8752155c2048437073a0cec28d82ef05bd1ede20a839e8f6b1df40ff45cd8aee17323d9c41d0f631354017460d8c0e15bc327850c8aeb15d430647af8c66192430547ad84061eae30686290b951ea633186068f4f08e429045c98eee17223d2c4490f471dfc28747a18ca2194c322479f88260e7a2d9c64b0b651e7625485388f370d9c1d1839a8efb143c3be85c48f330c9c0114797857e11221dcc5570772147a3cac367074a0e623c9c3490f1d1e460c6848e8f1f0744017478d8aaa151a3c5c17f04b11e2614b8295005d1e1e05d80048f0b10ec282478389a61e062a885468eff18bc3bec6630c9d1dee1b485048ef30afc22286330ae6182c3b947778ae618ca3bac07304311dce15f83748ee301cc02b838d06ee181630286108edf0f6c1ee80228edb106420b802e8ed715bc2e282008ed315bc30383768ecf01441bb46058af218123a4c00102521d223b2c36f00091d8e13b84ae8ec309dc13a80228ebf096c3aec1f50eb707dc002475987ba12ba3abc489091e06c419080228eab033c05f4753863e008a3a8c54f0a951d3e26c858f89ae00ba2c1c58f0acf006c2b385828ac31584000474d887a00123a5c0010e93006c2b0865b0b011d1e28782170c9a1d1633285ce8e87153c2a344af896212bc01147418b1e009a39fc36d0009) (q (ReplayFast.packedGroup 6 0x4a4102496187da0e2a200c07108020e324afc27f0a9525760468228927b055c0e7893c92b709a44acc1d50cc1255e2a8854a92ab0fb41c649538616133c243495189ae105c2a6494f8a9a13cc2a5494d852615324a5c1cd02ad252608180570131251e0e7815691cb04340ff456588722392092c26902490b6616c85650299251613481ff1287066415448e3874e238a4a0c18b04b924fe484800a927b071c24448bf83160a5412e47fd84d622fa2eec2810ff9172e02b85ca860715a42ee42b385660c0a49dc07b071924e61cf83a305bd230e14188c2926f0c541ba493581920aac0638376819303241bb4933875a0e62498c0fd085924be094826903fd24b60c584889257049c3bf45cb824e172c1014929875e23ee11e851e85ff0afc451882685f70bec47d82fe924f1d9c094812300b2249616082b90e95248e077829c895b04a422344ab895a12ac011492180ca083248fc27904f6008a3ccc53904f209ec3cc47db8a72114406d87da923b14ac39c47ab80ae1eaa48dc0cf04b5246610c876b8ed6174248bc257034e097248ac4e70f431e8428548899072096c0e488889227206c321c62f0c850a1e10c81bb050e1632488c29304a91d260918748843703b404741bb843206ec10d490f87360d1e1a382de921b0d2416f483d8b161862176c2ed059d1ee6093883c897312e43dc444b85821274225490b82060ab2484c57f0ad5241e05483d486330d5c18c84e69197048446542d585aa0e2a482c1010859240e2968738920314a429783d90e2d17a61dd85e891ff1144229845d059920de04383af106d23f6130889c91f70cec1b248f988a623de0a0848c91eb01641bb48f386ae10a2478c36f03e61412477c355092a139a476c1f111d710f428248e9819600ec03348e786820b7a472c4a908a5238e1b3838691c31df41004037806e0e3246fc335071523763f185388b97172c2ba877291b710e422842b78b1a164402482b70b012366294873291af0ad430648d584c22322469c2810d8d06f61d78896837307c40f9800482bf06e40de815e919f143432787a9119d23462c6858105820dea467c58d0b22160415b8049119b01443fb42b7856e0dd2465c2b508a5232602b885d118f178c10048c5887a061424448c384c2230607e82aa84cf099c45fc059040122f61ec86fa917710e425684529173002417548b7893a0d5c27348b5824e1ed2225c12708951eb602b87ad0ff122ce250801b0c7922c61d2851a915f049c417c62f0b8a11244178202915b0d9c1d388ab810e0e621a9c353085122a60438224824b04940ff45eb8be217aa452c8a51025229e0ed84ea914b12ec21c8539034e122424683450fd9228e3e68374914310e42548539089e0c9c44fc0db07d122760ed82a89137125c2b348998a02089244bc2350a3d225611a851c912714a4297871691230b041ba477b8d4a0fb4351460184c2180237ec5290a4e1b3a1ffc77b0dfa1c2c1ff86fe8dfb0fc41fb86fc8ef71c8438483ed0e2d1d5e0c0848a8cc706343ab466186ae0d442c1465f8396073c08f44a5831a1294244465d8696108401484e08cb710f40f585048c9703d4048463f83d6141408b820a8c5303641c3461b83da1dea0a0c1130281185e107820d035a050a300c12703fd17a622e85208bbf121c0d4848e828306940a041c1842e178415441a38382068a00dc5df0035167e2ef859e8b5b177c2d640278c7e009a2b4c63f0ad1000631f80008093192c02445af8c9616ba2ccc64b0b3115fe325857e8bb3197430045bd8cb616f22d2c6630c35164e33185d88b1717a42d245878c52185a298c65f0a6116163308530804f164c013401b8b16006a2b5c585003515a62c3801a800315ac00040498ad20002023c047009120fe1b7883e8a4708f429145b983d216e2447c31d061d079622f85208347068c0f246538616121a27dc34b067a13ea27bc4f7067e13f231cc36b072d171e32985c6894f198c31c44a5894a129c011488d895e14e2445c18704a916362c68026911306a40c848878812152a30ec1bf037a085a2c4c01b0c3a16223e7c7cf04a917b632585ec9107062c12a452388d20eec291487780e619da43ac18d04a921ce0f4825490df11a4290484d83ee2132435c4130a9921a622f851c905b149c376475784ba095406687568093012441645f18cb617c225ec01f003a12f2150c0f301ee1e5214fc2a100520a7a409c3e707ca008a3f4c3e10fd11fce1f886108fa70fd4218832f07151efe00f802104f91ece2aa851a81af083c10580d700d118ce140821682b3119440941318fe615543d98131038613542aa854708121fcc3df887d10de13e4248878910d218cc0ac86ab0dca1f0413d87f10ef21bca277c6c10a561ae2177c52f0e21056622b870d0a5e1b4a098c7f30aaa1efc017841d053603a407982ef10de21ac16f839d075e056409884570e4504c62aa86330262147411f887709661c8a098c4ff08ca147411c86a90e7e12cc098845082b31fcc017841d0aaa1f4c3c4863302b2119428e82390d5a14b434e41598fe600bc20e80f30aaa1efc43582df073a0ebc3ca80e905de0a6c3c486f30aaa1efc43487f3005e10742a387d302b2140c27f886f10ea13bc2f380db07d2008439f819310e6047a43ac5550a3a08fc43a88778bce13f413c81e290eb) (ReplayFast.packedGroup 6 0x124c7c98f0d2905562818155045129c614086b694df076c3494a6d8d8e207434449c193821a8a30bc2430c2d29ae296868294d3121c0e5848c94cf14a43694a658a521b523abc4d90ead298e096811e830313640c0848894c302dc0024a5f8272082a52ec5290db5296e1cd8a59807200120c4c43d0312122252bc43d030a123252ac0ed016e08a408c800494a70e6c282808b0e99130639784c10e5929460e481c30365293e0c3848c911f0a8c07b888e949b140421e804a8c73104c31c4a3183d228c250fca1f030e1224246830b09c1292e2af88dc94931dbc13a88dc948f236436a4a45879615142434a43853600ba4edc5050cb6276a520c7210df61ac42b78688947f0844105822d00d128f606c80db0421083e115820e947707442a34a398c1a1bca51bc1b90a09012e0258004937326e41ea4a3587b21f92519c0a1047d223e01580ef111e0f5205ec0cf01de02f2518c271042128be0e8875713a10c761cf8397075e086a166c31d059928b651383989457236436e4a29805a0a72107c1e7041d26fe4df869c944f022c0024a25846e0832481c9030a52149436b490392061b7250ec03b1439288e14b802e9443142c32c85771429287e0e881c90911287606580bc943710ec0f8850494331a5436a88fd0d55285e36d87378a5a1cda052c0a5014e03440354a158e361b5435587ff0d01284e36c86af0e3e23543424a118a4a1cda097c239025d283e292872c941b14943924a0b8416084411b806886470bd419182cc939309c44e4409381da01040494347868e0e62504c279096e14e2407c1e9101d281e014802b09bd28160ed87a0842704e4109493f8202040c49f48e380ca238a3d0c7a1101527fe20e89fe9227154425a47b98f72124c4894a0184fe23f436a496789aa259a4e3c3a3138d054e0a9822880cf0e1c314806693f727ec20e8a00940723543404a0193f627fe20d802e92bb0a6c4ae49fd8462005c05041d7833a075c0b049fb81160db41cf47bd8f7a242a4cdc1ed03d600123ecc537041a018c3e047d78fae266c3ec49f98552178c0ff49f7846a08cc0094847874a211a445c27511151fc623483b104661482367c52d0a561b3a25ac7f1096a27ca4fac25f04c21f2436a49f38a7227c61f2891e91470afc45188168327069c0c9490b83b6242a097c12f041512d625a891e8313062401749ef835214e23bec77d0ff527b6281813304f208424f5c25b01de02fa4f4c4df0a990df627f837d08a5279e2a889438fe20a1e13a881280eb01d4143419d833a250a4f2c0bf004603bc13a818304a91d5612d825501de1d524f1c129088e06840ff48238462208a4f0c4a30915277e48f853913bb06bc10849d7824a159a4eac54909ba08a24e6c2890e750d8e21b832506c51fce20488870a8e0a5c3c98397073a0db40474777895e1222394c397073e0eb40474715868a1c1e1b583d50f3e1b1606789b88d0f0a5412a81cb0a99143e144853c88f3273c4eb8491095214dc25784b1019e03641f189d503d2273441c825b0e36084423c81c9031a04840a187e1045608dc28786870efe1c54293873c8d0f1ca4386872b0fe619fa287c27f0e3612a42488297005e151c4d983eb0a1e111c39486110cfd143e3bb86550c5a1d1428786c50e0e1dd434349db83da00124eac9d50da9276624684870396063a4ebc9d50a7209cc36a49d1890e274424549d5939e274e297870e93a310f40e4818e939f0f6c1ee891f11192736139888d01b208324e5c341061926e607689b8939302cc12d49c785ba0e5a43cc52b0d590d5629686ac85cf0a6c43c42bd86aa0af417349c589a6151a4e1c60906e92706039866e937f1b4c093868c937b03cc14e49bb87aa033c05e49b9808202f24dbc6e510970afc425431b86720c6c1b24109820e04240688011014926d6119825d0232055a4d7c299135d26ce20d89b189ae151a4d7c4d90a9126b60e884de8b4301cc02b81030eea168404c476b8ed61dd226ec1cf005d126e24d84ac89b7136c01684dc930b10f44c2491183de24424b6c11312d9086e020821a92cb01044b245e9846a17a24d5c1210f6926a609089a2934f022c4b440d7800604dc06b49a583ea1412404c0fd1011002600481609347097c3da49a183ce021c1168226931b079c06b898d000625a24cfc6090ff1267611e852093370eec23749998226050a181c30304d9265e03282108f3f0dac3cf45858b1216122b6c1510445132e2b684ca932b124c3bf497583de214a46fc1d512e90cde19b88de932704dc108499185620e3a419c8330551263e0ed82ae931b083c01c80d682c708a40b18224931702ec12d464386b20afc273864308892626232898784661472439c27310e525a64b48226930b0634246464183d2082c138c26f04e2008a2b6c56d0c81260e21d845293030ca406d802292ff09d429c497d8c6211224bdc43b000925e607a808e92ef016448287cd06ed192e022864a8e930d5c3a4497583b2160a4b9c2b1071525c606d80cf04b1249e49383768f471e8c07f496f863a0c324b6c1a5031d1f8610682110472050a201c3f70fc10a36201828d0a791d261fb842886670b0415c874881c70e3c199838c80e301c41c680e30131080e093820292d701cc04c43b7876e146a4b4c94b0449259e2a8854892cb03b4048496384d2))) (q (ReplayFast.packedGroup 6 0x171432c85770b26058c355412b825a15041ee812b146d058e49582610ff6074c09081b302ee120c48382488257140423f89b902c5022e0b5808a806b142432785c504ca1aac28486590aee06744708035015a16a42d7812b0de6284451c416b89fe1dbc1e785de8117142409683d907a611ac04581b703ba273c096876f07b614cc29a8139146a2314160802b06ca0b8400281ed0422082c02e816b05ed0b0609c854d14a20a720eec9cf05e221ac32d89bd000a07b4020885307aa11ec3b78535027229420dbc12d07b20772087c2611256043c0db824882f70b0434d828102f50b0632785c502f61fec53882810ffa183419986bc83bb193c2e283c70a7611cc29885470a9a09fc3d8829d01ba1dbc29988590a6a0014018817b8c9e171413281210d5619642bb81950c9e164c3d4892b04c2074c15588e10366031c0bb8249015a16ac2b4872311221bca087c2650d56067449582610556238412480c7021e05ec2e085bf0b7a16242d785c30256077424e844505821bca3d8c76f0a6614d4528812104cb1fec355408b825a0f641e9846b0a8e153404582650e6f1dbc29a8599827229d2132c64f08e614ec1e385310a9a09fc2a3876f0a6621640ca82e70c9e164c195830b000a0f542458031015205dc124821f0cb215dc32787a904c2099435486a70d421a8c44883770ad6159c2cc805b0206184415683f903aa1d0210fc2610d5d022e178808b043e001421e88528a6317143d4862f0da61b2c34e85311122278c3fe8568812308b4048471587aa295c530465389ae194a36dc3490e2918e609d88ba88b30b7431c44058616177a1e9c3d308b204b436d84170832101425985510bce1dbc1ed81ab06c21ec427c46db87a6116451a812d09660f5c2a886010bce1e0c3b783db035606b41b0845309f213fc26a8811129d1ab618f83d487a704b423383d28a8b1dbc25b897e87a70f4c09686db0a8a1ab44b3876c8d5b180439b454587a604b436d86ad0eda151439b81c983920f2c4f046ad825a285c300c55114b90f4e09683d308cf1dbc25b82750bcd0f4e517888507a61dbc50484670a12193c2e286d50a5a1ab434b86010e492a86432872c910b0f64284864f0f520f4c442852d0e4a1bd43b986e6910b22143694a4b86d6104c52589c5129e1354533802e953f0a642a44a67882603cc0778a6707a925ae081896a94cf0bc454a43d389460f4a331c2950cc6001252ec4cd0a8d28be2a8812c90af13fc05d885713150f4e1e9876e90b310f42448487023a21621e9c12d099a0f4c2a889c50a8e152420c83cb145e00ba1e9c12d099a061c244848b06161e241e9894e9497104c2a343c18102001217bc3c105ed04b60968732942301441994a0d8eb220aa4e4c447066611124ccc50b0c9e1ea4317877f088a1d9c199492d830e262a415c3db0ec214e2096c12d141d17260d681ab02d9143e1fb850e83bf1aac3be86d4825b1dbc096827514c904b609683d70abe0f7444641a38962068c0ef8777091a0c261a284e081a7063408f40d181a2034c10641178286045c0898308825b04b439944498b9211223d7c1c904ad116e3d7882a83c305fc12a412d825a078450842058ca207dc28241e188b60814233812d07b21424506864f0f52078429287730de9078629286e6825b08140f0812c8f6b09d40c38a4f0a02096a0f0c20508b624b41ec84670f6904b63b78a5d03c2128c13a812c925b24b4533492b84c20aa23dac5090c9e1ea43da852911091ed6251876f04ea0784096456d83e215b2096c187131604b4002460384de04e40f4820a825b04b40c281b28613180c184848c8c0707a44e4802286b710a42b3832f0c060d6a102c2050e61105620a818b005d198e21e81f50cc50d6e3a0835b085f03f4217420587b20812279c00d02c10816507847308b6138c34a87230de60f6c284864f0f52171429488910daa13cc355812712561ed40d0820492a7233419944f3923e07a423c876f09e6061c4f083d104b524b6251876f030e09d44c58005087a07d443a8953125a096c077802e9183159c18188c10e8118ee0d28998840b128431d858900b209ac10247e387b6247a22dca350fc612a421c845308b6292a3f1c7e312052a2e54b820a8fc71f8c545445b946a12cc22d8a9f08722a5c2294a9f89662a2c481445b89662a2c51a8903096610e4229845b11ba06b43b742f1873e0bc41cc49c5882e2712545ca35153210e42298a971492116c3b78439143e2a2a22dc43908b613cc0a0848894970f5c3b781ad14952a76148828f005d2a6e29287029533283c399498b83ee262a54bc13f0edd24b6268892c952b239c1cf48399072096c0e4819081cf00ac073836295271bbc1ac86de9517293c1e88a8b0eb6245a548c68f0dea1bc43dc86a0951f1a7c2b786748f1709d43c54a3f83ce28fa546c1870edd2a2e0fa818304b9215635686f50e3a2524341433d867a0d2c27c43d38a020f4c42a487583ea21d2543c1f5150d2a2614486c0939b27343614a87831a097253fc985000928d651a83d914fe11743f34a858e461a5430086aa95070a0435f4861824e2182540c211041608ec0344a7f856a1cc41ec8a3894fb14b437a4a7b85be0e7253cc36f02a929de020800491a7234c36e47b786d61eda53ac1e70456082a539c701103a1a020aac02f02aa) (q (ReplayFast.packedGroup 6 0x106420b802f0daa0984379871b07d61a5c2a7872f025214b439684d9095210e4522854882531b5429b868112ee153c017826103f61c8c296872d135e136435f854905020b043e381c30a3208f429186e506b20afc2248121024604a40b6800705d617e42fb87a90fa2224416a874a8d2f1bcc34b827f05321afc2d0868102c60774331872310e21a52359c7f90d111a5e2aa84d50a911a3611e88688ce711a44c341638ab2115c0b1851a83bb156423281dc8cc7118c1dd87b28c971d9c4e444ad893e12b231cc0030c7107ce00181f28bbf06e42ef464389621ed231fc3d9114915762ae8a090fd118e64f280c283e707cc4d3460b83d220e22f1c7651459177e0778a548bab00844ef45d183d222222e5c1d11485172627f8a4c814727f405145bf88261c1a2c3c8a5114113de26c8662825f07ac09744a586ce271a189c43d09490a0e21d828285670c4c1594395872a192a0d8c1b11301067e18c82c4833306640cf8807084e13b224ec4a911b5120e035873088f70fe449843d38206015c15f87c4871f10e4254844f093a1142035c06b148d0d8621c84a9152e11421aac7230de61c6c397872d043e1b9219fca730d7d0c8e1d58a2c843f124c32141638ab22374259876f035a06ac43f832309f9027e27e84f706c101ae01a854f0a3a058c03589cf045e0f4a035c54f00d6120c2a7854b0e8601ac14d8793006a14744fb8233112a146c0b1809f04fe0f5c4d683bf067e0be415a87e511ba097c10f83550d961b4434e88c90ce50d562a7854b04fe29f41aa86a70cde1a2c48589c30bc90d563d58a6a80d700d42a7851b02c6027c28e87430a96074413f835509ae0a741ed83dd0ede0f5c1b2888d095e097c0d3847b08fe1f6c035823d0e5e146436a406b877e0e3c03586cb0d3a161c359438f80d616fc2e585870d4e0e3c33745878b0e1a022dfc5bf0d6d01ae03586a28b7f1bbc37586a10cee1ffc2f0877486ab153c1e981638e86153c2a581d1138a290c1eb85310c0204c401a854f0a3614743a1854b03a209fc14e80ef0b7e13fc2e48163047a0eec1aa86d48b930f6c25987da86ab1bcc1aa82610a5a1c9437388250d2d058e0b186cb0da21b3434e86730b421aca0b1c5cb0b9208640b185d48b971adc34d86bb11aa19c22e4c5c3138229ac13088d50b0e1bfa2e1c8770dd516fe4e286010c91027e2a382f10a9626cc26c809e8b1f151c2a589c509aa027a2c3c0570ed50e3e08180730cca17442ea87a90b46161c1ba809b071e0ad400388148a6f0984410449d859a0c3e534896d0919077611e851c832719842194151822a114205ec6ab0d2a1a042e586e4813f0dac1d5802f01de03cc54a83d480d300ec0658068808f0ca419284fc806b0f641eb8035008e115c523854f11ba170422f8a350a9609fc3a1876f0a6e06b445d898308a626b41e987650a020d140c98969046a1aac36a85bf0de501ae36686eb0dfe235433c404787ae170c01a8a470e86153c2a581d104fe01ac2348465061e011c1e9829d137a03a41ee888d04be1aac39786f30e461afc38d87010dca168440f82bf06b21a040268375047a027c30580070bfa0baa023c0350a9e152c14d84650e8607441ed876f03ba26b40238345017a0f5427f850302a21d920eec1d10b1d01ae01a8a470a9e170c03581dd0e5e152c1e9827f07ba223412f86ab0b921a344df849c8b931cbc28cca190bc62a1223dc71509fe123210fc6d90d5e087c23d41dd948e00d42a7854b0e86170c24183db008e02f40ee89f50d55077601a8a470e8612fc2a785c300d611bc2c484830a9609fc28c8a910d561c6c4648680808f011c0ee451994261bda035c5c3006a291c3a1854f0a96074423181310c021e0c00b83db07ba0b9c14e89bd01d203bc0ee806b013e1464519409f8a3e027c1df41dd86de07741ea45c3948e00d42a78531139e0f6c2e1891f0b9229d41e945c9806a291c2a78531139e170c3eb83d3045e26322e1c3db0ede247c0d785388b831f8c46e45bf94061c6a2d7c2bf0b530d6402b81030f8916261dd88968ad31ac437488810d3114c62ac8a090edd12760ed89f88907152c2a389af0536163a187c36b061e00d223dc6f710421a12235c1eb0c7e141408d85c887a7152c2a3812b1359035e0f580d6861f0bdc289854b05e2151c53389b30f1d0bde1b58399072e239c0c942f18a8e152c36d89ac83271b141ea415182a2298c0c989ee80b3016450842c180f2014448c4035806a1cc2141c4bb026a114a132c8550a5a083e36886cb0d3a252433941dd868a0c3a0dbc71d02061a0a0bdc13d041d017602e800482d71e1400241638b4614b442a4035806a2a82096c52d0e5904ae0158a28821f0a642a6403587a600d42368439095228d42298121152e077a01ac035146a18e43b7403587ae00d406ec36f0ede0f3c258808b94ae001201ac08b0ede12c401a812d09ae136401789db08fe1c5201ac3dd07b204b404584d909ae0574239853b078e04ac446850904be193c0b1853108e60f1c01780dd0d56142432785c50f521fec0b5803514e20a0430689270d7900d647085090cb215dc32785930b8a18bc155810f018e00d20b5c1230e45058e173854a825714d43b784b107b204b404584730a760f1c284864f0f5214c4095816314e20a04141869b0ece05ea0b1c5090c9e) (ReplayFast.packedGroup 6 0x66424f877e8797076c27941c98eda0f340e483ca882712a4224849c87970f3425383cb0b1e1cbc209870107b2104c1e684f702521b5438d85090cae189c1f589050c9a1f441c6864f0cb215dc3a285c5036a1afc140821700f201ec16c85850d550b66130894511fa239416c88ce8b1f0f641f58413079a13dc09485090c9a1f441c5870087970f2c4d741c989b207222c2c3cb139d130e37c86cb0de21a843478261116910c6330885a86a72414372835305ae10c424b8582894f0f64379443186b20b5c40586ad08610d6e0f7835b0a0911de49b842886b725ec31682288567142432b86270c9a1f4432787a90c5e06d409186f70e3e1cd435787270b1e23d4448849b06b5048e35582470a12193c3d4862f0a76048c37a872502f323d425688910b09048e37987230e0201de4ca81230a12193c31784930932126c07f82470c9a1f4425387a907160e3402c88f50666160403b85bd0bfe23440bc84c305650f361e68aa0888b2a4c37b42b388ee0acc22243cd852a1dbc1e6878a8a5b14b4377433186620f5237fc2970a9919260d889dc86630d0432441e1852a0782159c33105650be6236801305f11b9e09f88ba816f02dc1ea443b845a089209ac43b026a1142366c2950a991b16372871b0d6715c439746ad81fa237a34bc493122909be0f48a3104de069412d467992ca08a20fcc0d5020d054621c80af016e12ac0a881f88cdb017c1c3466b87621eea328c3b511f5180e11c86028c972a1436a44178762105a31bc55b0a35034606881068c6b0a8c1bc462d838e07da2fcc63b04b5163e1c5870486f30de412e45698d661bea1dcc0bb077115560c1825a87731ab441f431d913a1a62145c10b01f1045e1ed87610ede0f742578187022d094611d83b882d70f5405d825102d507de0fb87ca82c71bec2b4872a817b0f5c005406b817a1c8a005c00b02c6104c03585551496163c28d406b8016058c209806b0826153c3a18a0d0a960a2c14989ad0f260d1418e45c186d616544a88251082116ee1d5886e8afb10ec4d245758f5e096a0e2c4fd09ea07140f1431d86d60c741ea456383ea23aa29ec55913110dbe1b583970732239c1b74531847a1f520b1c163148d14b638c871f0dc6158c38e450f81b201b2272c23310d1136e34087f90d55058e0b18a9889931af436084930d85131e1ee876f0fce12e4217c13b08a910661448218882b1a6c35d89490ce104be097852515110f461ee876f097204ec228436f84360f5212cc0870fbd058e0058163141a14043a680bb0a6a104412d841510ad08be1d5841682c70dac3ae8504822f0964527400b822e141c094800b03d209cc00183dd0ede04cc5404117822e058c21f822e825f130429e4117801614c400581170a9e273a08bc5070252002c08b843d04e61dbc4968004822f058c2838129001608bc0c6800303d209cc439812f04b602cc2578a81143e045a117c5070252002c0f487650a09087e09c876e82ff23c400241638a0e04a400581e90b8209cc10f8163045e14cc1ed83dd0ede2a5c540864106de02ec4c585150b7205fc4478454845f09cc0f4822f1515058e21c83608017141c094800b043e1064384800b0a0e04a40b18a9b087212a452485350ede061c5278a1f04b30f4412c44198016141c09486f30d56087c28381290e66106425f8163098210e42548a8d0911106638d873302c61cbc21786bf083207bc26d84390952165447883cf14fd10be1fb89770a1e0a24333866b0cda18242e385d30c2a189c2bb8805042e08641c58749128a01e42b5842f029601241588374885f198421444198d7e07bc507843909521654244818d0ec90de648b819085d709ac33042d5850a0754156428d86b2237c275428b88320a5c2a5421f8a9e2922005c6ab00161c8a101c8df0aee0ab2005c00b0e0101c62b7867880171bcc10f852d0e361ccc1fb897700161a540ed80710406188c322828b0e92202c26484c70519080e15f812712f901c634a81db024e1ccc1fb897704061794311874905161324263828d088e18b431a86370fa215d42d185bb0b9a058416a800d00ae01c44b188d085ab15ec2be858d0ace03f4134898e851b127c272842f0b050a2e333864503b60fdc146853d09d6206c145849f0cc1080e0ed81270c6216dc2e3844b0406058402b800d13ae15f2005c71b0e660fdc4bb815d0bf20d6400586230c8a199c3a4843101fa0b5426484c70b06076424f880a85ab14f415284ea80170afc31886090bf61854400837905d60b54028800b0af6158409187968bf31c6c39983f70dca15142b786808bef252441e838c8a5b14b4397421f8e461aac28381290a9e20ac3ac84910a5a087a2d0c65111e1087e38d87010de6153c2fb85e50c461914397872d043e1a540ed87b910b620cc26284c306ae09a4135847b0b05087e2a785a10dca087c2fc88268b4319cc29186bf0d0216842bc45f987d612fc3a145a18b420fac4af45f78c62182447a864a89ef13dc0fb80bb117d15161dd84691339094e129848a8a5b141c09485590a8914660f78225136a08a2241c05903fd0d862548a9706c2112651a845287970f2c3b785330ead04a60948730825b0d3c219412982521b5446c86d50d56153c4e7812c825304a439841c98392259a094c3d70251105e234851a8253120c36a88d90e02)))) (q (q (ReplayFast.packedGroup 6 0x1e637786a10ffe19da000c701001a0724064800107b210e41b08035093a048400c84a911ae113a00cc6cb0efa1a82000c001004e290c00c40499122230c47a88df1255006600680010a12193c25385c5019200640e4854b004e00bc02484ff08fe14cc38a876e809301240bf8079079e214203cc6d50c961aac2b6853704621a02024c04901ba0f52024c0af0bbe12bc24640198392009c521854c800300340e480c907b200d400084390952113c15a8a38800300340e486010192129c01a83c70d7e1424327871b0daa19343e881470cb215dc3a285c50c6600640a5800080331cbc00c822280031b5435f8a830e461ea449a8593112216c410c8079000201242d580ad0219038e26b80e30a8d0326064800c81c70c2c3b78533030e122a064c0270392032426b8789005e02e45438a0d000a14d442b81168193072401386ff0a9a151c017830b0f221d941ea853304a501262b585810092038c03c81ba804b1b443fd86a6801b1cc400680248177255c26f407b8dee255c03bc78314850096396807710c90036550870107b20034013829309c607244a68a0700f60092048c50501920f52012c4e3004e07244a684df065612fc10a83d90de61c6c39686ab0332009203dc27310e616e405980bb012228fc08c8075834a0642012c50d0c9e1ea447a864d0fa21954323802500f60a3403a84950ace15ac2ce85ed119a1fe4306807d1322067a006c00d0e61032605d897a801b1cb4432800d00ef119c397400d8e5a21940068700804b076424b84e8801b009403b83d90a22193c32a864d0fa21bcc38d86590aee191c3d481fb048e138c01381c90d7e05c40a3832b001a032449a807b092a125c18188df0551032613981e904fe03fc2dc80c50202032405d898f027a282a006c5110c9a1f440a386590aee1d1432a85730c9e1ea413981e903f6091c0e484bf098a1d042c885db0afe153413f8935024622743de826d0342075c502800c82471a5409e820b0eea08dc3404077804a0f643798723132a048430f880e804b072428686550c9a0094253871b0fa2193c3d484410c8e009c0b9832b00ee048c355850d0c9e1ea432c85770caa191c195864d0fa217140a686be8333143432b862708f5053649a8147051a01ec4a2849511be006c27582ad0bde109c1ba8973033d048e35f80ff11ea1aaa07fc147050a1d0403d8495113501ee27484e7126e237a03bc1c9004e143432787a90caa191c3268745094e1c6c0b9832b0cb215dc32b86270b8a12fc26286ab0d7e201447a85910b6611d403b854d04fe085c4a2814d0cc2239421982a709d901de0928430804b0f6437983d9078e1c6c01381c902e60cac01280770e46143432a8647092613a40ea83d1024501de0df807a804b1c8c28686590aee193c3d489350c5e091c4ca849901fe067401283f900ee23020b9c4e302e3137c37f802e8107079c041843a81c716342b0807901c503fe28686590aee26540ce864f0c5e126432687d10caa191c3d4893500ea159c26283370e8101d6249869712b213a2013c3d9017a1cc40e482630e5e0724016807501fe1364087802710d609fc0e681c3039200d4284864d0e8a0dac38d86bf043201bc3cf839905be05c41d686950f7a1a020b8c3ad05e605cc0b8821f0481009e0138700832f1a7c42586a883031b2c36886d310961b2207fc72d10ca01d625381c90332098c14a84f7004e00a401687010e361aac435850d097e137432786550c9a195c31785c50c8e1d142d1807503de08a4037808712921a0203ac02d06d60ee439681b50d7e1ff403a857d000901d63978723132a03fc24d8697116e0ccc2c0835100ea19820a3c3f91275009e0e48263004d01ee284864f0f5218bc39687230d560adc03b4027804e07dc21c84a903021dba013c72f078e06d41ec8389094e065c0e48035025207dc26c810f0e360acc00cc5090c9a1f4432c85770e8a1954323864f0f521b5439186bf11220a04332863304321a040a3807b00f200641c5802706a20b5c19a88a709d61b9434a81d3002208dc0b94027804e1d02159c5090c9e19642bb864d0fa21d142e282238e361b5435f86ab050218cc402826104ce0b0400c82d9071507de0cb8aa08123079c11180910451065e0cb8730833307a41398198832f0acc14a81c90d9a072c0fb897b10e612fc25384f70a12193c32a87a90c8e0d4c0da872d0e361cbc35583f907ea23d414686e5032e1a5440d88a7092e1982146c8ef05190d4e284864d0fa20acc14a81c90d9a072c0fb897b10e612fc27b838d071601bc1ad85090c9a1d1438d872f0d561afc402835286b700a40168a7906b50d4e28486570c4e2414396864f0caa191c2e281b506a6065c34a81250cc2229a159c4a7052a13dc1ec81b5078e1424327862f0f520f340e58873056e0aca1e8c5090c9e18bc3d482b78e5a1c8c24c82b6879b0a540e4854c856f1cb438d87230d560fe41fa849b11ea160a159c3890d8a0b8c159426389aa1e020ccc1e10edd065e23083d0804f24d41e6401987ea0fe4286864f0c9a19643d485930e8a15dc49a80270e8216342d580ad0332085c086866500321602086c2630552065c1244019804e166c286864f0b8a1ea400c87f7056e016c08687fa879b237c2b382630551066628686590aee1954323864f0f521b6436988910ace) (q (ReplayFast.packedGroup 6 0x9cc29c87c1147a033c2fc403d85121ae200ac3a5002a14841198531029a153c01e80670596045c10d88130a6a14cc09d813508a2127400285010112240c2ba863480cf00540a688130a6610ba01ec3a5002a148411987a70a6205342ad854f06ce02041c383d900ce0f94409804d11d2000c01e8a5b0a0a272c21f864314ca1c8434486b10d8e1b740818261118e1772040c0150a620e943d3814d010a02043cd82dd0a9e1e542ad83d9084203c415082c701161d843ae82568117299407f408587b2005429883a50f4e1484119814d02460f9c04082c70116211c4e584a50436153c01180f90112010c01780850a6a15d414f40f98436153c00285350a66295c01c8902810b01bc2a7855b0086245c37e8084811701bc2a7855b01ea023c210802d0a6a0a8c4268a65010b1cec39086b10d8e1b7446985cf0bc203e2040c3a5028d00560a6812308be11a400a8081010e045a040c8130a9e156c1d28367022a0e6c1cb806f010202141f5808b0e66130409786670cd2174c323816b02da05bc0ad84190d7905be20c86ba82db273410c86c282b7056c406416b88321ad20adc49309922a2410c408b87b2007425784210686022a08ac0210a9e239c176811507b214cc04581518e6604a629285270e2100e60fa8554802b053428a84690ab6153c09183a506ce04a401c83d9102614d4299860314be140400a8795073619744738487120500560948813074a11a401c814d0a2a14d452f8501027229d41b3801508d6180c314854f02461fbc014815b02da068c481412988be11a40944117874a0d9c08b414d874a105c458851f0ca2117c11c8147807204a61f282ce824711942ac88b080730d9c1c380670072045e4878794822b0ed41b4866c821f12c43f4410d810e029207fc9010db903e613087ff063a151434440f38d5215bc38c40e38a7209d43f440dd836227ca064c41f0002108a05bc32907d102be29c80ad87c2247a054c0bd047208cc363823d0e2e02a431b87208153146c35886890df6109408187f914821eb430787a90ab20fcc2e685770c421cec3fe82d5100e064a051c4390952028c1a484e111ce29a2051c43911ce121a048c53f0a8203e203dc4390956114c09f81370ea6276203cc13f08a1012626c810e806b0a4c2a540279476221a000c3d70001009626a8a9e80030f6405e8000803328f454040018e620004024807906d6286c013801913f6001200cc1c900020064024807900f600d436d854706d6286c2f183d905ba0e4c01281b9098e14cc3f3896908aa08b409081de80f70dac4a681ef068a024203cc049003200040e4807b0b8201e203dc6db025621aa03cc049003200040e4802b06d6009c1ec857d00f61e7c1cb806f01460eb452c821b0fde0de43b783db04fe09bc285864d0cae1d142d1807904321052051c00103920dac00c804900f61e7c2be83c1016d01ee1b58349068205ac4354049803200040e48783004e0f6405784d7061626cc208895101c616fc054876f0a6609fc49180a305a60b740ca848b02ee142432786550cae1ea42c985fd0c4e012403d80ad0192065c35740c984c2092203dc6ef00f61bc422286df098610cc17482bd02ba24fa057c3d9003200040e4878300560dac05780c905e203741a0833905a21e7c1cb806f010e0f1417c85090e6e195c2d1826481bb16844dd40c9839202bc00082930a961dbc29a891112ea060c21f40af803200040e4802b004e02bc36d829d10d502be00c802b00020dac0e480af016e0b741028728816f0f641e2836e815f006400080af075a1162057c01900020f6435f85090c9e1954326862f0bfa1d1437980b704fe02bc41d879e815f0f640e487830a5a0b4c05740b7803200040e4878307b221ac25f835480f3086435b402587b20f1417b40198392009c000836b005e01e400c84a7004a03cc3cf82df017603bc13f8a2113b6187c2e440798392009c0008019004a00d41b5802f07b201e421c849d06c20e3c42980bb022a06e4002815107ba02241454079800221ac0e48019004e0dac01783d90a12193c3d486f300f202ec05b84da80f307240138001003218040178079011a1e7c16983d90a12195437985fd0e3602be39789b70e4501e600c81c907b200044358027004a00bc05787b700de021405b850b0c9a195c32c87450b4615dc10780790b9e105203cca7100f102be00c81c9000221ac013802506d600bc16f80bb016e142c32c8577015d02de1b589db0cb611fc05b80048177021449940af8daa2a0c50a40ad8e321dcc371404983021b6200cc0010392009c017801906d603cc07783310f3d00963b7818704ea262c3c48875000900660008027039202ec435400187b203240008128801b1ea42e2848306e900060068001003210e4254865280330724013800d0192000405184d70a9a04ac1ec80350032072401380a30c0211cc29d83c7015a142432787a90cb215dc2e281c9004e028c26b854d04fe0cac30080250e5e1c8c02486aa804b1c6401286a704ce2664221860c815b142432787a90c5e1b6436981790d39028e26b830b0a9a04ac2a381b90056028c27f853307aa122c29a8a1d12da0842051c4d7080a1dba00cc6cb0a1219642bb864f0b8a09fc35084c3003201e4130892b024208c410082ab03a605bc0ba804d01f6088400883bd0145) (ReplayFast.packedGroup 6 0x15644a1400b801612dc2ac87eb102604a4278813b026215242a380f7038603240f1803d131205b209dc00b094612dc3b781508253002c25b88130ede128c3f58129007a027a07bc54901ee151a094c13b0ab21474005812902b2198c0b14165805e032426a878c82c712dc25187c1019e1dbc0d8823f0f92027a0acc5590252058c00584b709461fac0d887c110fa1354017876f0ab205642a58297013d056607b815882c713ec3c14159813e033c4b88257023a0642094c00b0946011c09d84b710261dbc0ac812902c5056625180470ab2146c25b88130ede12441dd81290d621a64395845b0ad103ce0bf80f30de104ee00584b70ede128c00c809f8d9e0bbc36b400b8ab214e406d851b0276008c0d584fd086a027c1d8800b02e504ee2ac80db00420f841f28325038a00f40ac827c808f156422b84b3008e147429c80db0356008c193832510fe05940e240478966115c2ac84fd0a3614e421a804701b6027c01182f5035a21fa065c1e904e6203c12d803b019604ea06ac0d506c5067621c8565082603e205bc0b70a71039613d80e4832b26cc4d7886d005d064e0c98194801316dc2fd8647001105ce44f8538815b02b42a9817280c7018c116820c826b00042a983e880f704d4254879d0f32036c03d417382e614e203cc4bb00f105e62068178832f0dc42be4195887212a43ce80db004606b447f4193863e0c9c0874179881e00ba0b7c439089e1144187814102b725bc1a28488829b158c3ad859481ff133c268802e815300ac0ad409b83d2096a04cc4ff09120d1424640858912123c190830c810313fc138820901fd01ce14789408013076c42d8491001101c623480730df60ec429080730df61fc43638469002a01c411e868907b21c8438483ff0af101ce23480850d6201c43908373010208cc11e80a90d8e1a241d5870900e617dc05e83fe81030dcc05e85bb08d2021403883ff01010216042866b0df5021600c86dd06e602f4449408188d201c42a28373148101c62ad83b680af02b40b740538e5e1b9417f8722809f096c12a80ef054500f605e814d0e36013c05e8019007a015c04084650a7a014c0cb8019010a01c43514085817a0064042866f0d4a100c35887b3077e026443c4085817a1dc433d852702f2146c1df80850133128c266853909ea0d7c3b0405383ba015a027c0bd003200f402b808108ca14f40ae82470d421bb435b81dd0dd61bbc33b85c3103a040c30986190c2a146c2d2858b0bae188c1df896b0136014c40281bb08560b8c027800f0af6169c2c680ab065a0f22040c131010204c44948a410a4e026202bc03d00321bcc0c9819512521c6c02b8233032d015e38d819512521bcc117803d003221a40798057151d066e079805701d103ce079867e80af015c17f86ae80af0afc02b82ff0d09015e02b81030c0e0dea0cac71b03261bcc01e8019032a148c33981978ce215bc34d419583261bcc05e870f0e5e1c0437286bf06b2228c272872283271bcc01e80bd0326148c494871b047a1b944348723057e0dd43d48621032a1c3c40c872e832b209c38241938de600f405e8019032a08bc38d81930ade1aaa0c9c67d0d0a19d441386230c12064c3b9867f08be161a0cac6f3007a006435586810ee21c02072c4bd0a710266352870b0ade19ea01ec0bd00320fac01e86a10dde1bb41f783f107e60fb437d86eb0a8e152c3c4822f125204c44d984bf04fe1b7c33b86f70dea210c312862b0c8e15dc146826b10b900f61f580bd003200f42a380350a9612fc0e8827f052e00bc3c184d7032a1c6c3bd80990326148c34683548133015c3fc860f0f52040c2c585770c42067404c80e510ba10cc156826b12b506561178929032a183c3d4858b0aee18840cb819d03261c6c4a481031086039435a82ad10ba10cc16a819b05d5067638981998a561cd20cbc6af0cde1a9c421869e832b1aac3fc81938cf602162958682807b02f400c83ff007a1ac449486890ff21ea4310860f0b9a08bc374868903061fd412f80850a71060e39088430e750216248822f0dd212cc3bc872a807b02f400c852707fe08bc352870b0dc200f44c481bd09ca1c4c33d85af02fd00f638583fd07f600f4042871303ba19ec464825f0a72128c2928710810b00f411786e106b2021411e867b00ae040c46488410f8a09ac31582bb04050216370851f10d20ebc04283d30cf50606293873282ff1cac38c83f10e1905e638485690c0a29b20bbc9d10a99042600888ab010e208c075810882eb00bc20689b082e70f8c25c4171875218da0b7c3e3111905b609585490696152a0b5c81306fe27b20adc02d054500660978019029b153c0a3c73301b3149c387401981b204bc00c40d984e614e4194813503d2000c06c888d0046174401d85d481b3007406c87e0803309cc29c8329026a07a43aa81a91026008c00c80d902261f8209dc1e904e627ac439413583d209cc29c879d097212ec0678a3d026e182a004c009119622e2013c409004d02be2a980ae821f12a421c88f881c7043c071412f87b202f2091c99f0c45045600e81870eed03fe193838681d31ba434f83730cea02f437083f10add015602a837681a308ec0f38837115203a406840f9864e084451e838507d1022e21b80d50209022611981e4810b149c3864081905a1bea033c1e90ab2))) (q (ReplayFast.packedGroup 6 0x22c2a78170825f14bc36a40d186ae210205fc0d1017e1cfa044c08b025e02220c1c0b504ad0446088815682ff07ac4c940cd819a037a0bec71b0e020fdc1f6873302f30004387403987ca204c1ec87610c7200e2084c3e510260f640c2810882eb1624237889481d714e425e80b681131ccc01380f90df9005e2f483af0112005c075806a82e3009c038c63f00e105be4a3848a82db06e45138968821b04344e840fd820203f4146416b82d602920b3c41b0949039e0f380e682cb08dc109415b852619e43e441598366204a0aac439061e114a0a8c851113208a41158156829f136426b8a2280e3161c22f80708293261418f8108810b123c1a180848283052434a413f8a5e1b7205fc231017d043e14b825710ea02d2027c02900560414027400f9212003a04ec1fd013903ae456883701d607e203cc49d152e01e4254844f061e043c40982cc827729dc1cf4131858a17ac16d412b83ce26844a588a88247142432787a90ece048c306412986a20fbc214412391ea249207bc2db0bd60b0a065c3f312610036515873d01ee1cac06587390abe010437d860d0a12193c3d4837708f21ac4006805904be20d43bf40f781961ce42af873d0f3a01ec12f87610d620c9c4d585648197157c39e847301961cac5248150819711cc39d844102461ac40f4827301ca14e41948023035e19240d48641019621cc12d83d904fe142c3d180690cb203dc11b85770639048e24984730a161e8c3bf864f0b8a054407b820107b2016437d40f7848e03dc45e411f824e217c08ec56b0afe0f2a02fc05f070d042621e8108822f10e424e84a90282113c0ad848c821f10e424e84a9061e113c4b782c9005a25b4084410d834e122a084c489091a0d141864105953a095207cc55b01c503de00080f901ee1ac207cc00109c6141c36e81e907ae1dbc2af85090baa193c026876881ef124c13589530efd03ce4098279102604fc079899b042103ce409838501e503d60f4881307b204fc07c821101e70a0c002409787da255404b842c81db151c2a4829513fd022e04580e98daa00044e9408b8116009a05dc9ff094a02ec01740e7845a248206fca7701da028a06ec429085a0c5c40440d981be02aa06bc327059d035632d800480d70ebc035403581ba00d2068c231075a0422047c553011e26bc0bc854a81930b941ba402580020092061c1b914a502fe0f8825880c7079c03140738e7e0c8a030c1ef00e500160308004816302c400240b5816a001202fc05f000900fe01f8004814b0da4002403b80760012022c045000900c601880048007000c06140a3800602fa04fc3150c190126016802901920122047c9af053605d2045c55701160a5c14a81748117155c2a5854909b205e2043c61b000901de2f882da80e311e40c9406b810e08d400b81f301a20292033c54f0a350106143803587ce2232013c12f0e5a14ac387402583de0a4c01a85490696281c26f89d50396244412e8277008202fa00ac25f03810026004873f0a0608d400a8259002d00561d7836706da08d408640098016009c012836706d613fc03386af0cde1a9435386a10d3e1ac41ac807710860054311862500121a2a033c00b004e00941b3836b00d6019c045807101e620b403b82bf0e2616a433d408b8df61a24091818280ef0fc40cd4071808600941b5815080d71c6c013c171004e101c205802f07521cfc28184ff00d6053c2ad851f02ce047c0be87e880d7002c012806a804f0ea40388027047e156c28f402782e201c41d4836d08ca156c013839d01ce023a038c55b0752147c1198027073a0234038800b06c6035408240718752146c01283e3020a10dc1ae806b80d611ba013c2df067600ac045402580e2153c01283a90812009c2a3809f05ce0d2403b409f88121fcc4de812b14f500961b3800b004901de1ce821d0a3d01c6038841b0ea101c63a880710e7e140c27f8391083a00bc2a785490a36147c32f8167047d01c61b68751083a106c1ca815480d70dac021815080cf03a436f4043802a002c21c84a900ce010c05e806b0326153c289855b00ee01c404f82cd0aca050404c87ec813f1f9c0874077895210e4473890d090d01c61cb839b01ea19742108343090d01ae02180670872002c03d854f0a2a144c05180d70e7e16544288397073607b44bc40438952002c1b3863f0b2a153c21c8117008600140f8811d011e123424480290611019e2548015093a019c1d283670a421654103875d07b205ba033c4390952113c24e838f059a006447b40258d021cbc379871b0dca009426d40478a561cb2012c7cd1085005622f8047002a02f4012838f013d009600a8025017a1bf2023c01508be05c401e4025845e153c038400b8252156425a81290032002c0978690801704bc2ac80d90262019c005816d0252157407b400b81b2002c2ac8025008e01dc4a7404781b21564012813b02620dcc005846308ca011c0bc83bf0f8601aa033c13b0016118c232804700ce01aa09dc00b08ca011c0ac812901b204c41b9812f0ab2094409d8559141208ec1288131025e002c23281e7004a1f640f18173064a13e426981650b96020a0acc06702510366399812f01b104a60ac812902c704bc4e986d482b31bcc00584630dca011c391800b057e119435588610d2904ee0b680f782ca03dc266809e8253) (q (ReplayFast.packedGroup 6 0x144432b85a30e3614ac341896b0e05007629387210d120074308402b80da0bea014c07101e600a448983df07ca00ac05285110cae189c06980be805700a406188130962042407983df01e2000c03540299026030c01a83e5017e0f7c042802901ce00ac293813e805707a44458187009e02a406b808c8053030c01a83df010a204c258810902d60f9c05f80d5010203c40f38211010e0694513804b016200a401580c08163079c02780b102760232078c0d501df03cc409800993360022040c8130962042407983df00d7020403540d58186001640984b102120012061c0f307ca030c05280b312260f7c05f80710a22195c31380d38e361cbc38088190dc9030e0598071122602d61ef85110cae189c38d872f0dca0d644208680816702fc293891c8013084409982110272002200ec3ed07e21c22001c01d000500960f383a301aa030c51382dd004a012c0148398814b0b3c471409981aa0842047c16703c21e244ff89e8811b03fc4f0408981660c4c0694083831613642444075841a084409e808880d3033403a4019803209cc106820b00d2017201cc039014901f606780a3026601d605e802280bb026c2ba800a805b09cc43985b900d20834108822b0c7500a607880c0803f011c0bc4015803e0054391401f833205e200ec299005200b40f3817909b206245138229038e122c18f80d6802b124c396400393fe079c0bc819500060d9c47680d5144e012c0a8839f01de0b9c14985410682030400e81768007023c0ca81e702f2017426b874f0a822574041808d044a08ac0888157028210f408c848d01ae007c08580030029017604789ff03ce15344a682e700ba13fc04c873f090e25b40c28307147a008a02ec54d05ce25344768a27073e0e6416e834100ea04340bb80b500ba059201bc32f05b617cc2fa85d90b3e01f401b83c90a560c4418240f5892e125408080fd0ace0472075c16707ca1e243b08813096205c206fc73f02be1e2443a4003878e000a051c3c70145036e1e3837081af0f1c18640c1878e0302069c7870e1d03361ee870e816702cc38740b981721c3a05ec3db0e1d02ee1eb870e80c707bc0ad40018002018a05bc2b101ed017e052805e816b08b409540678836019a03cc43900f102c60f7810481230d9c05d403983ea00e2004c0090c2d0036004800c8117002417c40898012090a042c0090abd020600483c280eb00241e24073801211c2038c0090e6101b6004846c80d7029400280d7070d019e16e83ad072d01864ff85431105010e25185e70aa2010c2518067099a000406d827d0356069c04587ed13c1010e251855100ce13345048539123e152418f89d0807b1f24034817e804f1d740c1402586ce213c0f7802500961e1c05a802f051e08941148153038e041401389390731009e004842107420204122402583de046c54e8228803309cc07a401581221d3a004c00902c5002e08980748013009c07c8025017a1c3c00481810a9e03b40a781250a95002602180190016009400486bf002a00f2021c025017a0fac1ff87430a9e053c2a540158de61c0435580150ee21a0201ec0df004b005c2a78040802f0f640a3400980120f640a380090a9e01040124009804e02f43878043001202f4038870e8013022405e803d001213fc21e8019002e002c0ba850f00c21c3c0f780cd090215240c0406183de012c06784af111a0fa4126824f063e08a4245806102ad002601e80bd00121c3c0f7850506e201ac036807185260602036c1ef045224f40ab84af031625c2035c0bd00120dc402240438a9e060200bc0090112006401e80bd03de065c03881170b2a10e42548515127a011411340098112006401e80bd0012005c013811708ba010a004c02700120eac0448019001600f405e806b00da158c0398a2701860b740428029052202d428c4085811200bc210854f135d01b639f818d029101ae2588763028a01ac27f873f031a034c43a8a9d1222088416e839d0cba0212035c763095e07bc427856308fa02c412d4009804e02dc00c8009007a022403580bd03de06442b1816d0a2e289c29c817304ee0c7c036804b049a093c0b78228816f0064004884f0112002c05e81ef0a6606c407580b708fa246a0b6c56302d900f6044803c832300640048563144e0d1c06140df817a051a012c00b0a9e0092015c02b10cd018e0f4822d0526018c3e480df044905f60328a2482e31f3c0c3881280cf13342a880670a9104ee21e848506860d0409d809a82bf1cfc0c6809880730f9c01c4141845a16e4034880e824f29dc11440cd84aa097413b80de80c307bc0e581cf00c20954066822881a707d4069411d898a1d0206ec00109dd02fe1ec870e81170cf43c14067852e0a5401784d309461e0c1a1848b049614e2029c681017e1b9200ac09502e21c8c397808b0e36000438786f300ce05f4029854f05c6148c2c486950fae1afc0ed86ab024e04742f286230c8a200c094815f1036124424f80dd0a720504142801482bf14ec0138473099618742da815e80cf1bcc2a7809502e21c8c397882912520ebc355869500ce11bc171811d0bca19140c884bf106203b4500419183b61aac2a7808b00021ee4396881b092214e40b9825f0f7e0aa4076895f024b13644ff411d8d561a5439181270c6216dc2e3844b024a1ff408e41718002) (ReplayFast.packedGroup 6 0xe200040038043003d000600380010d56000c286864f0b8a00143d48179001a0dd415a800f0aca04840ff825f0ff610e42548009042a004c36a80df109d002600080070d56000c286864f0f5205e40068375056a195c31380cb0b8a23d400284410a76011c2398565024207fc134872f0a1a195c31381290c9e1ea41ba87f700a21fe432687d10e8a195432386bf0016002400883190acd000e001871a802316743a0807f037500160388723001a000c0008005000e1aac0bc850d0c9e1ea444888f50caa15cc2e2862f042a1c6c3fc8773119a0dd4199852b125e1dfc459811f0d2a014c00940058002000c0038005001e11cc35581790e461bcc286864f0f52224447a86570c4e171438d892f0fee032c00d83750246016431e877f094204a42c186bf050a052c3a3400b82520dd41f68961103225cc23b8130801318742654003800e05e4007812f0aa6038a000c071000e05e40028009015a00440f3800b008612a421c807b0b2a000c06d8049002a24f4000807900e6005c22682c9123e067200bc1e70b2a10e4373818f008a12242a08228800309cc0008062802b00fc0bd40138cae189c32687d10c9e16943d487010196004a005c00900222a840f38007015a00141398293000224443e4803d0032050400581c7024d004e1ba837707da25844aa8817012e25cc06480368023001c0048179001e12a421c8013002204ba009c00702f20034004800f095202b40218441002601e4284864f0c9a195c2d287d10c4e1c6c3fb860d056a05542b28301027a01cc38082e312c2255440b83ed0fba0ac40708033013e0f2406382c50a5e02ac2d685ee8027001c0bc800d0012003c25480ad087207ec123827303d2020c015810f033a1d3c017850d026e1fdc24383070c9e195c018804d0602008c2d2862700ea031404a805b0b2e169c38d8013085a03641e4401184e6037c424400f803e001a004c00901d2001a004c723001a0024003800f108a09cc0f4810f0e9e004407680610d0e00bc284864f0cae18bc3d4862706ee013440781210e3607a407680610dca0b74223849101be2124033813b0d020d34081812c80230034003800f008605e400885090c9e193432b862f0f52189c1bb804d101e04841ba82b90fa2111c422872f0e0204a424f83ed12c201dc00a401180121c6a007c00f1542079c003800504e60a4c000802c801f001c0088551154209cc0f4800f0f8228f4067805c8023001c0bc887b0012001c0bc80050332142432786570cb218bc3d486270aee1c6c550852b04e607a437a86c1019622443fb804d0252203c090805d0efe217c248800f019e04d40108011144a1a0c0db805505aa160a008c1430c7601f414b88728013001c2a98057000e15742a980e5154202bc0bc827303d21fa40d4864910e6026c14b80a30075001e0c0873314ca02f454c8009000e1d8403481870ebd003600286f2801300240068011010a149c29486d5019a02f43b0888c802b2414479858080230024507800c801f09cc29c40098e66149c05d400580e200140748016800b001400b86ab0012003c1658035002215943a78121029a140c4d1810e801f002400280170d56003c25480110e9e0534281837d1352043a008c4390049003e01c801702f2218c00b800f13ce0044380850d0cae189c32687450caa191c0bc872f0e5a0d642b88843025210cc1f583f30d0203d41d388ab0f420e6435f82a5107500460bc83ed0d65003e1ef871a8013005c0bc852f0daa00e403880170012003c1f281670ec21e2400880eb0ac6009c3a7401187ca1d844f388130eba023a007c009002e05e40078047074e158c1f282cf00bd003e00b89e70169002603887010e46005c00283df0a1a00a4355801d002a1c6c0bc864d0fa22554037838b05c60dcc01a801103de0a4c114804911da08940ab815d0462143432c85770cae189c2d1864d0fa2193c3178681001212b4081840101a21f4c46f80b7001e0abc04e87a4802300d400b800507be1434327864d0fa205e400a86ab003a1c6c32b862700820e2c169895500de0cfc1d98533115e20bc409853500221a5201ac01f002d00a600b89e70e5d004609087dd0852061c00880fb069e0564053816905f9009608a8812803b01c400a83df002e1c6c4f3872f0ae21b9200ac3df002e05e438d801387da1c02004c1010fb9001e04480b901fd00164f880710052005401a800500ca039c1d9899b01e608440be81210c76005c0bc891307be204c1f383e502d614cc1c382b5000e019c04880d70ead001e0bc80070a5e1e9436940078a2219542b9810f0136041c04980a10f4a001c393869314de0582002c015006a00a41ef881307ca05ac0798533000a079c2cc80130012244c001806d01320694012801d01160e0417e401d85c20d0400e402586ca0c6c00ec4d70915002603883df002a00140b580350a6604241f380bf0052009400e400581e6204c0048005002900ae0f4810f0e9e045200ac02900e202cc0bc80f3002a01941d9899b132e04840b58387056a1e9443d4015816603cc489804b0056079c1088121002a01c43bf8722809703bc015c0b301e6244c014881307ca0e141c1802b0096266c0478aa080570f7c4898599002600aa025c0b307be01c406e804d02f2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2113616 : (runProg 6 (evenMask 217) (s2113616,get4 s2113616 0) p2113616).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h51 h52 h58 h59 h61 h64 h97 h110 h115 h122 h123 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have good : Claims4 f s2113616 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R Z1292 u25 25) u28 28) u58 58),Z2395,Z3663⟩,⟨Z504,(R u32 Z1535 32),Z2739,(R (R Z4026 u51 51) u115 115)⟩,⟨(R u32 Z755 32),Z1852,(R u121 Z2943 121),(R (R Z4126 u51 51) u115 115)⟩,⟨Z1034,(R u110 Z2154 110),Z3372,Z1034⟩⟩,⟨⟨(R u70 Z279 70),Z1365,Z2432,Z3759⟩,⟨Z575,(R Z1583 u96 96),(R Z2777 u62 62),Z4052⟩,⟨Z845,(R u70 Z1941 70),(R (R Z3102 u122 122) u123 123),Z4146⟩,⟨(R u6 Z1077 6),Z2250,Z3432,(R u6 Z1077 6)⟩⟩,⟨⟨(R u65 Z405 65),(R Z1424 u96 96),Z2541,Z3825⟩,⟨(R Z630 u69 69),Z1710,Z2808,Z4072⟩,⟨(R Z892 u66 66),(R u71 Z1997 71),Z3246,(R Z892 u66 66)⟩,⟨(R u71 Z1139 71),Z2272,Z3524,(R u71 Z1139 71)⟩⟩,⟨⟨Z457,(R u32 Z1482 32),Z2689,Z3871⟩,⟨(R u7 Z691 7),(R (R (R Z1798 u67 67) u97 97) u115 115),(R Z2857 u115 115),Z4104⟩,⟨(R (R Z977 u28 28) u52 52),(R Z2059 u72 72),Z3317,(R (R Z977 u28 28) u52 52)⟩,⟨Z1202,(R u126 (R u110 Z2369 110) 126),Z3614,Z1202⟩⟩⟩,⟨⟨⟨Z161,Z1307,Z2414,Z3710⟩,⟨Z513,(R u32 Z1541 32),(R Z2748 u125 125),Z4031⟩,⟨(R (R Z790 u72 72) u96 96),Z1886,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4131⟩,⟨Z1043,Z2170,Z3378,Z1043⟩⟩,⟨⟨(R u71 Z311 71),(R Z1374 u123 123),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3763⟩,⟨Z580,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u126 Z2784 126),Z4056⟩,⟨Z863,(R u110 (R u70 Z1951 70) 110),(R u61 (R u57 Z3118 57) 61),Z4150⟩,⟨(R u70 Z1093 70),Z2255,Z3445,(R u70 Z1093 70)⟩⟩,⟨⟨(R u65 Z412 65),(R Z1449 u25 25),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3830⟩,⟨(R u6 Z650 6),Z1731,Z2815,Z4078⟩,⟨Z903,(R u71 Z2003 71),(R (R Z3259 u123 123) u125 125),Z903⟩,⟨(R u71 Z1150 71),(R (R Z2298 u41 41) u46 46),Z3568,(R u71 Z1150 71)⟩⟩,⟨⟨(R Z469 u66 66),(R u32 Z1492 32),Z2693,Z3884⟩,⟨(R u71 Z720 71),(R (R Z1824 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z4112⟩,⟨Z995,(R u121 Z2100 121),Z3321,Z995⟩,⟨(R u121 Z1249 121),(R u110 Z2377 110),Z3620,(R u121 Z1249 121)⟩⟩⟩,⟨⟨⟨Z187,(R Z1320 u122 122),Z2419,Z3716⟩,⟨(R Z522 u67 67),Z1572,Z2753,Z4039⟩,⟨(R u65 Z821 65),(R u6 Z1909 6),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4135⟩,⟨(R Z1053 u69 69),Z2197,Z3385,(R Z1053 u69 69)⟩⟩,⟨⟨Z368,Z1409,(R (R Z2460 u44 44) u64 64),Z3778⟩,⟨Z612,(R u1 Z1644 1),(R u126 Z2788 126),Z4062⟩,⟨Z875,(R u7 Z1971 7),(R (R u61 Z3129 61) u62 62),(R (R Z4155 u51 51) u115 115)⟩,⟨(R u70 Z1103 70),Z2263,Z3500,(R u70 Z1103 70)⟩⟩,⟨⟨Z431,Z1466,(R Z2589 u122 122),Z3860⟩,⟨(R u70 Z670 70),(R (R Z1744 u66 66) u97 97),Z2836,Z4082⟩,⟨Z926,Z2019,(R u126 Z3292 126),Z926⟩,⟨(R u71 Z1156 71),(R u110 Z2311 110),Z3574,(R u71 Z1156 71)⟩⟩,⟨⟨Z481,Z1513,(R Z2698 u115 115),Z4017⟩,⟨(R u71 Z727 71),Z1833,Z2889,Z4116⟩,⟨Z1000,(R Z2112 u97 97),Z3333,Z1000⟩,⟨(R u121 Z1257 121),Z2385,Z3642,(R u121 Z1257 121)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z1345 u25 25) u28 28) u59 59),Z2424,Z3724⟩,⟨(R (R Z550 u28 28) u44 44),Z1578,Z2759,Z4047⟩,⟨(R u65 Z830 65),(R u6 Z1924 6),Z3098,Z4140⟩,⟨(R u6 Z1069 6),(R Z2219 u123 123),Z3415,(R u6 Z1069 6)⟩⟩,⟨⟨(R u65 Z396 65),Z1416,(R u121 Z2519 121),Z3803⟩,⟨Z622,Z1701,(R u126 Z2796 126),Z4068⟩,⟨Z882,(R u71 Z1988 71),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4161⟩,⟨(R u7 Z1120 7),Z2268,Z3512,(R u7 Z1120 7)⟩⟩,⟨⟨Z440,(R Z1478 u125 125),Z2685,Z3864⟩,⟨(R u110 (R u70 Z677 70) 110),Z1757,Z2847,Z4086⟩,⟨(R (R Z949 u67 67) u115 115),Z2028,(R u126 Z3301 126),(R (R Z949 u67 67) u115 115)⟩,⟨(R u32 Z1178 32),(R u126 (R u110 Z2361 110) 126),Z3591,(R u32 Z1178 32)⟩⟩,⟨⟨Z490,(R u126 Z1525 126),Z2730,Z4022⟩,⟨Z735,Z1848,Z2909,Z4120⟩,⟨(R Z1025 u5 5),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3341,(R Z1025 u5 5)⟩,⟨Z1263,Z2389,Z3653,Z1263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z1293 u25 25) u28 28) u58 58),Z2401,Z3690⟩,⟨Z506,(R u32 Z1537 32),Z2742,Z4027⟩,⟨(R u32 Z758 32),(R Z1874 u5 5),(R u121 Z2944 121),Z4127⟩,⟨Z1035,(R u110 Z2156 110),Z3373,Z1035⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1370 u123 123),Z2433,Z3760⟩,⟨Z576,(R Z1585 u96 96),(R u126 Z2781 126),Z4053⟩,⟨Z854,(R u70 Z1944 70),(R Z3103 u123 123),(R (R Z4147 u51 51) u115 115)⟩,⟨(R u70 Z1086 70),Z2251,Z3437,(R u70 Z1086 70)⟩⟩,⟨⟨(R u65 Z408 65),(R Z1426 u96 96),Z2560,Z3827⟩,⟨(R Z631 u69 69),(R Z1715 u2 2),Z2809,Z4073⟩,⟨(R Z894 u66 66),(R u71 Z1999 71),Z3247,(R Z894 u66 66)⟩,⟨(R u71 Z1144 71),Z2274,Z3545,(R u71 Z1144 71)⟩⟩,⟨⟨Z459,(R u32 Z1483 32),Z2690,Z3875⟩,⟨(R u7 Z695 7),Z1799,Z2859,Z4105⟩,⟨Z986,(R Z2060 u72 72),Z3318,Z986⟩,⟨(R (R Z1210 u72 72) u96 96),(R u126 (R u110 Z2371 110) 126),Z3615,(R (R Z1210 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z1317 u122 122),Z2415,Z3712⟩,⟨Z516,(R u32 Z1543 32),(R Z2750 u125 125),Z4032⟩,⟨(R (R Z791 u72 72) u96 96),Z1892,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4132⟩,⟨Z1045,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3380,Z1045⟩⟩,⟨⟨(R u71 Z312 71),Z1403,(R (R Z2457 u44 44) u46 46),Z3764⟩,⟨(R Z601 u5 5),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2785,(R (R Z4057 u51 51) u115 115)⟩,⟨(R Z868 u2 2),Z1958,(R u61 (R u57 Z3122 57) 61),Z4152⟩,⟨(R u70 Z1097 70),Z2257,Z3446,(R u70 Z1097 70)⟩⟩,⟨⟨Z417,Z1456,(R (R Z2567 u52 52) u58 58),Z3854⟩,⟨(R u70 Z664 70),Z1733,(R Z2832 u51 51),Z4079⟩,⟨Z909,(R u71 Z2004 71),(R (R Z3260 u123 123) u125 125),Z909⟩,⟨(R u71 Z1152 71),(R u110 Z2304 110),Z3569,(R u71 Z1152 71)⟩⟩,⟨⟨(R Z472 u66 66),(R u32 Z1493 32),(R Z2694 u115 115),Z3885⟩,⟨(R u71 Z721 71),(R (R Z1825 u44 44) u52 52),(R (R Z2884 u52 52) u64 64),Z4113⟩,⟨Z997,(R u121 Z2102 121),Z3323,Z997⟩,⟨(R u121 Z1251 121),Z2382,Z3632,(R u121 Z1251 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z1321 u122 122),Z2420,Z3718⟩,⟨(R Z526 u67 67),Z1573,Z2754,Z4041⟩,⟨(R u65 Z824 65),(R u6 Z1912 6),Z3095,Z4136⟩,⟨(R Z1054 u69 69),Z2205,Z3386,(R Z1054 u69 69)⟩⟩,⟨⟨(R u1 Z370 1),Z1410,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3780⟩,⟨Z616,(R u1 Z1647 1),(R u126 Z2790 126),Z4063⟩,⟨Z876,(R u7 Z1976 7),(R u126 (R u110 Z3198 110) 126),(R (R Z4157 u51 51) u115 115)⟩,⟨Z1105,Z2264,Z3501,Z1105⟩⟩,⟨⟨Z433,Z1468,(R Z2592 u122 122),Z3861⟩,⟨(R u70 Z673 70),Z1746,Z2840,Z4083⟩,⟨Z929,Z2022,(R u126 Z3293 126),Z929⟩,⟨Z1163,Z2317,Z3575,Z1163⟩⟩,⟨⟨Z484,(R u126 Z1514 126),Z2700,Z4018⟩,⟨(R u71 Z729 71),Z1834,Z2890,(R (R Z4117 u51 51) u115 115)⟩,⟨Z1002,Z2117,Z3335,Z1002⟩,⟨(R u121 Z1258 121),Z2386,Z3644,(R u121 Z1258 121)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R (R Z1346 u25 25) u28 28) u59 59),Z2425,Z3735⟩,⟨(R (R Z552 u28 28) u44 44),Z1579,Z2760,Z4048⟩,⟨(R u65 Z834 65),(R u70 Z1935 70),(R (R Z3099 u122 122) u123 123),(R (R Z4141 u51 51) u115 115)⟩,⟨(R u6 Z1071 6),(R Z2220 u123 123),Z3417,(R u6 Z1071 6)⟩⟩,⟨⟨(R u65 Z399 65),Z1417,(R u121 Z2523 121),Z3816⟩,⟨Z625,Z1704,(R u126 Z2797 126),Z4069⟩,⟨Z884,(R u71 Z1991 71),Z3211,Z4164⟩,⟨(R u7 Z1127 7),Z2269,Z3515,(R u7 Z1127 7)⟩⟩,⟨⟨(R Z442 u2 2),(R Z1479 u125 125),Z2686,Z3866⟩,⟨(R u110 (R u70 Z679 70) 110),(R (R Z1769 u3 3) u51 51),(R Z2853 u115 115),Z4087⟩,⟨(R (R Z950 u67 67) u115 115),(R Z2034 u8 8),(R u126 Z3302 126),(R (R Z950 u67 67) u115 115)⟩,⟨(R u32 Z1181 32),(R u126 (R u110 Z2363 110) 126),Z3599,(R u32 Z1181 32)⟩⟩,⟨⟨Z493,(R u126 Z1526 126),Z2732,Z4023⟩,⟨Z739,Z1849,Z2910,Z4122⟩,⟨(R Z1027 u5 5),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3351,(R Z1027 u5 5)⟩,⟨Z1269,Z2390,Z3654,Z1269⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R Z1295 u28 28) u58 58),Z2411,Z3707⟩,⟨Z507,(R u32 Z1539 32),Z2745,Z4028⟩,⟨(R (R Z786 u72 72) u96 96),(R Z1875 u5 5),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4128⟩,⟨Z1037,(R u110 Z2161 110),Z3375,Z1037⟩⟩,⟨⟨(R u7 Z295 7),(R Z1371 u123 123),Z2435,Z3761⟩,⟨Z577,(R u32 Z1595 32),Z2782,Z4054⟩,⟨Z856,(R u110 (R u70 Z1946 70) 110),(R u61 (R u57 Z3116 57) 61),Z4148⟩,⟨(R u70 Z1089 70),Z2252,Z3439,(R u70 Z1089 70)⟩⟩,⟨⟨(R u65 Z409 65),(R Z1427 u96 96),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3828⟩,⟨Z633,(R Z1716 u2 2),Z2810,Z4074⟩,⟨(R Z897 u66 66),(R u71 Z2000 71),Z3257,(R Z897 u66 66)⟩,⟨(R u71 Z1146 71),Z2275,Z3564,(R u71 Z1146 71)⟩⟩,⟨⟨Z463,(R u32 Z1484 32),Z2691,Z3881⟩,⟨(R u7 Z704 7),Z1800,Z2862,(R (R Z4107 u51 51) u115 115)⟩,⟨Z988,(R Z2061 u72 72),Z3319,Z988⟩,⟨(R (R Z1213 u72 72) u96 96),(R u126 (R u110 Z2372 110) 126),Z3616,(R (R Z1213 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R Z1318 u122 122),Z2416,Z3713⟩,⟨Z519,(R u32 Z1544 32),(R Z2751 u125 125),Z4034⟩,⟨(R u1 Z795 1),(R (R Z1900 u69 69) u97 97),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4133⟩,⟨Z1048,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3382,Z1048⟩⟩,⟨⟨(R u71 Z313 71),Z1404,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3775⟩,⟨(R Z602 u5 5),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2786,Z4058⟩,⟨Z872,(R u7 Z1962 7),(R u61 (R u57 Z3123 57) 61),(R (R Z4153 u51 51) u115 115)⟩,⟨(R u70 Z1100 70),Z2258,Z3449,(R u70 Z1100 70)⟩⟩,⟨⟨Z421,Z1457,Z2583,Z3858⟩,⟨(R u70 Z667 70),(R (R Z1741 u66 66) u97 97),Z2834,Z4080⟩,⟨(R (R Z921 u3 3) u51 51),Z2005,(R (R Z3263 u123 123) u125 125),(R (R Z921 u3 3) u51 51)⟩,⟨(R u71 Z1153 71),(R u110 Z2306 110),Z3570,(R u71 Z1153 71)⟩⟩,⟨⟨(R Z473 u66 66),(R Z1506 u62 62),(R Z2695 u115 115),Z3886⟩,⟨(R u71 Z723 71),Z1828,(R (R Z2885 u52 52) u64 64),Z4114⟩,⟨Z998,(R u121 Z2106 121),Z3328,Z998⟩,⟨(R u121 Z1252 121),Z2383,Z3635,(R u121 Z1252 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1322,Z2421,Z3719⟩,⟨Z527,Z1575,Z2756,(R (R Z4042 u51 51) u115 115)⟩,⟨(R u65 Z826 65),(R u6 Z1918 6),Z3096,Z4137⟩,⟨Z1057,Z2209,Z3390,Z1057⟩⟩,⟨⟨(R u1 Z373 1),Z1411,(R u110 Z2472 110),Z3782⟩,⟨Z618,Z1693,(R u126 Z2793 126),Z4065⟩,⟨Z878,(R u7 Z1977 7),(R u126 (R u110 Z3200 110) 126),Z4158⟩,⟨Z1110,Z2265,Z3508,Z1110⟩⟩,⟨⟨Z434,(R Z1476 u125 125),(R Z2593 u122 122),Z3862⟩,⟨(R u110 (R u70 Z674 70) 110),Z1748,Z2841,(R (R Z4084 u51 51) u115 115)⟩,⟨Z935,Z2023,Z3295,Z935⟩,⟨(R u32 Z1172 32),(R Z2328 u125 125),Z3578,(R u32 Z1172 32)⟩⟩,⟨⟨Z486,(R u126 Z1516 126),(R u61 Z2702 61),Z4020⟩,⟨(R u71 Z730 71),Z1836,Z2906,Z4118⟩,⟨Z1003,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3337,Z1003⟩,⟨(R u121 Z1260 121),Z2387,Z3651,(R u121 Z1260 121)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1354,Z2427,Z3756⟩,⟨(R (R Z553 u28 28) u44 44),(R Z1581 u96 96),Z2765,Z4049⟩,⟨(R u65 Z835 65),(R u70 Z1938 70),(R (R Z3100 u122 122) u123 123),Z4142⟩,⟨(R u6 Z1074 6),(R Z2221 u123 123),Z3424,(R u6 Z1074 6)⟩⟩,⟨⟨(R u65 Z402 65),Z1421,(R u121 Z2532 121),Z3817⟩,⟨(R Z627 u69 69),Z1705,Z2802,Z4070⟩,⟨Z886,(R u71 Z1993 71),(R (R Z3236 u59 59) u64 64),Z4166⟩,⟨(R u7 Z1129 7),Z2270,Z3517,(R u7 Z1129 7)⟩⟩,⟨⟨Z450,(R Z1480 u125 125),Z2687,Z3868⟩,⟨Z686,Z1777,(R Z2854 u115 115),Z4089⟩,⟨Z951,Z2045,(R u126 Z3304 126),Z951⟩,⟨(R Z1186 u8 8),(R u126 (R u110 Z2365 110) 126),Z3602,(R Z1186 u8 8)⟩⟩,⟨⟨(R Z495 u3 3),(R Z1528 u96 96),Z2733,Z4024⟩,⟨(R u32 Z749 32),Z1850,Z2911,Z4123⟩,⟨Z1031,(R u110 Z2148 110),Z3352,Z1031⟩,⟨Z1286,Z2392,Z3656,Z1286⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z1297,Z2413,Z3708⟩,⟨Z510,(R u32 Z1540 32),(R Z2747 u125 125),Z4029⟩,⟨(R (R Z789 u72 72) u96 96),Z1881,Z3052,Z4129⟩,⟨Z1039,(R Z2167 u122 122),Z3376,Z1039⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1372 u123 123),Z2444,Z3762⟩,⟨Z578,(R u32 Z1601 32),Z2783,Z4055⟩,⟨Z860,(R u110 (R u70 Z1949 70) 110),(R u61 (R u57 Z3117 57) 61),Z4149⟩,⟨(R u70 Z1091 70),Z2253,Z3441,(R u70 Z1091 70)⟩⟩,⟨⟨(R u65 Z411 65),Z1428,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3829⟩,⟨(R u6 Z644 6),Z1730,Z2814,Z4076⟩,⟨Z898,(R u71 Z2002 71),(R (R Z3258 u123 123) u125 125),Z898⟩,⟨(R u71 Z1148 71),Z2276,Z3566,(R u71 Z1148 71)⟩⟩,⟨⟨(R Z468 u66 66),Z1487,Z2692,Z3883⟩,⟨(R u71 Z717 71),(R (R Z1820 u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z4108⟩,⟨Z992,(R u121 Z2093 121),Z3320,Z992⟩,⟨(R u121 Z1246 121),(R u126 (R u110 Z2374 110) 126),Z3619,(R u121 Z1246 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z1319 u122 122),Z2418,Z3715⟩,⟨(R Z521 u67 67),Z1571,(R Z2752 u125 125),Z4037⟩,⟨(R u1 Z798 1),(R (R Z1901 u69 69) u97 97),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R (R Z4134 u51 51) u115 115)⟩,⟨(R Z1051 u69 69),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3384,(R Z1051 u69 69)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1405,(R (R Z2459 u46 46) u64 64),Z3776⟩,⟨Z610,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u126 Z2787 126),Z4059⟩,⟨Z873,(R u7 Z1965 7),(R u61 (R u57 Z3124 57) 61),(R (R Z4154 u51 51) u115 115)⟩,⟨(R u70 Z1102 70),Z2259,Z3491,(R u70 Z1102 70)⟩⟩,⟨⟨Z424,Z1462,(R Z2588 u122 122),Z3859⟩,⟨(R u110 (R u70 Z668 70) 110),(R (R Z1742 u66 66) u97 97),Z2835,Z4081⟩,⟨Z925,Z2011,(R u126 Z3291 126),Z925⟩,⟨(R u71 Z1155 71),(R u110 Z2307 110),Z3572,(R u71 Z1155 71)⟩⟩,⟨⟨Z474,Z1512,(R Z2696 u115 115),Z4016⟩,⟨(R u71 Z726 71),Z1831,Z2886,Z4115⟩,⟨Z999,(R u121 Z2109 121),Z3331,Z999⟩,⟨(R u121 Z1255 121),Z2384,Z3641,(R u121 Z1255 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z1344 u25 25) u28 28) u59 59),Z2422,Z3722⟩,⟨Z528,Z1576,Z2757,Z4043⟩,⟨(R u65 Z828 65),(R u6 Z1921 6),Z3097,Z4139⟩,⟨(R u6 Z1060 6),(R Z2217 u123 123),Z3412,(R u6 Z1060 6)⟩⟩,⟨⟨(R u1 Z379 1),Z1415,Z2486,Z3783⟩,⟨Z619,Z1698,(R u126 Z2794 126),Z4066⟩,⟨Z880,(R u7 Z1978 7),(R u126 (R u110 Z3204 110) 126),Z4159⟩,⟨(R u7 Z1113 7),Z2266,Z3510,(R u7 Z1113 7)⟩⟩,⟨⟨Z437,(R Z1477 u125 125),Z2684,Z3863⟩,⟨(R u70 Z676 70),Z1751,Z2846,Z4085⟩,⟨(R (R Z947 u67 67) u115 115),Z2025,Z3296,(R (R Z947 u67 67) u115 115)⟩,⟨(R u32 Z1174 32),(R u126 (R u110 Z2358 110) 126),Z3579,(R u32 Z1174 32)⟩⟩,⟨⟨Z487,(R u126 Z1517 126),(R Z2723 u49 49),Z4021⟩,⟨(R u71 Z732 71),Z1847,Z2907,Z4119⟩,⟨Z1004,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3339,Z1004⟩,⟨(R u121 Z1261 121),Z2388,Z3652,(R u121 Z1261 121)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1360,Z2430,Z3758⟩,⟨Z574,(R Z1582 u96 96),Z2766,Z4051⟩,⟨Z840,(R u110 (R u70 Z1940 70) 110),(R (R Z3101 u122 122) u123 123),Z4143⟩,⟨(R u6 Z1076 6),(R Z2222 u123 123),Z3430,(R u6 Z1076 6)⟩⟩,⟨⟨(R u65 Z403 65),(R Z1422 u96 96),(R (R Z2537 u97 97) u115 115),Z3823⟩,⟨(R Z628 u69 69),Z1707,Z2806,(R (R Z4071 u51 51) u115 115)⟩,⟨Z889,(R u71 Z1994 71),Z3245,Z889⟩,⟨(R u7 Z1130 7),Z2271,Z3521,(R u7 Z1130 7)⟩⟩,⟨⟨Z451,Z1481,Z2688,Z3870⟩,⟨(R u7 Z688 7),(R (R (R Z1795 u67 67) u97 97) u115 115),(R Z2855 u115 115),Z4102⟩,⟨(R (R Z973 u28 28) u52 52),Z2049,(R Z3315 u96 96),(R (R Z973 u28 28) u52 52)⟩,⟨Z1190,(R u126 (R u110 Z2367 110) 126),Z3613,Z1190⟩⟩,⟨⟨(R Z496 u3 3),Z1534,Z2738,Z4025⟩,⟨(R u32 Z751 32),Z1851,(R u121 Z2942 121),Z4124⟩,⟨Z1032,(R u110 Z2150 110),Z3353,Z1032⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),Z2394,Z3661,(R (R (R Z1291 u25 25) u28 28) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2113616 ok2113616)
