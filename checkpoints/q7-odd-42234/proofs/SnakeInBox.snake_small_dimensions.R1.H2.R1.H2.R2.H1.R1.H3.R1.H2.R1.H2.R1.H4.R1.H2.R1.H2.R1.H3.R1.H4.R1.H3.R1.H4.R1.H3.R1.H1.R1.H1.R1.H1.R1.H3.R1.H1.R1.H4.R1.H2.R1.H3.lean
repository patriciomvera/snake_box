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
private def s2115161 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195211) (lf 155653) (lf 155653)) (node (lf 10994520702001000833058) (lf 15301656676) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 129207314800843) (lf 13429720636300764741676)) (node (node (lf 29138736029715) (lf 3424633) (lf 29138736029715) (lf 29138736029715)) (lf 797232803100295312) (lf 1744981) (lf 141303419314353)) (node (node (lf 50029725442067) (lf 12483436602) (lf 50029725442067) (lf 50029725442067)) (lf 855787295844221098) (lf 14698586269) (lf 3162371)) (node (node (lf 2886000675) (lf 139650057355316) (lf 2886000675) (lf 2886000675)) (lf 1663175) (lf 15772459235) (lf 3309861))) (node (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315234853) (lf 15906480325) (lf 15906676909)) (node (node (lf 116560313417877) (lf 3473791) (lf 116560313417877) (lf 116560313417877)) (lf 103916265447589) (lf 188022327394326) (lf 3080313)) (node (node (lf 10478020867438799962132) (lf 15704662122) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 12685107381) (lf 53332690001999) (lf 3227913)) (node (node (lf 125906229469349) (lf 119859250413626) (lf 125906229469349) (lf 125906229469349)) (lf 15369609413) (lf 1044961022799544484) (lf 3391789))) (node (node (node (lf 1417373) (lf 3424613) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 13893198023) (lf 69826438324271)) (node (node (lf 118209782161559) (lf 15301640197) (lf 118209782161559) (lf 118209782161559)) (lf 105015642841239) (lf 123709622509721) (lf 1702429935492874298)) (node (node (lf 4228112407) (lf 125354526933016) (lf 4228112407) (lf 4228112407)) (lf 34638576148527) (lf 140202833862871) (lf 3522835)) (node (node (lf 88859811084653856798556166) (lf 136352864600136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117661570236615) (lf 136905372803241) (lf 3506487))) (node (node (node (lf 1695919) (lf 3309933) (lf 1695919) (lf 1695919)) (lf 12819226791) (lf 101553901283135817486237712) (lf 1144046262788145326)) (node (node (lf 101715094462613) (lf 15033171975) (lf 101715094462613) (lf 101715094462613)) (lf 833265998702641304) (lf 9150562459341049888920) (lf 140754603065566)) (node (node (lf 53328528793629) (lf 128654135607336) (lf 53328528793629) (lf 53328528793629)) (lf 1144019321196232862) (lf 9371950412022486253726) (lf 3522841)) (node (node (lf 128104447402149) (lf 131955757547606) (lf 128104447402149) (lf 128104447402149)) (lf 128107668906181) (lf 131407411765419) (lf 3178821)))) (node (node (node (node (lf 73733) (lf 3260753) (lf 73733) (lf 73733)) (node (lf 129204361732267) (lf 139653278580836) (lf 129204361732267) (lf 129204361732267)) (lf 5436448843) (lf 132507057873069)) (node (node (lf 29139004497941) (lf 3539321) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 186922681532436) (lf 9445818464107209818288)) (node (node (lf 102815008792731) (lf 14228267092) (lf 102815008792731) (lf 102815008792731)) (lf 855786745484361882) (lf 1843413) (lf 3227907)) (node (node (lf 55528088969251) (lf 117659958689846) (lf 55528088969251) (lf 55528088969251)) (lf 1859787) (lf 59930162274341) (lf 3227943))) (node (node (node (lf 109962438246537) (lf 3277151) (lf 109962438246537) (lf 109962438246537)) (lf 11611234469) (lf 5436465223) (lf 69826572574827)) (node (node (lf 30238650343447) (lf 139269) (lf 30238650343447) (lf 30238650343447)) (lf 828761849185206420) (lf 122609976533143) (lf 136904835801273)) (node (node (lf 1286299) (lf 16644186232) (lf 1286299) (lf 1286299)) (lf 12685058205) (lf 69825498701855) (lf 3244301)) (node (node (lf 125356406538405) (lf 128655343566906) (lf 125356406538405) (lf 125356406538405)) (lf 1026937276964864197) (lf 196819964190790) (lf 3260721))) (node (node (node (lf 253969) (lf 3359079) (lf 253969) (lf 253969)) (lf 7449468971) (lf 16040714439) (lf 110621361578709332567638062)) (node (node (lf 117659959230615) (lf 16643981317) (lf 117659959230615) (lf 117659959230615)) (lf 855785096552431766) (lf 136904298930389) (lf 1941693)) (node (node (lf 10805829787) (lf 136349643374616) (lf 10805829787) (lf 10805829787)) (lf 69823216672799) (lf 122610245099727) (lf 3277077)) (node (node (lf 12215189671) (lf 123159530176596) (lf 12215189671) (lf 12215189671)) (lf 44535120453641) (lf 1117024664621449384) (lf 3195197))) (node (node (node (lf 270353) (lf 3309935) (lf 270353) (lf 270353)) (lf 1450033) (lf 132505178579145) (lf 62129856946225)) (node (node (lf 119309428007063) (lf 16107044871) (lf 119309428007063) (lf 119309428007063)) (lf 1116994424494424216) (lf 6376087579) (lf 140203706269886)) (node (node (lf 2214830105) (lf 100067638165556) (lf 2214830105) (lf 2214830105)) (lf 4228259873) (lf 1585320401457250336) (lf 3277083)) (node (node (lf 101716168319113) (lf 125358956118106) (lf 101716168319113) (lf 101716168319113)) (lf 8560226109437932765320) (lf 1071986469458493610) (lf 3162439)))) (node (node (node (node (lf 73735) (lf 3424597) (lf 73735) (lf 73735)) (node (lf 128654538801323) (lf 17046683750) (lf 128654538801323) (lf 128654538801323)) (lf 7315497029) (lf 15906726093)) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 169328817643556) (lf 14295916693) (lf 1859763)) (node (node (lf 119857371906203) (lf 14630920282) (lf 119857371906203) (lf 119857371906203)) (lf 4094124061) (lf 1745101) (lf 3416479)) (node (node (lf 29140078370853) (lf 12214648886) (lf 29140078370853) (lf 29140078370853)) (lf 55530505183301) (lf 1603340847750348836) (lf 3424553))) (node (node (node (lf 368645) (lf 3408225) (lf 368645) (lf 368645)) (lf 12685025453) (lf 6375989323) (lf 62129856897103)) (node (node (lf 47830836371475) (lf 12080021509) (lf 47830836371475) (lf 47830836371475)) (lf 34638307581975) (lf 999917878962077846) (lf 136904768684216)) (node (node (lf 12684861589) (lf 98966247473176) (lf 12684861589) (lf 12684861589)) (lf 4228341807) (lf 69825364418639) (lf 3162383)) (node (node (lf 30239724216359) (lf 116561655005256) (lf 30239724216359) (lf 30239724216359)) (lf 56630687899719) (lf 1612349146650951718) (lf 3424565))) (node (node (node (lf 647199) (lf 3506535) (lf 647199) (lf 647199)) (lf 91277957943850287122169894) (lf 53331750412365) (lf 132507192090799)) (node (node (lf 18143619768341) (lf 11274616839) (lf 18143619768341) (lf 18143619768341)) (lf 136901614297269) (lf 136903762026649) (lf 8523735103)) (node (node (lf 10671579287) (lf 102265856147496) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 140202699612319) (lf 3227927)) (node (node (lf 22542605918217) (lf 131955623329876) (lf 22542605918217) (lf 22542605918217)) (lf 1477220814650114056) (lf 1925227) (lf 3326271))) (node (node (node (lf 1319057) (lf 3441009) (lf 1319057) (lf 1319057)) (lf 3288703017) (lf 8855446076609906966672) (lf 1657386792662171696)) (node (node (lf 7969822190145161576596) (lf 10201735192) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11584834534455803985946) (lf 14967070875) (lf 141304358969585)) (node (node (lf 87046200935750735069642768) (lf 117659824472116) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 175926021685280) (lf 193520556703776) (lf 3178785)) (node (node (lf 6789194545579406164104) (lf 136354072559706) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1663051) (lf 62129722712165) (lf 3342663)))) (node (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 136355548954736) (lf 3288703013) (lf 3288703013)) (lf 14027432133) (lf 132507057823917)) (node (node (lf 117110136316053) (lf 3359103) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447603) (lf 1761367) (lf 3080313)) (node (node (lf 4093878299) (lf 15302008932) (lf 4093878299) (lf 4093878299)) (lf 4094074909) (lf 53332690034775) (lf 3547567)) (node (node (lf 88253503491431971867082756) (lf 139650191573046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11953940561512800755716) (lf 130307766132901) (lf 3162411))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 14027448523) (lf 69826438324327)) (node (node (lf 84023517438318590189256710) (lf 14227767301) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 170427993604118) (lf 136903762043093) (lf 1040443)) (node (node (lf 2214846491) (lf 116558433779736) (lf 2214846491) (lf 2214846491)) (lf 4228309023) (lf 105785658223678075989245982) (lf 3293455)) (node (node (lf 56628003266595) (lf 125357748158536) (lf 56628003266595) (lf 56628003266595)) (lf 13893181639) (lf 136904835899593) (lf 3359031))) (node (node (node (lf 1433745) (lf 3441003) (lf 1433745) (lf 1433745)) (lf 16040468655) (lf 62127843418185) (lf 140203773485231)) (node (node (lf 1261025489527685140) (lf 13422362631) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101716973658265) (lf 136903761928345) (lf 141304358887647)) (node (node (lf 14966579351) (lf 119858042454056) (lf 14966579351) (lf 14966579351)) (lf 140200551833759) (lf 8265145767599913156766) (lf 3408153)) (node (node (lf 1333091880732508168) (lf 123159664394326) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 119310502125705) (lf 131407546245291) (lf 3440961))) (node (node (node (lf 1812111379) (lf 3539313) (lf 1812111379) (lf 1812111379)) (lf 97318524526761) (lf 1745107) (lf 132507192107185)) (node (node (lf 1269787) (lf 12080783412) (lf 1269787) (lf 1269787)) (lf 105015911276715) (lf 15101288661) (lf 17249018081)) (node (node (lf 1008894837821472912) (lf 12080431156) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 1630405) (lf 15101272273) (lf 3522851)) (node (node (lf 8560118009301034123400) (lf 128657893703776) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 15772262603) (lf 59930565189677) (lf 3457353))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 10994736874783114616866) (lf 128658162139236) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15772377291) (lf 132507057873125)) (node (node (lf 46730922074131) (lf 3449251) (lf 46730922074131) (lf 46730922074131)) (lf 1080961229026328720) (lf 22817710148) (lf 9445818464107210014928)) (node (node (lf 10404224882845128286226) (lf 13422362641) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844221082) (lf 1794253) (lf 3187075)) (node (node (lf 1306066984232058915) (lf 102266795671606) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 1728711) (lf 1876195) (lf 3326245))) (node (node (node (lf 110512261243017) (lf 3539287) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 1941709) (lf 8855504637150434525356)) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (lf 103916265447573) (lf 1540282755446259734) (lf 141303956185305)) (node (node (lf 10805813403) (lf 16107044881) (lf 10805813403) (lf 10805813403)) (lf 12685107373) (lf 69825498701911) (lf 3326217)) (node (node (lf 125906229502117) (lf 123157785346106) (lf 125906229502117) (lf 125906229502117)) (lf 15369674949) (lf 1062975421309026468) (lf 3440941))) (node (node (node (lf 1679517) (lf 3457381) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 14966972619) (lf 69826438291535)) (node (node (lf 118209782210711) (lf 835589) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552530086) (lf 136903762043081) (lf 2105581)) (node (node (lf 6375596055) (lf 10201382936) (lf 6375596055) (lf 6375596055)) (lf 34638576148511) (lf 123710025162911) (lf 3178773)) (node (node (lf 88859811120685952352403462) (lf 139651399532616) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1646665) (lf 132506789159081) (lf 3522871))) (node (node (node (lf 113261375897744) (lf 3342701) (lf 113261375897744) (lf 113261375897744)) (lf 16040452263) (lf 114912858317001) (lf 1144045712696787118)) (node (node (lf 119307280507029) (lf 15301640199) (lf 119307280507029) (lf 119307280507029)) (lf 1116994424628740264) (lf 9150593986187843141784) (lf 140754603065534)) (node (node (lf 2214846489) (lf 131952670539816) (lf 2214846489) (lf 2214846489)) (lf 1144019320927797406) (lf 1843297) (lf 3162395)) (node (node (lf 128105521160359) (lf 136353804124246) (lf 128105521160359) (lf 128105521160359)) (lf 128106595131529) (lf 129207851638955) (lf 3195205)))) (node (node (node (node (lf 172037) (lf 3342673) (lf 172037) (lf 172037)) (node (lf 129205167038635) (lf 15704342630) (lf 129205167038635) (lf 129205167038635)) (lf 5167996997) (lf 15906726117)) (node (node (lf 46731190542357) (lf 3162491) (lf 46731190542357) (lf 46731190542357)) (lf 102266796671155) (lf 14564368595) (lf 9445818464106941382832)) (node (node (lf 120409073885339) (lf 14362001425) (lf 120409073885339) (lf 120409073885339)) (lf 1548349) (lf 15101239453) (lf 3260675)) (node (node (lf 29140078338083) (lf 119858981978166) (lf 29140078338083) (lf 29140078338083)) (lf 1017928978064261316) (lf 195720318328900) (lf 3309863))) (node (node (node (lf 237585) (lf 3318163) (lf 237585) (lf 237585)) (lf 12684992683) (lf 6376005711) (lf 62129856929871)) (node (node (lf 47830836387863) (lf 1187845) (lf 47830836387863) (lf 47830836387863)) (lf 846776247694688404) (lf 999917878962176198) (lf 140754200363224)) (node (node (lf 10805813397) (lf 17046683665) (lf 10805813397) (lf 10805813397)) (lf 851282596235411612) (lf 52232909938767) (lf 3260685)) (node (node (lf 125356406571173) (lf 131953878499386) (lf 125356406571173) (lf 125356406571173)) (lf 1630279) (lf 196819964190758) (lf 3309873))) (node (node (node (lf 385041) (lf 3408231) (lf 385041) (lf 385041)) (lf 4228243495) (lf 16040845519) (lf 110621361574202983892762670)) (node (node (lf 963870386419859607) (lf 17046683653) (lf 963870386419859607) (lf 963870386419859607)) (lf 855784546461073558) (lf 123709622493337) (lf 17181802684)) (node (node (lf 10805829783) (lf 139648178307096) (lf 10805829783) (lf 10805829783)) (lf 96114251522628260181950494) (lf 140202699612375) (lf 3326229)) (node (node (lf 12215238823) (lf 125358553464916) (lf 12215238823) (lf 12215238823)) (lf 44535120437257) (lf 1080992018976014504) (lf 3277117))) (node (node (node (lf 401425) (lf 3342703) (lf 401425) (lf 401425)) (lf 3288719401) (lf 132506252353737) (lf 62129856716849)) (node (node (lf 119309428007061) (lf 16643981319) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 1558297154224209946) (lf 17249067257)) (node (node (lf 53328528777241) (lf 102266661453876) (lf 53328528777241) (lf 53328528777241)) (lf 4094042145) (lf 193520556818464) (lf 3326235)) (node (node (lf 128105521160357) (lf 14630568026) (lf 128105521160357) (lf 128105521160357)) (lf 8560262138234951729288) (lf 1062978719843958954) (lf 3211591)))) (node (node (node (node (lf 188423) (lf 3473749) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 131957099724906) (lf 1417261) (lf 1417261)) (lf 14027432139) (lf 15906726061)) (node (node (lf 83418980732527781374738436) (lf 3277179) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 169328817643540) (lf 14564368533) (lf 1728691)) (node (node (lf 119859250954395) (lf 15033171985) (lf 119859250954395) (lf 119859250954395)) (lf 33539064504365) (lf 1745053) (lf 3449251)) (node (node (lf 55528357437477) (lf 128655075131446) (lf 55528357437477) (lf 55528357437477)) (lf 55531042054213) (lf 128108474425541) (lf 3457321))) (node (node (node (lf 368669) (lf 3440993) (lf 368669) (lf 368669)) (lf 15906250925) (lf 6375989319) (lf 62129856897071)) (node (node (lf 47832446984211) (lf 12214255621) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036613654) (lf 999917328870719638) (lf 1153058409375531192)) (node (node (lf 1286293) (lf 100065759117336) (lf 1286293) (lf 1286293)) (lf 4228341791) (lf 69825364418591) (lf 3211535)) (node (node (lf 56628003282983) (lf 117661166649416) (lf 56628003282983) (lf 56628003282983)) (lf 56630687948871) (lf 136905372803301) (lf 3473717))) (node (node (node (lf 647215) (lf 3539303) (lf 647215) (lf 647215)) (lf 11879702699) (lf 53331750412361) (lf 140203907735759)) (node (node (lf 13745439023113) (lf 12080021511) (lf 13745439023113) (lf 13745439023113)) (lf 101717107875993) (lf 136904298930377) (lf 8523604031)) (node (node (lf 12819095707) (lf 109962437656616) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 140202699579599) (lf 3277079)) (node (node (lf 26940786647049) (lf 136353669906516) (lf 26940786647049) (lf 26940786647049)) (lf 1477224663142154248) (lf 7449976939) (lf 3350935))) (node (node (node (lf 1450129) (lf 3457393) (lf 1450129) (lf 1450129)) (lf 7583703085) (lf 8855446076609772716176) (lf 1657386792661942320)) (node (node (lf 7969822186296669536392) (lf 11274616849) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105016045559987) (lf 14698569883) (lf 141304358969569)) (node (node (lf 123705863938201) (lf 119858847760436) (lf 123705863938201) (lf 123705863938201)) (lf 1441185969645944864) (lf 15101321433) (lf 3211553)) (node (node (lf 8560118009301034123428) (lf 139652607492186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1486237360290627659) (lf 62129722712141) (lf 3375433)))) (node (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094042157) (lf 139654083887216) (lf 4094042157) (lf 4094042157)) (lf 1712333) (lf 16175177933)) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740181) (lf 52232641372183) (lf 3080313)) (node (node (lf 2214830101) (lf 835601) (lf 2214830101) (lf 2214830101)) (lf 11658617006051033448476) (lf 53332690034767) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 109963645616186) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 13758963909) (lf 128108474179749) (lf 3195179))) (node (node (node (lf 1286289) (lf 3539297) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 14027448519) (lf 61030076833871)) (node (node (lf 84023517546408279781031942) (lf 14362001413) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396149973036613654) (lf 119311441764505) (lf 876635)) (node (node (lf 2214846487) (lf 117657945423896) (lf 2214846487) (lf 2214846487)) (lf 8523341879) (lf 123710025195735) (lf 3326223)) (node (node (lf 56628540137507) (lf 13422608456) (lf 56628540137507) (lf 56628540137507)) (lf 14430052551) (lf 136904835899561) (lf 3408183))) (node (node (node (lf 1695889) (lf 3506539) (lf 1695889) (lf 1695889)) (lf 11745452199) (lf 62128917192781) (lf 1144046262788374734)) (node (node (lf 1261021641035644936) (lf 14227767303) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 136901614280873) (lf 9150593986187843240136) (lf 141304358887615)) (node (node (lf 14966841503) (lf 123156577386536) (lf 14966841503) (lf 14966841503)) (lf 860289795624386718) (lf 9371954918371161194654) (lf 3424537)) (node (node (lf 1333091880732491784) (lf 125358687682646) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 128106595147913) (lf 130307900334251) (lf 3506497))) (node (node (node (lf 1812127763) (lf 3252619) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 14698602707) (lf 141303419363561)) (node (node (lf 17044376608787) (lf 12214255633) (lf 17044376608787) (lf 17044376608787)) (lf 105015911276699) (lf 1843419) (lf 17248952545)) (node (node (lf 1008894837687255184) (lf 128654940913716) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 1663173) (lf 17248821465) (lf 3178789)) (node (node (lf 8560118009301034107016) (lf 131956428636256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 129207314784459) (lf 62129722662989) (lf 3490121))))) (node (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 10994736881380318609451) (lf 131956697071716) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1053962173398221003) (lf 16175177963)) (node (node (lf 46731190509587) (lf 3473785) (lf 46731190509587) (lf 46731190509587)) (lf 12282405043) (lf 22817710100) (lf 9445818464107210014896)) (node (node (lf 10404368998033204142098) (lf 13422960712) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844155546) (lf 1794205) (lf 3195139)) (node (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (lf 1859783) (lf 1925347) (lf 3162407))) (node (node (node (lf 92369178460297) (lf 3359067) (lf 92369178460297) (lf 92369178460297)) (lf 90673421238059478307651620) (lf 1695823) (lf 1957999)) (node (node (lf 30238247673875) (lf 3539327) (lf 30238247673875) (lf 30238247673875)) (lf 846777897163571364) (lf 122610110881943) (lf 141303956185273)) (node (node (lf 10537361557) (lf 16107315312) (lf 10537361557) (lf 10537361557)) (lf 12685107357) (lf 53332690001951) (lf 3178765)) (node (node (lf 98967590600869) (lf 125356808634426) (lf 98967590600869) (lf 98967590600869)) (lf 125907840344261) (lf 1062977070777794724) (lf 3457327))) (node (node (node (lf 1679533) (lf 3506533) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 16040714443) (lf 69826438291503)) (node (node (lf 100066162573463) (lf 15704342533) (lf 100066162573463) (lf 100066162573463)) (lf 855785096552530070) (lf 119311441666201) (lf 17248919741)) (node (node (lf 6375858207) (lf 128653061865496) (lf 6375858207) (lf 6375858207)) (lf 69823216705591) (lf 140202833862863) (lf 3195157)) (node (node (lf 100617059377319) (lf 117661971955796) (lf 100617059377319) (lf 100617059377319)) (lf 44535120453701) (lf 136904835670185) (lf 3391803))) (node (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (lf 16040583343) (lf 132505178595529) (lf 1974385)) (node (node (lf 101715094462601) (lf 835591) (lf 101715094462601) (lf 101715094462601)) (lf 1116994424628740248) (lf 9150593986187708924056) (lf 140754602934462)) (node (node (lf 53328528793625) (lf 136350717116456) (lf 53328528793625) (lf 53328528793625)) (lf 4228358193) (lf 53332689952801) (lf 3195163)) (node (node (lf 128104447402121) (lf 139652339056726) (lf 128104447402121) (lf 128104447402121)) (lf 8560262142083443769540) (lf 1071986469458690250) (lf 3227973)))) (node (node (node (node (lf 303109) (lf 3375445) (lf 303109) (lf 303109)) (node (lf 129205167055019) (lf 16107044966) (lf 129205167055019) (lf 129205167055019)) (lf 5436448837) (lf 130307900350669)) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (lf 1482805) (lf 119311307530437) (lf 9445818463007429755056)) (node (node (lf 120409073901723) (lf 14362484822) (lf 120409073901723) (lf 120409073901723)) (lf 4094124085) (lf 1843405) (lf 3326211)) (node (node (lf 55528357404707) (lf 123157516910646) (lf 55528357404707) (lf 55528357404707)) (lf 1613893) (lf 195720318328868) (lf 3375401))) (node (node (node (lf 368657) (lf 3342687) (lf 368657) (lf 368657)) (lf 15906218155) (lf 7449747535) (lf 62129856929839)) (node (node (lf 47832447000599) (lf 10200743941) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163456660) (lf 999917878962176150) (lf 140754200363192)) (node (node (lf 12684894365) (lf 17046839422) (lf 12684894365) (lf 12684894365)) (lf 1564735) (lf 69825364451415) (lf 3293453)) (node (node (lf 1368103) (lf 136351925076026) (lf 1368103) (lf 1368103)) (lf 47834058006599) (lf 1612349146650951718) (lf 3375413))) (node (node (node (lf 647185) (lf 3424615) (lf 647185) (lf 647185)) (lf 7449468967) (lf 8781650092566125297862) (lf 140203907735787)) (node (node (lf 117659959279767) (lf 1187847) (lf 117659959279767) (lf 117659959279767)) (lf 101717107974313) (lf 136903762026697) (lf 2089087)) (node (node (lf 12819112095) (lf 98967321215016) (lf 12819112095) (lf 12819112095)) (lf 105015911309487) (lf 122610245099679) (lf 3162391)) (node (node (lf 1384489) (lf 14227914836) (lf 1384489) (lf 1384489)) (lf 1477224663142154308) (lf 1117020815994978472) (lf 3277119))) (node (node (node (lf 663569) (lf 3375473) (lf 663569) (lf 663569)) (lf 62125695688745) (lf 8265082710607389065360) (lf 62129722499121)) (node (node (lf 6789122479188201341064) (lf 17046683655) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094124075) (lf 14967070931) (lf 17249067249)) (node (node (lf 6509830173) (lf 109963242962996) (lf 6509830173) (lf 6509830173)) (lf 1441185969645944864) (lf 1585320401457250336) (lf 3490077)) (node (node (lf 128104447385737) (lf 128657491050586) (lf 128104447385737) (lf 128104447385737)) (lf 8560262142083443769480) (lf 1071985919098699946) (lf 3227975)))) (node (node (node (node (lf 319495) (lf 3490133) (lf 319495) (lf 319495)) (node (lf 3288703019) (lf 136355146301546) (lf 3288703019) (lf 3288703019)) (lf 1679563) (lf 16175177957)) (node (node (lf 99516339658901) (lf 3309947) (lf 99516339658901) (lf 99516339658901)) (lf 169328347742228) (lf 14295802005) (lf 15168323762)) (node (node (lf 1286173) (lf 15033573472) (lf 1286173) (lf 1286173)) (lf 33539064504349) (lf 1008926177527169180) (lf 3482023)) (node (node (lf 55528894308389) (lf 131953610063926) (lf 55528894308389) (lf 55528894308389)) (lf 55531042086981) (lf 128108474425509) (lf 3506473))) (node (node (node (lf 630813) (lf 3473761) (lf 630813) (lf 630813)) (lf 12684992677) (lf 7449731143) (lf 69826572574799)) (node (node (lf 47832447049751) (lf 12482723845) (lf 47832447049751) (lf 47832447049751)) (lf 170428463505446) (lf 123709622509781) (lf 1040491)) (node (node (lf 1548445) (lf 102264782405656) (lf 1548445) (lf 1548445)) (lf 8523341883) (lf 105784551419033653416149022) (lf 3244303)) (node (node (lf 56628540153895) (lf 119860189937736) (lf 56628540153895) (lf 56628540153895)) (lf 12027664488512367419398) (lf 132506789388489) (lf 3506485))) (node (node (node (lf 9961593105864873607174) (lf 3359083) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702695) (lf 62128917192783) (lf 140203907735727)) (node (node (lf 18143619768329) (lf 12214255623) (lf 18143619768329) (lf 18143619768329)) (lf 136901614297257) (lf 123709622395033) (lf 69826438225983)) (node (node (lf 14966579355) (lf 116559507521576) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 140202699579551) (lf 3326231)) (node (node (lf 1333091880732508196) (lf 139652204838996) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1477224663142137864) (lf 7449960491) (lf 3375425))) (node (node (node (lf 1712273) (lf 3482023) (lf 1712273) (lf 1712273)) (lf 7583703081) (lf 14430150867) (lf 1657386792527724592)) (node (node (lf 7969822190145161576584) (lf 11275477032) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105016045559979) (lf 14698504347) (lf 141304358904033)) (node (node (lf 725166411895472272) (lf 123157382692916) (lf 725166411895472272) (lf 725166411895472272)) (lf 175926021586976) (lf 17248821471) (lf 3359011)) (node (node (lf 8560081976655523119240) (lf 125359358771296) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1486246156383649867) (lf 62129722712109) (lf 3408201)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7315267629) (lf 139654620758136) (lf 7315267629) (lf 7315267629)) (lf 15906513101) (lf 16175177901)) (node (node (lf 98966516727957) (lf 3408255) (lf 98966516727957) (lf 98966516727957)) (lf 103915996995749) (lf 188022797295686) (lf 3080313)) (node (node (lf 4093911069) (lf 1187942) (lf 4093911069) (lf 4093911069)) (lf 103916399665325) (lf 69825498701915) (lf 3178761)) (node (node (lf 99517413531813) (lf 116560715481146) (lf 99517413531813) (lf 99517413531813)) (lf 14295834821) (lf 1062977070778040516) (lf 3244331))) (node (node (node (lf 1417361) (lf 3375461) (lf 1417361) (lf 1417361)) (lf 1433647) (lf 14966989007) (lf 61030076833839)) (node (node (lf 100615985504407) (lf 14630469637) (lf 100615985504407) (lf 100615985504407)) (lf 101717107957911) (lf 123709622509769) (lf 876603)) (node (node (lf 4228128799) (lf 119856968712216) (lf 4228128799) (lf 4228128799)) (lf 8523341871) (lf 140202833862875) (lf 3358995)) (node (node (lf 56628540203047) (lf 128656283091016) (lf 56628540203047) (lf 56628540203047)) (lf 118211393167559) (lf 128108474212521) (lf 3424567))) (node (node (node (lf 1433759) (lf 3178861) (lf 1433759) (lf 1433759)) (lf 12819226795) (lf 62128917192777) (lf 1144046262788374702)) (node (node (lf 1261025489527685128) (lf 14362001415) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614280857) (lf 8265118743802991411352) (lf 141304358756543)) (node (node (lf 8191210140627843104918) (lf 125355600674856) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1144019321196298414) (lf 9371954918371161129118) (lf 3473689)) (node (node (lf 101716168335525) (lf 14362132566) (lf 101716168335525) (lf 101716168335525)) (lf 119311039013061) (lf 130307900137643) (lf 3522881))) (node (node (node (lf 1234000593027235859) (lf 3375481) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132503030849705) (lf 1761491) (lf 141303419347177)) (node (node (lf 32437673631771) (lf 12215001142) (lf 32437673631771) (lf 32437673631771)) (lf 105015911211163) (lf 14698586317) (lf 141303956250849)) (node (node (lf 2617548835) (lf 131953475846196) (lf 2617548835) (lf 2617548835)) (lf 1728709) (lf 17248821409) (lf 3195173)) (node (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (lf 14698537163) (lf 62129722662957) (lf 3539273))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3211601) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 102816082665643) (lf 136354743648356) (lf 102816082665643) (lf 102816082665643)) (lf 1679437) (lf 132507057873101)) (node (node (lf 46732801122323) (lf 3506553) (lf 46732801122323) (lf 46732801122323)) (lf 12550840499) (lf 186922681532436) (lf 8892402629997261095088)) (node (node (lf 10404369013426501156891) (lf 14227767313) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 846779546229620890) (lf 15101239501) (lf 3219847)) (node (node (lf 29139809902627) (lf 116560447045686) (lf 29139809902627) (lf 29139809902627)) (lf 1728715) (lf 1876069) (lf 3211559))) (node (node (node (lf 109961364504713) (lf 3391835) (lf 109961364504713) (lf 109961364504713)) (lf 11879686315) (lf 5436465227) (lf 62129856929895)) (node (node (lf 47830433718291) (lf 57349) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163571348) (lf 122609976631447) (lf 141303956054201)) (node (node (lf 12684861595) (lf 16643981329) (lf 12684861595) (lf 12684861595)) (lf 12685058221) (lf 69825498701903) (lf 3195149)) (node (node (lf 125355869667493) (lf 12483084346) (lf 125355869667493) (lf 125355869667493)) (lf 125908377215173) (lf 61029808136231) (lf 3178801))) (node (node (node (lf 112161730035856) (lf 3539301) (lf 112161730035856) (lf 112161730035856)) (lf 3154468903) (lf 14966972615) (lf 110620845065368920025317422)) (node (node (lf 117658348617879) (lf 16107044869) (lf 117658348617879) (lf 117658348617879)) (lf 828762948696850582) (lf 136903762043033) (lf 2105533)) (node (node (lf 86441664369572614550798358) (lf 131951596797976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823216672815) (lf 140202833862815) (lf 3227925)) (node (node (lf 11678318759) (lf 119860995244116) (lf 11678318759) (lf 11678318759)) (lf 40136939708425) (lf 1117024664621449416) (lf 3440955))) (node (node (node (lf 139273) (lf 3285391) (lf 139273) (lf 139273)) (lf 8781505959783715651750) (lf 123709085556937) (lf 62129856946257)) (node (node (lf 119307280507017) (lf 15704342535) (lf 119307280507017) (lf 119307280507017)) (lf 1116994424628641944) (lf 1794139) (lf 1153061708313116862)) (node (node (lf 6509830175) (lf 139649252048936) (lf 6509830175) (lf 6509830175)) (lf 4228358177) (lf 193520556818512) (lf 3244315)) (node (node (lf 101716705222821) (lf 123159932829786) (lf 101716705222821) (lf 101716705222821)) (lf 7969930299079227113608) (lf 1071986469458690218) (lf 3342661)))) (node (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (node (lf 102266259734699) (lf 16643981414) (lf 102266259734699) (lf 102266259734699)) (lf 7315529805) (lf 130307900350637)) (node (node (lf 46732801187861) (lf 3195259) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 14295916741) (lf 1859795)) (node (node (lf 102265185861787) (lf 14630469649) (lf 102265185861787) (lf 102265185861787)) (lf 4094124077) (lf 1843357) (lf 3350935)) (node (node (lf 55528894275619) (lf 125356540198966) (lf 55528894275619) (lf 55528894275619)) (lf 46734412161093) (lf 195719848296484) (lf 3408169))) (node (node (node (lf 630801) (lf 3375457) (lf 630801) (lf 630801)) (lf 11879686309) (lf 5302214727) (lf 69826572574823)) (node (node (lf 30238650327059) (lf 11274616837) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 972895731106496662) (lf 140754200232120)) (node (node (lf 1319069) (lf 92369177608216) (lf 1319069) (lf 1319069)) (lf 4228341815) (lf 52232909938719) (lf 3326221)) (node (node (lf 56627600613411) (lf 139650460008506) (lf 56627600613411) (lf 56627600613411)) (lf 56630151028807) (lf 196819494158374) (lf 3391797))) (node (node (node (lf 385055) (lf 3457383) (lf 385055) (lf 385055)) (lf 7449600047) (lf 1712209) (lf 132507192090831)) (node (node (lf 1253401) (lf 10200743943) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 119311307448473) (lf 8523735135)) (node (node (lf 14966595743) (lf 100066832859176) (lf 14966595743) (lf 14966595743)) (lf 105015911309471) (lf 140202699612367) (lf 3211543)) (node (node (lf 26940786663461) (lf 128657088397396) (lf 26940786663461) (lf 26940786663461)) (lf 12101424440460528091144) (lf 1117024664621220008) (lf 3309887))) (node (node (node (lf 1187977) (lf 3408241) (lf 1187977) (lf 1187977)) (lf 7583703087) (lf 8855378520966094717072) (lf 1657386792662171728)) (node (node (lf 7969714099905612644488) (lf 10200743953) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228341803) (lf 14967070923) (lf 17249067233)) (node (node (lf 6509830169) (lf 116560312827956) (lf 6509830169) (lf 6509830169)) (lf 175926021685296) (lf 1585320401457250336) (lf 3490079)) (node (node (lf 128105521225897) (lf 131956025983066) (lf 128105521225897) (lf 128105521225897)) (lf 8560262142083443753096) (lf 1941613) (lf 3293511)))) (node (node (node (node (lf 581639) (lf 3539285) (lf 581639) (lf 581639)) (node (lf 3020251173) (lf 139653681234026) (lf 3020251173) (lf 3020251173)) (lf 15906480331) (lf 132507057823949)) (node (node (lf 117108525703317) (lf 3416479) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674136010772) (lf 972894631594852500) (lf 2039929)) (node (node (lf 1946378261) (lf 15301640209) (lf 1946378261) (lf 1946378261)) (lf 4094074925) (lf 1826911) (lf 3514795)) (node (node (lf 55528894341157) (lf 136351656640566) (lf 55528894341157) (lf 55528894341157)) (lf 11953868503918762827780) (lf 130307766132933) (lf 3522857))) (node (node (node (lf 630829) (lf 3490145) (lf 630829) (lf 630829)) (lf 15906218149) (lf 7449862223) (lf 69826572574767)) (node (node (lf 84022336846697872777953286) (lf 13422362629) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 170428463505430) (lf 119311441764553) (lf 1040475)) (node (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (lf 4228309039) (lf 105785658228184424664121374) (lf 3260687)) (node (node (lf 30239724199971) (lf 123158724870216) (lf 30239724199971) (lf 30239724199971)) (lf 12027736546106405347334) (lf 132506789388457) (lf 3522869))) (node (node (node (lf 1302673) (lf 3391851) (lf 1302673) (lf 1302673)) (lf 12819243183) (lf 53331750395977) (lf 140203773485263)) (node (node (lf 18143619751945) (lf 12482723847) (lf 18143619751945) (lf 18143619751945)) (lf 136901614297241) (lf 136904298930329) (lf 1720444884026638398)) (node (node (lf 12819095703) (lf 117659019165736) (lf 12819095703) (lf 12819095703)) (lf 140200551833775) (lf 9371954918371161194702) (lf 3375385)) (node (node (lf 1333088032240467976) (lf 119861129461846) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 128107668906183) (lf 13355938164705535279146) (lf 3408193))) (node (node (node (lf 1543675923) (lf 3506545) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 14698586323) (lf 132507192107241)) (node (node (lf 7969822190145161560200) (lf 12080021521) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399648939) (lf 999919527894007962) (lf 17249018097)) (node (node (lf 1008894837821505680) (lf 125356405981236) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 175925887369248) (lf 15101321377) (lf 3391779)) (node (node (lf 8560118005452542083208) (lf 15033221216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 129206509478091) (lf 59930565189709) (lf 3424585)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3473751) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094009381) (lf 1679557) (lf 15906676941)) (node (node (lf 116558702772373) (lf 3441023) (lf 116558702772373) (lf 116558702772373)) (lf 99517816152213) (lf 188022797295638) (lf 3080313)) (node (node (lf 4093878293) (lf 15704342545) (lf 4093878293) (lf 4093878293)) (lf 103916399665309) (lf 53332690034719) (lf 3211529)) (node (node (lf 125905692598437) (lf 117660227125306) (lf 125905692598437) (lf 125905692598437)) (lf 15369576645) (lf 1062977070778040484) (lf 3309867))) (node (node (node (lf 1679505) (lf 3391845) (lf 1679505) (lf 1679505)) (lf 3288719403) (lf 16040730831) (lf 69826438324303)) (node (node (lf 118208171548823) (lf 15033171973) (lf 118208171548823) (lf 118208171548823)) (lf 105015777091735) (lf 136904298930391) (lf 745531)) (node (node (lf 6375612447) (lf 123155503644696) (lf 6375612447) (lf 6375612447)) (lf 8523341855) (lf 123710025162959) (lf 3391763)) (node (node (lf 88858040197222780681601030) (lf 131954818023496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14430101703) (lf 136905372803273) (lf 3473719))) (node (node (node (lf 1695903) (lf 3195245) (lf 1695903) (lf 1695903)) (lf 16040452267) (lf 101553310987325458780586000) (lf 1080995317913600174)) (node (node (lf 1261025489527668744) (lf 14630469639) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614182553) (lf 9150593986187843240088) (lf 140203773386943)) (node (node (lf 1318945) (lf 11275124776) (lf 1318945) (lf 1318945)) (lf 1144019321196298398) (lf 9371954918370892693662) (lf 3490073)) (node (node (lf 92919941079177) (lf 128657222615126) (lf 92919941079177) (lf 92919941079177)) (lf 128107132035269) (lf 131407411962027) (lf 3547567))) (node (node (node (lf 1220629) (lf 3408249) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 1794259) (lf 141303419314385)) (node (node (lf 32437539397651) (lf 12482723857) (lf 32437539397651) (lf 32437539397651)) (lf 102816351084699) (lf 1794261) (lf 1157564758855909600)) (node (node (lf 2885984291) (lf 136351522422836) (lf 2885984291) (lf 2885984291)) (lf 1859781) (lf 9445746397715736690848) (lf 3227941)) (node (node (lf 25841543503907) (lf 139653010145376) (lf 25841543503907) (lf 25841543503907)) (lf 15772278987) (lf 13429734148749316948012) (lf 3162443))))))
set_option maxRecDepth 524288 in
private def p2115161 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd542aa86e894e31cf41fb820b122a1054289804694d71cf41fb820b122a1adc4f383fb15091e8648a83f70e7a082c3d0832514d5298e03f82948f431cf43d0835514e11e861fb873d0416245420a8047025214144f3811514c617841f8820d03fa0bac48988bf0dc60c0c37486eb0dda0a1c28b844313fa27ec4ba8063090a120c34c8137010e0e5443e887f0e361c4441287a109d6040c3b187030e4a00e42fe8317032e09cc1124a6387ee1cf42f0820d0416245420a80470a0a279c35b89ff14ce1b8c370835514c5299e407871110fe1a6437589fc94c7110c031473d87ee083448a873d15121a3c349847d08fe279c35b89ff14c617942f78a350c1618144fa89fb15160c0c1aa835100c6299c4c64a9d8726162c421871510262a8a548c7151085299e212832d022a276434984790706272454886e10266145c5338a9d1542162c2c68393030a26dc15585c512ea06544ad4aa1907a210c38d87150f72204c5518aa1136d2a9605682b695470e4c2414aa18b8a27dc4ad8a9f836a0ad254ec6ab13ee2a7441e871b0f72206415b849d015a0ec449f84d9136d2a762c5858d072606144db82ab09b225d454dc93f153302b454bc08d152b127c2428a7f94fe2062533c9d91226238445f89fd0d3e21f443f871b0e221ee441f82b7056a163405980b502fa001c3828a6713ed2a46196891311c222fc36e86eb089a27f4227869910fa21fc440871b0e221c4c3dc883f10e20adc15a858b0b1a19d4059817d072a09cc5294a8b951211fc3478a630bca245451a810914e5298e1fb8a8908fe279c35b89ff08fa2764349873d0416245448988e1117e18942ec8a630c9a1b2c09b835513f627dc375830313fa04240a88699008e21f443f888108f2101c38d87110e262724424880f10e2120c24285ab0b5206b41d883b3059626340dd81bd00aa1cc439987030e0e1c943f088050e0a0e6422f80070cde02142fe803895130fdc54482ff1516177c34a4a8b922a04a451a8a8c95132a2c54484f713ce1adc4ff8a9115271b0c3704a9195162a362c285e4951724541fb873d151213dc4f386b713fe082c31285df0bb227dc36586eb13fa1a6c43e887f0e361c44424880f0b520eac1c5838d083e011c28984831391176e2ed869495131cf41fb820b1512279c35b89ff151a2a2c547c5d90db21b2a546c6910bb61b2c36e83029517179436186e305f21a52544c915150f140c542c505008d29962a8854f00c51cf639e89ff07ee0bd417b830b04162454192832114ea011c5328a6e94ef1c443d7829294df161434a4a65880e25d448a868f08fa17944ec862514c604dc4fb8a650dca144420f851702b2272453b89fd0d3a29bc43f808714f71c44407848494ef25d447088bf14fa27d451b89b714f61eb43da871b0e2e212440a85ab035a0b2c4c681bb037a29dc0038a83810e121251bc3b1072628dc540c48314ff1c6c4064a7d8b4616742dd81a494f70a441498185011a168c49f89f509b2065435782df12b529de48988e10e021c1438187070e4a1ccc02a83b314ee0a443d68a798e3628da53bc913117e06142d189f5032e16a401c8849011e1c6c3d6829294df276448988e1117e1a7443e887f0e361c4440c88490f5e12742d58291076606b40be8a6e94cb1bac4fe869910fa21fc38d871110921ebc2d58291052605f45324a6f800e0b2c382898d14cf1c1c0de8a2894cb0614347891311c222fc23c837d1392168c047808713ea2946003819714a11cf61fb820b122a1adc4f3832514cd0fde48a873d14ca1a4418383f713fe1adc4f38a6d864a0c8c533c503008d0fde1fb873d14ca1a441838309122a0d545318a750bd10fde39e8a650d220c1c184891514ce27fc1aa835300c60fdc5364a658e7a245453289ff14ee298c2f68a6f14e20c12537c91514dd29de53289ff0e7a24541aa830514df29bc2f58a75864a28d2537c91507f229b61928323008d299648a86b713ce100c5324a67864a299a532c5eb0a0a28d220bc5e70bda08e420b80468e7b1cf40938915146a29b239eca7514e6279c35b89ff14de27f42c280f9122a244c47088bf026e04241aa815502a228d41808a650bce1a4c144828707e218944c6897513ee10541bd83810a2a12cc34d89d910fa1c6c39e8825109213ac2d585a90a56126c0dd81bd076201544db87330e0e1c14003807d010201fc49f84cf092d29be53782fb14ea279c53986b702aa29a44ff4a75922a042c51a8a5494df1614180815314de29c42f64a7382520442538c91508060ffc4f380630d6e0d4c4ff4a6f82a6245413280630cae11144ff8a650d6e279c0858a3494db299448a8127064629ae20a804694d31bac3724a67922a1adc4f3832307f6011a532c5850bd5298e32c865700c529863998a5f80721c1c3934a5d8c4e27da52dc9f714b3189c2d54a578e02001a52ac585080617aa529c00714a300e43808a4f911a1c92526c69f056a292e43e8a4991361ee2523c6eb0dc128ee51d8730948b1bac3714a439032290638d8a3f90fa1a6251ec45f0ffe28ee446880494731c6c1d88a37909216a251ac6130c22011a519c69b13f928c61c989b6945f0ff41c54a2d837606f4515c00700aa1c14448873294531ccc02a4a278d7e268a512c37f06f61792511c4b3075616ba510c0c1095d287e14f83a3092d) (q (ReplayFast.packedGroup 6 0x9ac1d881c2976b1a442f34baf814622ec5d788bf097e2cdc46586b7117a2df623d8b7c976705bc06f4bb18df222fa5d7c00f001600240b780df0eb21d6c3888713101e20cc24388b9156e145c2b54bad973e23025c5cb8b09112d86407889710612d663fa878f001e00340048b6103ae0f54457845d16b12eae22e83d497530b443584ba797222e7a3cbc7190f2d1e464418790974b2c3c55d4ba38a4e1b5a5d0c7b90e361e340eb4b9f801e00342c74b9d835a075a5bbc61b16ed2b7656e8850973718bc2d44b99876216ba5cbc62f0b552d36007800915920b440d686ad16aa2d325cac28906a20c0a5c9c00f001a002435786ab05aa16fc2dc88af118e230413a81db0b1e2e465bc878e971f290444c4b218dc62c843724b8d84c2018a5c5c811171315c45c3c71310652e1616886ae97072e043eb4b55801a00242e28b549703225c3d74b61801e00245b083d516ff11744634b7d8a7612b25bdc7f516f3225c41f4b778c3a011a5bac2b516e729243c64b718d3a037c4438b6f90721d7a5b6cabf105d2dae2df86aa96d31ee45b3c89b0fa92d9638988808ec722343b14b639102220c3ec4b618b82230c0da88ae96bf1f6438988810d352d762e28b0096b7056c1b1476591221d925a6cb4d116d2d662e088c696af0c841814b5583ae22ba5a9ca890b5d2d4637c8b4f801e002c00482d10d5e132426988b9116e121c40787110fea2d361e88b4b8762230a5a4c885168f2a242d54b45890e22e25a1c28505a20b125a0c7150f252ca61668b28967f18840234b3d89721ac259dc4b90d5d2ce63d787110f1e075a59bc4bf0a822cd623e84ac9667003c0058486966311d42574b2f801a002c14a82b5165b29243d64b2b8a2e12b2594c8af164f00340048b2595c6075a453c8a70f252c8e53882908f6f1c643db4b218aaa19540314b1f9636203a58ecb1911612c6e388887f0d392c6634f887f162f225c3d78294962b0a1416682c696271c5c40a4b11875612ba587c487161b210c585c87510252c2614a8b07902a20e43da4b058fea2c0e44b880e96030b6c3584aff95221eca57ec475096a12b42a0853b11961adc45e4afb90fa2be644d889895ef1a842d48af5957e21f2579c00f001a2bc62c78aef95521a7a576c67315d72204441887095d3152c25948a9875e16a2453c8751109070e4548003114e01540e187350f1321ec3c44ae791622b96006800b05292b8e3c98ae18e2a221434f4adf910e2b761e887fb8e2e1fea56dc60b0d952b6626686aa95af0ecc24e84370b512b5640e8883113d2b4e39a87ed90f61fb2568c3b107a12b3e29583b309392b361d585a8959711d425b84ae94e31a7c53887ae958b003c0048ac495930a1416882c68dfb1bf43554ac7836a230a562c3d108520f52561c1b5052a16bc560c7ad157f226c4244abd883e011a55dc3930b1d2ae637984d70d5d2ade23a84b9095918662d0859f084218640234ab5889209940314ab38de21b82558c275036a06542d58aaf83aa28f6424873d91361e321fbc3f713f21ad44ff86bb13ce24542818505008e0c8c51e8855155e1b9439e86e8955f29942788a67840e0c1242ac35506a6018a39ec3f713f21aec4f3873d0d6a27fc34986eb13fa1a6c43e871b10aa1bb44fd86c30d22140c48a8505008e0c8c31286db0db2299c18284f703fa08a41f8837b0bae168c2f889f494cf18941fb89f90d76279c39e86b513fe1a4c37589fd0512263434d887f0e2220fc43e871b10921b0c51e86910a062454282804706460bfc27a810d00c6096411d89f7030a16a42d583ab036a0e2c4ad838d033e163c4fa4a3d8e7a1a4c34883f713f21aec4f384ff13921ad44ff854f07fa13dc17d86e90dca1124533838b14670e34241473d87ee27e435d89e70a0624542828047064613fc4e486b513fe244c39e8301060607f4116820709e604342788063084a1b2c37586ed13fa27ec37486950c4a160c4fa86990be221f443f88810e361c443898855107e21c42eb858b0cde10241f9839314791e8624183ab071a0e2a39ec73d07ee27e435d89e70a062454282804706461ad44ff835506a20d4c031898d14ca1e8418384f314652ab63298a6b8dda1b82519c425065a1aec4f38503122a141402384ff13921ad44ff8a6b0dc21894224865313ee28cc4fd4aa9907e29c644b887e94671b2c2f7862113ea29c4519891311c222fc55081b512b62aa438d87b9056e028c25989d9155702d40598a2c9553203441e858b072626dc2e286ab0d5a136416d8485154f24fc046897495430ad42d58a8b8f7e2a2643a884e94e321f443f88810e361c4438987b9109220fc43885ab0b1606f41c983951226238415b866f0146117c259880513b21c0c05a873100a929ae36d86eb0dda27f44fd8695070a160c34d844d13ea27dc440844f0be2189c38988710cdd1e8617e847f09ed1cf61fb89f90d76279c28189150a0a011c19186b513fe13d41838303040e0d541fe80628bc701fc24245dd852206142d143f794d627fc48a83f7041a2a2c03183550e7a1784374851714e22a2437186eb13b227f434c887d0e36206424f8a6702b2053c0aa89c90f4227d42f185dd04161b1c241848506060e3403f8289050e168c2ce898d034a02b40f581ed01da24fa545c3ff0e792a262f0820d122a2a141ff8062950b) (ReplayFast.packedGroup 6 0x23424345ad907e16b42c54a41948221222d6c921030a0e346098905072624242d6892900e601bc34f887d11021c6c38988491066300c0f881ad0b5616bc312863907620f14496890d096a12ec48a88f10dc2145c60bc16f0add300e4908185071a304c4828393121216b4494869f110e1c5c3af88810e2620cc3ec887d0e3621243dc8c170c4a18e44968c030b5e0ec448684b50976245447886e3065a0ad447e82cd06a223e460ec901183705bc60cc30d06e1300e31c892d0c7618940c28c19183618e4601892c9837016402b832d06b6306c47c8321050e124c1554c1b91fa23344558065051a0b9415b84bb1556243260cc6e306a22ff260bc5a907560ec41e283c7121a11d425a84bb122a23c40b7856f01ba145c05184b2982b05bc06e45ad80ea01cc03784b909a2170448688f10d1607d40fd83b10c4a06b416a85ad11fa213c05687150f7e0ae2609c07500e601bc02c85c30d1607d41f481fb0c4a06b41d585ad10921c6c43e869f1252304616a81ca981f1894606c1ad0b55302e1868290981301d4037858d0b1e2aec2f8838d120a24942e183e8980f17bc2c64c05955623f2601c6250c4e1b8c376892498031ad44904bff8be22fba5fec6bd12012fee331868897f31c9401c4bf78b5224725fac6b512592fce26c88f117e302342424bef8726162a587caef0b15295e587858a8e071c0c52b4bed90fa2fae38d8819123a2fa61d8849c97cf1a645f2c08d17c72f7c4434be18d1a24925efcb1309092f76046829297b70fa44824bd98b162c342414bd7870e1a525eacaff0b191ffe44687fe97a71b2c2898b7697a3108c5e7c50f008d2e760388075121a245425f857e96ff18845434b598036037a598c9e509722752597c47b15a313dc282810e8ebb2cbc3d7457789762cc2078cb590eba230c07888af117e028c00680090aee1a6c4598885050a1c54163879317391d760e188ad059e22cc4618577917e03c43ae88ae81e32f3c45b88bf15a222fc0e188ad01e212ec5a240f1917e2dfc0518bd316fa22f45e788b7001e002407888b91666203c38887f507a20eac258854117a103c60e188ad05b22f4c051809908f203c42bb84ac97a72d6445f800f00162f4c5d888b897a72f4c0e188ad014622ac04c847901e212b4097814f02ed2f4e45f81c3115a0b645bf4bd18d6e232a5e7cbcf16b32d644584bcf917e070c4568bcf099e2d125e7c8bf038622b416c8023014603cc04c8b4497731c44418856a968b2d1445c4bb1963e121a585c7f91616121a568cad111752b8643a87f895a3230c5688ae10ff12dfe5a888b096b32d4445f4b4b8a3215aa568c00f00122b425a2c69d16662c0c43f4b1d846a011a564c717108922fe46481c3115a22fc006800b15922dfc57e88b1052a1ebc38886af0f1e0b5c16f88b3177222ba57ec2dd0d5d2b26007800d00162b1c45882950f6a1c5c355881516892b1e16e86ac917f2324007800d00162b1c45f88b1052a1ebc58e87b2917f23245638b4b0d4a1a8c37c88bf038622b405188ab001e002c57e848711720264079802916b207945644b4b801e00344078813163b1c4438a878f10862c742c788c7118216ec5d888ae958f2b1c5a54b4589a22d125a5c8c9038622b4007800b0d62134426c84d7098e22e445b88bf1176121c406871b10322f3c4658523169612725e7c6eb11912b1e46481c3115a0b7416b82df116222cc56388ae95bb2b742d44bcd960612225bfc00f0012134426c84d7117222dc45f8b7f16652f2e38d8bc9903212725e3c4c70d612f162dc8bac96ff203c40987110e2a1fd44218b7f07a92f0e3268ab2977300340048bb8965f225c3c74ac78dd6232c19d8ac7165d2dfe58e8b7e9783226c41e4bbf910620725deca7f09392eee44d881896b316ec5ae88c1116e2e7c5bc8b5895fb2d7457e88af118606b40da8ac9959222ca5dccac703ad2ec6006800916a92e9e11a82a896ab09d40ed4b29957e20f257ec5b915fa2d5258ec5b317592bf65d388c083872bf405688b303862324051800d00162c7434e8bb1119622ac0058009110e1c5c3af80df02de22fc594835906a20d5c03188b50dde151435e86e10cae23125d8c6b7117a1a7443f8711101e2ccc27f88b88f9b1cdc43387cc8f9322443e44baf876216a2594c28516512eae2c0869495fb028c0e188c911761a74007800b001221fc44387110e2e203c3af848701be22e40b78afd117d2d46006800b16312d3e0d085b70b02180c2cf4b2985960b140d68b28969b11f434a4b27801e00245d5475d836a2c9a39dc82d0e1f0154387873a8387028c5d780ad015622cc3ae88b116a200340058009052a070c3d787b50e221c5c3ac881501be2ccc45c84c902de22fa3aecb51001600245a788bf169a1c543ae8bb2969b1e4c3fc8b4c96a30034005800916a222c414a87af0e221d6406f816f17612d4637b86eb118e232c5a1832d001600245a888bf02de148c06f87570eb61c6c38988990fb220cc36b8bb786ea19ac2b74b9388ba15ba562c84911361fca0e1c8b3038605bc45f8b851162003c006800b00121abc35582d5115e2b140ed878f0e22203c2848b44958b0034005836b04ea0a5c46387b30b661c544608843173d070e004800b01be1d7438a87f90f2622cc007800d0d5e2e4c16a88b7115e2b141e881d703b6))) (q (q (ReplayFast.packedGroup 6 0x329a656c30d1201329e03a806f093a0eac48e83b1120a0df41f34c8d80e201bc35780f5125223c45f18bf780fe023415388f8854713b401f803b0a2a15cc02b805b0ac21bbc48886931212243428b8c8d054623c464e8ca70d5e2fdc5218928994f329c40c871b101a32b45f888f8995b0c84655c6bf1201329e1858059194a329c47c4ca980b2329e24f80ad11fa0b2c16681c6994b0234651c485160f2c1c1494ca180ae00ec0884bf7858a2fda64fc0ad093d327602b80c685472424486807100de015c1518c9501de03dc05180cd19370b5c64cc9291923290c24f42a3921a01c40378057054603bc07b82cf01990a8e038806f00fe0a8a646c909121a145c038806f191a23c464b807f192a0a8e24282a3101a03d438d80a31921325e038806f00ae03bc07b82bf0199325601d80a0991b00f401d8c8d125231cc47c832b011a0d4424288fd101a02b4649c71b1923206424f4c8d86160cb46464c8f815a023424f8c230525323634e887d10fe220438d87110e26206440787d9093e121406883709917016401e86e30d96321c17a820e99132f5c2f24c878bd20e242f34c7380b2015c1908b8506b530fe03a80730c9a18143444be189060e4c4828bf3190a23e25d2c92106da2f84639858d107a1c6c4248c45174a01d4039806f0de21a2c48e86250b520eac1d88905099a13641f4890911e20df4046837f11f230fc34a4c738be231cc4924c8585b623d45f5c2750ce12f864908bf506da24845f0858d0be224942df890515762fac4844be1907a1c6c5f085bf120a31f448e4be190861c544098be1122a134c2648905154624225f0c925107e1c444188be11212133427f89051222320e22e8c658a32159a5f0c8430e2a204c3548c651242161c01e8483072624142e28bf311f230fc0d382a8974b0db44908ba5099a24245f085bf124a17c43ee4be1988a1bac5d284cd12120db44908be10fb9320648e8c7f8c4a16a2611cbbb0f592fee1d583e8974b24141b68ba51212308c4904bf7893e02b447e4beb899224541b68bf7125a148c5fd858d17d620f25fdc92100ea01cc02d80590bde31cc3518bfa97ef132448a836d00ea01cc378891d076231f438d883d0b1a17bc344862517ee13fc42789110e2a146440f849c98fb0ec43788819109212742d4851718f718943704c7985aa0b1a639c6f717c131961b6807f18ca23c4249890918e613644828ba587262e9263bcaef157531ce639892898eb226c3d64c73892601fc4848be397c61a62638c2db0d5931be313891c98d718945d7891c98d31a84554858c98cb033c01d8493013d1f7624287dd102531165fa8920988705bc5c94c218dda1b2a3eec7151086163238cc7190fb92d6631c85a88b5b1c4c420858c86db24840c285ad0e22212c62089291842319447a8195188623e20e9c8f51202311403f8b59121a061401d80cf18da318405180ad054a23f418582c5065a074c0b789150992027a0e9c0df03a60db25acc4bf0986131c48a890511e205bc5ac4c45830a01c403782a9055a0a1418588fd065e0adc15a80a3039e03b41b688f102de318448a84bf1219308662089290b5a1c443dd8921184223e416d82d111ea23f46348901065e311415a4c69988224a449085ad0e221eec61088f905ba23c416888fd05b623d43ac8185050e31ac48680ad18d231b606d80d9003605bc48284d3122931ae49085ad0e221eec6208929184223e414382dd11e20b6c47a8759030a12fc2618915120a05bc00d80df18d301fc633c3210555308635486a7030a01cc037819511ea0b5416f81f511fa23c40d682b9056a02b4196833b121a24b4372854b18413196039806f03e207ec0d685c1124a296448e4c5d88ba19ba624c45d0ce9310658d85ad924216b447a8c410b5a23d40ca88f9030a24846248c5c98c70e442c54c4989263122630c28511fa317e0568c4b865e0ada624c5ad11ea065447c880f030a24844848c3f1892178c1544c499242203c2d688f5032606240ca88f9107e242461f818501d623c462b8c4a9883065462088f881d703ac6244c5d987e0aaa62dc1b50b5d316603f848694971a7c52582b698af17dc62ac3950b15314e1c9848698a300ec627c09f05591d5e3dc889b0ead2f8603a80730bde17c45f04c4d87622472625cc470909312662082aa988f233445580650106022c5294c45836a2472621cc3f054a31061908bfc987f0a1c5fe4c3d8d6a1af44968351120116b62d6891c9877130c25c89050726242261cc5f10b1530de0b4808901b130d600387870e0b22443824c3382de0dda618c16d14c3298402a4a4f8072293c3c24c2f815a1282383c21f04320dda2d6c9210b5a24942f886270e0d30b656283cc8e0f20fc0c2858b182224a434c887d11021c6c389884910e216ac338817d04321c1a608cc11120a0e4c48484b90992243448a8c2b87621174614c66f14f221b2608c07300de01642e281f5182207ea383c1cd101e233445580650d3221f4440871b0e261ee442488710b5616a43378671081a0f142148c290e0e1c1439387e3000e00e41cb8085090930a612088cd00ca1ccc3c387eb00aa06fc1da8c25867202d415b45ad924216b435a8c24984f059c19c8374984b1bb449645ad924216b42c4880f1826308e27f8c218d76244260fc0890525304e24189089807) (ReplayFast.packedGroup 6 0x23c447e816f036a09d464586e30c4a16ac424871b0faa21b41bb8c8519db0c2c672c5ef0d95322e37586af05a2016402b803f007a31cc1ad86cb050e29bc3114c7f8dd61eb43d7871b0e2221243eb8c7f11f22bf416888f111fa05bc661827519ca0dd263fc7b30e2a210c3d6871b10921bac03a806f032a33642c785ef0be20e3449083e719160eac63f4cdb80fe336a675c32d19c619c2674c6eb0cea19cc2f786250c4e322c4904ce78f72212415a85ab19cb0cb4671c6250dc53386060857699bf0b8c04c82e699bb05bc4784cdb871a125a66cc1950b19335642787150f7e0ad25e0c1b5032a0ad42c68bc10f7132f62a589110dda2e3e61f83498d762482075c03f007603ac1a485410a9614521a4c0eb1212145c01f803b125a32f448a851508f613bc2788349124a311466a807300ea18143448625171e336438d88990dae0cb419a833b120223f414486950bbe0c2266cc82f107a21f434c89290b7e17042d9890511ea24641c9856b0b1e05bc0ca88f111f2335e2638afc99ab2e3c302867b15192e3e302807500e6332c312868d0d8e1bdc4948b8f19a71b5c35c832d0676240447e82890605332e03a80730d161b0c3434349925a03ac65e8915007e00ec28a847b09de0d2447e866500b6016433086b51242016401e85850bda1a54144820e869324b433289090a2e016c02c86b512420d244948ccb120a32fc4188711101e120c1c989190c161604668c6610bc9332e4968909123a18bc6654ccf80ea01bc1f383ed071a330c2dc884912321c6c512883d199b17bc2c54ccb923a130c03a806f07760f9c1f6838d1986120c55f880c86931a645c38499119a019443e88810e361c4c42488991066159c22a891d0c5e1b5c2d585a904960d241da8ad395a601525c3ccbf170e1a62664c4c30d61331e16e8a9711e1331604682949987171447a8cc1836a16aa65fc45d0acd32f649680eb0a7632ee35b89108f7b227c3d0c8830f791e4e441884c8e2f2e1447e4573832a0a4457f8aba8ac3181433142a3818203d2075c05b00ae158402b805b0ae615642778909121a1e4c151851701d61c5c49486910a2e1a7443e887f0e361c4440c880f0f421272656c1bb0b551c5e48489150dd61c5c37586ad0d2224346568919123a302448283d707c20e2a656c90d0b7216cc48e8905124a31861d8845d093a206438d882f0acd1c5e3488909121a24543548c6109b22b1c16f890511ea32b465c89190b42167c30a838d0bde24942418275102a312438b88769973302448e4cad807a0692630c909121a23c426e8cad11f20a1414388fd1202327c65b8c60995b2fcc046880d102a1c6c38b88190f6a327c14988fd051232b265bc82110721f02075c2a300ae016c2b9855909e21e4c28b869501d624a448a858317bd2ee65dc880e97bf2474484890d1232302448284d917be23c435485c50b7e05bc47a892504ea15ac41888370e221c5c40787db090a0ddc1858bf698130ec41c9849d14fe120a5efc07500de0e141bf83e881d72424486869709b6137c34c869700ea01c40378059007a00ec43e887f0e361c4440c880f107e127c24e84850906028c1d5807f071a0fa40768585124208442c189191882163460485ef034e172461080eb06560b8c1a883088ae72424486851700ea01bc2b98bdf12521a7443e887f0e361c4440c880f093a120c1d5838d07ce313662689048f2724245ef89290f26145c48a807100de325447880ef195301fc5f14c9582de1a742b58b87970e22025efc05b00ae2f7c2ba86eb0abd2f7e5ef86ae8ac3157c27d856097bf1e4c48689090a2e01c40378c950aea32a447c8cb711e203bc16f807f11ea1aac484890d197224640ca829517be1ed265cc5b9120a24745dec3b1177a121265bcca911f20234242880d10261c6c38a88191086327c47e82d511ea1aac24e891d196b0eac03a806f076224142dc83e712320e34658c1950b1d32a65c282dd05b623f447888f5015a127c40c881f0e361c543c6880d109e1aac6548905003632c45518918996316cc48e8925036a32be13a81d8995301d4037891d036a120c2d7838d194f0eac1f34c958f26243428b805b00ae24542af86eb192a23e45c282dd11fa23c4650c0ad02de127c40c871b105e15aa64ac90900e201bc01d828d191a23c405080ee991b0234242880f0e2220c454bc16f0ad51e4e484851700b6015c0518a97122a157c64689290dd61e4c47c8c9511e232760468485101e05bc388875901b12a5e051890d0a2e326448485170aea1e4c47c80a3121a325454b88f0992b01c4037803b192a0b5c64dc0a101ed325602b80cc8f2701c403780570f2632344948b8501960b7407b4c8d8146324448647938146325448642a39212243428b807100de016c02b803f007613b42b085150dde15cc65082a30f26028c0668c9d191a0b3c07b8c9580fe2a52646c07100de325464d80f696372eec43e4793921201c4037879311e203bc03f8c95090a2bf44078b1b12511e4e4848693191a145c657848500fe023447c82ab030a329c1818901195221f4442871b0e2a20643c9849f015a034c47e82cb059a06b40eb88f4995332c465488fd19672084056832f0e2e1f0415b4ca78a2e0cb4653881910421c6c38b887d0f8232c455288fc99632e1434f8928995f203438d88190a2e)) (q (ReplayFast.packedGroup 6 0x1a52247c0cb01d6016402d84b5143e123c4948b9d1a0e19845ebc03d00761bac36586e518e60cac17a82f317ae17aa5cec05900b634a2247c4b5143e016402d8d29091d287e02c805b1a5d123e247891c891701c403a87af122a122c486448f896a032c075807500e2016401d805b007e198424785150f5f1bbc2bf448f896a2494065891101d6142448a8a1f120a1ebc1bc848f095624345a6c51918c1298e67d849c8f5f241449286970b3a168c2e78185034223e434c8b8710fe146444b890d0f5e11d45318496943f01d4037803d074e16742d183e70b7a06941c18a1f0d2912d648884b50c9a3452331c61500ea01cc37b85b30d1912d630a8625019603ac03a807300e2016401d805b007e247433186ed0afe1a3428a85b30b6a24a4482869f110a21d44278c6b0b5224341d581d388ea12aa065c91101d6032c2b1857b03a624345ce84b5097a13044948909120a23c458f8919197234c430a869f17ce21fc47c8897101e120c1c68583169934c62bd84b5121212f44828b1f1232016402d8d29098223c425a89091a622f9c47c4d31896a242402c805b0d4221fc44b880f09060e345a68d2f8b02197a65cc0eb0dc234525a6c6cb0b460a745a64b1f8726138658f848283a7032c2bd891101d6138449484c909a6242448281d312320e4c241880d11362124696892d0a5a32e2696cc6b0dc134ae0568c9f067632dc15b41d392223454065857b09c224a426480eb0dca0cb437084d3120a135c478890900b2016c0e9890106a223f469388f906421b2c30a8d298c16197a693c0ad011a1214655c2b70a57292440641d381d61b9402c805705d60d6c2958485101a203c40a889b112e20e43dc87590f1e1f5c3da81d311f23136186829283a70b4435685b30b76249447a82750036074c0ed452b81d61b8402c803d00b601fc04688f905a20a1415382a90d5a1b242d9859517ae083c2f5865e89c32444065857b01d61384296892d189a242429588fd0dca0d446554d2586161b2a620cc41124114ae488852d125a14bc295869d10fe221443e889710ea226c407884f0f722064242891d1a4a0cb437386251a4e126c15885b09a4f233403288ab09420ec448284d511e2020c51682b89a4b0adc46680651156126c55585ae9a470adc55582b48e6b1cd402a4c4d8a12032a5f6c0ad07621282270c9111a2a032c2bd80eb0d3a21fc43e88971136203c40c849d0a1224242428483071a138426a8c4c89c301fc484887d1136206424f849d0756220444187d90d2e126403a806f11e2138464f80d1011a0fa447e88f9050a1b84372832d06e20dd418586cb05562fdc33b81eb124a09d447a40cb922200ec01f89150a2a032c25d84cf09a224344828929091714645f6869e8197245406580eb091624a425c890d0a32345425c890d099a241437586e10c4a2474690c3b11a3f127440f8875109e16a268ec6151841122e47889150916249435088811a32220c4868833096e241468dc45d190305bc2b8448b8d6e24b4478848b122a03ac3768699110a21d44278d19121a12cc37083ab1901346644088831066345e28c8a968197032c68ac6b71259344e31286888197032c6554b898dda1a84492888108ba05bc5c440cb81d6032c64cc7110dc9032e051805706a2344c48680cb0a32134464c4d1386a223f419680a30972292c4944d0d8ae2325e41c88368e3723f419680eb0d3621f438d87b91032325c686890d1a23342c2564d0d80ea01c40378519192a127c24e8b8711e2028c1d58cef1209325e2488475192e24344788519192934162c1891899bb0f9c48247118dd61bb43884c4198821c4e2f8858c8e231b1c075805700761ba43888303022213cc68286948e231bbc494828711f20a2447e86930d2203ac3748625124a1b1c02d805900ae00fc01e803b122a1b0c686851502220c1410885e103961a6c43e887f11021c6c388871310921ebc4198d1107460e2c2d1859d030a069414a85bd00fe24141e0849708ba12ec66e85709a232474039806f007a06ac2d585a9036a0eac47a838b03ea343e1ce85c69a1b03ac02d80591a12197a685c0a3056d3426349840314aa0bfc27b4d0780b6016432f4d0580b601642c2865e9a0706142c64d01876212745a9cb53103d33be67780ee99ff028c24f4cfd86a21b8a67dcbbb105d1c560da82b881d71c54075805b00ae13fc284855899f3226c4364cf7850e0c0a678c09901ed1c5638a8cf099eb1e5c0ed4cf385ae03d2678c0eb00b6015c27f85090ab933be24a83e6997b2484645c6270b5132162c586670acd1c562a08915197a249407587151252145c34d88810e2620cc65f8905096e145c2a08915197a2494075871512521a6c4408713106632fc482807500de0eec1ce83e68e7b0adc19789008e2b11d401d86eb09721abc38a88f505be0b6c16a873d095e0de463fc09d092d1cf602b80c48e2b1bac25c86ab124a150448a84750a2e247439e871512312c460518b108e2b16e4482845d04ea33a44398715106a159a39ec91d039a1bac35586af124a161c2e58c7f190a23e40ca8c8b0dc609d439e88fd06a2302c4804c8b923a249402d80590dbe197c0e686eb04ea322c47882d711fa1cf60da81d50e7a339a645c8f9019e0b84148830b061a1b2c48085d905120c02642c5870dd61abc4928afd05a2) (ReplayFast.packedGroup 6 0x13ec48a85611502249402c805b125a198429183490d8e1b0c35185db144a2f6a2edc91d0ac22494317803f09f62454160852319a613d45464349858200fc27f890901d613ec48a8561150224b42ed88f911322e941a44899913e2264441889b102220bc5f98c4512092e96160891d007e13fc07584fb122a1584540892d00b601643308523124a18bc24c86d7067623f41448ba5191216045ef4ba5925a24742b089250c5e00fc27d89150582148c07584ff15021264364860b19a62f7c27986948bb70b0448e803f09fe2424496856109f6245429189250c5e2e9436b86b9065a0cec48088fd06420a2418186cb060213cc2ed4ba580e201bc44f88991106226c408881d105e121424f856b198e01fc06880a301da23c2540c05900b6248432f8a4717e9158616086630dee24642b08c3f174a2a022b0c03f09fe242433189190dee0b0427d8915123a24b42b085230b7e30244824a81924200fc27f89090cc62464160891d17fa16fc4828393150231f269dc2750ce9337603a806f07560ec466e4d378b523456312862f0dc224b2682c5b9197b0e7c1f74c7585120b2a51cca3910192f6e03a806f113e2264441889b103a20bc24e8cbf07562f6a635c88310213116492892d0a4632fa61dcb0d0b152ff635586eb17e91fde44188408f5f11fc34a42c180ae03ac01f890d058224a423d8c3b0d2a311425987f7098e03143d78bfd124130ee48680eb058224a401f847b188a12cc3fb84c711e213fc484805700761a442c280c5013e160c1c48919165e30ec1b6858f108621d44098489011a23e41688321054d31161c2803f121a11ec075805900b61a541c084f7197a0bec17f8c99188a17b452a86050cc11fde1608929007e243423d80eb00b2015c25684ab0fee1bac37286af057e0d6c635869505f6292a635c03f121a03ac600c47b070a12aa3fbc90d01d600fc23d87f709561fe434a858518892e26441875a8ff331ac52547f7925a00fc16089290fee1b0c37b87f894970e0427b47f9925a016402d8d150cc2341460047f791fa03ac01f890d08f60b0449484ad09560cec35788fd0756028c02b891d018a0b7c47a81b5056e1efc43a884f0b6234dc5c4473d91061fda1a4c6b912010b06486873d058224b401f88fd08f603ac1a484b301461fe452547c38fbe1f0a1a4c2c1069224944968c750c4a24741d58af698eb24741d5803f0d32221443a884f1a761b0c63a85a89a771ad449085851a0b100c2f2473d921a0b04622803f08f603ac02b85851a750b061a48925007e11ec07580570dda1b94370891d065a189434c888510fa21d444d884f0f7216a41d584b30e7a0d441608b2f07121a5239ec0a3056e23f21a4c03f09fe0d2439e869910fe225c41f8d050b0a1cf268ac6b50b0a24823fcc33b11f91cf63fc80eb007e11ec25980a31a2a23f434c887d11361ee439e82b7065a326419d892c993303ac64c473d91fa11ec25980a30e7932f602b803b021d1fe61d5803f09f62454484847b01d6015c01d891d0d32221443a87f9109e1a541c083bb09ee2414087845d079a0e4c48c8cbd0c16342268ac0eb007e11ec1a4869910fe225c41f8d151a7a248434a8bfd85122ff269ec47b00ae34ee3d786949a2b1614682cc411a0933be335837498d7015c01d8289021d1ebe1448403165d1d7e23d86948e370a1434a471185121a521a4c349125a03ac01f847b0d32221443a884f18d612aa1a4c0eb007e11ec27d891509fe242434c888710721d7c43e889b0f72221443a884f095612b40518349018223f415b832d065e1b94245c71112010d2623d805711e2031405183ab02de036404688f9050a247434a85851979032e3138920807f03ac03a8071007600fc48880cb069214543d78d148693032c488807500e201bc2848915069224a424589250e36243428c8b870d323464482887d11e2226c40c849d093e0eac0518cee8e37247407580cb1222142448a83491252122c49286b7125a11d425583ab095a1a6c4428875109e16a431286270dd2248438d82c114dd34e6544881e971f01d4037839d07dd122e488848b0d6e2e3c496448b89162442699c38519770a2c34a4c7580ea01cc31286390d12181449043498a1224541a48919019603ac01e803b1a6632ec49686e50d561b8469c85c10cee247447a86cb061631cc19588f906a2065447e81b5052231d46734d3980b2016c370865f0c4a332c2f7858517ad332e48e89250d561abc48c8ccb0b8a23d469c888310e22faa69cc5c511ea21044268cd911f22e1466188fc9997249448285cb08ba0b7c33788f110e605bc43a88350ae1158603a807300b2016c66585610d1934de03a80730c4a1a24302891d0c72248269ac37106de05bc13a88f105be23d2699c9110dd63452635c3ab18d532e605180ef11e131ae5cd891c971318bc4924349922231ac1a4892509171bb468a43499222122c4828d15069224a4065891101d601d4038806f007600fc3d789150a2a0e9c1f383ab0776243428c848f94861272245c349125231ac24780cb122203ac03a8071007600fc65c87af122a145424584750dd212b45c488f101821c6a65ccd15122131ae2478cb912210d26247891118d60d22698c6731a5f21d44394d298762341e22e83cc98d7016401e860b0b02179c2f2837b070e083c53e84b5850e)))) (q (q (ReplayFast.packedGroup 6 0x2a045eb85ef1842220459b4bd798821bc45408bd7110331144404c4786a231d2622c65506a61b8a5ebc6f116d62f5a620c55315592f5e5eb8c3f933a2f6635f89c697af2f641c9873313692e9613e86550d15210e3788b6b166e308430a86050bde2a0435585c10cee1b842a58bd317ae2e445d281950b1a210c43a8813061a30f64ce8aa313352f5e4d2830d17ad2dae2618b6a966f2f7c32a865315021bc459b854b08f61b94608c063180b054c0ab84f7070212ca59bc1350de22a045ef86530caa301402280630aaa1b940ab8b37156e1452602c135051a0caa5fec19517ef0e4c38b4bf58b6616925f0c6bb14052c1e583848297bf2a0437886e10dc615042a9855517be1ab435584c709862f8416a835b04ae2fce342868b0c3611b25f0c28d17c20b825efc6f115021b8c37085530aaa15042a585b30b7e17045648bdf17c30d5c0314bdf86160d6c12b86890bde18145ebcba51793280c35d89e8974b20fc5c84b9d8ae626ea5c8c9590d762582564c41b08d92a0624c82c09103018c42a8880943f0d64440c5550dc9210635e89de907f06543928cd8902b34cc259480f8d7a26723fcc6bd134d1ee65c881d68e63223439847338d7626f2392caff0521122e1d8848a8ac327c426689b4891716a4594858a86e71af44d241ff923a0b0401f84ff121212641a484fb122a24a407588cd00ca22ac2b084df019e07fc34c887f110a21f444b88751136203c4278819090a16a456b85af094212741268aab00ee14941b6c055016e1cdc433875283ff0d244948a4305820eac01f84ff0692126427d80eb125224542b084db09be2464484807500e601bc34c84e110fe22141c68395112e21d41f4883f101e213c24281ff125a0dcc3768c3f0b8624841b688f50b1a17bc34486250b5606d447e8c3d0dc90dce1608349007e13ec48a84ff0932242407589290ac2137c26d83ab123213841ca806f00ea0e341f4869910fe225c407848503fe24b443e889b0f72220444188330fb2221443a884f10e620fc1d988cd00e6019445589250b923104245849f0a4a0dcc2d581ad0e6620540f881850b1a17f401c8725111a1cc402a826f0ce615943fc4815919a019445582d305b223f447c808714591fe60d688cd00e601bc03288ab03e206142c685fd0cda00e4392888d0e62015412583748e67233403288ab011e021447c8a2d11fa1c9e14287018b0a1eba1b9c6991102220c41987d9110a21d4439887f112e20fc46680651156189431980550e66224439387010ae2199c335858d06e600e408f837686e7087c1b9832d0dd11c0603288ab0aca05b401c85fd04e619d2245c07f007e13ec48a82c1076603ac466807100de019445580a3093601dc076856b05a6059c47e8a2d0b560ad4312832d065e122c37341ff80fe24a448c86991102220c419888510ea213c43f88970eee0ecc06788cd00e201bc03288ab0a46127c2b3856b014601dc0b3816d01da07fc49285c90c5e0b4c60285aa83ff0f0c4668065115619942e1846111ea2014403888d11221c0439887270e8a001c02a8039012206bc0c781ff03051c5e2418b0d0b1d158648c89090ac224b4466807500de019402b803b11561a64270888510fa0e341c9887511363374482884f10320f9c56b85af094206b40518aab08fe0e0447e84f70ff2043c1a882ca8ac3148c34c84e110fa0e3444d8cdd17910d262b08925123a210448c8349058200fc27f890909f62454075805900b6205447c8a1f125a1984291862f1812347c48283ab19ba1ad44908a25199e1b0c38b4a1f924a247437586e51a2a31cc36585ef1995205648c890900e201bc02b803b102a24b437586e51a2a287c66e85a91096213c44b8875101e207c24284a100fe023465c4a1f86f60dfc23f84f70d2a0bec087481580ea01bc291862f1812241468f83ab19ba0fb41c685c5090623d440a8ac91969226669c849c90830d242b082c1007e13ec48a891d00ea01bc6828905076221044968c450a46298a420c3490ac203ac02c805b148e197c50f8b9d17ad20de66a85b090230e4c3adc3cd160a120a1a4c3490dd600fc07586e5065a24742b089251a2a13ec48a84ff12122a043ad884b1092213444b889b110620fc407886d0faa226448c84830726241426c8bf311e223e42ed830b0d9617bc5f0858d030a31423adc561124a00fc27d891506921bac07586e5065a247468a82c115021d6c40788111026225c44188750fae21bc44c8843123234b448284d911e2176c18586cb0bde16342c58671030a09d460888f48eb71584492803f09f624541a486eb01d61b94196891d1a2a0b0427f890915022e944418841103a1d6c24e83b1120a13644788c9f02de23f42b58351106e240441c87db0bb60c2c18686cb11f217bc30582d118a2340c48c4ba580ea01bc3ec85a9090612141d583b1071a241426c8bf307d223c447c86a91986176c47e830b050a2fda44cc8710fb21bac30586cb061634d435685b90b76241447a845d04ea33a23adc03f09fe2424241838d007e13ec48a80eb0582247427f89090ac224941a486eb1a2a226448284d911e205bc3ad884100ea01bc5d283ab09360fa42dc85c5123223d41ca8c6d0b5603740d781d1188e2f6e2fe858c974b03ac48e8561124a1bac69b48998dd634b22edc16f06e10d2607582c1007e) (q (ReplayFast.packedGroup 6 0x25a243dc2a9054e08d40d34875832a0a42433c32f06dd217e201838a90731334415c5b90d61209e2f2822d0bd9209611481a490430cbc0da8809856a2da41b74801836a076464f801e8fdf064c2c647d38ada21cc33a407384a601ca00fc067003d0076033801c8043019c010401f8022007a00ec01100390086008802080731f4c01c40078fa6001a3e8c7d30fa11e0e3e987828eab1f4c3aa47238fa61c8a3a5c7d30e951dae3e9876a80ab20ac02a47df90561fba395c8670e551c36433870c8e17219c38547c590ce20223d4c8670f511c2643d87088eff21ec3bf475190f61d423a3c87b0e8d1c8643d87208edb22443b647a59122217a3d1c89110011e6e448879a8efb22443be474591221d123a0c88d0e811e6644687988f0b22343c2474d911a1d320c1c897030501f644b807c8ef3225c4134777912e1f1239bc89b0e6d1dd644d88248e731f7c39c472f8fbe1cba3b0c7df0ec1051e41c8146824320e4090476f90722082128c87504a11b0644986c08edb223c360474191161b0239fc8950d8109463d28250844b1e8c11241838eee060a39cc77903051cde3ba8182828f1dbc0a341218eda048203ec73f00f91cbe3a0807c80ab1ce402a472b8e6e015201cc72f00711ca639480388e1b1cac01c40078e1a001a385c70b000d1c2638480069557004c5554a2d802a28b26b7c627175d1ace16f86b29a6b0b7c69a4b57850e2d5a05cc013017109de035827682e301a40b840938016024a0ccc00d0331066e006819a8177004c05d40b7802602da0e0c015038106fe00a81be876b005c1da43b7802e0eda1ccc00f07310e5e007839688bf01b422f401f8012007a00ec00900391186036846080430024010409180160242664c5b91991359e11481aa80e701cc6b3485580ea2152239c07508e511b603a846c88e301d4238446f80ea11ba140c073050105d6038817482f301c40bc417b80e205ea141c073050505de03881769adb16ec3584d6b897e1aba6b4c19d0421359e11382829acb112c21e868a9ac71a1421f868c9ac311ec2554883804603da3d8c8830f61215e44b88569abf0e942d24d5d82520c0a6adc1550605181e3038609008d356651a86ca9aaf082c18047318e6201526aac41f0b45354e2a086e49aa3169c15a4d4f849e093415a4ce799ce1692396c03910561cb2426c3b1110621342d4487390e621d441a4d4d8dca189428b8d209a9702b415c8cb70945352605182b88f9b1f3402a47058e0a001a6a3c3ab09612d265a4869a976b2ed418047e590f61f926a2c24304820ad26a1c20d06011f8e44887e29a8317143564d3f8be2273a359c5c509b21aca69ec125014134de01180ec9a6b008c26c80f49a6702b449c4ad595aa327a696c4d90d61345635a89ce9a0b171426186b29477118451d80549a070eec2574cf9850e0c02674c5c50d61339e0c2829099ab0e7c2ce4cd3877612aa667c9c719971aec4e74cc78a961ba2661c15f0add32e62dd86ac903b220c40e849e996b19bc424ccf91091324e35b89c699130ffc1c54c7d8a46127a639cc9310f931b61d2859c96cf0154398871c8fd322343f44623910621342d5404380860104311435f82ae056c55b435d86be01741ae481982de327c1b88b671031314606d80d902de256c00d89b698830d3c55a4c118a2614440234bcf8a1a2f3a5f9c51d192907a60f581e907dd2f7e290856f085212725ebc043008a0caa590c15b06c12c1637886aa95eb1a6c57a85ae95930aa415288818262027a42ac41d08d9213e19782b490871704638429998822a043788b2118821bc45b58a810532195412b86e10a822fcc2e0829904ae19543788a810dc215046208b6b17e62b2434485ef10aa22044218b05109e25e44dd8b7706522f4c54e89cc909f1bc45408b6b1882220414c865504ae0d5c370854115921a24302884f16f7264c35d898a909f1bc45408b6b1882220442a82990caa095c370854117e62c1456486890c0a2dec4d4884f12a12dee3788a8116d6310444088550532195412b86e10a822fcc5828ac90d1218145bd884f17231afc4f64b7b8c0a2e42427c1b50532095c32a86f115021b842a08c4116d62fcc56486890bde145c1ab805d065a220442182b519ce1efc44d8875107a20bc42785af16f617bc5bb813507562dac5e9813312de26c44e48bc90b22061415682ab0d520b7434980c5095d2f261e2856696f71aec2c58b37872626d2582c5b313d22b7635f89a485332a04620806308fa0a62550c97b102b1af44b54677836a2a8214cc6f10aaa1b843128157156e2f0c1ac8a8118822154196888116d6205425684b3098e0eac1bc83850d2a19dc610829d05322fd435685c1166e2c145c88b7b17922b7441b8986979320dc4c24add8726006c56e4b7b906e24ca582c9cd1376250c4af83930036120c58283d08cef18942f786150cee1ab416d8b3717222f2441b89cd13762dec4a14bc9930e26144998b7b8726006c2c58b7b07a12cde4c78a0112ba20de0da88369103310454086f10a9611ec37286e10caa3042421cc410de22a0414688430a9611ec37286e110aa1954031835902ae2052421cc4115021bc45908881108631045408855166e308430a8bc89103310454086f10c0a193461086e310aa2f7a421cc410de22a045eb84b91102210a5ebcc410de2) (ReplayFast.packedGroup 6 0x27fc66189670dee286c13a830d125623b446580290f661eb43da8b811a5e2eec58987d710ce30cc1bb8df506de26644a5815f02da04fc1988ea31126270c74b8c491b2e27942908e650e6a1d4427f89d51506120c05b838f0942297c1e383128053259c1868291030e0614149807f13fe330c37b8a1b1d6e27545ee8087129600a43ec873d1d7a1af450b860b0b02167c3528e2f0b72266444980c1098e03ca75ec9ff13ca1af450b860b0b02167c2d185b9071a270c6948a109d770ec41e6402992ce09d449588ed11960ddc1b78029027e0cc426389e51d7314845154eb78a2e259c13a89ff1d3e13fc6cb84b903a600a424b83ab0fb20e341d3873d1a0e270a661c9670dee286c13a830d198628240ca8d9d0f661eb45c08b4117761f5c0ed81d510ce30cc1bb8df506de00640d689991296057c1968e97059233fc4f24eb58e421ca2661c9670dee286c13a830d19861eb45c08bbb0fae219c61983771bea26644a5815f1d46224c4e18e9713ca39a424e4cc392ce0c341488185052601fc75389d517ba252c37b8a1b04ea1af450b860b0b02167c35186a50b7200a444989c30fb603dc22e8c97198500a64968c3306ee37d44a5815f01ee3a8c0144e999d320f32757c6b912ce287434d887f17023abc6ce8a089d67159c09f85709d63116c208866e9d5f1ae450e869b10fe2e0470686ff0c2a302c0c286bd142e3ab62c085a30b3e19ec5124eab82da15aa754c6bd142d3a9e35c86bf09fe27ca752c07701713a8e26c882a9d4311744a94e9f88ea11dc6cb4e9d874e125a74dc06b0ce536260368d889d332eec3f94df9918637e274bc0c1098e03d2679c0c1098e33ca74ac45d0ce53a4e36185e49d230cd4747c30d1b8d3a3621d84709d170c2c1494e898c061672743c74701253a162d188250bd53a0e04784849d03116c2b34e7f866a306a73ec4590be619ba73dc1b513ed39e600d83d09cef18bc4f54c1f8c16168a18ac315183d39d625684b307761392739c01d07a539c60da8a4c91f323e40314e6f9bde16aa736c475092d39ae09780f69cd30ec45084e67828204f406e4e65828a1484514431383220c4c10e875d03b5398e53882929b6b36d40494e61992e15aa72fc077093d3976229856e8387002c00481c301b5396e34d89269cb30e9c2d24e5787aa240a72ac7b516de036a729c18714a501ee03d849e9ca311ec2638df09c9f10d424e4e0d9c1a393635c89809c97022c06f4e4992fa18bc4bc4b7f96fe1b2a723c73114522f8c241839517f202143824e4587260f42721c6b913fd39060a182b69c7f1ed45898aa29c7316042cf4b2b81462caa71bc0b30e0538d63c781d49c1b38346d486b90d7a259c50b8e351296023471b87b516262fc271bc293052a0c2c0ca8adb141138d635c86bd142e259c71a8a1d125a0c34067892b11da232c71b83c3142238e450481951b3a1ecc3da8a9116822c4c2c78a87072a084c242808f010e2fe439487031c7b1c840d78e3b803e075a71ccadb0c1616042dc859f046a2a1a71bc92d138615cc5048adb0c162a1c1158a549c6b1ae435e8a1712ce1a7443f8b811b3a302c50481850c1616042d18e33871a1382718c30d1c2d38be2d98a1b1b5e284270cc4d91c3138b619789989c57131c6dc4e2980ce01ac0ed4e27848a09340ea4e258e622fe41ca84889c471cd43848e21810e2f8a6d2c2b71a9e369405c4e1f810e121a70ec3930b21386e0468c529c3316e4355426d8ce219bc1368d889c2f02342ed8b83052538561868e1382ce0dc2708c3151c1f023c1494e0d9b521ae4705c4ff13a938262c0860f0b45381e00d83d49c0b17ec22d866e9c0706545914e01832a1642596cb2d1b3937fe0468b0917e137f62ff803910c537ee25c86aa9bf3246c4728a609bef065466d4df59866219c4a582d71331336e5bc8b810b1e336c14a4df388ea12ec6f8c0c1095937be0d981af145537b622786889bd706146054de988ae159a6f3c1590ab937962d0859d046e06926f1c6150d05378606082c486270c4c6efc191052137763f487e09bb709d46194dd59baa30426ecc2750ce5375e509845d1379375631085810d9608d46e9c3a30b4537465b084829b9f325c2b34dcd873202443a587e69b97160430586cb0b3a107c6e4c1350a29371e13a836e9b8b16e44dd4dc3868a0ada6e0c9c304ea31226dfc5f514bd36f65018639140136ee2688db985ae1aba6dbc0a3058936d63a387289b6701b4034856e9b6327d44ed851913d1244648880629b5f09d441040078732001c3f34dad85ae1ab26d5c5f90fdd36a635c8da78d7e27ca6d2c7510e69368e1ca84829b4325cc28c89709b3f1e8c1fa4d9d861a21d26cdc6b91b331adc4d04d979b2e36644f3852d13b1366628e852313ad365e4ff89e50a3227ca6cac2090bd1364e24b8d9186f212ba6c7c5530aaa018a6c6c43d088e0fb26c5c385095d362622d845514c1361e0aa81109b0b181c2f24d8380c2110c6c0c5ed104e083a6bfc44708860e2a6bec9471a7624ba6bdc45d00360f4a6bcc9671422316c4cc4d77889615746bac05d0cc1156e02e855e8aaf156c02f85569ae719ec33e85e49ae311e45374a5d82b2031a44dc49f196e0ae244bca5d13f122560d382ac912701bc0144891927a02b44c5488f8266125a446c5e7104a168a445c93105ae))) (q (q (ReplayFast.packedGroup 6 0x13fc01f4c13871a0e9c6094e9782363a5c2304e6f900e11825c7c45d072619bc771858a919b2de440d48ab819a03d2032c91d119a01d40378065115640b434c887f110a21f45818a8915f22eec0ff902f120a2e3c484849f093a0eac1d98cdd07da0e342de85b5090e23d44928e5f0c5e1b5c0a08e6ea05f2eec5f44b8f971e16d41d3892519ba18bc53c502d8a46245402b805900b614b427d8910a0570e042f24bd5832a2f546ce50298b82409e16a86ac99f30c8467c4e3b90fa292415c80b3015a0ad40a0888515122d042d583b11a9e3bdc39881890e3a38ea7e4cfc9058d408e15482a50262408a812c287054a0c7e18e831f008d408e11c8046a0431c3c435501f8cb21ba280ec2db05ba009280dc2750d362bac3385019884604d40235017850e3bea80ac50f179e2ddc809c3230d9540463fb858ea01f23f4031500d82b203122c8c00f001a1642805c09b022140260478eab200f2d84242500591e2018a801c45b1fc540061c183ea9fff189c4bd4ffd8dca29741654ffb929a25e44b4897d1b5e25aa7fcca9f13b93fde01e803b06a20caa7fac1f50d5207c27f9c27314c13fc609a812906093c067808484948329046b74aef95de30e27f7c6271a413fb61d88c2d19150bde11582f69fd708c41414fe98452083a7f3c2a705560b6c0d34d2b8a4634aa7f2c533067e1b5a7f1c5230acd3f861ca8a509fbb3f547eb8fdb1fb93f7e2508433093d3f766f78a2903aa087452f4fdb8366389c2d54fd98156127c09f80d89faf16347eac1930312294a7e9c19505293f460c782949f9f02b406c4fcd8b7e3f2e26986aa9f933e4c1624fc78dda1b8a7e2c151018d3f0e18b8197052d3f061d88fbf8a3212727dec0a305951f363e6834a9f7702ac297849e9f7309c40c981d4962f065458b4fb7865a1b927dac23d038d3ece2f78f229f63098c3714f6b838e098c7b54faf9626120a7d6c44f07d13eae0d681f69f5305bc06c4fa7862e3e961378d889f47132437986ae9f431bb43724f9f8a32127a7cec4010c9e17927cdc44b0bc93e6632b854f0dd13e5e374867b0dc93e561a886e89f2709840e34f9182de023406c4f8d84963e327c7c17d0521293e52781be9f1b09041b74c1f8b02307a7c5cb0315453e262b8842b08c13e1e03b8a529f0b15c47c1c66d06ed1f6e0b7845d06e234343ed4f818616176a7bfce610fb53df613a8e949bbf0c5c6ef4f7b986a07027bcc31705223dde10c836e9eeb021c3974f7380660c641bb8f3104ed39b625d8e6c9ee308341844f6f9d6a00727b6c4330b513dae12d85e69ed309941b14f6784220c1a729c1911ca5383e18c8e0e9ecb057c0774b1b8d3e2c6c5f44c19865e30627b1c14b01993d8628c8c9e9ebf1d647aecb0317e13d6e35786ab0b760b8271fc08d1c7d352e1d88d4a9eb30ae4524882e8c7f18fc3984f57963612823e5c70d0f953d56555849e9ea71fb41db4f51876616a27a7c0b5093d3d3652482b89e9706d45a44f498a2e1ba270ac3331c292e8e31a8ba29e8f18d429886d6823b0dd408e836e9e8b1bbc3704f43881a120a7a0cf3f06e2046c2424f3f823e121279ec4c509593cee4438c97110a34bc33983690ae13ce631286d685ef0bdc1074f3782ce15aa79ac26f1a9e19c2799c53d0dc93cc622e85709e5f297c0a18a289e5b065c795c31705213ca610685e69e4f0cec15a4f25852a16242444f239a4a0a42790c19518d13c7e0ad815506093c762a28aac9e3705bc78ccb5f06e1344e0da82b50f761efc5bc8b4115c22a242c581d907aa16ac2f78269089e344a78bc0f701e602fc0bb4e3f832a38fc14a4ed784ea06d476b85aa9e2b131c789c2df0d5d3c4613a81d49e1f09d4786c1b503a93c2e1d88c5a90cf09d44334f09832a09d42d687d906dd2c1e1868b069e0f03dc079814b02ed3c161c98f039ba232fa746c3eb1d1a0fba780ca83032e063c0478eff872a294a77ec14f02ed183e0cb858c8c1b183c30680469df702641534b5396a61282562cac507a53be60da80ad0762006c617881f10462d043b087c303b203741b482ba9def0ecc5154ef5864e0ca40234abd8d960c9c1948abc963b1b2c2cf813516393bce35d8a16960f02345834ef182520c1a777c2b714ef29dc3dd4eed860608ac1844eeb8cde091e575869a8303091c0c082009dd306842cf4ee78c52162c772cbeb1dc72de44374ee1856e3b4419c87309dbf0d441804a2787ee289a76ec3f7134529460c78a509db70b441614ed9802e297c7694ed7909219c276ac15101893b4e219814514513b4615b824b05713b3e04082929d9b16f401183ea9b031a446c04e5780da019c72b4ecb811a398a10bc17f042e080a764c0870e1139560058009117e2b9472a88ac9d8f1d844114ec584de0dba761c379092d1cee3d98a911d8114d639d85349d8306543894ebf8a8614fc0314c59871a316274dc06d1d352cfe30f8b3e9d7b38a40ca89169d6f0e3c1e64eaf802e004c2504e978072202a700c3950bf63802717cd9d13d138361d3859c805300a47264df582de0dd2661c5fd0ce10c4e0d785aa80531ae44b3892b11da232c4ff8e0d1d5e1bdc50d830d04ea330c0148a09032a36743d98b811a5e2d043eb81db03aa219c61983771bea0dbc00c824b1332252c0af816d0aca3a5c33a89e50bf617f452f8e648053) (ReplayFast.packedGroup 6 0x9d434d88851a5e2d04065803d11fa06d40ea81850b460e341d383e1007500f6032892d207224540ff8919007e241403a85b9125216d449285bd11ea09d402d805900ae198c47c869b11121c6401e88f1186630741868c99120100f60ff8919007e241403a85b9125216d4492891d0b7a23d413a86630d36221469780cb206e00f40378909074e2f32037c1ff123200fc48280750b7224a42da8925123a16f447a82750cc61a6c4428d2f019640dc01e806f07c22f32037ca81121a07fc48c803f120a01d42dc8929123a1a6c43e8bbb10fe2c0c038806f17f601fc07780a3094228cc66e4bfb83fe246401f89050b722f8c4944bcd834a168a032c1ff123200fc48280750b7224a42da85bd00b601643668064869309d45c087d7186501d61a489290d3a21fc581902d121228cc3318349125201d434e803f120a40b44848bcd098a24345b281ff123240dc2ce85ef17f52f36331834911e2016c02c805711f224a434e887f170207fc48c9037011a33140c285a1071a2f3203ac1ff123200fc482807500de32f201dc05b00b2015c33188f91252242434e887f05c62f3401d903a994f036463dc761102d316616b8ea2968f1a64442862f168d24861c685a48583061459140658cc20b040ff8919007e241433190370d6a019449083e1207a2232609c5210939198e1608663205a2422331c663069224a40ff8919007e241481b807500de1a74442887d1a5e2eec609859d0b420fa42f7904b207a06841d58925124223d424e86b504ea145c49686710d8631ea609c3491c6624a2331c3491252198c47e81ff123200fc48290370b7a16d435088f5124a247443f888504ea06d45818d2f1682075406581851826168a331d02d069224a448481ff123200fc48290370cc616f42da86a111ea249448e887f110a222413a8b031a5e1c64065905b194e424c62c85a2819717bc81e80cb0ce1329e486834912521a84444871910fa2eec0ff8919007e241448e85bd11ea16d44928275050a01642cd81c71f7a0b3c7e48ca721293ef64869039122a23c426f8df519ba0cb47de84a0a12b0a1415382c306160cb41b75093850a40e448a82a905560b3c1858c3311e1416e81b847d0e35198e1a48929121207fc48c803f120a40dc03a806f0d3a21fc4428b031512120c1c6859d07d2412c81e83ab124a2484645891c807f416c01f838d03fe24643318929205a1384484509187620f3453c87f2a0b7416c4929039122a247422e803f071a1a644428ae1079a0ec41604c3182ce30c2246c48d0d29423623a8694807f00fc1604cb58036076a01fc91d007e07fc48c9039122a40dc2ce85ef209640f44928921147f11743138cb51add00fe01f905a81d7145c68f403f950224340ff8919206e24740758925007e28fc55f8d6f1242168c81ec1ff0c16246201fd039122a2a04486891d076203ac492845d03fe246434b83c30b9e068434c888515c20f4c2cc8185007d3fde1448351058500fe02d805900ae23e434c8887192e21fc5c08697052a40e448a803f09fe15c481e80d711e103ae540890d123a0ec40ff89190b6e03ac47e88f50d3e221458dca8918b503ae8258a81121a2474846892d16361bb461080eb1fee1b92847c30b16452c6e540890d123a40e448a805900ae016c84789110a322c6a847d03708fe1c6a846d039122a148c58d508b850a030416782c6a09707fc30a89189673006c59c8cc498df0a145644bfb80b6016402b88f910fe2c0c5f888f120962494241838d10e22fec0ff891911ea09d4338908b0c1631bc490508b8c4a07fc48c90370b46209448e85e70195412e43f8b032072120c1c6849909021a5c0ff8919206e18542ce85b5123a136c8254bfb90fe2c0c241838d00b6016402b88f917e223c424c84810d2e07fc48c903d0c1618544908bfb124940f60ff8919207240dc2ce85a30b7a07ac26d803a97f72214544903d123a21fc581903909060e3424c88851512120434b807500de412c6458bfb09b540f60ff89190b7a40f2844cc6b17e1421e04c82d90551421616f86b0a10713642e54ca780ea01bc05180e3194e12823e5c7cb06352b3656683e6a1032d9c00e507f81320aaa83ec0a315d311ec574507b9606120a83cc72d0e7d41de1b88377048609da83ac30b172941ce383858ca04305f42c6464ba042192a61acc35037d307681c8915065a0d4460e50718be219c2837c5f118d141b60c28c6897432e8415c506b803605bc13a845d0ade20cc41a87910e7a34bc0ed8e070b123122834c39509c1419e10e822306ed41962078570a0c7104418c8dfca0c3086c13b505f832a2bc272ec5271cb9417638f801ea0b70d244944edb850a3b6a82cc2890ebd415e2fe8bf8a0ab06d42d588530f863c9a0ffc58703fd414e7c5887ea0a318dc3394c9b849a28a201dc07100de00ec64d504f85ae1ac27f9c26f1fe541360488171027e397a825c87d177621fc581807100de337424284a100fe028c07750498b3a168c0f585ce905b0ec45e587f28a6f1c3c4168536a08f02ac299849e9c9f10dc7274b5580362d52822c693013e0aaa821c42b086e19ba675cceb06dd410613a8376a07f0df434a503d920a35bc48e503b811a23c281cc4fb007d40de2c181fe82cb05942b55035843a0dba819c2cb03c60b12554caa90b1d40c619685daa05b)) (q (ReplayFast.packedGroup 6 0xec80a4abd80762af277ac03b1de93afe01d8ebe967f00ec59f460d807618326acc03b1ab12c7601d8b1c96ff00ec5bf4dd5807637526c2c03b1b09363e01d8d8e988300ec6204bcf80762f3a303c03b0c0d2f4e01d8bd297a300ec5e84b7780762dda30cc03b0c31009601d8024804f00ec0134ab580762ad2023c03b008d105e01d8416946b00ec51a4a75807629d2861c307060229ce0a98a72a1830a4414a858f023e104439450bf832e1634111829085470b4c15145018c0a17a227ec03b0a0213f402340fd8e5203f439a50bd846a06aa85dc2d31bc142e601d8ef50d9642de11b82aa94cb00ec53250b59bbe297a811c8f10595304601d8c10884300ec0d08ee90b42108481150b38676286a858cabf18b539ee73d898c88df15fc20d846ea15f322c54582b6a14b00ec2a08d530dc20d5455a80c509610c7e01d831ea14708e411b82aca14300ec51a85e6a13712ac2598f87898a0312543c03b150d29b601d8a6c9d3311146c0c47b09ee2ba46adc129212d2fce1a9830104be1ba240cc15b1ab50d960da81950b1e20f44238a490f2e1edc15a81d506ca0a42285ce990941141e01d85070a16011a2aac33b0dad077601d909d214217bc30586c9146a184c09481330a1e0774143909b19ee0c1c1fb82ab0bb209740c281a71fce0b3416c8555103231a44f886b71439206650389e914122fcc4a04555865a0fdc30585ef06aa00fc37089250a2e15542c68a07192a25022aaca91110a20f4524869f132e278c552894883bb00ec40c90a1146a143c4d18605213a427c6cd89af03ba1964371805d00c21b842ac85170c26428c19689191306108c2388513133a182c4d281330d9217bc2aa89ad1fce1a442f6837b07022a744cd90a5098640741f345558d322e1c6348c9510fa266c0c2893514920aac26282b70d26028c68141dd807620648508a35213a366c4d7860b134a04cc30986c90bde077437186e102b600fc2218d811fce0aac83689ac83bb00ec40c90a1146a144c4ce850f134642746cd89af0c1626944d088b511fe04bc09986130d9217bc3128657007e269c09b8a9d133607744cf85550dca0d640ab8983214a3e1c49a90af135a3f9c2618693095942be34c8c9517c6221428d80831512429e51685aaa14b26941568895030a341463489ac83bb269c09b88b511fe14640ee835902ae42920eec9a7026e22d447f86e502b20774852c983214a24d47c38d371129077614282cb05560a9c0ee81c6a14b347c1d98c9f1036207c5818a89090a16ac0418a2ca14300ec36583271dea0c8420a8585041f17ac2f2825f041d3e1e16782dd05b2260c4d68f4b12a1330e1398cc2903300ec84e828d05d636a435f890f117a237c850830b064e3bd43648c11179e101c20a89c713ce20644f890a7065a429484f90ad0c4a099432b891113d60d6434c898b110a21f44448a8914921c645f1837106de32b415b816d04e63e1a856d0a30bd1429e6d486e30d7e36a44f582eb0c4a193432c8657213e244434c887f110a21f44438b0315122eec64b84850b56429c37250ab95ae42a61978d22a14f04dc45e890f0a2e155464a8eab0ace275c22a849f1cbe28b405b80910e8a1d3a40cc03b213a0bac6d486bf21420c9c3648ef5082a2f3c4f3830b214a427c85386e50dc6145c22589eb0cb224440ac85551686275c4c58c61065e36bc4da881912b21acc49e50a785d6161485185eaa14b19342f486e32147097410750a180761afc84e8d590a1e279c28989c705d61b2c302909f0266045456d89e90c2617bc850898b214a27c485182ad112a1ab40c285c5166e1c5a851c6bf05ba0b6c49e8959065e09d46fa87d90fae1fdc63587a120f6163424283952145429635f88df117a243c634869909c2061443f888510fa0e541568b79160634bc52484852146256416c893d065e3cd464a8083056a0adc8219021028628aa851c6bf11be243c0ff80771895428614282ab054e06141688c6913e1427e4d586bf13dd427601d85030a0a3bd46ac509b80760c846ac8133054d4266428876f0a462fa2251cd3909451cbe1ff821081ff297c382808501fe1cba84bc151021d425635a8980a1271adc4c0505b877a12aa825c6b512f5411635b8972a07b1aec4bd503b8d7e25aa81ccad71a4540de22a866ea05b06640df87850ef53ffe35e897a9fc306d40dd819888b311641c883cc9fab2fe479a87309f7b0f941f48ef78046137a773c6530dc109ee13d86889dbf31ac2414ed3815a24c2756c02912d537be0b38d889b2712fc2554d83846a0c02683c6b912d5337631c9054997b34e42d5448b8726122a64cc9a5032a254260ec15706b52fee4dd8b8d8726341a540c97d1ffe25e2209c439082611c253bc1c5058505e60bb8179025624b601180f292531f0c691491986ae2462492c553123b195c37049198cb21b8a48ac3b107261174486ce9917d12426132865e920b02b4046816f154a1d5c06c490194ee2a9247ec1951bfd23d601181fa91e3098c01f46638be23b9a32ec4752089196e2fc860e8c07196c030865c83ff00347ea40cb801a3f8203ac0171ded01c63018eac80df00546f7406588f2364a031c44b1b05016e3478d8a80b3005c769405785123b7a01fc03b00c500f65c6803b807e24140ff8919206e01d42dc85bd0b6a24a447a8925123a) (ReplayFast.packedGroup 6 0xb4c0635205833a0a92901c33b130547fe35c89aca3fb266c4cf8be9134d0d161a289869ec703dc7b180f2a37f26948decc990b1d343e19a89a480c7018c23f837b06fe46fc687859b0e2246f454391fd06c518a68ff862f0c52282a8ffca0d0c72284a8fec32323ed343e27f806308fe46fc1bf837b1a1e107c1d485c508fe46f4543871106460d8c8fb869503530a1c0d44d0f80c6107c23f837b06f246fc687859b073e2a1c27d832316fe47dc01f91fd08e61bfc8ff86db089947f6031847f237e343c2cd8a87064647dc1bf8c210f5e0d8a8fbc25d04ae08ea8dec47f23fe47f27b3c34d05123d9a687c063237a47dc6879202a37b0dfc1bd847f0bd6461c51282fd09ee056c8de5203a3ee0e34900d1b72402272c4e88c39139d48068db91b909c2285461c8a18a3ff0d4c2a7803ea3fb13dc17d8694a3ef13fc1bf837b00c62a1c8fb91fb841617aa8fbc063150e107c1d485c3231a0dfc1bc837b08fe0e348df832323ee11fc8fd871106c547ee12e8257069a08ec0c291fb143a28544b28a0f19ba265a8fdd16d15e2456a8fcc44d007d47de1a98355007e153c329844ca3eb277c29189f8a37f056c8df51f3941625847388992a3e300fc32784010bd135862a58d60a3670a1c8d951efa30e082c2f385eb080219828f6c32323d71bfc5bf51e982ae00fa8f3c4e122a54796543832316fd0bce17c82f30475352e01489a3130625444d7899b134e267c49a81b50a46352a8f1c15b007d478627785e5089619828efc4ef0dbe17928dac47f080646d28eec9ff13aa2604646894aa3b71ae44cd51d985560a94167809ea3af04cc09a82aaa3ab0b3415451d3933e02b449a51d184ca1b828e7c4e1133947364ce91cb8d7227528e4c2cf055146f6225803e80c746f48e484ef2362056c1bf8063007d47261bd91c788fe46d2725c2651c95471635782d50b95470e16d85caa38303bc17051b5a36a13da8dfc15306f613da8dec41f06f60dfc23f91b509ee463c23f86dd0a9e448436591bb9dea32ea8dcc9cb09c2281a8dbc84515222c4c44286990906274a8dac12902a6043a8d9c31f055546c61328d9521591ebe14487ae95bf28744e18967142227944a583b10d3a006c56f4e79937a258450589df1cf225128d7c4b30956131c76a51ad935a46ae35c8a1ca35327ec4fb89f9131a46544ad51a78d72267a73cc3b11cf146960e188aca347267c64f8934a34300a44d7519f80c20d6a154c2850551326664c896aa33b26948cdc6b91411466616c82a687bf0f7c20c846ca32f2eec35a9177937a45dc5055195836a29628c9ce0f1bf9463e8c786b923231ad44d4518f9d5226ba8c6c3df08320ea28c5c6b5142546264e7898713a227344aa862920a9461e132825d0bcd46164b38a11143a39c44cc4b9993ca28445cc89c29fdb11747f6518392be269c7478978a30321044cf517f935a45f635e8a14a2f703cc07a812b014145e64d5897d13f638c44a34e7b9cf6256a8bbcbe913bd45d650189db140226e41d88b58a2e725ec0ca8960a2e31a64507516f8d6a285282fd05f130145b65788a08a0bf28744b3905f141145ae16d82a4a2af455c4ed516993ee148c4ee51679436278429189faa2bb45744f251659422458e35a8a0aa2c318e468f515f941a0ec44df515d9386286c50b8fef1421456e35a8a02a2b3278c29189fca2af148c4fa5155854a0aac16c809ea2a734544ea5151945a0ad28a7c15702a20c228a6c0f71ada224a8a5c19503ad0d0e2da8e0c86830d041a18a28a29306cc8a3c63d0b5538ee193861d0d95319e1438c6695a706d44428a890b5610d443e8a491c760ae415a8d4f076a0504569464f8c9e194401f514580ba017c32f514384ea44da8a0d1390132107c6088ef5227f0674156513d82da05bc7b7513b8f9e0d2a89cc0991cd937be6f78374a26f091c624513586f60fa2899c6ed0c3544c676085f11dc944be4ec89b308ba1a845758dd8a25b05541448309103208ac108512b86320dda894c32d1d1e269a893c6551f8d416e25b905aa24b1eac83b5123838a0b2a890c357223f0d6401f511d892e223c04e511b838a0b2288cc5451e89445e01f83bf21f144567188942a22702f4164511185a6224c077510f99b621fa886c7ed0e51392e12b868884e3087c13881da82d305a4725510b8efe1ca2884c403041d02ee03b80baa20f0c446c451058e621c74010510396be436a880c1f903ee08bc14150ff8cae1ba287ec285059a29da564cac9013e01040d350fb80362c9287ccd8f21ef11f425950f5877a12c231fc6410c7d3ade7a18eb69eaf3d5c34c50f3988a1b8c329803ea1e31b24153809516ed1a06340867d0475420e563908315f943be1b78b83052143b616b82d5004943ae25c81d29aaf0c8c6ab50e98dde354a873c5c5099a0b5435850e58d7a1aec4d0461b97a6186c871c6cb21c3144477a50df8726374463250dd984e362286dc2751be9186e30d8ef49ff326247fc8956a1b300941f34a7194e2302a86bc30721ab054c08850d38cbe1ba2868c3250646011a867c9d7219b1adc4f24d7580be35d2865c6ed21932f4c863c3231821431635d89dea12b02bc7704cdf854a337c155503593c2189c4ee50158df640527bbc2232069087e10f8f76a03342544bd403b8076406280ec03b2039409601d9024a02b))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6443f8885110e1ddc5708c971a520c34178917109c20da4956c9c9252e15c2944c0f10a0a0dec23f82e309ee043c02f8593115603c42cd8a87231e01c452a822b0d953bb677a91d89a630cd47164aed92ae27746608988915749fc8c740f185c6018c4558a6901e11a061bd91fa85ff1a4c2798eec81e30e7c5438323115613ec340859b0b2613fc1718063071a0dec2e791fb08fe0de427b810d25121a5414482ff0dd208ec312826904f200fc21282871a6203c49558aed246a45c449389e3155630b2955ca1909c22742944c37b09ee0434191838d15d241643af80a30dd20a1c17f8625047609a413c803f084a34c694483f722e2274c4e0848308ba34c440951718d32138444292971a612bb64dd89f722e211745765297939211744d852899246231c4748a1913a228344fd897d132a1a7c442887d11122a245248719195a3b446138e2291571a042c982e3083e4a5c2dd85b911260dec23f83790e2213dc094810d008e47ec27d832302ee2dfc35186a5235e22ac9479288a5370c7c1439266a52f1a048f6ca8709f647b2340c59b05c6107c1bd847f06f213dc094810d008e0c8c5bf867f0cf6444434051f992aa06d44c351bf942a13844e75173a3660a1c114929aa223081c8fc4f9b8a46277a799c5b30b7e0ea256fc22b0bd50b8e27884ef00c63e6c171854b0a9215341bf803f24fe2b7c54344a39422259c50b8999135e4654545926285c73e6c17184ed0a2e107c031838d252e3ccc2a78551150e141427f86eb1dfa2af436586e3064608ac31288f114aa0dfc05091bb09460ea42e28dc51e06120c4098a91237e1af48b98a029e0725544e789cb226225ba6e2c96313a22814934897c894716e42dd92ad2556371425180a305921aa48888f03136e26c4957c96d191a24da781cbaf109621445818c97197e48ea6e2cdc513ee3c0c4e652ad93c227644d98957197e117413a922f9a6220d2251d22f1362128c4e6522fa45e120a251cbaf0762128a955ca0d22be347a94bcf9b05c613c420f8063071a2a1c27d84ff0ab60dfc94b83a90b8a47848c78eed16ae0a2494ed1652516456c8c486b522e745cc38b52979f360b8c28b85b909f60dfc2ad91e122ba4a3e35a92969f370b8c20f85b30b7e13fc1d44d138036344a1efc99b12a626ec931898485c73e6c171854b00c613c49478a8685c713fc1718f9b071a480417184fb09fe3e6c28b838d073e0f7a7f6c25b25390f7e1ef89fd13c6283c50c8c6113810f7e27089d1139e26c44e489c51fda2732171cf9b07be018c2788a8705c64a3e9528adf89b6463a533c1671451136e1918a6685c70f7c27d8505150e13fc7cd84f1083e018c17143df89f62a1c2a785510dda0f7c13dc03f0caa09ea171c38d05c60ea42e184db231d20b614291d889b70c8c7768cf70512417c947915b141e25944bf8365132d0b8e28b838d073e16dc26d8efd231e224c1918eed19ee0a2405082e301ee2b7c35a882d13bd3e6e1bf84ef14aa3e6c90a803f0aa24a9c107822b24fe4aa66b986caa54f082c54352a58a92153401f52a393a227844ca8c8f128d4a864b7819512a94a7e4bd89cf13f23e444a241a983521a0294ec25504754a6e18f8300835306a41805287840e4a1c11d5299887a112c344517593b626e45049175213227d294bca0b142e26f44ef89f90c524a5684c8baea5271bc462252919326277c6478944a51f1a6c43f8b790d6a280c4bd8cb112c14a3619d8992a51728244b3898106ca2662944ca1112ce270c4f289991df2252a943c1e104cd4a168598994a5070cec4c84ca7815a329a820d233131139e6509904112c120b64de8a0b105a39e2940c62717d549fe2f292150cc148d691a8996a4fb26944a889a706ca260a2adc0610ab549ee31790548f7b1ef415a5279935e284450d89671b5e266293bc94d198225a293ac993141636bc4b052739402257c6ce8978a4e30a14168887aa4df26f48ca8952a4db0cbc4c8526b8f5a29249315269832a1c5a933c2ab054a0b7404f4f338de63cca932c6bd139d498e0da884ea4c325444d38f4b1305497e35c89a2a4bb0cd44cd525b8ff621da92cc029134538b671689aea4af0cd44d3524b9352266c4d3924b135545668ac8a1ca4ab1ae44ce4f9b88023e6a929c9a30a46267a928c285059a0a92927c9ab249b1af4509524b9ade267a694cd2912e1492670a8a289a5325b44ba8d2912f1491e4ee8c9f1285491635e899ea487268c920c6bd13f1188e31187d8a47f19cc10e866ea47b24e46ed8954a47727244ba8c03127d48e6820895e985b27044fe8a0f13c6286422e83b1185a16c291bcbaf133d48d64c289951322264c52089889d7726144c6898908ba3aea7fcc99f13120cbc7fc5233930a2fa44c84ebb930a3aec4c85231939a27145f489b094b7296c4fc522f94fe127a916c9cd130e1c544aa522b9b66244a3e3d22b135a278c4a48997065e0bc455287a10f8d48ae8e7869910fe1ddc17884e1244948a6578858b0bfa442e8858198a44f0cbc4ca5225865e261a911c27512b948860de921f816601d290ec999193e252a8d1d1a313053b4e7698970a4370b9c43d52198d7a251290bc6b5132548562f2825f0bd5484e35c89a4a4234834317920f8d7226aa906c6b9134d482e32c8d94a413196410485e6a40f00fc0e282c30596) (q (ReplayFast.packedGroup 6 0x2e7c6d1922b1d2e159c95ac643256710a42d44e97950e12142b5856704263a5a944c4290acd47c627a83068cff19fc1f341938392465c2e692890326496c90641938326496c35c895083271a6c0c992b30c0a1ae4738899d130e0a24543820b0646355c183834d02a647c2959c32d066a0cec4ce898723b30a249585065910e325c43f8b7902de41942b8840d0b15064e4438c9709f6064c03680691d9315c4489419389f60f0c33291d910fe2de43f7888515124a745cf88890e322d0458185d11d923ddc0c992b312e9476627d83c323b23b7635c8edca5670cb419a89a3050e4ac66ab8a86a55b11842b8485f8b0a217a8ecc88515124aac94e887f16f22e7c58185230a4e14a48f691d90e694aae0d986450b550876444871910fe2de410e52a98416011a94ec017002a16ba944c1c9232e28044ae869910fa292427d915724b626940149263131e0a142c2875ea4b7181491dca8723eb082c52a51e7820e3dd28ecc7ed23d5465e0e491970d6a47d427f91d8999b0e346668062a3b325845058a03118a239c48f828d139e1a6443f887d110e22245bc8af9192e1c6427d89f90d723aac4d491d90dae190c32291e7043a384a8f3c39523cd384e52f87cb1c2628a28ecc28706420cb49468cf916ae042c8ec92298452069a8fac6b512c2282c0e48a03118a239c48f85cd07861a64442888711122d045448a9116261c6427d89f90a4e14a427f89cf03261b3c2d583130366391c10ecf770fdd064e29485270daa0cf418991ed0e6a1fbc0c9821d04461c840ed8c33003d47ce05184b0a3db14a472351eb835e0ed42d751b982da15c2218c43107e5465e0e486650d6a247c4628a0312f6258479081950d3621fc5bc8b810b1e13fc20889cf2182464e1098a86a18317fc430918d0e593b260ca869b10fe2de42c78f21082222145448b411fb6222438c8b811d92190c860833f1eee464a860c73110ba42fc2ff4ec9832a1a6c43f8b79110a2a245c08f210626377c8608ec9052946360478319052d46164ae8cc1131d360e05180dc9957140c77a41c98b2e072430585810b46360c65541c98392463a8b8ca1313f2375c33741c9839245a62828b3e9b07165c30a8d8322d2160469485a2a2d318540e4918e9b0718540e48597231e18542c085a31b062dfc11a8a86a223029c03a4fed812a0ab27cdc4b307ae12b2739c7211ce53cce23d871a827f050c09f80dc8b2f165c0314f299512296275dc54f1dcd072603181c90b02168c69491e5185a360e2c085b70cf635fe41285e6995713ec543823523d507260e491ec89db1ad44ef43e389f61bfa0e4c58307c6405450e85b700c6168c69489810d3621f45dd8885151216d44e189ff12ce28440d2823516fe13fc33f867b13aa11fc71081c91afe13b20e4c1c9065a46145acc34f069a00fa276c8cb125610941fe844d07560efc2d789e500de14945f443e3a2de16dc03185a31a5220940d2823516b23c7c27684f11afe00fc1f1834d065a32aa694c1a3150d2d6603185a3202a16d42db81a5046a2dfc33f867b0d3621f44428a89034a08d44128b5903920cb469484f5060e0a246554d29865a06a41a68cab8d6a47ca0e4c1a5046a08bc412830107c60a2408681c896b30ff422683ab077e465c8b48b5923e930b623f840307161794224927e84cf0eec1c541c98392099c01f43e3904a0f8c0d24b398ca23ca2583d1871a8529a66c181a48e6f061c0d787368f8f475c8ec475b99ee0c1c12e82108a1706d459c43e3846a0c12171d25b1c0d06a623f803f021a13da078c9c313fe3a5450d406385c6018c0d48a6903520b8c27f841f08fe3ccc1bd84f70a0a0dfc078850a87c3456c50440f189fe107c07883a908fe06a479985c506f62a1c1bf838d23f61c4434a8287253906a627f80f106f6107c23f82e309ee03e4543821309f614141d483e307c20dfc1bc838d035235846169097021e01740a4875b0b9248045128a5503fa08ac11382290c4a07349558b07051a49440e581f105b21f1c4e9899713c625244d6832f090602b465547c7a3724aac8db8625239e1a6c6588885173e162c5a48d2f0b1e17ec0be8e9b24520c443e34b07a37246dc05080ef1a52274c4bf8949160e26b2694d1cf0d3221fc442888916062e046978a890e3248ec74d8e0519622e7c2d485ab09c225bc49c830d192a176c18a8f8d1db132c627089cc8eb70ea41c686ed0b862af43ad4c2d864647ec6109200835313fc078837b08fe0b8c27b850506fe0e340d4810f00be30b493f9200985b0dec0d48a8706fe463c52a822b255106a627f80f106f611fc17184f7150e46341bf837900c60c8c8fd810d03521724301844d007e09e494341a989fe03c41bd841f08fe0b8c27b810d150e0c8c1d4918d06f2018c2e181a90d951d6e8db875b23721384950858e91571ad47cd475b92ca281c658897e835319ec88881a881e30b8c03180f114d24a222c9cfed038d142e087805f115503c6078839f06f20dec23f859309fe0b8c031838d0a0a13ec27b80f9021e017c02e92891b023e5c37486250cbe4aac52a81fd0eb61c6c69488c9124e283c4e089e3132e27f461683b108ba31842858521155534a68e7869910fe2214443877715c2325c75d832f05e245c4270836b25591d6e6948a0f13a627044f189fd076211743ad4d29a39e) (ReplayFast.packedGroup 6 0x17346838f5d139239fc4ce50c1882611c421f85e49f17140c86886ca9673096c0e54acd8d6a27e2536ca6d22de29b48b18193159a3e2c0e485c90b8e29b4011862923161ae42818b3921a217c44d44acd94da458c0e481930b8e13547c585c914da462c011916d0be21a7443f888516f22a2456686b908ce43444d44f8b94da458c0e481930b92171c536918b09f61bfc36585ef0c52008c59cca8704261a7443e88871f162d246348af9192e131400a800d0d6a27e44ef85231fc63f9475586d7067a3622536cb39218229b48ff52c58a0a28d2956c235046207c28f6c5230aa945b60e481930b8e13542e480230d323e2e317887f110a2de46978a890cde113c566c62f199a2b3259cc3e30392064c2e385c909fe2a1c27d82131f1643041918231241e45b4169869b10fe221443e8b03170234bc5448af915ce484459c516d804607c4907920d035a2d1a860c19309f61bfc2828d5896733a6c35c88d7134e268c4ce89830b560cec6568555037a2ce282fc61300e609e485085eb088a19827c5c19309f61bfc5438505046a356259ccba323d90f8e0c98b3922de0f8c84e4c4f833a313a0b9c4d505b202540b98882967313ec27f81930dfe42748c786b5050e273c2818a8717c601fc85c4a3b865a33e23e3cc010ebd04b60ce8046825704ac09682a68b9b1ae449a421d821645520c9c4ff032608742e189c31476145c0e48a09143a23b4465892b13aa0e4c27d89ff18ee1a6443f888716f2325c5f78eab1bd208845fc85cd1302063c5d880870e0517360e48193141208742e189c3143a275451d84fb13fe1a6443f8b7917de199428b8887192e37a463b8221119624ac755872d10c217fc2e892ad231d087627f84fb043a07240c98a0922da1f1a10ec193039228742e684fb13fe259c34d89d51412284443f8b810786232c4958665255a260482f81951e422ce420882891f16174495890c1065a0872956ca3b06422a1c27784f1258e18749684b399412259c5088885151223b4465892b13322b4c6bc4a3b832607245048a3b167245b650e84ff0a063bd496b4b3994da28ee27d8b390f8f064c4d789ff039228245088a1d09fe2a1c4ea82130d3221fc5bc92d70f8e315c8b6869911121c644438c97110a2a2447688cb125619941e185c312ce452496292ad02da0c442b88a3b06e14ab65fc8a5f0e62201c0b392aca5af27544d78981061a4b5a3e3ca1d13aa084c4d78a0914221f1c8b6cb1f13851f1e4ff89d50d32222438c8887192e21f4524887f1606282447688cb125619941e185c312ce498c4cc87c7072a41948b684891296061403f91c88f8f1f1c755816d062215c41b8842b066228ee1998a3a8f8f0a145bc872d10c217fc2c681850f8d2ce659c92c69f17287450b869b10fe2de45048c571302196c4438c97110a2a245a08b81160623b4465892b0cca3e2c54192daa58f064c50b81c91412284450e88ed119624ac33284ff0a062a1c28284fb13aa084c4ff869910fe22144438b7917022d045448c9718ae4b1c4c08e211f164b6e4e185c312ce06548a492c5231a47ae5fc8a5f1fba1fa43818807257a14948f552c78326275450e869910fe2c0c14392c7060e08a42f191b2a58f064c50881c914120bac4ea8213143a1a6443f8b0316f2315c14692db050e03e496e92c70b994b76146869911121c644438c97110a2a2410982eb11da232c49586650786170c4b39149258a4b740b6812106e201fc1969172a5bb2fe452f8e130e62201c0a292bca58b18ec2d4843325894b6e465892b1e7e1f2a96bc9810d3621fc5818b8115460a444e181950b86259a392c7250b1d4b3e12e8302a4b72c3466c4d95840e0c02303c6070ca236520c9d25b22de07240c985c324b613fc34c915b10fe2c0c96786b51546273a967c6b51379496e92d92cf25b647fa967d2d724b7064c0e4925b259e484c96dc60525b32a1c27784f125a14b3e2e18605150e13fc27784f10d3221fc58192cf25a30c8c10591fb0d220c1a92dc1930392496c27f85c325a14b5e59c91fea4b7496c90952d5861a0dba969c20921414b4634c887f16062ce4967c6b918794b3603680690ae12ce63028b38a59701b4033890b07620f4a960c1c5007d182630492c0a5930c740ce828705494b1e0ce9154a21316148844f9d803a0f5259cc58508063e7459c81a8a5830c7413f820b033a08ea0c9c193258218148b752c183264b048b752c59d564b0e2b38a5f0852201c95e52c1832648ec8ff52bf811603627a8c6431ea14af65148461256b059c2b642678b0a100c133419389fe064a8f8c01f03b5465e1098046a0c701a403583748327465c2e881c90cca064c48d88c312be28044e685030d3221fc5818b810d72368c4d391f112f206547908b23044643020c9c1930392465c2e683c30cca418c4608917139613ec4fa8699110e325c4428a8910fe2c0c2708567081a4ad474b52bb80522692831c50309f6418c4aa895b0d3221fc58186b91b4625448f8894d0d32221c64b887f17022de447988d1115e17443328eab217e1cb443085ff2573162c2c692b79c42032a831c4fb0a0617441e186650d724adc48388b9133a47c44b792a11e421a6c43f8b7917020a446ef90630b1d47c677a828703ba2a1c33d820b23e2140295bcedd0cca1a6443f8885110e2de45818a89192e))) (q (q (ReplayFast.packedGroup 6 0x26744d4896b0c4e1a742f8906f110a07240c78b491c4230d20a4c85f029217242c0860b0b2e168c69492c7904a29528fac9a71356254413a9314829305242cb8203a6262a1a0a4c4fb08fe03ec99386590cae217c27f8a870426184c0a4909d264a080c34c887d14922214544885f0b8e03ec32c806304ce072c0ce862507c629541d583db00e616a40f889dd13220b6481ccc5f1285080e31289a5116a235c4d389ab11fe268c4ce803f13061a6409b887f110a221c5a48b031512325c0dd81bd0b52391c22a84330acd03f6731869911121c6443e8bbb14922214544887f0eee2e045818b79065a0d6c1b88203026e046c07e414982924c9a7eaca831fa9052627f8699110a2a2407d8a870c26018c28286590cae189442f85c7014240e401f8a870c26018c20183e309ee0eac1eb83db02a205242d480ef258d40e64bc85a919630eac1f1477f930e25a45f8893281fb1a6443f8b8115ce222438c887d177629244428a89160640e4831836f043e1dfc4bb897912fa234c4b78971033209bc6d18ad701f91dfe34c88890e32087c8318e6300f204143b387690e8e1dfc386819b23ea23944e692d7196147de992909c847f47dc1ad4203861a4b54101823f05e13f569958969065e3f52995c87f17023f546059225065e383c270898f11aa23ec0655329950e14146ac822b21413f56109887f17022b9c444871910fa2eec5248885151234bc581906320720614994897712f225f4469896f12e225a42418da315ae3d042c48fd4a653222438c9063042621fc3bb8b0325aa0c3413483711cc608ec08d81fd05e204143b387690e8e1c348fa8a011b4627328fac87d14922214544929d23ea13841ca870b131e06ec15a51f593962724832809284072b9c8319039043e080c4bb897911a625bc4b889691b462b5c7a091f5056d080e10f906325aa0c341b88e6305e2046c0bf82030f3e1e743cc872d0efe1e9c0cd82770bf6162c1ca89cd11b627148558986a073418c605897911a625c481c8968a64f4c8407d5325950e1b1c991c19d24a14c868da86e8a63f0c344be531d859e031a98dc449088a0e2a98cc9a71356266c4cf8a4113514c5e3b981709d33112474c50d989be436298ac9511e1a260a989c19f1c1135861de8d60a4c349844d389ab0c4e26a22cac6910b2a0a9297dc58125f509b64a788d511f6264c313826ca6231b94132847b25c22ad474c803ea61f00fc05e828520654c361dd8d60a5e34bc4507530b87624c269318a8b18b5217e42f859701f618546108a87046a4c1e2c185a282470524091810ea60b050c29b5303829a0d6a980d1f9056a261a97fcc0b1c2a061c71152fd8b02461c97dc5e71fd2168a42fc0fb23d2217a97cc353224d4bd6543861d2025217e42f80fb135a4bd497c912714c94be696d917ca5eb217c07d89ad25ea299436f917d25ef09742778500a5eb03ec8bf92db8dda4b6a979c52514594bc69318996a5df0d641ab8ebb007d03f63bf80fca5970cb437351ff92364b2c48151f5816a29828f5c49b0b5d217e07d885f23d32a1c30e8323184130f697789b890bf13ec07d91ff23ea30f41e185c310be145c2a5869910fe2e0427f8665150e084c71d92f10d32221c64b922b10fa2eec4428a89168221fc5818b79134a22d446b89a71352268c4cf91cf133a25444b58eab072a2a0c56b914923d5217e07d91ff155a30f442f91f5150e38ec2e184ff0d3221fc5c086e10c4a19548f492f18d7a25ec4b08d9d140547a634c887d1776221454488b511ae269c47f89a9133e00fc4ce895112d604dc56b91490626388a42fc47b10be3e6c75d8f970caa47a2975d2eb22ed4bbe5008be913b54bb67808c0aa5d71af48fe52e98caa00fa61ec4ff0d3221fc58191f518794b9e50089b9175e276a972c9cd138a2ebc4d84c3d987a1af450189cf154626f261ecc3d13494b8e1ab86e2a5c3152c60252df94022574931898ea5bb05bc7e751f58c0a47d296dc64d0dc147fe37680faa3eb2a1c07d864d23ea1bb475d86e10dc6154427791b1007d217e2a586e087c711fc42f424186aa00fa0e4ca891a5e18cc2d582410ce1064e0dc85aa828f18cc3338eb3145103ee1f184fb13fe07245048a110326286c50e85c7078617240e686ff23fe285c2f8862701f6260434e8aef18d22d24775887f110a21f41c68185031e065c0d6844f08aa2c0c6978a89149219c4645826904de0eac0a38e0a82c31e143988c25037d051e47688cb1256391c5f8894b004607c41f382d3098a266461289e481f7286c50b8627141217c450e88ed119624ac14684ff13aa1a6443f8885110e41bc5bc8d2f1512315c338866f19162964137827308aa05f40cc877b0f021e143f487030e621cb40df83b501f6058419c8525016a051a8ffd2c523fd4b5e04380caa3ff382c504909d13021a7443f8b81160623b44958f8b1c4226bc7088c0b0196120a8b7c13b02e10f8e0e483e322b60f8c0e4819309f61bfc35c89a51cff4b147c543e387c645bc9628e7ea0971634065858a9cff13ec0c983e30dfe3e2c8ff4a6d8d3621fc5818b7918d24b5c2c543e387c629b48258e7ea5af2a0c065504b89fe2a1c309904b25ae2f9c68a52d78d6a2512963c94309fe2f9c4e64e7f94da0f8c0c98e7ea2db25ac5f889349cff13ec34c88890e3221fc27f86ff1f16) (ReplayFast.packedGroup 6 0x7c0ed878f0f1a2c0c57c8bbb15063f9405b8c7c9b7313646dc4b7d81f62df42e0935496fb313c07d8b7d134e28344e68a0112be25e42df932d13752df607d936726ca03ec7288c4f16fa4dc695d80291d5a26744a8899b1c7e24d29b3c0fb26624d962df9354a66313ec627933125754d8e4c089c317fa259a998d1a10052267c4ce899b2662268a627c0fb09f64d9c9b185c5189e4cf48bad36522e94d8e9b1933ca6df1ae45085175a6d645d29b2d365213a1be49b6d19d26d74dac4f289c313aa27fc408c3b108ba20429b5c62f0d72267c4cd92951345313e07d82db266e140c2828a87098e3bd462750a3813e428a9b1d363231d4da64ef8c7d13f13b8e50b85f117d63b8c2c6536781f64d969af9354a6c703ec9af909d0df24d543938bc5978a26bc4a8927b13052f165e2927993fe256c93d898c978b172c8cd8bc521bb1ae413a88cb11da266493c9263061e0c443df87a11a5e07243ec90dd1a75466e35c8966978b466c2fe85fb26c206d49318daf065e1eec3df87c10f420c445bc8a89192e1f645e28b97253a35e4660906314be10d40a353618d7226629afc6f726bb38ec543535b84ea43ba9acc8710ce54cfe37286e112320d6499f535795162a92970c47b25c203ea9aad20f14354d4e4e88a05153a26fa9a8c2610395209e502862f1411043e27b88271aea043a9a7c9d5194a252a9a6c9d1194a251a9a5c6e50dc23f5448453498c52189c50b4ac5958a16a2616c58118594d1e3c98baf13894cce1689332a5c34cdc35186e51ab61b84970892504ca00fa9a2c6b914354d0e1c989c2a683130c669533f8cae00fa99ed20d14214cee5b492629ec7026416e84d11ec54ce626b8db8a66f11ec96384aca66b0a1453753339ca231ba998c52318114cb61868572a6532afc6bc4345868a26725bec4bf08f62df4963c4ab070224a26decdbd1411425e4e7863913a93a4e4d88987261625526adc6e11ab61b9207ecaad007d03ee07e80fb22fd356e74c89089253356c27b47d5833e08ea101c45d141e189c49388c913c62ebc1d888510f261fec64b887107a639f491f913d0ae1048e545919481f703ec2cb85810c16168c6948203258d03ee07e917f08fe03f4749885f0b8e17244d68123213a1b0c07d412381fa3a4c507885f0b8e2a1c309812281f703ec84e86ef00c6099c4f189fd0c4a283c49388eb11924c944cb83e3065e0eac2d48d1f10a61484494462384de06f4311836e87af2afc3ea412380c613fc4e9850512fe1894050840307c613dc1d583d707b6425c09185a901de212c7ae89489d2703f44d68e9322f94c562429261811e4b5a3c1c78303313bbe05980871ddd46de8db904a9d27161499484031d25467e54386c30346168a07ec47f01f9391e4d58beb12a130d694f81498d7a4c5207ec85f186a052407e92610d3621f4524919e81fb13ec07e8e472157160c38d4e4790be052427d80fd0b2e391c27f8c35150e084c31086250d3621fc4428b03170234bc544932d0b46061485586bd265f302c4bd50ab933a25ac54190aaa65b13ec2c180fca39f1af44b050ab916a235c4d389ab11fe25444d1899d12d6473c85583131d62023c5295315934626744b58f91126930d627d80fd0b2e2a1c3108c34a33f1af48cf52ed941a48064ca926312c5467e505899324c625827c3c9f902de2512780c1a123a9391e27d80fd0b2e2a1c3108e4703464c1a723c0fb09f603f472385831975391e282932f26564c5401f4c35833e4c1a07ec85f0b92052407e84770d2607345438505186a06741939154986b480478082af186903f6976885f029203f48a285c701f613fc54382131f0e391a780c69910fe2c0c900919f1e014bb6157885f0b9207340a484ff150e480461a8327264530d634c887f17022c0c61a86bd001e280c48f88e712f64bb44e7532796de1af494f530d93f627444be8f91128d4b2e4d2906f135508fe4d18983133e4b7449a40fd81fa217c2e48a87064e0674928821309fe052407d823f1c8f391c90050ab890a2672723ce470d7a1a6443e8bbb14922214544800f1416247c47389df2156264a723c69910fa2eec4428a8910fe2c0c00789a511ae269c4d588ff134626744d48983133e17c43138cad0392296456b8e471556149424f423f950e1b8466393330d8608fa8cfd19f065e2a4e35e899281fb03ec54980fca33f48047ff830d26193f5602f919e81fb2a1c27f885f0292171c07d84e701fa01749958f8724021a6c43f8b7916062e049988fff1faa0c3436392cb261b1a6c444871906e2418c43f8b8118164c9c7314f879f363e1c986532b86ae1ba207ec4ff10be17240e6814901f64cb401f932f2666480427f869b10fe2de45818b8126622a1c2738fd506161b1c3738fff0d7a1a6c43f8b811816280c0c780fc9fab1a6c4428a891faa4cac4bd897912fa25c41d98c8aa6674b846635331934a235c4d588ff133a26a44b585f11506383c825532f86b21ba2996c50526294cae34d887f16063c04007887d14923f544bc88f711a625a485489709fab1a6c43f8b031e02222438c8b81061a398c995922506663f52995cc0b061a418c1b893278d7a046c50188e725ae273a780c00f134a235c4d588ff133a26a44b58f0120dd4c5602f83fd021e13da838c977150241c44be4c35934a22d446b89a71356)) (q (ReplayFast.packedGroup 6 0x76a8cec3c3269615cc5b585cd271e4e9c95d935500524d944a8919d23994e3e9a58ffb8d7226744d1899f126a3fec4b55179a2f226aa9a5c57323062dac2e6934b2752471c2e6918326964ea41e1938f27570b7469653a98b02182c694859ea71f15cc4a5918326962dac50d89ff13aa2794504872726b705bc49588cb135e38b44cc8c5f015a1eec3e087a116062dbc3ec8da301ba3d041b890db26b54d2e2b991830b9a46849a585810c164e3a9a5c57316d617348d0934b238e4e9e16f8d2ca74b28048aec9cd13ee42065068a0b222a26ea7d6c9e5142223b44958a1713fe286c4e18627076235bc22e915d158a1e4c290852510e203c413a826f2101357e1d58fac8d8b1b146af8ef4a74725d44988969015a31f2923d24713214e864e2893918be261a9cfc94312664d3e55585aaa697275499f89aea38f27548e38a1aa2f30cd48bc533f92964e5c4c05327929638c44c051c79412279450889ff1022270a8c4d18913a939467288a08a22b17c45c74b6b8ae6173437b935f230613ec8e38b6b0d9240a46d691148d931bdc27d91c70d92136435546c98dee1814365935f09f6471c5b5830b0d92393435c934ea4331bdc2c18ed2a38f140c2828a8716ee1b2c1188d638d1a358c23651838ae6463a364c9a3133e26bc49a8d2b130515ce37586c9267e1bac3728a470ae6471a364c6eb0dca46d436449019202261a5b4d18312e124064e489c512de24e460d8b6915491b26375934b0ae71bac3728ebb224213ec9af92db0532173437586ab0d5a291c3728265065a0d6c0a9939f0d1e3b4c48082df09b21b242b989a7134a25ac4c1895106ca0e4c4cd4ed38a06185458e45738d923ffc18686bd140626f42b989608d931b244e64901920226744d1899f12d624d4482898292033b4c48082b7264e1f02769c98712d226347188932920334cc7699219061a38c448089d89a6734cc4e2539f89ee140c2828b77071246ec6104c058dc21b9475d865518094e7692f89fea7372634931895aa733068492853478c5e4d1a480c08d12014e5e1868ca4a72b2b5c9c9cc2514514e4635c89e4a71f16742cf837b033e083a9c6c63314514e2e1bd9389a42a3fa42f5538785be1ab29c2c2dd1d454e0e2c0871aa70336242b8537f9faa1ba29bec5830b394dee1978932a6f30b7c75153778de61aaa9bac2d10d594dc61d5844f07c94dae4bc895f128638fc4dd4fab830a3eaa99dd33b21b54d6e010830f1d694d360e487be980b11ec602803ea623049404f52e180ea127288ac02923423ab44cf899d134624d47fdc523191924a64ff895b13f233744c646c9933a3a4c4e246238846106c34645cd89fe03ee27d80fb0c4616e42d985cd25c21bac5bf830b16fa16ec2cb86e5065a291c3128a870d9208d470485a312124d2c23f8691088a0abc4948fc905ae4d349888ffb134e44544e65183933e27149b589d89ff73fec8c1935b1345460e9ad9182a6d738c449d535b994a48628c1c99f12a2266c8c189349ff726c44aa89c5252e24e41d88ffaa62325e44a6897112da25d44459183876211747fdc01b1589188e27d85cd0c4603ec37586e50b82291c8da91c69d73269c655c6bd14153076652893e8c4703ec2e686eb195630749b58a4726222cb4372826506b604dc9a5832d0c4a14146ac830b1ff6188c4a88c9926b5188e7fd8b2d0c462b068c18b8324e5188e9b688af11a223cc4aa895d12b6253c4ab8eef0c463ae40c78cad15820a4275cc0751d72347a9b6cdaf04ea263c900c19521dd2cb64b189ab141a28144be8b2d24014dae2e680fb148e1bac60e86e5267e471e4848445238d4d364d5897d263e4d329b3c9a512a225ac89889a8a67b276c4b889572262277a998c9770be225ea8e0cbeb129945e68bc89d09f37195c8904c1d995603ec2e68a470dd61b9413285bf05322ab4449850522420d6c60e814d01423e6c35491c09f371abc07684dc9957173407d86eb26be42742818c2d1dea32ac928934a995703ec2e686eb26be427461690832696313e1688c6e985b140c5438ef5046e1b2a2e6c0fb178a1732436ca7910da19ca5e2c5b30b2e463c3058c2c8b2b2df48cf86c70b292df66558b7e8b9b13ec5be8c4f01f62f147cd85c50b824cdc54386a90d46131c2e692aca22b44544fb52ad93a24a148bc4f9b81f62df46278f9b0b7e468492ec02912a2260c9b2919da4f64d527cdc0fb178a313c99b84c726e139464c089c312ce38fc4a54bc581f62f142e285c1267a4db49aa4bc596fa313c07d8e510b7e3e6c5e293649f374d9c5064e51a6624cf25bec4fb01f63e6c16a85c516fa313c8ce8e51266e1a8c54385cd8b9a476e4d289771412272c4fa8941066a38c22e6d1a70b9a269c4e6897913ee250c92b8e30a34f26044e189d513fe252c683c39308ba02340b78b8a8b9b495492f80270b9a266c4b6925d1c6224da2e6c62f07262e3c2f786cb255a06b45cb884b16061224683808d0b9946768ce80fb1f3617145be936b2679424631792c726ea476c1c9845d2122469a9bac9b7146e2762963c9b1138a272484c92e49f372df433282af189e03ec2e583c31f3613ec9b94f9b88f63e6c26192c6a6e746748e693658052269a8e6d1cd1d5a00a48d088b511fe267c4a88c99134618bc13a8523150e1c5c646900904260e5439487210ea2) (ReplayFast.packedGroup 6 0x2a445448a4917762c4c3eb93bd25ae4e52528cf5b061a29441484f5b8bf6368c586904a9d27263c48a89849cab1af44de4ca5851a281459686b3170730244df4b69946615442a7827b0752145c3758b6916fe140c1858b690dd62e0c65286bd1ca92e0e1468f5b09ba16e435e92910c16160458e4b698dd60a345c189e116d200fc196832f0dc6262431286590d924cf25c1c6eb17061af49cb8e55a00a24644a24b83861a4a8c72a9397128224fc47788cf200a4dec499823d1202347c24e86311036208c5bc8b030f864ef49c94901876645443dd87a116f22c0c3ec93bd24910ea64e891cb138a145c37589010752386494b89b107620f044aa8e9304ea36b42cb886d0c4a189c37189cf06ae182c97d43c185be32e21d4c51712021bac2a789c513962e0c94b89b107820ec461489cf0a060ea41f14c298c4e30762f88c28970736e4359922526da2552480c6eb061a27241468939120205bc3648f7f24791b2616a846d09ba1aba280c30d12aa48f45c18d9c88db1714813427b9466145c13d899f133a268c37b9219134a1404364893508da30244cd46c9934632344ce4501934a153c2a8803f224e0cb41ab8983120a24d49e1938713360e4c93e446d8b7e36e4236427b84f60a3401486f720521704236c6c9231d09ee90c8a330a0230749e1854f0aa21bc42818505150e11b45bb827a983b15442a78517061a4f1c97484dd160a170472a8c1d187a250440d8b8117b930769e08c1d205e1eb29e3c9d9007e24ec893832d1c2d4ba62df8e5507864ba460e89f5278b32344a04c1d861a19949e087ad0f6a2eec5898c97093a48ac1d98c1d1b463a5a9e0c30d17ba367449752e98de20c3481492e90c0a1934543827f0d094ba635e92909bdb09a46f64501a396140490cc5b3243114062a8854f0a2e272c9e0938712aa2f542f78c2125d213bc543822b0d7a14044e753878dee17049c353c38b7e136458253c18dee2724146893902de240481489551b3a39843da4901a44a24029dfca832095107620e8470946713ec51953bd9b46183c7418a5e8c1f17f43074a33821e26b41468a32a6db0c349b6530fa1fa4c3a776c2851dd944f6034913ca25b056c89652d18c264b428a0c2d922814d263329348a7171bec71d8bcea2a30adc05a80b322a1384e8318e129ee705b47b9528f80d24e2a7ebc5911fad20065f48800a37743448dd514d8d9a4a3a3adc2870eb544f6004913ca25b01748964ea39d46453285cc0452171467e8cf8b7ca777099488f5173808a45ca6c0c54b1b01372e6ea8dcaa0b71a4c66946078082181a133c47f04cd34c623a905a94bb0bac6984431881610c2397c0610e5d129e20583f28473129c52e403b847200ea9dcca5f17f228a40c98702a76f3ac41cc53b58ce64ece2b28374a763086411087070aca19d29d7ce250e6a06343844f198666059c78c53ad8d3221fc5c08c0b030a2de41868e63011e021c46e890b11764eac4ed8b6b10814eae85f904b031e17ec5294faf80d201ac1bb4e39a2d216925b5c60b1c7128ce519810f0b9a274c4fe897f061a2dac7d7938f811e328a9c5c1670aca4b829b2c5251e6d064e31981929f5f0c344e991b70b02182c2cf859d030a0e341488faf0f6946de50c830d13a6278c507892711d6232450391b7010e0a4c3d987ad0f6a2e045488a8917762c4c3eb8ad7090e38549b2858d0bfa4b5c7125365832e16240e48e24a36f0c348db87b30f5a1ed45c08a9115122eec58987d720962b5c6d18e150bfa2fe439892d78c663e342d551b7861a0a4c1488197031e4b5c52985fb236d4d2e3188a28a5df286449388eb140e17c482550c1810e368c85f818f14a528ce08785cd0cca430496d860525de269c4d6899d1346267c4b589af0d3a148c43f887d110e2de45818b8115f22eec64b8c7d093a3aac1d9934111ae23fc45a85d10ae626942c08a330b3915ce2b980050162388a9a0c33d0c8a1b5a977c10f21824b6c30286650b9a46ac8e58e4d0ba20c3434e887f16f22c0c5c08c0b15ca0a4c7088185010e38e435c88ed125615cc50450c1821e173486088b511fe269c4d6899d11ae267c4d4896b0d3a21fc442887d16f22c0c5c08a8914922eec35a89af0dda460c4c18e0f184a484c4d2861516fe2a1c24182351241484e6d190bf15ae2fe439891a78c7a46760de85aaa3071bb455686e11f42195488f50c1a4ca3ffc5b5830d0d3a21fc5c08c0b0526383c04381850b9a210434e887f17022b9443e8bbb16062de43328eaf0d7a247c2b98a030c2a28cc2d24b6b821e45f256ac6ed25de3e822b9cda3217e37f4825410f8ae62dac8c184fb15aa430484e86c3021d43062e68b6b230613ec56a857321824cdc7fd84c723b646748bc91a7133a268c49a896b1a0e266a8e6c16f011a0e4c5c5410f88f6161420191090a0a043a8d3c6b9233b15cc2e68b6b230613ec56a90c11ff64cdc26391db234e286a860c47b26812b565b591830ae64d2c56a85cd1ff64d549069091a122484a7fdc5810c1616749c5859e95ab17347fd93ab1ff64d2c5b5920f21821ae44d389a3133e24d44c1862f0a462b542aa50c18e4e460a7fdd34b0ae6460c5b585cd233a1604305859d0b3e0e940c290c11ff64e9c26c9355104a179c312837907da006462c80291346267c4a889830a4609d42aa8af90f1a)))) (q (q (q (ReplayFast.packedGroup 6 0x368c6608a5f27191b264d68997065e286450788eb124e232436482d9129205bc62f87570f761efc3d0808301162c0c54487d91b460dd413993b88d93265c50c89ad141e1b2403f8757129223e401189c107620e4c5858b8c91f32a1c0ce81fb03ee09e40e5475782de317c3ab8fce84a308cc4d686bd142a0944176c233007a25fc8fb88f884a308cc50389e3007a25fc4d6855b143227f435e8a1503ba265c128896505da2994528c4ef150e1b0c90542ed935a274c5b3894905b2283c07d8a5084a3265c1978a0f11d6249c13a92f11b5e2b1c0da87bf05da18cc1284a51935a2d9c4a48a19122a2704475892711921b24011807f090a20345818abf177620c424f849d15ae3aac9b2856701660eac227845b27720fa42fe838d14ad23e6119803d12fe427428286c30d8e20b49148a548d93427454386c7227d156e376935c875316047444233807a08cc4d3936f134e25e4375909d195508ce087803d0466267c4b589a307524d7c4d586c90ab626bc590862f1db62d0c0d680a3197a31f2364c10f0a9e154401f83571db6098c52243a9933e268c47f88b5021e145c4c1935f13560ea44d7862f06761b5c44f8bbf0f2631f424e83b3269d0ea69af89ab1306043c28b83a912a21b244d286eb16f91b26375909d1352189c29ec5f11dad0ea64d182db07521bac65c43a99356267c4ce89a5122a266c141c6eb152508ce01e853d0d9208cc9c8810f0d92156c59082830052071c76d42838d92043c2ad8b211c9a3b6c5a181ad0146145c24f881f15121ae45cc9325152508ce01e853d0d924e4401e853d0d92390c119803d021e14f41d486c90ab64d148cd828321ba17bc2c291e08507128c9a486b520aa264a119c03d0a7a0ea43648e4d046623e4721423385b6043c2ad8bc50342072c0f98feb05060a9411986911dd123e601e810f0a7a0ea43648e4d268a45d41e18b690d72252c9ad8a088d930ea408785170a9e15443758a5111f21b245be82d1210630b463746c98dd64dd43648bd5261d23e628b854f0aa21bac52888f912323ffa528ca5112e227644f08989213a2df44ef89db0c4e2e0c2f889b31dae2a4c4ab4a5194a225d484e924095270b6c6a04a51973a42745be8a5121062a4a72ac94116ce263a549d24d15262d9c47788cf125e401411e8ac694a30b6c35685c514a2318472a4c29955629625cec8f711a625f447c8969047a2b1c4a68b6712621acc1e0896d122a25da5b3ccb3193d2b1e13a92630f7e1f043d08b4115121dbc3ec8ad71002309c5b343a987524d7c72643a9821e153c2a8935f11f20ea432a92f71ffd28ce1ab83a88a7b00f44b791cb1392043c2a78551007e4d7c37589d1213a2df44e789cb0c4e17c4519853d06ae3ec476d453d930e14f476b85c512a928ce4e289b1252e0ec4614453da44a2b1c356893927420b6c3d089550fb2436a01eca33007a26b45ce853d23552e7601e89ad146646ac5328b9d0d7a28542c0860b2412442269cca491776309415a849d037601d265bc2d322352e7601e89d313fa26b451991ab173a145c80491b6973b299432a86bd142a2b0697b912694a728243058a16807b13ec01e48558b8a1aaa345cbdd12811a1665b8aa484f71a2c42a8684807b28cc13d89a726de27742a8854f007e269c18689cd13ee145c5ce86eb141a00f435e8a0b0cb2182c2c091df0dc500f648d89a7118623949cb894320121bac01f830d051a280435e8a0b123219644c886e3065e3bbc01e825715820b7c35989bb08ba0e4c3928185031e065c0f8801907aa1fd45818da314a52e764e683a9065a0d5c4c88905128648649c393c314022e744af490197e2252a1d4c6f10caa1b8a13dca330a2e0a3413d83a9133e26ac4d189011a7226bc7ad82af1efe2f147fd918e9eff26bc4d189ab133a267c28b89a5212224545b493729eb718bc47f88b513060cec2aa889f0f422efc61282b5056e12740de81bb243d34e64d5851709ce1b342a785510dd600fc11e8f5b130636e448c91fd1a72492a7adc99f133a3d6c4d28e19078247f44cd89511637207c1d88b1a9eb723fc46b891513361acc4a881b51562226c31386311d2702d4652c76d145124064d1899d0a2e323449a4841a4d636721d4ca3304f60ea428b828d108200a44808b692722240406786b913fe286c4e18fad122a28245e28ffa96d3136401185c51b1a157c0ac814f1a69240614686b9267d2106519827b0752145c2a7855116d224044f0803f0dd60c3465283c112ae36bc4c4891910813296375803f13b2276c6528989123236e44ef8b831365329618686eb007e27646d7895705be1acc4d9845d07261c940c28b8313be1964371803d04ae07c400c83d515c220d465f4b838c4e4452480c901194a31643758b82994b0c343758e190782329474983b11a3e189431386e324ea182c1ad8581230d3a4e4c28daf12a532964ca896322be4c22480c9010dd636e45c1cb830762347c3128c238dc62f561ab803e970700fc48c8e5494a32e0c5024901861a1bac6528e9314a236bc480895a94a30c34807898f129e4db45ea832d0be21b8c32c927492034024186832f1b5e3bbc47988af11a200fc4ae823d12022944611849c9d271acc74989f5181226da749ce931eb631844dc4f5b865e0c347779009122a22dc48188d914a21ecc3d687b51702) (ReplayFast.packedGroup 6 0x48ac45b8b428feb2d4c465892b1386245445f85210a4a1fd43f98b7916062afc9de8b9919362eba721c7f70e7a2efc3c98b9f23fe2b5c45f89c318fa2e5c05181ad155631e44c248bf87622e32439cd41119a2d4c0e88697078621cc3ec883310e232ac72185230c5e40249158b43117e2ca44564e43839a2d4c465892b129602340b791dd0a421494721863314521cc438e802101be1d64763cb7916064ef2721c52102de2d4c7028d2d0bfa390c18c8f849c8705bc0468a5f0e3e00847af80de9a5b19c41378d2c96533e44763849e90b321c45a993491d36216429186b5201223145a1485990e24d2474d8e0510b22d4c4658a170be22ca2439c697007a1fdc5df8b9f1956390c2918c7d0c5e028c5df879315ae16ac0d68c791dca36cc4398e9a9dcb1e4c844939e98f30a2463c4e43a112252a466cd4103a22c2c34b803d141a459c7218963032a3b945f488cd15753b964fd91672012248c4638a1b141a3b943ec8833113e1ad45098e4d0dae3ba47bb8dfd081e3f8a774c19519b220fc41e8845108e0c5c5dd8b130f2e1edc24e8da3198a169c52f905d22953b9649188c718d61e443d887a1177e1e4c6d18fd318fa3d4404680a3198642d44a389950e3e0b5c144801f058e06b48a54e43961607446a089fb22ce40245068923118e073472188331dca457c4df849d072637a440d881f16f22c0c570858b1576300c1e882211edd3b9658581d122ce27ec6558e89952e251a726c32d23b24a12721cbbf17d226fc84485c5274e251a6a0cb0b03a21a5c01e89c5139a22e448388db1392272c4ea89d10a4618bc96383c31a82255495082751b5e17f472187d910e2227c3398fe5268236240b6912a9c8718bc6d785fd0bf609d43fb87910f26163c7ed8f51072e1f843f3873100720cfc18c90ee9b5f3b9466c4d4193a218bc29189071172171435a89cf120a227c5c487a10f263d445cb81ad1986261c14482d50d620b0c16384d9069a028c49c910102de006406e4cc386764542482c5550dae261c136c32d23b107465858697007a1bac7c585ef258a07445018a011396276c4fa8977140a189c51f89b904da25745f588710f2616ac661918484db1bac23686b3131e24144a041d18d2e00f43758f8b258a17bc58582eb04da25ec54088f7116225e44b8896f12ea25f4245896d1a8225348e082751dae21c443c89690fee2e243c987191b72163462b87ef0b5624c40e88c3302d21f2a6a0c9791502122c4b6897d1162234c47b897b08da1acc4b4893102de3504419887120e219bc139826f194f05bc9b28d890116329c2424d41815a2e245df87931f9e327c7ef85ab01064bca136c697007a1bac7c592c50bde2c2c273826c998706b414483511b723ff2136c3f719861bac136890b11ba27744f089df170640d44d9933d22621acc49d9089106621c4338866f04de1154696c16f011a3d742b587591f22037c0a1910484db330c37582eb1b5e1f64419885910e235041368a0b1a5a257c13a91311a7633ac316862b08b60c5c18c93651bf134b63758d2d137644547218cbe9a5b11b43598991128624164828ca084db1bac7268e8904da254c4de8627226109b67818b5326ca34b46dc8ee9062e0c647ad826d1b124d3479a4f5b801e22cc1b288ae9e0734ec337862712c13ba67d78ceb04e609bc13a88af1dd22582744c6eb1d113b6e13786709c9b39346304e438a2e390a5a9c017002600545a94e8990224d9469686b3116e23644818e89137934b69b28edb101a204c55f8a9103924a745cf860f1e0605bc69685709e0723bc4a28ee98c4e32f43374edb96662fc44778945119e3a2631386710cde09cc1378cbc9a831bac5068d411425393628b848b1c8718945234905920a371628b8fb69a832a746a0896319b220f44228847157e2eec58987b71d06258c49188e9118e37141ca8ad7229242d4514880702ce149423085689a834d4c6a0846d0d66205c4ca89470ec202b47c84daf8fee31ac39e8bbf1d061bac66c858b1d5e16345f88a83019647fc47986b311dd35065f893530d66251a661c6eb138a273445c88db139227444e7862719863c0c3ec883310e219c4337827304de4a5c35989391a5b05bc9b2856b1b12145c18c90310dc9330e3c987a1171227144e489071172273c6b78627191629644d88f03076611b4359898712723094516816f01023f3a594c6710cde09cc1378455197a1494804872d00721e7c40183f30bae08040c080050b562ca48254cbd88aa189c5148d890f361e8c04790091d06295c218880d0bae2afc0c08a58995713642e290848353100c0d44bd58cb208342c28bc5880617b217ec2fd0bd105862d485ab16d20ecc0b087e0973b0d4c1204b69975e38141cb4b439a3e0ecc4198871113e400c9a08fe50e62330c5fc4b0b8d2e00f4563c6f725e923e63d08bbf184a0ad415b922109391d5e2df8d2c8d934984148423389a620aa01ec233135a00f48d542ed83420952128c60b1a524ea407dc5970b4500f6119803d12fe26b41288b7d01f6299435e8a51142903ee119803d12fe26b412880fb275245f2101c203138109560fd81f704aa072a128c233007a25fc4e989ad0ab627f44f18a070d7a285412885170a42149407d82ed143226b450788eb124e23244cb86c912ca4bc46d787bb0f7e0c441878b031512)) (q (ReplayFast.packedGroup 6 0x12746d993410766241602a872b0b561e2c3a981bf000a02da47cd37923da270a445cff30ce5070e0e68635105e02340b7888b101a205c55f8bbb0ec21edc75781c31f22037c05380210e3a1c0c2d5817d1989222e5f8882f9296148c35a86d7128a0cec2c087af1265121e13681d10d2e00f463c890511f226045df89750a462fa44b688b111a623dc33287930b0e222c4a684871ebe24c2243c793062609d45df8523093a0ecc5f48c7d0f2231ac0b780a7208e20bc037800703b2034c243488b977e25d42918be912da16e424e83ab18fa028c3c98d0d11164e8a686c2df0046136469a8ecd07da05e41d2805f08e1326e4e18c59133123e647c8c0d8d2e0fdc01e48f98f2609b463c890503a223e45d785872112303464d8d0c83231c745fc801f0322076a6a0d1ff18b223ea686c7931a5a0c4c13a8bbf1d5e31ac59987910b0e120c5418ee51a1a1c0c385802f02ce1c743a9801f016e07647ef806e9937161c8448c0d177e3abc6358b330f26120c5418ee5005e116c7588d4110ee259c64b8fe2981b31ac599894b11de24bc2918c9a91f31e4c5d78697007a074413689051ede1e4c5df88f918b2270c6068c7c91f3074413689050d2e00f47b788f91956261247ccc6b16661e4c39e8cad26f247fc4e18523067623e27b7cc6b17e231ac5998793177e1e844a588ef0a4631f424e80a30766330c44589329ebf316493b4d7b876235ea686c7030fc2001c9db845b1a1a21da7adc38d07a13b962c38007062632b4696c95318b2253a63cc1d11a5a09b44828bbf0f4231ac0e88b3318f23b92774c5b307513b961368c6b03a2486475ecbf1128d35063c983130f4206d461285b1056a0cdc03a4d2da43225f263cd2191246286c8b38be9093a26fc1d98c5919862652606c0a3111524160e886970c6a00f22a8c551104f0d54372426d83a21a5c01e89cd04da209c44f8c7913922414606482783a209b44138697007a273463cc62f181b18d44ea49058a461ad448289ce9617261c8fc8f26905f116c917856a904f074434b803d139a09b431a89d5268e26c441788269117303463c482f93aa1e4c3d089cd120e22e462c89871ea2330a413c9c90a4624e40b7856b1a2a20bc57c89048c6b1bac8f2426da43227420e8c697007a2c2c0e8826d11ee234c458897912e225d44bb897d130239242918d1f0c6a20cc7558b428c6b0ecc45888f7177e1e4c63e8b97014606b45558969051231e4163894d11164aac1899047222109b658581d10d2e00f46a086351412280446088e3122e276c4fa9157104e2814804826d12ba326c44f88cd1fca4d048c98d88993709d48048c6b0f622efc3c9849d0626326c45088a31a5e325c33890031bbe1cb443086b50c01326e7f2934118072a0c03a426d9806227c35a85550dae280c136898e9807276c48b88c114021e845df8c3d093a17141d98cc3131e0b5435884d9278921667f9871906e918de2918d1f07661fdc6358bbf0f26183c70093bd1d0631f495583130e5228a4058870882d705ac2b546359a822c2c0e886351176242c46e89dd13b227944f0862f0c6e11745c785fb10b2299e41988710ce62334294852723723fca466c89f10e220cc533856e90b30e4c76f4637961618d44f089dd03a2279431789d91a821a5c01e86370fb221c444f8859267a255c13a90550ce6262414492b1065a4ecc36b485993b227944d9863710b2149c0e6887110661f644f089dd0c5e237448588cd02da0c642b88cab12763e0c69648cd93b22794293852913c227743178e0511ba242c45d8ff30ce619c42b285fd1b1221ce19e837490b3276465587f5991a24ea31bc9e1121622ec3fb87910f62183c31b8957032a09d470081db231a297c38f8cc5003d18de4d985c5274e422449d46359a82074446687f5118623944fb8a110a46402442c895f04ea21cc75e883310e2300c8018c490c6e18d464d4ebd87260654808487392be09d40ca8a110a46402448d88e5118621cc3ec88332006300c31b86351936163441e8845108e2eec5898b6f0f2e1edc0ed8ebd003e02347ec8fc31c493af648d88e511861c7438f873114be059c18b9238993717f433392b51bf1300e44f887104ea148c7f286d70ce62fac19e85fd1b1121ce13a81950fee1e443d88e011fa6076c046801f216a1c7a42cc9f71422148c80488e51186073442c845d10e620cc438889f200615bc0b38a670c6e18d46fc82730bfa3122533c6d706d219ca439c3930fee31ac39e8c03090e0f54043801d0e3a1c0c0c78aba90b327dc5088523137632ac64689428feb1a5c01e83f7119a35040e88697007a2d4c4398c9b0fea148c3179009122a299c419922b16851fd63fa83c310b1326e5998b0d173d299e3fb8791173e299c5cccebd11e5299e3c98b97035a2efc63e80a30f42148c3178d1f0766330c5339089129e24bc14482d7058d299e13a8b9890b32d4c17584e7119624ac4b38275173221642e88a670a42149464d86331949390e8dc8a5e993736bc2f7923a94cf09d45cc8833032a2d4c8048c9b0c6618c47218cd91c02183c3338a5f14ce15ba721c83d108e2eec3cb849d0b4e075264dd00904ea2e644388daf1c0a17f483c4b99832a1fdc63587910f623f4c9de81db011a4172439cd41119a2d4c0e88697007a21cc72188330fea148c3179009122a) (ReplayFast.packedGroup 6 0x31f4606850b03860b7c5e385c51a7a3c4c301847b01421a441c284ab254a2a1c27886c7040e0c1a13cc98f132226344ca8b83130903de4c789930be22652050c1c305be2f1c2e28a951e2611ec34a8b7f0a2e153495280a10bde3372050c2df0a0a2a1c27880a102ee136c13c82f303da03da69eca11141227fc50d89c31706285a66ec6290b3e228469786b522e12dfe23d84ab095a0e041df80bf007e140c54391bb0d8613dc13c82fb250d142e2c1850a8c6b18d4415c33b056d18d64b4898d1f2224ca2cfce370b271ad4946450b981a454c0e1847b0e2218d46068e730b26131c261882b254a45a428b91e50d462a1c278859f09b60614196850a905711ec28191bb16fe1a8c6f2837b09ee0de48d745939ce6070c23d87110d2a18d46068d3d0a2e4a942828a8709e22cfc26d8593065a095c17982e1030a20ac285ccdd130228444cc89671386142c4a54cdd9c6e227c45187b10f26325c8d48ebb19ba32fc93789ba9d7725a466289328b27141459f85930b720e7c9be4eb79092465266eca0d12c6337450945939ce6224c0e1847b0c6a1c4469e92a50a2e30342818505150e46ec27880a11dfa081c18280ef065a028c1fb86351d6e38dc5088a1b1332259c4e18593056e3df469787be9d6f227c45187a1192e0adc4ca8cbf130934f623d84ab095a34b41bc8381017e379427b85030a0a46ec69e817716fe1a947514e738b76362e2828a87167e067c2cf4d2d88f612ac25683811daa13da684c25903f1329e14480c105ae3f22380c7011cfd326e261885494cf11745c785fb14ce31ac3d88f24981b39fc0e1858508f6303434a47018e02303636192d91a112a56263847b0182362c82c471392ce23f44a5426d836a226a0e1c697007a070c389826d181a329c54a47138e26279464d84ec985b06848b5471383864d7c6068c9b0d2e00f40e18713152b0a1c19086eb0d96010c61692668e27326c6068697007a070c14383211a5a0e147398db3021a042c9339229034e33e40228237065a1b2c8a9871306c639340308471152a21ec03f8485101a2be455f8eb71422286c50b8999232a259a75bc5231c6d2a5680e86a70d4a0fb48a691c68e27303464d8e730d2e00f40e18287064236cc085926722a606141688fc924e2028c03f8a9522ce1214406881315223adc5048713142d3ade5dd86b526d139ce34b803d18fa070a696c697007a070c1908c9b181a34b46d984f3096939364fb927913f538de31486d69b670a1c3ad8307008a0104914929a9a5b1a5c01e8c7d86420a1c63e916a9a1b05bc4a54ca78dd6427264dc697007a070c143870098fb06745434c0d8d2e00f431a81c28c2f185c6364a5397d6254a47ccf4d0f190c7e143831f204a0a9c0d18095008d18d614383210a0a34a493344f58b0209420e8c5a300c6167a0e1c697007a074431a81c284db4a4c3788ebb0aa200fa0e1c1c313ca074434b803d243213b42c0860b23ca1b1c543820b23f647bc27a83048387074434b803d04da070c4bc86350d2e00f450888f90c4a486431485810c164a9c2f348f993ee284490c8a0d11f2148c804891b11ca230c8f6833b113e228c45287b10f42325c38c8c25056a0adc8018f7901661ca452981b70e11294e46188e51b12159a47cc9910512458c23f8baa83871a5c01e81d10b26070a417cae11ce61cd22c9c625243218d44178a1b0c5216043058592905f18d431285870c4e18bc9a48a530b02164e2f285e706f6082c53e44878c1616042dc8cd48387303434b803d03a218d4243889f0d2e00f40e189810d6a47b44bd896905121c020e1c1d10386121c44f88710d2e00f42c9882f08ba4a54339827512cd164e0e18487113e09b40e88697007a20bc2c9889f23da259c13a88ed1196270c43888330fb22fac33988f9129605bc3d79067194d23e643882750ce62fac2f787d9184e16e4067937d071a2a1c47c82130aca1ebc1bb8a398632362247cc87104ea19cc22d8e9b036a4024241880d10262afc5248b41195a0ae471b81908b27227c43888330fb223e451c852312ce26644a590db17d609d46198289065a17bc185830306023f144128a870b260b2a51ccc8d113e252c49986b50dae0a244a2832d256123e674d8587019e34b464d8beb04ea148c35a8fe52682400c339900908aa2d4c02a873110c218040188ddf0eba06420e1c1d10d2e00f431a81c28f5f0cdc13783748387070c243889f03a21a5c01e89810a461ad436b897b067616043d78968905f486450d91670d6a1b5c7268a12838707441368487113e21c434b803d038623e431a882f14722fc247cc697007a18d447c490588ba222a47cca391d064a541d883c311f226645d7885110a61fec3b787c31d6e2fa46128521243224ac47688cb14363fcc07848f9819e0f0c34b803d051211fc5d592191f59070e13681d1039a121c44f88330d2e00f40e180cf0c6a23e44068abf177624146864c798ed2041a482ceaf0a4631f47f2849d1b664d0436b83b30676241247cc697007a074413684871066227c0e1863505be23e464d85230dae0cb463c881f151216ac0d68ecd26f22612766c2890585350665589be98f31a5c01e86351936148c9a08fe5019e3abc63c88510ff6350463e849d07661cac3a98a83016d34369bc89c298f33abc06781cd11f2326c2918c7d1fca))) (q (q (ReplayFast.packedGroup 6 0x43c2a586eb148e39fc372855106a2242455a844509452b1646288e7123e2982533c8c111c6245c5304607898633a2280d39b1345016e02d8501231d016e0e18501021e15342a4805b150e13bc303803e8a174b3c1834501958e016a27ac68d0d06096414044a388f646bc27b434586161c92133c6f72051096e0d6818503e9016e02d825b0a02099c7268345135e38b45088a1b1332259c99d894a868b140412d826700b6043c28b8a67113e22943d087190c6a13d41a2441987da0fac20c8470868b27dc92b895f21b6250a133c50104b6016c0e184c7068a142c4d791a11422286c4cc896709460b749c292630d6228243dd8b79199a099a285c3450386131c280825b00b6043c28b8a67113e1e8492e82dd0d62142c31ad2ed1355142e53388a50e32227c3d0847b0a1613d631786b909e9142e92b895f1322269c13a8dc306ea028c0af84af07b603d227ac95120aa260a1a2c1c3098e140412d805b068a468450d84a305ba1ac427a85ca868b140412d805b021e145c0e1850b0b960d142cac2dd178d0d16533889f0f420f7c3fb834525760e4c01491bc8a17070c263850b05ba1ac42cb85948a17096c02d8501021e145c533889f0f420f7c4518c9726aa32fc92c4345939a0d14980450184b6016c0878517038611ec28084c316ba1f1c9568b6d14ce227c4528b890f621e843c9871916222b142858b9b075612bc051863496db26bc71689d5264e27fa588c9a3139224fc4ba830d17b92b161a2893912de306c4ce4a958ef6066a533d2110d72480c36b47c78b8a1c9e16f8bc68c0716ec16d82ec8a03016c8c7805b273a016c3938603021e073412d85170a0226bc7168a1113aa232c476892b143626644a589c3141205bc1c9845d0ade20cc41d87f70f421cf438c858b056e2e341b883750bf602a41d783111fe51c9e2dd8ffa8c07016c087825b0a2e070c26382df178e35b4301918e8cc727d44fd89b717fe27e2301c1cd0c0627544ff8a1b1386282465f88330fee1cf46668cb11719180e92f8501a41a495490786b90c5e266c4d28983072611742aa88cd171e228c39e85fb0bfa325c1ea913d0add11ce4cd8f7d12a1096e02d918f0386016c23d825b09860b8c99a91a1038611ec12d84c305c6016c99a925900b6070c12d84c305c611ec08785490c064cd4331917923b611cc4b78501133911ce0e1825b0986016c08782e30cc611ec2a48603266a45e48ed850b0e4e17bc2c284728e4f18bc75680291b5e2542331c4c308f6030468146038b02182c239c40324fd0b8e16a8ce884b7016c0878517038611ec12d82e3266a172c23982d7178d11ce239853d9ca22752239d1db22f200a44d1899b12a241ac49a42e38386016c087854d0a920b5417184a525820b1c164869106c209741328bc485c7070c02d825b021e145c23d92a505c61c9c8ed8473135e27544ff8a1b1296270c4c0830d02de11745ee856f192e1ed2239d17924aa11cc76e450ba4ae250c4bc8e31134d11ce35c88b511ae23fc4d3899b12d624d4317808d14cd0b8e0608cb7095e09741328381070a17b212dc10f0a92160430584ef24fd028616a8cb880b730340e1850b00b6131c26184730c524e94050844d04b646241f08e4d20aa0b8c4b18b8312a5096e0e184c3098e096c28b859f1146325c29e40a1981a142c0e1805b098611cc26386030142454c58881c308f61c4431493a50f8e198c05183850965198e31481c3152a27ec4ad89b713f20e4c3314a9585c62a544df894712c605bc00d80dd0eb22de455d8185032a4ccc4be4a958be22e0c529895310e244c43fb896d0b1a061499942e3942626f44a289611bae0e4c1718f7c94a717c45c18a528f8f27d4502895d128226e400d816f08ba3df4562887107562e246c184b28a7b1ad41ebc9f91f0e375c2b7425b8386130c263847b0a06141454383d721a2027c1d5825a88e734f44ea43d78c52456c8ae85a916da1ad41eb444d840e261a1ebc9f91f0e375c2b8425b898e130c01391af0966031402e8157060a45cc6b3807303963fd2050c47b0e220b5413c8385254a0b5413c847b0e22130c25980c3007e0e24226850308e5016e606850b038611ec050805b1a5a145c2a680c5095e0eac12d83e10a7a18a42cf889f11421e4c69785a9152a282a12dc25b1422275450d894b1a7a4d245ae85a913023d74425425b8c52167c44f8c6b0f26096c58083d7139a2e6c4e843d785e62e6c75e897c85e7250c5f8897884b717142d493a480b702842858c0d038611ec38882f30f8e016c254825b1422282450d8967142e4d248988ee313020614627425b83864a942a4802508f61c44588825b07ae1a947c5841d06fe0f9a1ebc37f07d5096e1a682891d9a06b412d830106161ad43148a0b1f0e16ac1eb8e789623145c8ad86b514ef27e450989bd128a41ac4b047c788f6300438842f383860a2416a8279254a1f1a13cc289069a29da050cc0d22a6303428581c308f6028465383e104f2334c179853d9422286c4cc8967142e4d2429e42f3994e0bcc19084f11b652a56506895f0be22faa179c3e10c520bcc35a8a0b20aa2582179c96913262654898894e84f339341f08d3d0c52081c19d82790a2e167c44f87a10f2642042d48b11056d09e619d84ab095a0eac05182b70c521efc54485a922c5081e13c89928143) (ReplayFast.packedGroup 6 0x26ec6f483ad216a17d46fc4f8b873e13fc28b89cd0c4e2bdc1d98699120e22e4442887d15122eec52c81ad093e028c5558f8b130d136e2a584ff0a2e1a6444288871a5e2a2464b922b09b6277445d89c513b2277c4f0903513b62e0c7558c8b1d7638142f884550ce20ed4139910c89b713fc28b854b0d32221c64b922b10fa2eec4428a8910fe2c0c1cf828d047a153c76087831666127424f8eaf0756028c26d8a1313f2282c5018eab15ae368c74b8993050a0d5c16290fd059e172426f802508313a5e05a80b3277201d42fe818d831a31a226dc4ff0a961a6443e8bbb0a2e0e7c146878310fe2c0c599823d1d820f0c4438c97245622145448b7909b627ec5068a0515ae315c74b4fb18d7a26aa26dc4ff0d3221f45dd8517073e0a343c1849f014621fc5818b33110e325c91588851512136c5008ad714b22aac0d6898f1f170a147c544db89fe152c34c887d1776145c1cf828d0f06127c051849d075621fc5818b33047a3b044438c97245622145448b7918720e3426d90b7050a0d5c1628fb1059e172426f802507d542de35e8c29934e260c5b4cad718511e0e34c8885151234bc43f8b791392273c4e889cd139617c48378c390c4e29645b48beb0ce240843f382730f053b0634c8887192e48ac43e8bbb110a2a24697887f16f2198c61e8ec122ee2e7c807849d093e3aac62b8ad722be17c43138a5917d619c48108aab149f09cc52750b588ba0eb46248ea19d4215ba1cfc4ff0a960e7c848c4db0079387e1d98ee1037630943f08075276e387a63ac6271a3e0ecc49388c91036212c24f8a59014606b45558c75132d409e50c8a070be2283c313892711922de442b92ef0cb6315c00280390e5a200c3cf82011f090e7e2a59027078613fc28b84e706e60e7c4fd89e1142625f4506869d10fe221443e8887151229245dd86bd192e127424f89ab08fe152c4f083b309fe231c474892313a208f428b9085132a2aac84085d50b5542161448c4ea1030ecc5819009184a02cc03a8a290306062c550ca5f09df3d0c2b3439f8a96136c8c084db09fe152c83c924309ce145c81383c306e61a6443f888510fa221c5818a891776325c599849d1d5e48ac55085171776127c524823d073e282c4d4830d07664e5c78c8e632152021c1b6439f8a2e2eec24f80a307561fe452c83b30d7a06b4555898306ae0b2c23f8691073e13bc1c55079a4ca2672626c18504a90dce11e9071249e2a8434c8887192e48ac43f8b8116062de41b989cf118a239c50189a9265e3a0c18690c11cc50dce34c8887192e48ac43e8a49110a2a24697887f16f2411c1b9869910fe2e045818b7910fa41bc61c907911ba267c9308c4ca0f32eec7579314a0e31a644438c97245621f45dd887f16062de411e835320b2274447488c713f6284c4be8a05199a3a0c6d1865b2585416634c8887192e48ac43e8bbb110a2a24697887f16f241644bd88d3116225d4540933112f225dc4b890710b56381453c8eab0766127c1398ff320422fe40588702a0b30bac34c8887192e48ac43f8b0316f21b3482c89cf118a280c741905d8c1e368c83c50598d32221c64b922b10fa2eec5248885151234bc43f8b79208e416446089db1402127424f8a590766028c55581ad18ea263a82cc699110e325c4428a8910fe2de42f8865b18ae164471289dd13b240d46458ebb1d5611545fc87e907693896837818f0d3221fc5bc85f10b22315c32d8c3905d621f45dd885716063abc24e849f24c23a0c0658bf901621e643ff8e25040218ac7c2504791b627244e289cb139a17c466c906f15de189c0c78160a0630c2c148502789fe152c28b84db007a1a6443e8bbb25d5404694b89d09f0b175c7c2858a89b70d4c54384f109b5403e4e289d1136235bc4e6500593ee26dc5f489d88cc7198c4e44fff83ea06b45a44ffd86aa1ba27fac02303e92e665cc88f69fd70ddc40ec81d0fb13f6e4d18c3312693f6601d90b69fa70b940f94fb186ae448a7a6d1451e9936561a98d949f5b168c0c28b189f170d5c1654f85885e129a7bfc40d0acd3dbe2e4802507d13d7e3138a590ce208647f04f5da46e266a7a6c1530dd138260d18e089e170b3c1624ee5833a07d2490c1a312413b8e1a986e89d8326ec4fb8ebd970e2832750c1671fe539e67508e790d3628545038965226225fa73cc87f110a2de46978e789d7717c47754eada2862582750ca19140a25f479089629b3b4dec49a473b8e76367273fc16d06e10c7614391b3063a08a41834e79a2e219bc33891c124463b04750895a9ce73f141654e51851635c2684c03f11e234225aec4cd16b9393667d856e9c6f0ec422e886c9b8713447894db385b64b226c1c8491ef932ee1ad86df02a613dc1c48cba9acf49cc4d34ad9899a2152564c5b915b121ee37c86aa82ef2b2443d412b825605da69ec41b08e1340e914830699bb12744c44c7d98fa273a666c49d13c1240648089d4996317c44b14ca79b8e259a63ec9f91426280c5c689bc95730b7455c42fb89ee0bec627c5830d2930362c1931a84f30b5413c4c05873e3792600c1cb22012f1e4ed89b91402263c785895c978b27549b18a0896ff13ec02d4b6d8b02082c30685ea9623135c7898ac78b961aaa251cd2103874dac500410f85be35b202dc1c300b6152c08786f11809043e0e1805b0a96)) (q (ReplayFast.packedGroup 6 0x1e0488d898f277a25a288dc699110a34bc74d849b151221f45dd8eaf10fe2c0c5998a49232a32b488a8e1f12ed445634c88890e322214697887f16062de483793bd27620662838c91b1416280462b9070a2230d4c884c25b0dd144164ca8a0512fa43767419212a0e3282c4fb8a0112f21494290865b1d062982760c499047a3b041e1907084fb096c13e86e78caa29aa13ec4ff0dce096c2e689d304fa437427f899d27522dac4b7818514e1437627f9078a1231a8443e8a49215109f627f89d30dce267412d89c904fa1484483823d11b6273445c869902c221f432c8a49265642a44c34a51882644d2373c23d09fe236c48389c904fa148429280550f9e27344e9825b17aa0d4c3738a5102c13dee6ca8a8694a313fc5ea89cf06a61b9c4e8862705d608f436686991482221444489b115121c642d58ee304be160c6c5895523f2465402b834b14a1362e2de8d8a82c327344e789d10c4e274c4e488db120e272c34c878320de17c4442887d2262063c5878d2f151229240b0427d9ef613fc4e689d3093208f412d827d2656196483c4f7b89fe27344e9825b06a61b9c4e88bd5139e189c57b83530dce274448388b913a61a64442887d15122eec52c81ad1eaa261c1448cff05953d561d98f548dcf195437686e69d9721fc4448b030e32368c750cf411d413a5e29085250d3a21fc43e8889160629245dd871916663abc7a0906314523a5c15a8c5f1d950856187836f042a0bc2765c72b0e921a7443f8b8117c628ac048817d18153a868318ff314be0c3c1b74e978d3a222438c88851a5e21fc58189ab134a368c52f93b10bfa31a2701c30f14bd333623f838115a1299613a91f084b7096c5324aa1a0121a74186887f10fa221c4448f191d962c0c5c08bbb192e1c64149849f093a021c1d9836d016e0cc43a78f79154129461858dc6902b004c1b6439f8d3221f45dd849d110a2a2456b849f1d2e1d1213ec9c50a9e267212dc25b073e09f22a5c3b321523dea07dc60b01f62daa13ec25b14a2205466684e70d9a13fc28b854b047a096c2e88bd5007a1a6443e8bbb110e325c9158ac1149209f446389e1141a265491383b322a109f600b84e70d9a13fc28b854b047a096c2e88bd5007a1a6443e8bbb110e325c9158ac114922214697887f17022de413e89dd117627644c48eab065e0ad415b8ff90b4e3a2470189b311760c341488293275a01dc9d585bd13b509f600b84e70d9a13fc28b854b047a096c2e88bd5007a1a6443e8bbb110e325c9158ac111121c64524887f17022c0c5998cdd1d420ecc854827d1ef7127c4b4830d1d960a4c70a8e5f06d93a8634c851710fa2eec24f887f16062ccc444871914922e0411e8991065e0ad40598d3904fa25e2749c4351dd534e600b830d1d1e3e3c7bd4cdd802e27dc4c683b32151333627386cd09fe145c2a5823d04b617445ea803d0d3221f45dd8887192e48ac56088890e3229244428a89199a127466e89dd117623744ec832f056a06ec69c8e0384fa25c269cce151c4618c42d44ac191ae269c4cf8983093a127c1d98e9294a3096c5ea854b09fe00f44e684ff0a2e08f42a589c517aa26742a7881594a224622a7c9071172261c91286a110fa29245dd82b5056e06ec05980b525c10e7e32c8ac084fb294484e425b89fe2dfc1cf854b09fe217c2a78e03007a205427f89c5133e277432a86ed0ab64b8c4b88989061a1a741978ecb10fe21f4738893b170229248e7802318160ad413e825a902b152c27f8e03007a0e7c32a823d0a2e1bb4971869d10fa20545dd88c5123e282c4d48993093e0cbc0598d38902b13fc28b839f0caa217c70186ed0ab641e42a783c30cca21fc43e8887192e48ac3fc90c121222eec24e83b31d5e2c0c5998b79047a205475586bd1d422692860c6bd134542466f1844f0acd3a8662b865b0072297c40592bc8a9f0e7c42f86550a9e1bb413d8257224d380e97c839e91eb274c4ce89cb12de25541868e02873f13fc5bf839e8e7724bc5b3894e8b43362469d44db931e25a439d894e873f0e7c27f854b21210e7e2a5839f09fe145c26d88f513ba22ec48588dd138a27644ef89e1206a1a6444288871a5e2a2464b8a59191606b47448b7d0dba168414282c3059e325449d45a193661a644428a8913be2bb40d085bd1d420e342c185a09d432ec403f8c6724893a26755845d1bd23a541d78ea091eb0e7c26d8587051a13fc11e851711ea273c34c88e7123e27e4505887d110e2eec64b849f093a2fa475580a307661d144c9828506ae0b141678f870ad523d626d8587073e0a3427f823d0a2e23d44e8892311d227ec5068699110a21f44438a891776325c56b849f17d23aac0518745132a0a141ab82c5059e3a223a2c699110e325c43e8bbb193e02d40598a290e8a1f8c0488bb11efe0e6247ac39f0a2e23d47c5c69910fa2eec24f80a3110a2a241428357058a0b2c16781ad14b2296c64a894291eb152c7c585170d3221f45dd8887192e48ac43f8b03166622145448d2f09b60e7c11e900511ea1af44c1828716d311fc62748f58d3221f45dd849f10fe2c0c599888515122da41e1869910fa2eec4428d2f13ee491c86084550c563764339895f04d206842de82d911e9430634c887d1776127c05a8eaf093a3d4c39a50059d5e127424f9005246a02d45b490b59d56) (ReplayFast.packedGroup 6 0x96c2e68eb90d3221fc5c087cf0d7a09f40c28d29265d09f613e8e331c711f3e27f849904fa00f434c887d17763abc43f8b03166622145448d2f0b0e096c2e6823d11fe492c4d483c30c4e29646458ad7035a0eac895849f014630a47c5835700ba13fc165847f0d222b44602841306f632dc26f83e486e7126427f803d04b617344d1869910fe2e0492193a916d637ac4ba419184fa126427f8123007a08f412d86cd09ce1a6443f887d160629245dd8b331d5e064432c932b073e0dcc4918a0d1356265442787ef1eaa12721b9c4e70d9a08f427f849904fa048c01e825b03221964995839f0d32221c64b92cd09ce08f427f849904fa048c12d85cd007a064432c932b0d9a0e7c2e88373075a1a6443e8bbb1d5e21fc5818b3311121c6452487cf0a4a148402a873f0fde263c6d186e9065a152a3f7c52121511f3e27386cd047a13fc24c827d007a096c32c932b073e174434c887d17763abc43f8b031666221c64b8a49110a34bc5bc85cd093a3aac56083ab076642a44c792331b464d945148ff314be17f42c587ef0cea0e344a7844f1f790eb634c887d17763abc444871914922214697887f1606246c4d38a011322368c1978c5f109e0adc4a181ad016a02cc74b849d0a9611541d684351bb219cc4dd895f04d2008c16c81f88a972ccc7508a28873f1a6443e8bbb1d5e21fc5818b331492221454489f71226268c66e849d1eae2b5c98243738d3221fc5818b3311121c644438c9710fa2eec5248b8104060dcc2a5839f00d223dc47d8c1911fd0e7e29085250d3221f45dd8eaf10fe2c0c599805514521cfc3e78977073e25a23e7ca290d3221f4524887f1d8e263c71181bb109d152e7578499245612742a58ac086e71a6443e8bbb1d5e21fc5818b3311121c64524888515122e0448989a313ea25d44c68cdd1c220cbc2d48a6d0cd24b52101c9f7134e26444bc832f109e0c347778e971a7212720c8c123249e13fc24c827d024600f434c887d17763abc4428a8915c221fc581823d00ba018412d84e71d722b5c0c8891f13f226a45018da3117e080c1b9852514521f3c99588f106ae31d614282c3263a0b2a3e7c87f16062ccc4c9839f865e3b2a1b9c28d123e21f45dd8eaf10fe2c0c5998887192e08f402e8061093e3aac1cf80a313264cac1ab82852045080e24c8699110a2a2443e8bbb15ae3abc43f8b0316662de411e911b06e5064613e84ff0932048c01e8699110a2a2443e8bbb09ce3ae456b8eaf10fe34bc5bc823d0c4e296474d924303220a34101852500aa1e043c586bd134a4b2c2f8902120363d7c0df42038d32221469786271d362a2443f8b03166621f45dd849f1f1642da0c8c4990d32221469786271d362a246b7887d17762b5c757887f16062ccc11e83730a4a28a435e89a51d8e25aa091c27d047a0174030825b09ce2f541a98ec113fa286450a902712fe216c77188f104be160c8138a0f17aa2854313892711d60bac24c823d0d9a048c292852100aa1cc43e7820312ca09d40c887d7109621bc8ca867306964eca0c8c97f12ca09d4313892711d6232417586cd16062e04741881d132e0d2c7fb805705d20c2c86880cf06de101c3ec87910f262ebc0c8481d84ea189c8ca8ddf0f2636249ac4203942a07346c5820282470d4c2c1902712fe2f5450a8627124e23ac46482eb047a1b3468f8d2118ea40241d989c11702362c4b28275024601543e78cbd132e0d2c144805705960c2c051881d06dd32f68ca8ddf10a236246e7412384ea059c09189970512015c165830b01463faa091c1231849216e5078a190c4e249c47588c905d6281c2f890050a4a14845148ec710de3814337867104e63fcc65e8e831626216a802ca0f1432189c1758d1f200a31d2813c28706423dea802cb031d06409a760cec106a6096c771825f0b0633e4312827d17aa0bac11e84e70d3221fc442887d11122c0c6978a8917762ccc7579005222244d449189fb12fa149429085ab175e3a0c39585a9137e1da424d8d8b020e3dd40378962a26b1a644428d2f1d362a2443e8bbb1d5e161c11e8baf15ae0fdc895c5250e1e1f9c891d3b709c1444611e891b141627dc50689790a4a148474190b51376362c4af8beb1bb217d46c450b59cfa2412802c27d0d3221f45dd8eaf10fe2c0c5998887192e29244428a891d820d4c12d8ee304be160c67c862517aa08f424f849d2456444485a91230b5640147aa8994a247264c6128cad243d401624c827d0d32221c64b8bd506a621fc4428a8916062ccc43e8bbb093a48ac1fb8eab04b63b04771862504be33e42c18eaf222242d4697823d0b5640147aa8d8b129e2fac6ec85f526ca362285ac699110e325c915887d149227dc50689791322309485a511188fe421285ac699110e325c7558a0b10fe2c0c59988851a5e2e0411e90b51b16257c6ef8d891bb13b0613e835317aa126427f823d00ba0184273869910fe221443e8b79160634bc5448bbb16663abc888862511e2097c67c8ec120e22b5c2d483ab22360fdc88282891fee0b2c063920701d203942e4841922be294c973511b923e27e45098a0312f614949de8a28a20b1a644428a8910fe2de45818b3310fa2eec75790710b562ebc2d48ad717020fdc292911b1246441288dc5250d3221f45dd8eaf10fe2c0c59988851a5e2de474d80551452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x120c17f838d1819058612d869d110a2a2443e816103220fdc5dd8bd510fe2c0c59985871a5e0bac09186cd19ba10942d08e9b1a7235bc4bc89691482322c52c81bd0fdd35be34e887f1606222438c8f41110a34bc74d8425166621f45dd8a89170235bc4c88dbf14a617cc2fa8dcf9c424ee26dfc69d1b17221c64b93649adf3d0474d8b330f9e42d45298f790be600e43f393b7090534e674d8b330f9a1f3c6948e83090a25e40428a2d14b11f3674d899114822964125912b093e05043e64d299d362ccc3e783371a1328a452985f31b7d294e74d8b330ce219bc7a18ff28b43096c091869d10fe2c0c4428d2f151221f45248bbb02c206445ea83f719ba109459988890e32221c64b8b810cca1894313862d1502246c4c88c251d061cd43c485d30b421ba419682b51ef207046c48f8f0ae20dac33a45a19bbe16820c8c66509fe27344c39195201e25542c18d8a82c313fc34e88851512058427f869d10fa2eec5ea84e707ee2d145248885151234bc43f8b030246096c66e842514a60cb40c88e9b1a1228044c789771482322c52c83371556387a684c69d110a34bc43f8b790cca17c45ff867104de441482c4191849e189c0c84a538d3a222438c887d1492418c5298a011a46263a529c69d11121c64831887f16063d045bc82eb20de315c529821f009e14947128e1299bb1994666c65f1ffa00fa0b0c665139a261c0b08627233930a61428c28997b221c64b887d1776149424f813b0add31de0c281d4985302f47854bd5802e004c25088dc95831cc438180b31fbd294e34e88890e3241bc10f887f16f217c42c88c5720c621f45dd88851a5e2c0c7a08a3114be18b47278a28946317c475d8fa50ce123c600b80131eae237240ec16f126d1f562f985f50f951e9e1c98c7717620614373c07f18cd0dce63382a500fe0b6496e893884b3274c4e792971d76272a0a4c9c9146227d2091c4ff16fe052412d812313c609641b9865914a10dce0a4917f04b3052412d812313c613fc4e989fd00ba01841a990270dd225fc478825905120b2c05180c1193a252212cc4ff0292274c12d902712fe048c1a986e904b2097c5078bd5142a278c23d86e7143227f447588c9047a01744cb83730f6620d470787a7150e29b41918621047627040cf845d12ca3acc40e47a789fe274c50c8a0f17aa285423d805d140e2e0c53689c086e7096c0a4899702460d4c374825904be283c5ea8a1513c61b9c50c84ff13a627f46978a8914a646544b28a87064618843ea41498f4e096c37381490cb20dcc528d1b5198d0dce12d87a70dce0524091865909fe17341b989c513b227844cf932b1312276c4ee8699110a0cbc43e8a49056a2b04738895715c2407c12b86e10d8646c452889b308ba2e341c983d518ee169c00c81851ffd29461bd841314a23bdc1f24ac180ba3332527c99d134626945c6899a8293017412d87a7149e11ec5608ad106f6104c2e6869910fe2214443814917022a245b789a9185238e42c18f33030a4cba614ca0b265618941ab847b09fe16a41d58ae90956028c060929f09ca43f47b7414980ba096c3d38a4f08f62b041ab932b15a20dec20986250b9a13fc442888715122dbc3fc85a907562ba425580a3018213941f4802521fa0522560c7a7249e1e9c527825b00ba2b044d489930d320cbc43e8a49056e028c6668ae895831a643d38a4f04b630a435e89a71582260a614c88515120cb437486bd0c4a173423d805d00c2269c4c18c8b1e960eac4a88ae90956031407380e91a1130164d1832f13192b06442887d1512292464582b7075641f2527c7a7024646023d3c35304b61e9c14486e50d8e3dea3d3ca4f0f4e096c81386e706a601741fb869d110a34bc5448ac108f6331c12f825914a6160c5368a870646188411d819f0b9e38cc6f24a5386a6331c312806104b62f5423d805d0b520eac57484ab2136031410385c701ce03a46608d0912c2461452989629583096c81387a702461b9c52783f70d3a221c64b887d149222145448d2f10fe2e045ea823d1176242c46e89df12e227844c490350b522bb47078ac113b6160c6c589b308ba3a2473e83af247e3b6472090b495831a7443f8b790be24ae2527c7a704b6409c373835317aa048c02e806113ba27dc4bc8cc70d3a1894478825f04b221fc442887d110e2de45c08d2f14922dbc52782890596028c0608f911285293e23d8a0b141a08f402e89911c1e293c53689bb08ba19bc2f78a871efa0c8c11d819f12bd29b61dd909a949f2834472891b118628048378c390cb63aec70280cb17f2115484a8d888f4f13fc12d90270dce0d4c5ea8123047a017403088b9120e27244e289cd139e25bc4e8847b198e1a7431388f104be21fc442888711122e045448b6f0e3216a42d583ab15d2028c3d382af01823fdc02b893905d20c2c868816f186e07347c78407149e0dda3d3c6270d3a221454485a90756222438c8887192e21f45248d2f11b6241c45c823d00ba261c84d8f4b056e26c419c83af0e6242d43d38f72917f3d5c2d382b890d321a432447efa2563d5230cc619033e011a3e7c5251e9d048e12d86e7024509f63be819883231a6443e8bbb1d5e21fc5818b3316f2246c5058a0112f241c47124123824606441b9827d249d0dce2c0860b24122a1a13ec4ff0932048c01e819106e6) (q (ReplayFast.packedGroup 6 0xf9419480e3013d1df635e896b084a490c34c88851512189c69782231d3621fc5818b3311e23a0c6c58a530be6373a3a2c4ff02c241e239cc4ff150e141428181a31dd9175633285a18cbe448437442ff96fa2a1c361892109c10646444871910fe2c0c2a588890e32059c6778cbc82c31994029812304b613fc7ca83510512189432f8449087e15cc0b08971138a27644ee869d110a221c5448b6f0b5606b47fb82cb01463e4449d82d301ca03a499e89570b4244ba0b0c4ff00a6048c1a8825b1f2a15cc3128699110a34bc74d828905d61b342738161139e25ec5b4869910fe2c0c74188c516f24174501416189fe014c09183510cca096c7ca91450ae60fdc0b086250d3222145448d2f1d3621f45dd887f1606197c212843f08920a2417584e714b206b47fb82cb01462d1439c8dbf093e17540c88699110a2a2494e8a591a5e3a6c43f8b79266225dc5f581c920420bfc51445d58d322214544929d1a5e088c74d887f160622247418a530be64ee45fc87630ba91ce627f869910fa29244428a8910fe2de4332900f12de1d1439c80c68e8b2a246979047139617c40e4473981ca03a42d0c3ed0b2e0f9a0b0c6650246096c7ca865f084a189427f89cd13ee282c4bc8dbf02c115ce1908cf916ae042c416831b845208420b0c69d10fe2c0c74188851a5e239448d88c30446294c85a8a310be61ca43f2912280a713fc029803d02c247a450c40fd8aa203f20b0c25b0246014c27f803d0cca333421289e3141e265c50a89fd124e23ac46481610f76206c425886f0f9e46544b2831b12fe0c841438573022a45548a88d6914750c6e50a8a0f13fa13fc4e987cf04b6048c3328ccd084a249c47588c90636205c3db8e0f0ae7189c11191a71b1228a433785f314bd0c6e2128e830c4e34a48a8416189fe00f45bc8b0302c20c6a2adc1a105b20a9218dc97f09fe274c18d8a07090a01fc54381a318cd0c6e2f8858d030a08762f18c6682c32c0c507862713c613fc4e989271192058440f882315121f0c64591a7195a3094601416193c613fc4e98b0313fa3a0c2128a0f0c4e00f4175892711d6232412d84e70f9e05840c8832d22a21efc6978a890446294c8d38d890be6222a0b0cb790cca249c4648a0725de183c62b80b3010e1c3463c807c80a713fc091825b00a605844e788c511ce247c4fc89df1326284c505855b10be1a744bd887f10fa2de45818b8114922eec741837323d226a42d0884f1896280c0de857282c3014c0b089e123d249120b0c053043a0c6c12d85cd02c2048c86087f90d3a21fc442887d16f22c0c5c08a8917762ccc5ea87cf1f62156c35e88ff12d616847079213134916862ad86ed1da61a3c7d08cbb0dc10876029821d23d2265210ec12300a6153c0b083f70d3a21f45dd8bd50d3a221454491a70d3a21f45dd83730f9e21fc5818b33111229244428a8909fe16842d58cc123d22c0c17584e71246258c5148aab145a1d9415b832d0baa25f4143832119f22d5c6b4821c8bab3a0c8f345a1a3d2248c2d0869d10fa2eec1b987cf10fe2c0c5998887192e29244428a89111222fc2ea8aab016602b43988743166616bc1d8849b00ea3aac39c8091275e1d122d0c69d10fa2eec1b987cf10fe2c0c5998887192e29244428a89117e17542d081bb1c4516865818b330b5e126c840454fa3d228320b0c4ff13a247a4407405380a62314473891f13f2277c4c98a0b0d3a21f45dd837302c242444d443738766304a0b0c2eb0d3a21f45248a0b13f21b34273816104e306f419b82b482c321f45dd87cf123e239c652405389fe0584922805311e243043fc827106371af44c142718d32221469786271d3621f45dd8a8915ae2964520887f16062ccc3e781bd155628a424f877d225617c48378ec71ebd014e45c890711b627244e6899d130e424402985210a9d058633284ff0246096c0b089c5131240d44ee869910fe22147a58b791a5e2a244ab8a59037a3334212827112e20c6c0d087ee8637322c4ed85f120de2ffc7af83b50fbe1e02138c665206a27744ec84ff138a1a644428a89195a237448588bb1c461a644438c9710fa29240b38339056e050c2b5422384e617d4338416182c2168447884ff168a1a8443f8885151221f45dd888716de0dcc1fb88890e3234bc5818587051a0bac36682230c4e2ebc56b8e9b19ba1f347a08271009e4b5c3ea8a5284e31a8443f8b0311121c647a088851a5e3a6c4438c97225615ac0b38d08844713fc5a286a110fe2214544887d1776221c5b7837307ee222438c8d2f16060a3417586650246096c48d8991199a1f3c212822304e23d0452985f30bea1f2c7f9836e84e30c841438d29022a05b479f923903424552111c6a110fa2eec3e7891b11121c645248885168221fc5818321050e0a34175825b0c4a18b451487350f921c84374832d1e821e0c6e391030636088c1389143003d1e0e4af81a1054a2a9416c894286e70c8414389c9139a261c52c91f903420dca2d0c16111e213fc14686650f061684212869910fe2c0c599887d177622145448d2f16f219941fb828d181a29043138a5919ba03dc4c78c6903922fac338902104e640b266ec6271d36296464587cf232a32b40de8f5514520bfc8954c0d940241bc0c287ef9952319a2d0c6650246096c66642ff8efa44520c8c6e9150e) (ReplayFast.packedGroup 6 0x426c4e040e3814613fc4e9847b06aa2a140868551017e189427b8b5712920fc4363897f060a3e440fe875910ae175a061ca190352285427f89d3141e33345c183bd1381014e12d803d00a6030c071825900be0ff4597425988f64212071c053007a096c0718e991faa331a071c053007a096c02f847b14da00f412d847b00a6030c10184ab15d2028c0918aad09fe038c07380e90b0628bc1c685970d3a300443e8a4909c248b2128c9bb1efa257a101c47b0892110417d8cc68187014c12d80c305fa080a061c4ff00a600f412d8aad00be11ec06182511ab62b44220843906f62ba425580a3018213947b78699264a221c5b78c3484a3096c0618053007a2ab427f842508f6126427383511f2a1b94312844915d212ac54385050d8e028c06084e50426027c02b91730d320f0c0fe887f110a221c5bc8b0310ae34bc5b7929f261a3a6c12882f315ee0ed43f587e30f460fdc24193b70be23e12128c88716de221454488b91392272c49c825112de41941da8c372219030e029803d04b6017c09180c31d320d6c66340c380a6017c01e847b04b6030c07183bd2135038e27f84e51a59030e029803d018613146b040c384b6014c01e8aad09fe113434c887f110a21f45bc8b0315c22a2452480c301c60cb412c8d0b15d1096627f825b155a198c1d58c7d0a02322c0abc9bf15462812071c053007a096c55684ff0d32221454485c708f6048c663862508924e942d58ae9095633040d68a8701ce03a40719173220239e44b08cb112b9030e4e789cd13a2189c12c405380a6096c38091b504b6014c38085cd1ff600f4091803f02ae030c57483bb04b6048c01e8053198e189496d803f02ae030c57483ab09fe1a644428a8904a22b841f18af70a0328345fd8a0087c72bdc4fb415780a600f438081570517100c6c04157807a0eec0ab41f3817e3cf20abc0530d3213fc01e8cc70c4a096c96d83ab110a2a24128887d14922b8437281230e02173499b838509ca055c54386c3039629543af8fe9044e0a2c0f9863507be0eb45c692de875b14044fb41f385b207ca128c5a91399055e52789aa80a700f412d8123007e014c23d815702a6292c5744191931a301415b4053807a048c12d85d5198d00f627f819100a600f210acb0317021b2424140e58c664672029c0530322039412d82038cae4c82072c19100a6096c8da80e504b6014c27f8699110a277454489c50dd2189410140e580a6096c0c880e509fe160412885cd16d6061410a860b073f38cc2ce4215933a29c44b740e580a6039434c888515120644385862510fe2c0c5c0821511e20e7c101c5a90756080a1cfc9a71402246c23f858509061c6c4bc93151815085627f805304b64b6c09180e50d32222438c8885151234bc43f87771702064438586250b9a27244e8803f139a272c1ac85ab1c0a4b940d685a90dca13fc96d89d1133a241c45c847f0806161454386c309ee17ac109871b01f207f47f4807312de23d47fa830d12720bc496b83151db23252072c05304b606442e68ffb00a6096c96d874503221df44788699110a2a242e686250ba21b3427380e5132216a41d58053040738cc1f140e58d3221fc5818b3301ca0e7c43e8bbb0f9e222438c8a4917020cbc42790630a9e080c0db8214840728341d68202873f1a6443e8bbb0f9e292447f89a706e60e7c691477d89fe1a644428a890c4a22e448388db133a261c4e685a9076642423a2c19100a61c2e12d91b52211039634c887d149203944fb45a1836a07622b9c5650ce5153e34c887d17760dcc43f8b0316664242200cc9923e90e7e19783371949039660280e5073d08565818b331236269c4c8926d14022c0c7a087771b460adc059870b02c21da4082821483530bf401f835503510bf632b82fd0dc106a67cc81a88323064402942fd88022a1c361820b0bd10646091825b0322195c0d4419184b6048c7fe86e90dc200fc200847f09ee1b0c17e41618e522fe43848ac101663b42072c1bd0569014e07284ff0246014c01e825b1f2a2b541a8857312fe189414489d309ce2da450c8351141e28544f189fd140e216c2f8913104de07244b28671102621c45f887931292296416981ad1fed0396029812304b60584072854f13c10396029816104b61684556924f02c2014c12d85a1155a064427f81231f2a0d443128449087e15cc34e8885110e2a245b7828906a213fc5d785ab137e06b47fb82cb01464c3416980e501d20fb41f385970b91168612d81230b42447c7d047399f2a0d442eacfa10cbd153e7d0854b955a447a0c8ca0b0a9e1fe20b0c1610322460217fc11d1bdd064627f805302c23ae4157825b024617342ea842524861d1439c89a90efa0bfc02984ff04b60abc0b085cd1d72048c2ea842524861d1439c89a90efa0a1434c8885151221fc58188f100be280c6d18783065a06442d5869910fe2c0c6d1891f1666222438c8f411b163fcc2a5837506de06cc7c384850616258403f91988323247c34c84250c6606423c1c6e9181e31d23bec91f0d3221fc5818b3311121c644428a8917022de4478897b265e0c3455081850efa38e41c691be8efb199496b911a8e731a6443f8885151234bc5bc825b0b9a19943138c8b14b20eac0d686bd26321df439c866509fe269496585f118723aec0c28e47071a113c92891d5162a))) (q (q (ReplayFast.packedGroup 6 0x254152901716fe331c11480470df21bac1ed8d97197a02f491482790422161451a83f90bca18945398cf7065a1b5a539ca7318520442663c287064233e4183834f022102f6143832105ba0a9c04a901716fe0a9418f8c2d03462cfc2c184151f9202f40888cf71ece0cb479c85e4997b227c63582dd0642405c5bf8287054e01fc35b8485138d0f6e2ca84c7025603040f683db197711f42574cb1a1ae33e220ccd8d0831329619086cb15b62cfc31081290eb5327649e86bf12692d9e4cd89b3126e2d9c4c24c7d864e1b2a63dc9b90be226f263ccd3f1395139637784e498eb182c2c08e848ff31fe439c4c6d8b76182c3a28ffa98730ec48574899913216c261ac4ff16fd307654e8c13890617f4607c5fb07a930368448832980b14646504c0387ea13aa600c041041642825fdc33b056e1b5c05185171a8e2bda5f6c3b121322e6a210c28508412f2637589c312da120449b8b7f136a14746464b7d808618325b4c08b09092cbe25c82dd0136026478b412b85ba0a146798de1029a04aa58ac45d072637442b84afb883e0aac8eb84950a292ba6097817495bf0b546b64ad5807604d42c285a3083e0dec56f804695a3243c01e892a9583148c28c8999007a262a08cc16d02320dda557c6b713312a863ea8d7a94e309d422e801b02de15c441988350f221cf46978caf07a6169c74a4a5d8d6e27a252dc3111c0529464c6893f18be268a527cc51127d292e3b080dc9483324c4ea4149939205242414a3b850e1bdc19086cb16ee475c0948d02945f0c1c18081531ed1239e7168a5d2405228644889d691170cec4c5482b94ba0ad2393cc7b01bd111e4c6851d13150d7e23a835b895e403425540f781ee1c9c25c8b010d620b540f8c4b910be0796473891a81ef23d437c86eb111612e423a85bb0b8a1a940f8914101ee03046f9835b1236111c44784ff1dfa1574679835f03ca0b2207bcc110dd61be425c8475145e12bc25580a3017e145c5208a3b0c52167c44f88a10f4234bc5258a4f14a203dc415898e94a320ac4c64a4fa50a0adc4ca40f781ee3172525c82b130903de2f880f7251a0ada51dca1b13fe28244e18a3b1421290627f80411b0e157422192d11ca128ee22e8a17269217c4337887110ee1fdc3c98c970b162f242d44a2f8dd61be41d5838109fe1b0c5178a3b1462286c4ff8a091386284450b845d2692307251dc38523f528c635a86b713d928be27f86eb1243366c45fcda7135d07c647a86a50df21bac44584b908ea22fc42f84ff18221b1c3618db3240a1a440f88ab7095e35dc1c085e5231d07c645f8c110972171442f88f50d4a1b1c9028691033a494423a80271b66223c375888b018a01740e581f120be463a45fc8bf08ea13fc48d88e711ea1be4375888b1aee1b0c1bf8a250e22463a48dc4b908ea364247ac4b908ea1abc6e182db05aa217c6c888e7818a056445fc37921d5222e2e086f71bf5217e23a911c90b717ec82b482d93aa0f0c1018ede8ff3184c5e747ef977e2fb23f2cfc113e51c564cc871514211f7e7e08a108fab1fcc5dd8fc08f9b2d9c4cc47c9875e28aa10cc58d0ce2408410c81cf22151e0e51389e68efb1adc4f7475f92ee32344fa43db87b6224a29fc53f21e91d1637c87398d960c8c5e7470b8076438a380c519141a30246a046c98dd6198635b8a1a8abf011c59f8c6c88c71a44349838a87730e6c01f83b908c515662ac803d0abd183621185148bab296c4fd446388c60fa22ccc5190b31173613583311be9166643f887d110e2c0c5dd8c9709063efc2b3838d1abd15fe21f844b0afd026e04d82dd09a239aa2a8c1b5155e33021f1c185233e28442dc85b30b32270c50d845d04ea165c23e83e30ace15c428b816f129615442638df10f1a3c344cc43e38b66286c13a85630b72270c41988350f2234bc65a8f7d129618949a484c707c6179425584af0886379a2cbc56313ca365c6304551943611f42638cbf0a2e12ac6f883ab216226621eac81316062b8441883d50a9f44f42b845018df21396365844d8a1a3bd2220cb7f05b60b544cc82df13e6110443d89fe88831aac21cc9811296275447688cb0ac605bc5f891dd1bfe205c58186f70a3e1edc38c88311436383c3d7870727010ff62c0860b07c61124330838124290f8e2c0902a86b712ec51042fd807a268217dc6d90db60572107c5810c1a168c0d1820f082a011a176c0230b7a0bb2179c7cf13c90a2e9a48a1084b704f409d82b6840727549a18a0883531a7457d85548247196499540fd926a2f744b540e986a21b92073d1d11aa500f627d803c81c71a7c43f887d16f22c0c5c08bbb217e3a0c6d183730f9e2982061c65525c500f627f8b7f0079014e8eb9266807b038c061805313fa00f412d828b0b9a3fec1d58a0f25b6286427f89d3140e294431285a910a21fec5c683bb1381038e029917f0187014c4fe803d0246096c06183511f2a13fc4e9847b03521ce4222844909ee2ba454380a3018225249889173193a25fa061c05313fa00f4091825b035228540718a19018603f4507862707fa11ec507820309562ba402f8a19132e13dc17d8c4f1daa331c348909b01ce03a498d89c10b2e30044b282599b06330207ec25b0246038c0d48ccc81c71bb407e40c38352285450384ff13a611ec50c85f101862ba40718a0f1706) (ReplayFast.packedGroup 6 0x28c6c482c50c664d041a880f0844b319422a936508b63fcc54184830196092430787f70449092652f93b90e9e214405b876f1f3d0896438860f0bfa0c5c112883d0ce209245dd836d1f3d2a3e5478c0918c236fc0508994951f26246f08833014231ac55189da915b081c0b48b7f00a622b43598f15151e379c4bc897d12da31844b84de78d663c5454782df1bce240c46c88b7137626fc4da89b30d6e270c80483c1137234943dd8831184a31942b5845b08aa3fcc3eb884b10de374407283671b1217f46754de7997236fc1c98483101a2c0c5dd88311bc22fa44f58c831419378665f89e09b7f276c5028c611401363635b8a16951f279c4fb89d9136e302435d89f5151e27e2456c20702d22dfc02988ad19361e0c6c68c8d11a622c447b897912fa25b46c8816f08ba3c14419883510761d7c5c487931a5e1c642dd8b1d150225ec33785ab191617bc1d786cb06160dc419c82b1257e42d26dacc8b13d9363649f8947126e32fc4198c6b1b1a2a8c4a08a8f8b76372a456c2af040e05a45bf8053153636d46df89311276251c49e90090d6e318453f89370b8a2dfc0298931119e23bc456893d127636d4547832d06aa0d4c01f84250d76251458e89411ba234965818dcf090a17bc69282149ba31eec8a84dcf96f22c0c9df4a8f919e23bc456893b00a624c46da86e50dc6112c3128559026e451458e89411a3e0ecc6e7830b151e3c7a6e7cca3010e085442590a69b7f328464689709b6b25e44a18a9913b92f5602186ca953725d454d89d890b325cc4f38c8d1279081e5bf8169040e27444e6885917aa333e4d889c7139227146418cfb17d12f565bf89c70d6e27545cfc925173a1b943718abf8cb2363a51cc5850e2121665bf8cce840f2724359846d193624e44c38ca1138905a65bf80530a2e05a446d896f120e22e44e489c70a36147428f851913aa271437086e5173a326c78a8299124a189419689b1127227444e78d1b106a20ec6978719216a0c642ed41698a2e2dfc02988590dc203a4372862504ca0cb41aa803f084a2ab432b81690f06368451c8207157e24f428c893a957f1acc1e08db109060e4c4da85191365081e4068813102e2afc5248bbb152234bc57087b71b66363435983c11b622f548ff8e05040e4e9415b860f173e03947078f2e9473033c0468bf1101a205c581816f14921d8438c88311b66036468491a50286176c2b8837506323e9a0b4cc9b1e2a05a440b8b030ec21c644188d911b6636343c18f9102de346c8d28013028626141ba85db0ae21ebc10d8a389b6727bc6d3c6bb142536464be893112ea346c4b641699b22234c45888f712f225f4498897512e625b44bd845d0a3e3204419883517121e4c6978c8b216a05a404583c7091136465f88d8d927a341e35d894490b32dfc0298d9710b2260478a894b17e22c0c41888170f6e326c4e1894b1b162f741858d070d95362e4ff8d1b1435341e2f78c9b1386185454e8a0890b32dfc02986b71b2e326c4b989e7136a21648148e2b014227bc49e8d071abd21664f385290a4e222c42c89ef270e24f470b830b0d9618146c1c6b513d921664458c9b136a237c48788bd08ba360c16f893d011a05bc70b8c8117160c6441d838f10b1360e4da86af1972131c52e91cd127936064b68be912e135be35b8a109ad328444cc896724c626ba6b0c9b70a3a270a6afca0913ea14744f44d5b93d227b483789ee94ff27944808a7f2439351e35c86bf13ca00f44eb4d41934e40e44c84d3f9276255c4d989c51c7e276a69ccff51fa534b650689951e96258a694c2cf1bc10bb60c780051fa20a4408f8db485470b349648c1082f30b64176414f804637c406082a3029e05e2684c013002a340e15c88d499ef16f4706491d807e151448e40e78e7243a42a080e71faa4c0c23747398e7233be2878b3e99bb14b48b04b1d8b02182c2ce841f163933364df89470d66258a42ac8550df232f418587f917ba1ed45898ccc99a312fc43d4ccd89022dfc70d8cc793361afc4da48558df2134c42a80cf051a0b843574cbd8a1e356220bc28d061a0a4420b93c125411a2e7178958882f1a2c4e543898bd20e2420b4cb193b639544d24c2d9faa1b8c22586e4962b05bc58a4a77872624da3adc3210eb60114020851494e70b441534a3f928a32844c949298dae1adc31789ee903328c477989f2892328441f1c6b713d50f864a18a0d13ee310c4dd4053985a1bdc37586f9017a0a1c19086c3186a430c0298c110a2636cc288820b0452009415282ab15f60b4435286a709220f8c2d2869500be20641c2847121d60f9c1f08d9722ca29dc4948a31143627944e185f1147d014e0298229196204cc53982a70b061a9481f859c9963027c02382a71fce107c352937c985b30d46164a73808229ca616c3210d96108c6528287218608b40238a7382663f9a05ec28706420b7480b82a5054e2dfc04a83db0452011c05e84230d9502f6143832105ba0a9c04a901716fe0f6c15282290dd602f41f1805d042228d42c2804700be1bdc1fc8cd087c70a1c088850b06c633da1edc287064232c205ec6f70dd61be4143832105ba0a9c04a901716fe0a941ed8cc70452011c05e89e513aa27fc4f98a1b14e648a44b38b3f0b060e841f1859c94e730b46558a09138609e622e90de817b0a1c19082dd054e)) (q (ReplayFast.packedGroup 6 0x188c30e8c11150e1c4c5188bc48e2718140f386f70d5618746088a870bde1364518898112ce282492d89008d1b1c4c4c0462384621874543860500a615e68728b91135113d64ee852d13d50f764b4898f10ea253a118c6f70d9604d435583dd008e08c434685791ac6133402d8c7c87bb1bdc09a80450a1a144420d84f501e2210c19541e78dee16cc30a83dd0d5a1b2c09a8231008e107c20d8bf503ce13d21eec6150b661bdc34686ab0d9615e431181351ac6011c1ee823517e90496143832118ce0c1c09283da9b7f04bc23746178b6a185a6d0c6bf12a135b635a89609abf25646a9c6b712cd29de53b893897ab0cc4199830f220d03ee2c08c1f01f62bea50fc2d91fd9197632e87108c1b1834365492586522f5215fc9251232287c01f40e78dd6334425f82bf0b72039a69cc9711b42148c01e898091bf237c53f4d358dd63862683c4bf26ed33be4d1893512a229c44cd4ccfa4c627aa661c5bb18e131f66e486ca98c30cb48814c0f889a303a609c01907cd303e3778546979302545e44c0d84ea15425e4c2cf054d2ee601e86ef0a292c16652860b15b62af409a820e8a8f33bc36545458a8a151a54dc6eb0dca1b8c8a28a8f8896156215fc6f31aa612fc2a083590d5e3d1415f8ab5096129fe56d8135008e29f611a8ad494c716042f5938901e2209246fc415083e31d22a3c547007d22b67e089c8914b0b4c88948a38b020e8c6f2489d8e5238f477f47f58c624acc337475f8b8634e2380c287060d165e2f384450bd515a61a68f708923134416e809901e510e65bf8596885f171421c89d5099a1ac421c89d521ce26642e280f7085e0b7c4a584ff13fe27946cb8ca0887317142488981085e27fc240843905aa0b7c22089991296130c4f280ad16522dfc6cb443989022dfc30385c5092210bc6cb8438892312445ae89d48923014c4d7848108d32dfc6d444398b8a10bc6558438888f1364011917a887312048ee442f8df23f2a10cc60f0bfa08621b1c2db06c50db62268cbc86c7132426b86a3179e143c8518c7c85c706745e742078d7e266a078cb7f00a603c4375826716fe1e0c103816916fe03c437586f700a60d8c1b682e310b22dfc02980f10dee05a410383630dd61adc1b6c9f31436252c5f884391606266441882d51a36181c5e442e38a3a27bc49e808d0a3a05bc46f88bd0a520db44da84c305c6111c4458e1706320c5c242881716061c6441887af27010db66068d1a86c7081c0b48b7f01e21bac37b81cd05be1f1c2638d6d06c6357c1b6851d13de26d44f5840b8c5e11741c98c13171d0db650d89c304062a8c22e8717153a065c607436396fe0d8c50d89c3105a20cc65f43638d6e27bc4da89eb13d218bc22e83931dbe2332179ca0d13763c14500420796fe03c43758a4082d32dfc07886eb00a6365c0b491dd1926365c103416996fe03c4375805302d2099e84989728493099c4da4153860e0c040a9836282d305a45bf80f10dd61bdc6558d9705e6092435a8a1a85e71aec4eb42498f06092435a8a108493318435a89c282d32dfc07886eb1b2e1bdc0b48289195609241798b7f01e21b0c37b89ef13f627845098701140a16ec2c0859d06fa2eaa179cd970922433c17989e718c226d2179ca2718c2099e35b89c28493274466789cc82d32dfc07886eb14822dfc07886eb084e2dfc07886f70dd61e0c6cb8169117a243c4f789d713e6402419d82491702099c44f88a3114a1e845df8c970e32127465f90030ace3de42148cc3221a0eda133c33b0449092644e8225925227aa0b4cb7f01e21bdc37587831b2e05a440d8831219a127c2b580a302be34d435b8a1b197e270a0b4c0f10dd643341758b7f01e21bdc37587831606120c1c68e8315062ccc3bc8d970d86014c35b892b1436285c0b48317044a13ac12481030ed21c342038da30a2a2824020858114f909261798cfb26c908962058bf90ffe0fd422a842f14c631920b4c92b11da2c0c2428b81042a0a4450481850b762daa078cb7f00a605a407882670b8209241b6822513ce26344ec8a9b0d6626dc4fb8c0913ea1aec58e89f8844b0db45bf805302d203c412485c104ce15a4112805308d21fd44b8446996fe014c3af893112e634ac4c08b0509ba11a481e475f96fe2a6449e86b714fe1aac26e8d0708d3181432686cb0d0611a48684569a70e03c2213caaf13150db65bf805302d203c412485c104ce0734175896f138e261c9c389c51392241c46d89391a66327c0b7881b10462efc35587790ec21f0c41984dd25ba037461b8c251da215a41e1808100421c743b187310206109c27542498532290414c8f1523ba081e35b885881e305a40298207115a03c478a824906da0b54112436d849203c478a8207193605a40298cb90ebe0db4957475f8ebe25021b6c36d1e0a25f21b6c39306da3c144a3436d811a05bc5dc848884932dfc3c140f1915a081c0b480f1131a276423680a1136e27d460489f681e322b4103816900a603c4359846d044b24cc646896881e322b4103816916fe03c44f58a0d13ba26ec4c8845d21be02846df40f196fe22b4103816900a62a3c48188d9116e26fc4da898512da26cc14482d5014226e40788833177e3e7c05186b7058a0d444e140f1a0123234144936518ca116c22a8ff3044a20344098af917762a446978f9f0c1e) (ReplayFast.packedGroup 6 0x214c5c087c3163619e410885c10b7e224c0f884f51ec60f743e685190a120eb233cc20703e2070c61a82110b7e17040f386f7139626c44e38955130e19e44e2829919ae27544b788b7161519e61d88c5b261221444ce876f202a22b2103c1c3042227343e685bf03e2170444984f51ec6081c33c44f583e211d455b4207838608444e681f1186a16fc2e088931ec613d41ee41f183e21bdc30d820689471bdc30d420783e2014c0e18c35187d07c60e18c35042216fc2e081e7040e07c43e689b1138e25544e6898712724a848fc801b174234cc14c8d3e83e3070c61a84a3139a07c41ee84f50cf3240450844a3838630d42518c3e8a971afc4ce44a3986a128c5e3453d8d7e260a251c211186a17045b382110b7e30d466381f1186a327477c82499a8e267a103c1c3042216fc2e081e712ba26e450089cb131e25040f88ef913b5070e61a86f704920a6425181c3185a24049c588748387092410886f70186070c2a58f968387092437b80c3094614f41038299090208442df85c103ce145c2a284dd170a070c33c44a38a7a081c1248299090208442df85c103ce1bdc80a8a3b09ba19e435782e101d20d4428b86e30c4a128a29ec249053208442e081e70dee14f480a8a3b11fa0f7428b8f97155a0d54421453d8492120461a86f70a7a240499c873b186a1bdc4a9c6cb17ae31f2480cc3507ba145c5e185788a7b092414c8481186a1bdc55c8b091201081e1248c35042216fc4da853d12a6081a584c6f71c760b7455c8299186a08442e08285018643c41408c7d08361a243298843277630a24a9c2110b7e0a644d98c35136a17040f386f7202a28ec4db851907ba23f607482d705120d44162815921e514f610885bf03ce26e42e08953126e0f8c51d88fd12d9105e0468b0887c708442df8c35198d092610885bf186a092424083e3042217040f3853d082e0b441428176882f0f8c02988e70a7a105c1c982110b821bdc5e889671422252c689899897a30f8c52ec053108330d46cd453d87c6105c0298c35042216fc37b8cd72716365c5e88aa3101a2eec35c91fc882f30d40f3884087c7120461a82110b7e17040f386f707c6105c715853d14ba1bdc1f184171c5630d410885c11a9625644b98e3f1279352e0f382110b7e170424086f707c6105c7158d3f8d6e14f220bc3e3090230d410885bf0b82079c37b84170d6e26045048967040649a220bc9e913ae25644f58973072638fc0ca893d0b1e4ce441e8d97205d070e0e1848117d2206c5c08c0912ee105c4d243e383ce08442e08c351a4a35bc0f382110b8230d469283e3155e424c10885c10726079c6a981b5116e3c9c9454d2593d225644c589eb13e625cc0da88b71e4d33b61bf869499630374055806e956f134437b8cd70d5e0f7428b8ab703a603847614bf7a01a12ba5fac9db136626244ab89dd133e498c45b861b12e12f464f28c0914211cee302857887bb30d40f3873b05320f74420c9e907c71adc504438984560e221eec73b05320f745088c3507c50f7639d829907ba2f4437b81e7042217042df884117ea26645fb936113052fde10885c1129e06543e68bf716152fd610885c10e760a642df81e717ea35a43e6820325152fd661a82110b820cec54f86b712b12f4661a826687bb1cec14c8c3504ce1eec5c08b790dee079c10885c10b7e1cec14c884117a2253c1ee8ced19b12f4614c8c35042217046af88b78f7e2a245a087bb16f206d462d819522960f1c2c74841937225b44a989851376270c0ca81b506763c9c5e087bb0bde2e04791473b986a08442df873b0f9a331c39d87cd042217040f3884112ba26944ed898f26162802420c73b0f9a08442e088b7133e25c44c489571082277245bc73b0f9a30d445b8ab3134d22de39d87cd186a22dc5e3c9830d7e262a45bc2110b8230d439d87cd116e0ec462d8b679b42256258dc9730d16268245bc8510ede2fa239dc2110b7e170439d89c5136225544e68987163648c239dc6f7042216fc61a873b019e17040f3866516ce236445b89b912da254c4818985137606d41b2839517221ecc3da8a9116822a245898cd91f7216ac2e98bc59d0637f25c8c395032a377c70782951a4a021c3c7889c96cf08442df85c103ce2d9c61e881f15122f1a5b3c2110b7e17041c98483101a2eec8208b6717d236041b2895696cf08441c985c112f249a44af4ab38d7e27aa39dc2110b820b8437b86af042216fc2e081e71566137480a8b6719622e4433c873b126224e449a932d125d1cee64f881b1702359c77c873b12a12e464b4894f130e24cc71f8984956708442df85c10dee13243e68d4b120330b443ac84302b619342bc47cd8dee4322389c9af0f9a252a33ccd3f12e1188e12b918e8c3b3c7411880c3223d09ee19a89a084af00f42bc4231a24e15147d040fd81fa2672108c2310c3a1bdc5e88c11042219e413d82990dc61b840ad82570ab20a040789029185909ee11886050c3a2a1c40c4211846218746088a870c0a2f4410880f10af1056e371815b0dc1084631186f70d5a08c43898211278609ea421c03f0ab21954559427b8c3a18145bb8129150e00ec1708b950af1084637b8713108608c430e860517a22ddc13d8655007e2a1c37b82110dca0d542bc421182b60842421cd65155908462bc82111fe11c4e118860503ce)))) (q (q (q (ReplayFast.packedGroup 6 0x26544b18a0d036a18d415a90b30dd6188456341ed83da25f43e3896309a211e4447849700fe0a4c14a931f030a06544d58a050c422cfc35285a48f8f134443d8f12892300f44f741ed89a202640f68479092d07b605e8a330296026416e84d10d5e2c0420f81ed0d8e0ab20f6c19d03da026c023414b85ba13444498cf10922052c066857d8afa335a3dec6eb1b751ee604c91c88efb030448d43658d7e26aa05ec7bd13c20d944be8cd7017a28fa1b2c3650dd6286c61a877c86cb1ef44f087c712c60a3426c8a0d019e36e470c8995140a2cb461a87cd036a1d741b2838d032a0f0c2e888b713a20e543dc81151c1e023c6ac87b3158643445a083ab0836304c8a547b99246231c3948dfd0e42163400f87b88ebb377c3ae8fb88f7b0f0c50680cf124623a44638a3b12fa1ef44e88b7f13de29046668db9132a06d435b8a1b1a6a28143e685d106ca0e545c887b30f6a2a445a08b1319b23ee45e24a41947625f43de8b7f0d9227ba51fca3f135528ee05e89ab147628fe37593449477136457e47bd8f7a28ce6dd86eb1436483c47ec04311eb0a246b847bd89321ef4146887b0d6613fc59687cd116f431c456c5131ab121ee3758a1b0d6e1fbe27f89ee8f7b136450685b9021e316427f8d3510f6258c4ca92851436459c0da87bd1251014602780510c8d1d1626886ae8afb0b742638b2f0afa33c239dc0991e0d19e60b6856e8aff0cec4c044a3931a2b044c441e793fe37044b34043986a010a0bac84d119905a62b78cfb193d010e40c857901d6014c3758db310ea19e450589ed13261fbc021873902d20fdc0ba8d350e7626f42638b4d13bd05d617086ad0b72128a021c6791032282c07585790dd621d44c987ef139e014c4bd8db31406210c4b081e70e8a24040218a33128a0cb41aa835302ea00fc88c857f097e349c4ef41e78cf2206450580eb0af21bac43a89930fde273c4f6805311fa277c78a81e68fdf15e4029897b103227b40758db30dd614241fb86211406210c4b08dc311ea2b644a289df137a1fbc28c883307ad210e13a81b5116d19e64218509108615e402986bb12e6206407586eb10ea262c6d989eb0c4e0fdc45689590cf22ac456489e8915b262c4f586eb01d6370c47a88ac908715e440c86bb01d61bac43a898b13d636cc4e3884302d203c407586eb10ea262c02989730e8a2404021893d14761b9437190e90a2e15146c389d704be323c1858304947724f402989730dd60cb41aa835302ea00fc88c857f1a4e12fc4eb4a338af203ac40c86eb0dca1b8c2259145007e097c01d8ff102220c12480ccab162123f635d89930af2014c4bd80eb10321bac1fb85191bce28fa45bc19515620754312878d0dc629241968a9e8c4330443109012915b2b6445089d7153626d41968c3882d3081c39c816890eb0a241a880e90dc6112c8a2865f04be015c18483250221210e35d89590c4e014c4b98ab1232a27a4425873916060fdc33c8bf11c3224f239dc0eb11262dfc2bc8a311b660abc42189cf137a258450b8275036a1bac35786ab05c2172c39c878308ba096430d873b1e05210e5bf86bb0c4e19e44b9895915621e0c35189e88f9b03ac6d9473b8c4a17bc37186cb065a1bde18588088c3721c469787a11a92186a351c6f90e7119e635d8627136a256475b8f7c8cef27ac4ac898b111618bc33b461b902620d4242857100fe3d922e0c6ab11be172a2aec5410dc114b619d90ee89eb2ba42bf446f89ea05360a6846e89eb11bc6df81748947128c35d893d136a29c44ac44a392c2251453889bc87fb154c77343e38cae196401f43dd93ea27e42f889fa857b2df44a9429997fe26d2107c20701d616043058299041e2dfc15e88df0dd61a8c37c835b87ba11f41ad43dd87020de463a435b895612bc0ac8d770aba110c2f242bd853216040758b050dd61a8c1fe847d0e360d6a107c4b908ea0e8c42f888f00a6083a14cccd10b02182c2ce8b6b07460dec7fd805314c5094e03f8f0084631aec505421196c2346a103c5bb040e03dc5bf8ffb0af1081e07b85bb19a203c20f8cc9b0dd610ba0f3c0eb1f0e27e44a289ed12f62fc46468b030a3a20c450b85710dd6326c6eb41c3a2da2672075c1f1038630d437b80eb09320a640f38b850972324c59841e783ce1bdc0f880eb1c56070c61a8c3f097211d4357885f12360af467641e781d60a640e18c350f9a2902075c1f1038630d410885bf0b82079c37b80eb202a28ec3e689c912de272c4d889c712aa27344e285191f8206541d88d1f103618945bc8c0718fa011420a841b0d120a041298a330bd2425a075c1f1038630d410885c103ce1bdc1f1823111fe22d44a889a1134e26744cf8dbb126a006c1ee896b1932128c45f80c301d62f4c10388430616268c212851902de3f04680881b10462e043b08ecf1961128e00d83b10a5a33746908bcb135218943c687f30c0a32d46f683d287bb1bdc0e1861b133908c60e18c3517b20f8c61a82110b82079c25186bf13d625cc4eb868b0f5a2eec6d4857917d2145c5e140eb8762056c1ac862501d63e82103cf1d223e08c20f8cc35042216fc33c87cd198e19e410885c103ce16fc44981f109ea3d8c1ee85170f9a081c61a86f717ea1cec5d78625148e22fc2968d248e7719e410885c103ce16fc44981f109ea3d8c3e68c351096) (ReplayFast.packedGroup 6 0x33ba17ec0a116fe366214bc0eb1355028642a80a0834b0d642e041698b661bf2050c0a102d20a1406984791756010a050c16901a603ac05084b905fa1bac6dd83a310bd02864d581a51336268c0b480a112a2269c4cf82fd007a268455087bd126906960b480a101a6316426683a70b7200945d483ef07d610ec07583a7083a11c42d28045034905a605080d3134e03ac4d5816910aa0a5c2668839074e16e480e840187de0fac21d8d3c852f052c6774169934e02844a8898301d626ac0b4927b135d05a637580a112a2260c4d380eb1356034c564899b02d2267c1d88dd51352189c41b832d10aa2a6a0b4c0d31592266c075898301423944073c9a712a226ac06989a90c4e096407389a28143028407b899e8143028414b82df126a260c06980eb13562104695816f135e00f44d0851902d211744cd86eb15910a5e07580d30b762cf44cf8841052e02844c186eb135e09e46958934852f32e406940a181a616ec56f80a1135e0a5c34883a30b3a182c8c84297935e034c35a89a90c161604246859c8143034c37580a081fb33ec7e040d3934e03f42ca80d3052e1bac20089ab21ce266c16a8fa3134600f44d08dc30d5e24d425c899f0a323f046908fef104618944d487190dc612861968f81115910063789028852f03ac2ca86eb01a603f407b80fd0b2a034c56c899b130609e449a89a7133e474c1d884a1103e208c54487c31eba1894371832d1549034e42080eb12a2165401e89a101fa269c4d580d31336172c37586ab1bf613444cf8aa11269034e4d589a701fa13340698935052e1abc6dd8afd12a625ac64c84010f1e22b45c09030852f1bac2ca40d38b2a1bac4a880cf01fa13344d582750ac6269c2ca803d13421abc4a98ba5170a0afc4b58c99133e1464456830b1fb61f643c887b1177e076c14b80d3093d2e964d584cd0d5e254c06782e10e171c2c4564a57871a217a2cac0fd05fb2f1427f89a081fb2dfc07e8ba4857b136426189351a2e267a07ec0fd16fe26844d289a701d61bac4d5885513460bf44d485f10c4e16544a98a930579254e4d48627134a17c44a893671dae0b444c145958d5e1ab426c84c30b8a24d44cf8e4702de1464730887685fb269407e8bd312d626745bf89a110aa268c07589ab0dd622d447f88d712a6016c2f78a35126a070c08a808d02de32346358a570a3e0bf42ca83951fe52f4e4ce89a7134a03f442a89a301d626ac37588b511fe235c549908312a224d40b782750b2a1fdc63587911b461214241808b010607fc7eb8f110bfa06bc77f45958fb220cc1ba8dc50ad503f64d2899b01d626ac2ca80fc908321544d140fd926a1bac4ce8393153a120c2f7881716061b2c3db8831061603f468d89a281fb140407e459581d626ac4cd899d134a269c42089a31022267c263859490831bcc5884595933a03ac4d2899b072609e42e58d070b2a04ac93e896a8e8b1344358427990aa268c61a89a105be26ac42086eb19563c543a28cb91336267c4ce8279134929fe4cd8fc1133d210642089ae80b726ac2b189a700b629fc5d2cd9b135d29fe3758db9130634d44d286b310862542480c5c3174921563118bd1135e1bbc5e58b6103ba26ac4c1896b17a626b4480850d0a12269c3128a7f133a269442a8ab1126a254426b8f1297a72f444d786ef179e2f4c4d28a7d15b52f4e284899d17a226bc3778bcb135607744b588b511fe235c34d887f16f22e047078cbd06162c8c731818f010e412c381885a97a313ec6cd490197960e242f7860b146a045437086e30a820cb44cf8b611306269465e830b135607744b58f0912a22f444d68901126a142442a899c97a322d446b85630d3621fc43e888916f2292438c8c25154a0adc1b880b302e22cbc3b94bcb8c0a19341c4c50f179e0e2465e4bc98c5e2fea17ec5270a360bf44d74bc7872617f4139907b10de31225e2c6b7135d2e8623e908b1616071475f4b91833e2f3a0b2c52902c92df608f8488829f0b4c262814e96cf021c14a4b618dde0d6448c85450dc92cbe2c6818f0e092c6e13a8c27023a0bfc398885b1a752c2e2608df096130f1424147278e4e1212574d29d2771086601b821890eb00f443a40ad893202b254dc0eb153520ae157882a82ab05547a647cd88fa1f32073c0eb01cd29b623e8a6c958f0a145e44569851215a2561c2851a512b064af894313762d545064ab9877a1314258425786a2095a27ac6ef09ea3d1255bc6bf1359298e1c784e0947f10342704a3b80c201742ac8122946714bc7a748038eaa200a48ec70911bf0cdc39a487b8d7226823f7c0bd128d15fe2bf89688f9b363c25540ada48e48cc24f8be9015a24da1acc91906b224723e3c6f30b820d541a9891c8b831bcc37286e30cb2151229fc4bd0a7d0f6e0998c1109fe08a41ed44918932158c28c849122cd0d1e1a38d4f0dad07b63f483b6817b07b44e880bd137e170426b89fb098e27845bf89ef141a14646048a050d6e286c37583c113a227ec4f089ef0a32302450286c9808619860ee88de8b8307b45bf89ef0cc207b45bf80bd0dd63c4c57e85c10f9904ae06082d7112604ac8bd41ed8fde07b426886b714361a9637586aa83db134435b8a1b03da1bac78941ed83da02f41d185ca83db134427f89ef03da1b2435741ed8f8e28cc26880bd0d4a1eec5c081ec8d4b)) (q (ReplayFast.packedGroup 6 0x270c0758a1b08ba010c263889303ce28445bf81b5041e014c1f7852b1ad1083e2c0860b01d60d6a0f3c4810406120c0758a1b135227fc4e18a09178e259c49588cb11da204c5818d2f10623df40f385fb04a6284209fc3891352259c075894b13fe05bc4e1801b1256232c4768a1b008611741078a09040641ac70387fd0e7a1d843cb871910e2305406f813f195e2d5486d8f7d00ee092c0c4843714550e264b389c31296006c4d489ff097211d41c484af21d6028c28b816f182a2e2441980eb07a327fc5c98a1a8713259c4e1894b003626a44ff83ab07120e3448d80a307a21ff43b08c14871312e4535841d10be0e2425c841d08ea16cc2694a6b94d611d425c8bf721d529ae4b3894b1386006c4d489ff075603ac50d845d07a64ca43f94a3793ca3be44cc4a219b52016a4d4c0430b2a30d445f4953808605346d488550df222da484c60b008523e65ac8300907302ac0538a2a8f8f1584621893c8f7b325c68d474585ae1d1239dc9bd13f2346c4a246fd9a362502379c62713d5136e26d89928d0b1fbc4f789fb13c226543428f608de32804501862714091a8e7b0898481370b74268809b0e750a2e1458a1a8cfb0a240608fc88b83110c2f645958df21fe22a1cd8b1385140601e85430a0226022a1c03d0cca1a5c4d7828709f62a1c37f8699217221fc03f8a7a8a0300f42f8892b11da0c6495b8c6889a72ea42e59383008512fe1428a72891b3044193851318222cfc0d1848d05561a446e9448d9822068c2898b3f092a4c1a228c621050e304427f86c303462bec98342678a323e7c068856a834b146c228856682d3011430f8bcc8077253401d897f0a02253401d897f12f224c44b481a502d108ce37086e306a6363a0d2c625129a25fc4bc869f10fa2924931896b034a1bbc80a87f9150106964bf894d12ea325428b8a6b0dd231844be41699e9625a2031c545091900ee170893112d2018c5bf8973007605a44b68cc912e208cc2a14169807625e4498894d12d23be44b8826712ea12fc0d28169130239242694267926225344bc806300762dfc4b982e114e225f42d986ad0de2424a01dc94d12d225e41708931007625b477c897104ce12fc4ba8a7101d625f2133c3890d6100ee4bc82e112d2253401d89710986099a01dc06316fe25cc4b489310a8600ec8494543980a25d2031c94d12d225e41708063099a099e35886af0b7e25f493d86eb1301018e4b4894d05c2150c4bc893112da3be44b884b910be1ac435785cb0cfa1bc403182668a8725e40da8931107225b400d8ef912e212e442f8b3d123616cc051897d11f232ba280c57f12d239c44bc44d392d21b342bf894d12f249dc5458a9e88df1be4237850109a612fc8e28dfa8a030de425f850108de217a280c4bf0df237ec8e186ae89a711d425f8d93095e150c062446f88de1be4588446f8d46053402d84fb1b510536021803b0de6069499c84d326ee16e40b487c70b82182c2c08c2d230e05320d2c03b09a64ddc2dc86f302d2010c3e385c1034a182c2c08fd5230e151423744f58c664d2a0a6c545029a00fa01dc03b0a0213d401d84d30de61b941328595029a00fc32b8042829b017c0a645959786010a27ac03b09ea14062a28659008513d601d895304ca1ef4379803d1f9a165428086fd00b613d40d28b2d0d7e27ac4c58959108625ca27ac4d30de624248a28fd5267213d24a9c6f30dc90e2607585ca8077010c3798cbd00760e22420c6e30dc20d4c2a24837a232056c61147bd807a27a402186bf0f8e2152280c0530de6134c5c28c2d0a0203ac2a286e1179e184c32f44d38dfa016c25f8d470de6134c0d2804289a7134c379804318da1982269c6fd00b6134c26b87bd137228044c78941076232cc61747bd81d61bf402d803d156600f426b84d309921bf402d909f0de61ef405685170d7e1b844da89c70c4a28da3dec4c909a6206c40f8b7915c22a243de8987130a208e1c983b1175e0f34333858a8f7b208c3e186fd00b6135c01e86bf18be24f237ec7c70085186e6a68a448c0724f404689c68b2b134c2e29376891b090437244738b5e09342d4443b859e3bea20ec4b90d622ea416b885e86b31bd462285450dc10bf60468726857b36c461e429782a2044213cc5670ad6103c61842538c62199c72181468387130451040e78c8622a2069c529256902862c6801f19ea211a02dc0d301ce16e40508b7f1342016c42a89a31b3626bc129883318d62efc0e182790986267c28c91a30dd64dd213cc0a116fe366c4d780d301ce16e4352425381422dfc4d088551346366c4d780d301ce16e415e86a480b7039c06988551346016c9c2896a80b7039c14b86650142016a073c0eb1356039c4cd80a116fe268406989a710aa268c5a6899f04a609e4095c4c70255094e4ce89351a3629c4419895118d6070c129848481cf0a5c4c182fd10aa268c4cd80a1133a2dfc4d089a701a6199422e8d9b169a26bc4cf83590386120c13c84c7071a254444980e7036a09d430585810c3619cc2d186251afd0d660508b7f133621544d18d9b135e19944098b031a5e20c468d8cbf126a145c13c8a470c4a11ca17ec8551346266c0508b7f1342269c17e89af01d626ac1ac8b4d133e1bac66b43ef890a01fc16e8ea301e6057c0518f590ae10d6607589ab10aa034c4d380270c06) (ReplayFast.packedGroup 6 0x240c024804b005a0134015802f1bf203ac491806700d223bc550890b0972217c3c6891b0ffa028c52542fd80ce01a417e89068fa71fbc49586eb007a13e448980eb124601ac034806d103e18940218a45148e145c41687d30bde1b2c63e8045082a17a417a90ac905b1fbc495881f0c4a291419680430dd601ac026804b009200bc015802d15921c2c4568a6711ee0c2c900481f89f2244c07589231d3621dc3f9cc9725991fbe0e686cd0fde074448b47ef8092012c016804d005600bc6fc80eb124618bc74d88710f2207342c38b9900a61f9635c88fe89f3053449586b7121e13e45bf47c1836a23ea3cac6b7121d1e3672b8a5723fd1686024804b005a0134015802f1bf201ac03385a08efb1adc49546b18d36229c71446ad8df232f22a1c30b09fb1a6c5b18fae88830e7424b442f9f1215aa20ecbe712950f4658e8042833f1be4356410f833e2dfc08780430b2a22fa0cfc10f12a613e4087413f833e3042087c10f142203ac09f81cd085e270c61a89e50762286c4ff845d11da24ac4f98d9707a23f0468f816702de207c3198631105d043e08780f7027d043e0758a1b083a27fc09f81cd13aa11040878a09085e270c101845d183911064a584fd083a04fc22086b089fb03ac09f85bb0b8a270c41688330a850f461e889fe883b27fc20e84d1129605bc50884cd1386120459884b901d630d41e8c9f31b2e3f0467d83d0883b04fc217877d106631ac20e84dd027e081c10184fc883b1df44198bbf138627fc263841d13c91df64e189ff0efa033c26389e516fe27cc64180eb0fdd1df64e1894b01d6362a3aec209007d07f647588c91455079e0fe81e68eaf22145708e568e8b0e646ee83b68d1b0eac7ab45018d3221fc5818a830a0213822eec39d18fd16e61698fc48afb18ec660452b88aa146c2b340a782d6029c57445019d063bfa27ec48313a90fbe34c8aeb0ce90b0616089af07de36a2269c3b71bba0e5a23bc51f1e6d0fbe1f782c10dfe4274311446988aa18ac75d43ef858226bc37f898107de3a9c4ea43ef935e0c3450e869d10fe2e046058293030a021c1f78a091d5210e656a8ada87df26bc50e869d10fe2e047088c0b125623b4065907a858328741608a0907de285c37f892b11da22dc4ea84e10d3221fc581848503ba260410a92610616339463442c187de285c37f8a1d15b62c1418590d11302107c1608c1e87df1bfc50e85d107de28248f28818886b1a442ee43ef8ba2286c2c3843513020a1c19089250d96108c02382371fb208b4812812519f20c1c27f832d0d362bbc988888907de0b6438c8ca6886b17c42e8892b11da1a6c5778c6910fe2e0440c83ef052613fc93089d487df0bac2808e0a871306545ed835b8e521c84532420f928e265462f89e083a316e40e880430b022dac30588250b3a079e1bd85ea83a3297409f415986f6167209fc13f02b216e4021858119aa24240acc0eb027e07442668a091422259c0ac89811436010c13a81e700b623d44cc847906b5079e0ac89a9005107465bf89a913fe27cc4ea8a091422259c0ac8981032a04fc1e1892b119623b40758a1b23421a346ff81d1055e0b5c33e89e51b2e1c5c804839503ce336441f8dcf108a0c5c3c78b13150622720f3c275032a17f442d8a5f0e9a1c7c00f81db0f1e1e343ca8b031776325c5418f9f26ca02da0e8c96704ea28244c081951256232c4768999251606d4558839503aa1d743c7879516f2325c1298cd882b3282409f89a913fe259c49588cb11da28440e88285050e26646b488e7036a1efc3d08d2f16822a243ec8fb90b5e330421a815913ca079c107894a83cf136416e8afd0eae29040728b1a82b30eac142869307861264261905b095e0ed40ac87f1018a1c8c06782dd003e1d5c6578a1a83a326a44ff896703a2079c4a580531ad2239c3d087d9041f03ac86d8a1a83cf079c0298a2083cf0b745bf84fd01322e9c77d41d180864cd423c805308d2016a0a5c47d266904fe0a5894b135227fc4e1813f12ce03ac50d81d1141241ac6cb84ff041d074607580431352286c0e8898100a6052c4a5813f138627fc2c081e708f21ef43e0871b1ad1079e075838883a3259c4e1814b1296006c4d489ff03a22754046816f0e4d074602181e70b02259c0a5894b051a270c09f89e5135227fc0e887f3177628447e08a37234227cc23b871083a3052c4a589a913fe270c09f89e512ce07444b389c30296252c00d813f13ca39a47ad8ee883cf259c0a5894b138626a4504819513fe03ac50d8b550f7a1e520e8ca1b1af628420a5c0eb1352079c4cc83ef029626044b384d1027e27fc4e189e51436010c22e8275142206d41d884391412160430584d30b4607441c68d971219134e4b38275030a20940ea85e70f2218944388f7c887306d41ad8e9f1a010e261c489c2883b28445bf87e483cf079c1f7c13f138626a44ff80eb0713286c107c4391421079e07588931352026c3a289ff138604fc4f289671436010c22e82751422172c30583b109fe16044f98fc110da207c3128ae10bce0f34412838d183d04fe44989a9027e131c0f389d508ea083c3be8cf31be2223c77e420f9332224c09f81e713aa15f44c08475098e26a44b380eb1436010c13a8a1106b6282427f820e86b706d40ca8df71c69079e09f896713521204095899913fe))) (q (q (ReplayFast.packedGroup 6 0x1fc1538185001e1a5423e80cf009246640d3858720920f0c1cc87e10fce1c8c00f80fd01c20c4c5928703036a01dc4c48f9f131503864a7895701c2256207ec9fb12b639ec657409b8d3221fc5818483001e12144438c9710fa2eec524888515121de42e8809b019e01241fb802b11e203f40f18971131227845418cad0a5628b448e82b483c70dcc07085191f3e13ac72f80b710060fd207ec02b131625cc4eb8cad15060dcc38488df1a45026e34c887f1606120c0078485110e325c43e8bbb110a2a2426f8aa7013643641f290330efe03f4070860312e503f64b88be712750386015851906e6397c853409b954e36445f38603128e24ec5a6893680db34e44ba406386aa0c0c180804d0b0a042451a85e50d961bbc375864d0c4a082c0a880f9007a04dc4f889fd141e286451a80470b0a1744608841b083e274c34a847d0706278c5a689c100c6265c02482cb058a137c86c81e307c9018e0158b4d1382146446488eb008e101c0318a071a3e0ecc03680e50b5628a455587a3093e0fd440d877909d501b60158519109621443c98b030ef2325c43884eb1d56294c1fa87ff10b5018e2af85a30b7a06146068964809b082c08483f9008d012e02e805f11f2054a024c2cb058a0b4c7b5402f93de03ac4f840098056002475a8020805b00ac004801114c100ae015890f09fe01b2015c06d05fa242c024804b005a0134015802f1bf2018c493809b11e61adc495814d0dd6244c56c890301fa0d2a036c063124e2dfc487806d11ee014c3c6406d80c6249c5bf890f120e03ac4918049009600b4026802b005e37e417e890b013623cc036828d06b2023447780e105be244c27e8c65169a20cc4818bbf19fe111a1acc063124e2dfc48782fd120e242c03680e11226401c63240e180c6249c5bf80e085fb018c493809b11e60d6416d82df11ee23bc07b82fc86b3018c493809b11e603dc1ea891300c6249c04d88f3120e119c4818359040e245a233c063124e026c30388f287ab0f5403186f9124d0f5603189270092012c016804d005600bc04d88f31a0a32e459d890314ce241c1ac8d6b12250d661c9802d005e026c03683d51545091e14780de80d7189c77540698d72405442a40679aa21b5a031c69d00c6019c49584f900d601a44438889192e1c641ba832d2456145c7d0406780ce091c47d406380ce23ec031892b048f0cec233406389f21bec026804b009200bc015802d00c623fc5e5824680c71bd41ac8c450ca6018a27cc92309f2019c47d806b00da119c34d832f0676221447f892b1a5e1bbc3398625108113e6491806711f601ac03684670d360cb419d8885110e24ac6978c970ce6189437485172455119e5af90628697244c28c922a825710548684067813623cc035806900ce23dc1a5869d110a222438c8faf06ea0c2c186832d11fe0a24181846709f224ac80a812b124513e687484f888cf141c23389228a0f019c47b869d11121c647d7830d11fe40541a544678092012c016804d005600bc6fc81ad0d3a2214544834b0256296423344f9858616e416542478d7a2b12033c09b11e60b34033824712261a74035806900da221c4448c970e3215bc1ba832d1586242c63284f889fb146427cc52315a110861de847d0955019e4778285013623cc166806700d21a7c4438b6f01be01fc2a182a6825734bc095439b8b7a1082123c09b11e60a14123839b00fe2f8c483446792562d8448f439b813623cc5d0890b009a012c024802f005600b47808a6708ce0e6c8e44467920e240c34c83930ead0e6e0ce84d5004605cc07980470146119c1cd868d07cd091e843819d0a0d04ae024804b005a0134015802f1bf201ac036862f0ce5026e27c812b0092012c016804d005600bc6fc809b124e248c31782471d3513e604d892715c6026c49384f911ee150c024804b005a0134015802f1bf201ac033809b124e07640da88fb050a38a40c28069054a0aac167807f16e223ba27cc1cd00d201b414684f9110a221c5a08c97173213f437d8ec889fb04ac27e89130d7223fc8f2890f0a3a48aa27ec12b202a1f9227cc09b1cb504ae04d89270d3613e4495812b12460734442888916821c645cc861518420c2c7d744f98136249c095892327160d2e489869b0fe6221a095c049009600b4026802b005e37e40358067025613e40ec834b0f8113e604d8ae3124d0d2e47b8e29030a0a1404d892700ce01a434d84fd110e0c2c5b782ab054a01fc16780df11dd04ae04d89270092012c016804d005600bc6fc806b00d201b434e888511121ac46978b410e3206543398d3b0b423ebc1ba8627061a18041a587d110c5026e024804b005a0134015802f1bf2073407589230fa6240c04d8b7f121e13e4495814d12262d3453892cd121623bc419812b0f22168447d478d8d7e23fa3bec0531b3513e604d8b7f0f29026e04d84f912250386487814d0ef9026e04d84ff121d026e2b187d312060124025802d009a00ac0178df901d6248c0e680e1013629c4477409b9126026a070c78d0fa6240c024804b005a0134015802f1bf2038448587d523fd038626887d312060124025802d009a00ac0178df901d6248c033806d08ea1fbc72b83d3071a0eac73684af19c2038447d86af24f61bac49547ef80d201b43fe8ae10f2e20d42d0856f11f6145c6f9478d8fa6) (ReplayFast.packedGroup 6 0x14b44e38dbb127a05bc1b0851706922b644da845d0c350d26186895906921a2a1b0c9190dc20d84372461b9c9a2fa2296c02f13e2010c245866113d2056c4c58d9b021e27ac15f89d71232016c4f381dd12e603ac9cb893d1b7226d448a861b0a2e0d84370448b808605343fc8a2082b727c402181dd12e600bc45e89e70cc2056c4f488b701e225640ca827509160c2c18b83190d9617bc2c6883d108e2de4524871910de309c79a85a11a75122e13a81950a5a043c42189ea82b727c4021866113d2279c15781dd12e600bc6cd805b021e0c341978c2d02b617bc3658bd718fa27ac42189591b862b6449e87db1369056e4f8804303ba25cc186866113d200bc4f38f0912b227ac47f89c71c6224f478a86b313ae238c4da815b0c4a122a47fc9f113d6279c01780f715b2275c47189b502b61894615406180c201742ac48fb807a2adc4f8432982660ca4153444d889a35623c4c4470f1206fa05dc16f182a02ec06f43619f360d8247bcf7705fd23ce312862f148a043a1b0cd7506c123c61a588610c0123be7dd80a68f1b05b40b3878c81fb16f42898b3f01f9154e2a98d3091db0a1421d48eb85b244fa474c3511ce62e52472c23b1821124624889e091c7156401f91d10dc9216e4fa885b180a043c01e89e891c301543d5827691bf16049c485a291bb16d472c48db874e160467b8c7491b321c44198b9311a2312246bc9f5152e250246ac37511a7086c35148d182ce1c4a467c41b016212ba45fc97319f2268231cc8cb118618e446248a7943a2d24508489d8c663b6a449cf4521d2090632c8657048121de4fe89e322b2146401e89f090db32b403a85a890b734ac4fa484193d62fa44da483f94a2276241ccd4113b920d668d893a905f0c6473f46619b9616ec330482d8d6e043a40fc4af057920561c98abb0b1608843e1450188360af20fecfe10b1d00ae01581fc802300440158500814f00ac053438980560e221adc02b06b5200e008802b1071094e015801104a509e6008802b04f113d6008802b09e91ff60088b2e8ff700ac0088b1a843300ac10c47f38056296a3f7c01117a91f96015885a8fab00440158dce85db00ac17647d3805637423e8c02b0022394a3e4c01100561f22325c02b0022192a3e5c01100563bfa3e1c02b22151f060158f5482c3004401581608a6f00440158536842b00ac008821485ff004417f40e3802200ac07147958022294a3c6c011005642d23abc02b10291cd601593bc8e63004401589048e5b00ac57440078022001a395c02b1bf91ca6008802b16851c8e008802b21b918de008802b0c6d1c4e008802b1fe51c3e015801124c1051e008802b028d1c36015801120951c26015801121511c16008802b25fd1c0e008802b1a4514d601580110a691ac6008802b15a50d060158011068118fe008802b0c7d03fe008802b01fd1a8e01587ca83ff004401581fe8197004401580ca8d1b00ac00893148d1300ac0088fdc8b7300ac0088ee080b300ac02c4075805601d22d9c0110056388a2d2c011005628aa2d0c0111b11150e008802b1b49141e008802b1cc913f6008870489f3004438444af80221c0a233c011005628a2223c01100561cd220dc02b00221cc21f2c01100561c3a1eac01100561caa02ac011005601521acc02b0e190d2e015872c807300ac01c42fd80561ca2168c02b14bd0af60158bf880df00ac0374281805628b20f4c6891c960a020f1c71313c9075e0ee804282930c84778860c81f30a5c25740e1836206f44af40db83ba28c200bc6bf135d005634984cf01321102008c01111c9004e37186e1230e363a008c01500224a74429879701b6238c00980e1253a036c47188530f8621443fd80f902922d4c46e81d71a0a005c46c41d785aa342200bcb5311ba03e40a48011002e2cec72288da802703e4469929d01b6238c4258b7910a605245a988dd002623541688b8503c62cec261818511b62aec46c40138f86005400982b881b7214c3e1879716a6237407c8149002a004400980db11a6330c46881d7030a340c0f1ccd705a22cec63740db90a61f0c4288b6f03c6236c68480f902922d4c46e8011002638ac467808d01b5078e3cb80f902922d4c46e8015002237ec2d985bb11d232bc46840c38186363a0bbcae3195d052607c8b5311ba005400880170292238c37588ed02ee03ac4748b9710a2214c37c87fb0f2e1f0c470914b1e4e234446a80f705aa236c3038b8d11b105de0bb88d28293052437588ec8293052446880150022005c07588e90c5e16c451e8cae82ef1bac02988ed0d72235a0a4cb53040e237209fc1a1157a169207ec13f1cb103e64758015002e2bd2070d14b11a1026e168869302ed018e42c89c680930d54180820b0606042402384070b0a01340a880f9007a04dc2e88a350bca1b2c312864d0dd61bbc0318c110836107c34a847d07061a6443f887d110e1de45dd8c97009227dc50689eb13ba320c29585191f7e0edc2758d9f0fd50126015869508fa1a6443e8bbb110a2a2404d89c91172271c4e285191f7e325449c80490b563d544c3409b8d2a11f434c887d177622145448b4110fe2c0c180820b060603e44788483090a01fc04d8c67054e038426f81e305ce03f40d081e90291078e16582cd1ed503f626f82e7034207a415e839314ee26d435189b281c3)) (q (ReplayFast.packedGroup 6 0x53461a81e48c230f94405460788be00e440545ad88ce028c61b82d08ac31364827419f90a2214c3b787970e322004613819e8aab006c60a452d978e2c0c2fd883104a5135e2c184c988fa12d20acc58302b112fe2b28376897320d44d94491892227ea093c127052d1286043808f103d0b6e4fb89dd0a461464087803d005d02ee00d85cd05b602ea237c699110e325c4428b0f03923dfc1cb88cf0fc111b627f892088171a049894315927a0c544d043bf877e32221b1c51316ed0d0e2c1834286c300f43c1434995de27ea1a0cea505b71d44223422f832a2c620fcd10f0d3507de0fb822f03f10b561698882850706d44f5423795863e4c845415b93ce22f43658cbd179e17bc4f68237045a2fac69d8bff18ae18ac092862508be268441b88070fe6219c4c5409b92b227a404d81dd13d902ae27a8dd8813700bc4f889ef0d36221469780638be24a044f5402f808603ac4f780ab12b209d4017814d13ce1bac0ad89e900c61c2c45b88ad12e6016c1858195069243bc49e832f1b76262a031c0eb13de02ac4ac8275005e05344f386eb02b6018c365860d0c2604cc04d897300a612fc44a805b13160b74197893d1bea1f643d08cce813700bc3758063029a183408a86cb0bde271c07589ef0156256413a815b13d222f40ca809b062e0a0c3fb87910f62380470e8cc506b50a0e01786eb00c60534306812902b627a407589ef13ce02ac4ac82750d9617bc0ca809b061a016c5ca898b062e045445e87d910e2309c5f58d3b0b4218cc4f5406381d627bc055895904ea00bc375815b13d20c2c03185ef0c223bd44b98195013716b43ec887119d5018e18580eb13de02ac4ac8275005e1bac0ad89eb00c625cc029908300b620844c5809b2669018e0ad89e9005e1bac0a68c7d13d60c2c07589ef01562564146819517ae0a0c4c580e90552145c03142a99b72172c6d6428384ea1544877832d11e500be01789e703cb043c02185951b3500be08780ab12b21a5c0f289c70086366c01789eb24f623d44c541e5821e1a5c01780ab0cee043c52e810f0d2e00bc0ad80ab03ca27a42408959117a25cc141893d0c0627ac13a862f162e36bc3ac87d7109621bc2fe8f911bb6436c955867302820c642d04283821e02ac16b867d10f507962b18d9713ae043c4f58697005e02ac4ac815b13d222f40f2862f201218dc39441e58efa25ca0cfc721088d02ae0ad80ab138e0a0c56c8dc3136a24f407589ef13d6067c4f3814d099211bc08786af13ae18bc16a8baf1316222c9ab419f8156271c1418dc3127a2b644da89eb01d627bc0cf81e513ae2fb4154810e83cb370c25c8b3b10be0b540f242a993de346c41d871910661e4c5d7862500861284522428381d602ac4e389ef0df203dc37589e713ae043c154893d05be0a0a154c0ab138e34ac4c582d505070a0c5f689ea85071a5c4da856119d1067e05589c701ee03ac0cf86f913ae27bc4f580ab138e2d744da89e7033e2fb4296419f8156271c0bac70b0085059628b8840815705944f380ab127a073434b802f195626d40ba86eb021e27ac0ad840b13d105d6055893d195626d434b802f02ca279c0ad89e91e2a27ac40889d682cb02ac49e84d70df23c4a055c16512e60b6c05589e70df2067c1b186ae815705944b9805300b605d40b2897305b60a0c4eb8607136a02ac28b80530d2e00bc0e686eb148e189422e815b13d20e4c4f588bd02de346c5c58b83171e20cc04589ed0bf61fdc3c98361102a16ac0dd898a850702ac4f585630d2e00bc0b2897302b627a424c88111b2e0a0c4da40ab93d605944b9805300b61a5c017815b13d202ac4eb8811136a2a4c3758174815727ac05588330d2e00bc0b2897305b6181c65f89b481571a5c017815b13d205944b9805300b60b6c45e87f718d61cf405589d70c0e26d41c98abb18a62e342c5818500fe022c1d785fb0bfa0ab415482d10616262c1a087da81571e4c5df8c6b0fee22f42428c9f093e368c56b807f0106022c4c580ab05521cb40c28bda82cb02340ad89e90d2e05944da8c531026205c5818a910f6e20c40178bff1a3627b44f38e8b0d5905d635c810e82cb023414680cf02b627a45f8880d102e2c0c52487610f6e1c644188fc302ca275c0ba898b08da1bac37c8d9710b105d60468fcf154a0d9c5ee41658d2e00bc2e288bd19a207c430389e702ca0b540b7898b11161ebc2b8882f0b41056e0ad81750a5b1bac087448b8c4a3d22103c82514d105d63be815b0df2279c34b802f0d9a25cc0ba820712b2122c29689b508fa3df443c87191d22016c4f5927b210a262a296c20703a1122e34b8e77005d05d64f586cd02b61be44eb897313ce1a5c017862f02ea256413a8e3703a226d20bac697005e18bc4eb86cd02b61be46cb89e701d6122c4c582d515be05d449e852d1066227c3e389291b36271c19682891b6e2ca2296c93d109a158464689c682eb122c4c58697005e18bc4eb86cd02b61be46cb89e718b226d422e817489171a5c017862f0d9a056c37c8d9713ae279c6958555127a227c9bc8bbf1081056e34b815a86c32f0c1b042bf8cc2010a0adc9f10086122c33089e903ba25cc0ad898b057e22dc4e380f112b206546ff893d1b722ff44da42bf93e2122c0ad898b005e279c021866103ba25cc0758d9b00b6043c15f89d713d6) (ReplayFast.packedGroup 6 0x2dac3058c1f0b7a27ac4da807903ce0bc203cc11b027201e408287690eca0f5427a88a8842f057c08d830d117a063c1e8821705e204e403c810509f21d9a1e8c07f117a1e7c3ce879906961f942c583950722271c27c89b500ee0204625893d1316133c16a41cf85d624844f782eb005e27c40e78517082e279c2a0843d13ad073e4f7830d05d6130c8c1898b065e0b7443f887d11120f443598b8114921c646058293109e312c7bc836f1f1a073c03b80d1084d130e01789f10d36222438c8c192306262a21ec3d10d3510d65b0862282ff19cc3388221081e0b42049c4990a2e2684186802f13e2279c6cb869d1e32148443f888907a22e043bb871913de024c19686e90c4a05fc1bb85651e7505fe4d0832f13160cc401789f1061a279c34e887f17020a4c03f83d113de221c64b8b031e3209d4139836912b205fc08a8e83062a271c2b882d308ba26d401184cf1e0d05fe4f788bd0b4215c2049c30d0526302c417836f183609bc02a879f012601e417886bd042d024e1ea876908361d0c01789f1117a024c08285b302fe0bc21e8c9a110fe222438c887d14922e04186802f13e2199421a85171242460c1e8898b13d6279c19786b304e239c42908f7911c20dba1e8c9a10df62f2c1e844359342105c35c89e713e61bec5e58622882f268421a84170d7207a44f94435805e27c424c869b13420c34332887f10fa22245c08a490e32302c14986b91c2a27cc0f4898b065e213c6258f7906de306c0e78f8d00ee109e05c82770f521d4a20bc02f13e20c34146898b065e275c34e887f10fa22245c08a4917761c64605884f06de06140d681cf04d225643af884083d31bb40f486e30c9a188a0f4c02f13e21bb430e89e72306448436f843d082e25cc8998e3b050a271c3ad89e9192a24f416790f10d0607a42e18b3709c1105e890832d005e27c437689a1061a1a74444871906de09a43b7860507a31af44f643c186a23f1c1a885631f420b868968a8e85bf05bc49e42dd805e1a644f84211816a0adc0a28c9083e3300c36041e380aa44ea0e8c62d08cd004e009814d807a2dea07bc6bb1325004e05689970026132c26784bb0299004e056893303a203dc4c2801309c5075e84686e90bce0be41d192fc802702b44cb898d0d32221c64b80131a36265207bc1d1096e00f44c4898d1266262c68c80f683a300f44c586ef0ff214f20bac3a3086905362518a43208104662d0856e80271bb400940f7815a1a644cb40ad83ae266405680f702321bac0a684cd0d5e05d4170414d81d626540eb89990dd605344c6803d1316074407b8991015a253c08c8933130a172c5508dfb1311075e366842709fe03de07b81d1823224cc0f2898d01d626544c880ad129e29c44c281d10dd61b2207bcb7f1316263c35b89990dd6075c0568119129e261c49989690efe065420b40ad815a07944c640ad823224cc0f180f71312158c251816f0ad620cc5df80ad05ba2b620f1c1191266261c5bf898b03ca263416f898503c625a4646851d03e2128a0f1c2df130a261c5bf81e5042204645808c7100a6130c3758d9b0946078a16fc98703ca08440758995131a0464499877d1a361bac4198c7118d61dfa108c0eb132a07944c68119126616ec2e289850422186a16ec6eb05bd046616e86eb02320b7e55784ff005d0b7608c8043116e046426882dd130a386457e8dc30d5616fc4ca89831ca2136a16ec11909a2370c35580eb07861d642e54119930e0794075898d132a046416e898f05be1abc26c84c7130a128c4c4891513210b7616e82df8dd61df216ec3c10d91046616f877d0dd60464364898e8233161c3be86eb05be03ac08c89850b960f4208cc98701d6265416f894f05ba25a40ca877d0dd607944c680cf11660f0c4c887930e2e065413a83950f2e1e3c3eb81db003e1c7439084af16ce021c3d987b51522183c17e811902da0c640904797872a2de458b860f09411e4e0ca81af1e221e3c3c1cb7917023ecc2c6477d96fe109a1e8c0eb132a07944c6845d0d561344263898713122dfc4c590df07a2263a3b7d29915591d8686388fa8ca70d541a9803f0ca6181455684430bd20bd436543fd87fa311401f8d8f104d004e302864d0b0a004a3adc6150dc6378c2db81e88def0c8430681290eb5052601e8ca506420a1c610860d21e205248eb82d924511ace444871910fa292419c825b06e1176e33484f5027b0dbc09e837686b70b4498b42f388ae15943f9837085b721fc5c0829311121c6443e8a491ef20adc2ed82fd00ee3a1a15fc943029e26ea070c0cf057e2804506814d13ee00f44f588c3139a1d8416d82f30dd60f0c3598db912be420c4c8827512f206541ad87d9106621c4613852b0ede2fac2f785fd04f21b2c07083370ded1dbe36680430ba2192c6a78b731c4d1d864e686eb019e0afc5008a0d19ae3c54263897912be1a942e583c306b61f6443887610c4a338c11991288ec309d44bc86eb029a00f48988a0b17d617bc3658c7d06162f5c1b78233157e3eda1adc97912be28040ca88c30fee1e443d88e011bbe383c1ad42bf807a053437582be8eb33754021473d8d7e269a37cc45b19011b865c88b6a829f11f40a746ad9eee087c634467d92f602344a246378c6e043a33bc077056d18de35b802e822f01e408b81028c372614551898e83cb))))) (q (q (q (ReplayFast.packedGroup 6 0x49492882a500fe262c16c80e5127a4c4406b8b57065a1ab416a858d0fea049c13e846685ab0bc42f889ed04f7082c5e7417381060bc4037868f0b0205cc25540d782c602a406c408385aa25cc04183d113d1020e041802f13e2026c17885fb072a2c3a041c02f13e2026c4eb82f108161a64444871910fa2eec4428b4110fe2c0c4f482d504f6158c45e8f41179e121410982d105fa1dcc3a3841712b209d41ba904d0106035c0ff81da882f21fc581809b13ae121403f82d512e62f3c193850d10fa292420b819d24a246cc4c588911896268220bcbcf090a0c9c03f88ea88170b544b983d1981e27cc01789f101361ad44f68bcf09c20e34704431598022f3a16ac2d513d214341e842d588160c544c5802f13e2026c13d82f113ae1a7443f8b0311121c647a0887d17762be44428b4116f201e424088bd0c1e0af4270848517e21a341c9807f0c0641bc4da83890e8213544ac8f4705a60b5401180f302be028c1ba849f0a661c4a205c02f13e2026c178869d10fe2de420383d113d217ec62a43d180f22684868831513160a242a386ef13e61ad44f6850f179e082c5b683ff11f10c5601789f1013609ec17889d70d3a21fc58188890e323d0443e8a4915f222146978b7900f226842b182b7184a2a9405983d1080e3d0c868831522de1dc43b984170a8e1bbc4f98f47083609bc8284315805e27c4178807913420f444eb869d10fe222438c827b10fa292415b80b3184a2be45bc83750f5e09d44ac831513e63d1c35a846713da105c305858108162f3a20bc8bd13d217ec3fe4315813600bc4f882f113ae1a7443f8b0307a221f4524827b056e02cc44487191e822de4377831513d217ec38643d1813600bc4f882f113ae1a7443f8b8111121c6413d8f7910fa292415b80b3154a30945818f41177622145448563117a0b443b9817106ea1ebc3898e4f10da27aa141c185050607521adc141028a127a13dc3d1065a1bbc4f9888b04f60a241ad8bce87a30cb40378bcf0dca0cb44f9888b04f60a241adcd5710310d4e23e8b0a86132e047078b0320d21384242868d042a31a418b872a85e327bc178938b12e50bc61e889ee82e70eac6da40d190fa292415b88890e3221fc5c0830b21a20dc414986b3080e034408d835a82cb00bc4f8898b0d3621f45248af9111618bc0d48af7056e2f2424d89d6813714244e3406f80de0c244f9406f805e27c434f887d177605cc4eb81650136262c03786f50a8a11ac480895913d606d416e887d1492213c1a9409b80de1bd42a282f125c501be04d806f13e6151417886ef25c627ca04dc98b005e27c403789f313de05cc4eb8517117a1bbc4f5869b110a21f45448a491776123c56b87c10e1229644d087f913d901be4f78517005e27c44f5862f0352262c01789f113d605cc4eb851713de18bc04d8509138e1a6443f888510fa29e46398b8115122be45dd80a30b564d047f281ad059201bc72f8be280df0ecc15788bd0eae01d4037817d12b233141668972844b0b3c5ab931118cd05ce0b9822512e60f4603c8353a02a2682112c1730df6150406d89f282e715044f9887b13de15044f98ebf013605cc4c58289044a0b2c091820d1b05089601789f1035a2d1c4f541738a8227cc19d8517044a0b7204dc517005e27c4196842707a200bc4f8842713de105c45e85410dba0d5c1a989d71316268404d895902e626d44f5869b10fa29244428a89175e18c43844173805e27c44d0807912e6275c34d887d1492317c49e8173089a188a04dc07912e6073418a809a884f105c196802f13e2109c36e8357131610f44da846b1202130e4ac844b9ce227aa21ec02f13e2109c2a089d70a2e0f0c34f887d17762102213c41713e6109c80a835c884f0d3443d4417865a15145908417202a27ba20bc5170cca00bc4f883d193e61a6c112c87d15f20892178c44b05e2189428b8575061227cc2a085450caa19644f589ed13de00bc4f889d7117a0c544f483d11342024c16e898b10fa2d2457b8bbb0f810f4601789f10be2406c4ac88bd00f225cc87e898b0d3a2bdc75d887d085229243844315981e1ce44b9807913410c266cd85750ff2360a178c26523c50136106820b009a1cbc01f4217871a2ec20f3c6151842107c86841cf816601d209cc33908cd049e81082b482470c041848325052d0466144825f04c615a418081270595024e3778b6110e901e6175807904f627cc197898b05ba21fc1988333065a2e046058185061a222438c8887192e22145448d2f039e22f43118b6113ce024c1bb870704ea256409c89e9031e048c28b81188247048c4f541199d560462091c959131622f4374812321fe189401f85ab035a1e240df88a50fea1e1418a87e48273279c5b585bd1e6226d2049c07906d200bc4f8830d05ba21fc5c0829302360bac13d89f3065e262c3118b6113ce0cc4199832d181606144448719110e325c4428d2f039e22f409c89b5012625643458ddf183e16841d3867313d6271c318870481270b7443f82eb00f209ec4f9832f1316188c5b089e702de24f40af830d17020a4c03f887d17760b4c0a78d3713ae028c049849e8273117433986250dd2041628b8cbe80f30b7443f8b8118160614186829311121c6443e8a49110a2a243bb8b79039e0bac7bc837106de3a3c4ac826f0d7a188c10b89e90b02) (q (ReplayFast.packedGroup 6 0xadc15a88890e3221fc5bc8125117a0aac8cc8185127a2f6c0b780a506e227ac18881bb0f9507fe01789f100ca271c03189e70d3a222438c887f1606049414688bd05d60a1c6339199034224f44f4816f1b460dc41ba821b0d46047c5f140db824a00bc4f8806313ce01944e388bd13e6248406d82870642319c37f86650d3a21fc443888917c62c0c64b871903fe222c16a9199034224f44f4816f011632545518da30ae20dc41ba85270436113216ac9f31116262c01784c313e107fe01789f100c6279c03289c7124227cc0928321050e0a9c34e887f1606120c4448719110e325c5f18da9051a22f4167893d02de022c64a85710da610346fa88d306e1049603f812482ab11740354125805e27c40328be3138d019601789f100c6279c23c848d00ca0264249893d192a1a7428b888716de0b540518125095a22840aa846a824b0194608892110320f6c105812480cb3044288851300ca24848b990d50639019624689e9005e27c489989ef00ca27b431185f120da319a032cc11091a00bc4f880651342319c8b98155033a0cb4261898a80cb174489989ef0a223bd4608806513ae0b7443e8a4903fe24f42138c5f12b24c8c4c541ff805e27c403189e722660b744438c9726ca22145a08d2f091a27bc3668c110426144477a89e908f222f4475895903fe0e3424b84cf136a0e4465f8f7d2286148412985891c4e192a0ffd13313de30442888ef511d6256413a802f13e20b74444871910fa292443f8b79091a27a4578858b030a0d4c3dc898b18960cbc059811d03fd019601789f1091a27a416e887d110e292464b848b127a12ec89c838d15e206143dc898b00ca028c625448ba26627bc2888ef51822018c4f3802f13e2325468d84270a2e26d44ac84b7033a416c155446b850a35c4311444d85a239ba21ec631206d0aee2b3849d085209e2150c64313d50a760c79021217e3aac57884110e55093612687430cee024408f8e7e849b1d3420d8ea5049a0aea0f4c4b71d3902ee77a861f053a0c2c01789f10b060e842d1818503420a844ac80bb127a123434d888511122d0438c81e913de09d44338dc703aa262c19681ad058507a601789f10d3621f452481e9089902ee01789f10b06187c1d085a3034225640c2806313ce22f40b784270d4227bc43e88871112185c5248b6f192e1c644da89eb0b9a0dc42b8855521f6498c0d7833308a6200c05d429d8d220a746aa443b93e634744f7843b0d221a4c142898b087a1234225c06313ce24f40b7802f13e2262c19788bd0d3621f444388891492325c38c8c4b06ea1ebc1b880a3114202a413983110b4215bc28b8e74887b018c246843d12b2068450f8b3f0c1a168c1d08bb8887b00bc4f8832f089510ee01789f10d4227cc21e893d0ab6256443e8a4908761136667898a887700bc4f8843b059e271c65482a6887b34744f7806313ce22f40b7842712b20684155925101f601fc4c589ed065e0b74442887d110e22245448a4916de1c644278c4b01be035c3d78375035a029400c826903ea16f44f589b503761f246454427805e27c435088890e32221c64b88851a5e018c4f3816f005e27c445e91031bb60cb43f7856f0916376220bc1ad09ae23a2205c42b01350526376814887a30a1c1678351158e2e5414b82c486a717bc20385fb13de3bd4610424580c6279c01789f11b4622f416789eb06a6275c8458ac3035a0cb48908b4906e20dbc7bb842502ce05b4122850086a727ac03189e7005e27c46d188bd15ae0bc41a9832d058a0b0c05181ad093e122c5a4435386de3ddc7a082bd08363e341228b4885e3059c1ad837083d3018c37681492306145c0f442a3954610bc00f836b03b5055614291330642015c5ca82a32452319c805804902a90b5603189e700fe02647d4893c85333dfc1cb427d976a082c60842379d561c320b9c64d0dda194c37141658b7a157a0a3cd571821039e28b81d2813714e41ea8828810718c40a3406f80ae3e541068d8e80c700bc4f882f100c625cc03c89a101ce020c34d887d1492199403781651316026c49e84c1112643a47a29145065a2ad48f982b68137018c4b9802f13e20bc403c89a101ce020c04d869b10fe2e045bc806f019e2f7418588930dde27b42a390a513d212f414c416581ce0bc4031897300f22684332809281cf020c073898b005e27c404d806312e601bc1a98be71279056e23e8baa81cf27cc01789f105e21a6c43e8a4915f222145448083093219942b182af06760adc4f5816504e224a425e8143136a039c29a4063805e27c413e89590d3621f45248063131627ac0ad89f311162a7a0adc3d1005e27c404d827d12b20bc434d88890e322214697887f16f2158c19086ef181e056c4f44063805e27c413e869b110a2a24041806312420c8411b82d513d232944f5850f179e15ec0d181730cb90b564f5827d12b2018c490832113e60a1401789f105e21a6c4428d2f0c5e2fac16a87010096143c0884063805e27c413e895905e21a6c4428d2f16c2303c4f6806313d109f6041809b090201bc13e81a108163c041a9888124a1102e17889eb04fa303c4f981650af6036a13ec9e904fa0f464d086b913e61bbc0ee857884fb27ac0e6828d005e27c4178809b09020a1c19082dd10fe221443e888711122de46978a8914922dbc38c82e318ce) (ReplayFast.packedGroup 6 0x27ac7a889d681b720bc3698eaa817701044f986b5103201944b982dd11121c644438c9710fe2c0c017806313ce01e44d088bd1546271c45b86ff0cca036c1c88c11024a084c05d41258082206401789f100c601944b9807913420b7443f8b031546271c45b86ff0c0a304410586c718d23c840c280ff92b2039e13f823a81b70104031802f103222f44f3806512e60b7443f8b791606221457089f30d6a2a8c4e38079134222dc37f866511121c644438c970b1e162c0cb80bb08ae32047f18567079a24f44eb83ab0976039a05dc72b0bfe20bc0b68861067e0cf472e80548083018c4f3806512e601e44d080bb13de1bb41fe89d72196271c0b989ed008227a416e887d177629244428a8910fe2e045818b79117a0f044c58c250e4627aa05dc04113d201944b982dd110a34bc43f885716f200bc4f8806313ce01e445e860f01b62bbc2f8858d031e049405d813d028a0af423486f301fd051616e806313ce221469786f31c0904f616e8887192e018c75589e681ff1e643ff8201094e175a05dc02f13e201944b982dd110a34bc02089e901b617c4092887f16f216340c78aef0c1e215c03c813d017603fc31287990ffe080421885d6827b01044f4802f13e201944b982dd110a34bc06d85f12086049443f8b790b1a063c577860f10ae01e4233879b0f46080421886f30bad04963168eda81ff01044f4806512e60b7443f8b790c1e222438c88851a5e018c4f388bd028a02ec41786251c0a0af206dc04113d21b34032897305ba222438c8887192e2214544806313ce01e445e87410eda27ac06d87e5063220bc0b692d706ee176c33685a900b215b206dc9eb00c6279c032897305ba1b3403c876d13da221c64b88851a5e072421e8467026e059c1f1856b017701944b982dd10fa292403c89a10a2e050c0a28f95056e262a041c1951e4208bc148811f0fc90106366806512e601e44d080410ba205cc3a0876d13de27ac3058581005e27c403189e701762564041845d136a33dc2de839f138d020e16e8887192e2214544806313ce020c2b3857104de059c23384f51ed9020e16e8887192e2214697806313ce19d40418672817701944b982dd11121c644438c97110a2a24697887f1702018c4f388bd1bbe02ac18c82bd08b634ec0418dd8815709d496b8377027a05b42d080aa808301944b982dd11121c6443e8bbb110a2a2443f8b811606018c4f38079134222f44f689eb0176010406d8959229203fc4f790cb0dda34744e383fd0616275c1488a8306e60bc40c385a481ff01944b982dd110a2a248a4887f1702377c36688890e3234bc03189e700f2268445e91950c4e296413a898b1bb206b417f828906a211540f182cb027a0a5c83a40db93da27ac05d806512e60b7443f8b8100f2268407980db13dd03ce68e81e70b6e0c2c67340db93da27ac032897305ba22145448d2f10fe2c0c01789f100c6279c45e862714b2088c06d89c701e603fc2f9845b00d503fe7418e21103d03ce0d6806512e60b7443f8b8100f226840be81bb052a262c30182d31fed036e31382dd110a2a246458887192e34bc03189e7117a03f44da845d075e1e342b8404180ca25cc16e8885151234bc01789f100c6279c03c89a1117a01041928c2113de30440948627138e2e5411184e113162f8c7588cad094102ee032897305ba22145448d2f10fe215c01789f100c6279c03c88bd0bde2cfc30a811513de189c21e806b14b2088c22d82bd0f321ffc0c083f30bad019601789f1024a03cc4ac869d110a2d0403289ef04ea02ec4c580db0506319a06dc0f312b202ec4c5802f13e21a7443e8a49199e268205dc0f312b201944f78275005e27c434e88851682036c366812501fe27a40ff89a1017610ea0ffc2850642319c1e88185082e0752032c0db00ca018c37681dd0dee188a07fc0ff127a161c03189e7005e27c407989590d3a222438c80db024a109c6ed89a10616319c914805681ff00bc4f880db050a01944e3869d11121c6443e8bbb110a2a2443f8b03024a0b3c8e482a7030a0c2c1228c6881e7036c092802f13e201944e388bd01e60a148ea82cd1e0227ac0c282a713d20c8434c8af1072a2684311887f110a22240ee8b7915121bb44f78bdb03fe0cb41778333058a0b0c05181ad0b56060c07f84f483ff00bc4f8806313ce036c0798065138e049478089e90d32222438c887d17762214544887f16060a1416682a7061647540c28c69048a0b7c1b840f3805e27c403289c713161a7443f8b0303fe03cc24141ff81b6049401789f100c60194146832d065e0cdc19c88bf13420a1c1908c67030a06840ff8d5b0dda1bda0ffc9a10d9a1744024820d0eda2444212846681e700bc4f88065138e018c4f3898b0d3a222438c887d1492221457080db024a22f415b80a301e60c2c1908ef50d660dc41b7862321ca101c0af816f02da077449e86ed05b234dc07689ef136a00641398713072611741e988f11d2503ce01789f1131601944e3806313ce1a7443e8a49056e028c4448719110e325c5dd887f1606036c3668125117a07fc4d08623087607744f486ed1b460e4c4f789b505aa1a4c22582d9004634dc079815f098a0dc43d789d70fe62f7c108846685ab01944e380db0d9a262c0ff89a1087627a431181dd0dda27bc01789f100c6279c34e887d1492))) (q (q (ReplayFast.packedGroup 6 0x42e441739b1e1b746a141538c0a30840a981730c9a04d4195822b0b0a42820a9c6050dda05cc3268e3b0d963bd4371841521590546542820d07fe00fa0a2c58306fa168a099c1e103d63fda080c3e306aa161432c86250d36221454485a907560e2c87c85e102a20c1203ecb79037a06ec09181cf07660f9420d87e710161dec22f866f247e1f940fe8101072e021403e412381ca21b208ac5e7009a1792075c649012f0f94435406581d6286c4a58071022a28240918981027a21fc5c0813300fe025c117829516ee259c0c284ff1822019440c413381d6286c1b18132827b1a6c03841339296304427f8e6d06fe1a0440c4123822a282480a8071050e44e419084ff071a2bec34d81851551045680a811502330c84228411580e2260407783a31cd903ae000866501d503c627f86bb005d03be03f8097167e12542c18fac81d7142416040e9807a427a073cc7b137d038601e8040819b416c1dd900d159502f614f8d7080bf0bec1f1405b82da2342000c00100b61a5c35c805f00e102b64ae89410aaa26e203ac03d0d7e010202fc03d0082000435f805a80a724bc7b089568087159c2b5845d10390006021859501d22dfc0178001105a1bac5cf400181d203c405e805301d603a402f80ad000203840914001817a03a45bf800100a603ac017805f015a1a5c03a896f12e225d44be9045169a01c44b686eb090e1b2c63e8977019a189467182f501fd03364a6827524ee3b5c2a8884b0b1241ea03ac6370dd61b2c63e830b080e01d205ec0e916fe145c6cb8a470dd60904372407581d602f405686370dd6198403a89cb1086255203ac0eb005e198431b80bd015a033446089db13ea257491181b519462024043832d06720cdc6718899076601d40cf8312819b02b4066884312ae4e3c65182150f761f5c40d886f04e23094567841b0e261f9467540bd892202f495140cd801e0034392400181d20464078860b01d6014c53a8a350b0a04bc02f812916fe04f40be869508fa0c1c2ec80e7173a1094523851700920cb43428133022a17bc01780ad01c2033451380ef028a00040a98971129a02cc1364153978225544ab87d50fa503be51389db12ba216c5a681b512822a7c4dc84d90f7e03bc5a08019195d05160a2896f116225c44a681b504ea3b5c54f87d3113618cc3df8b79160602d40cf8b411b461a220a2cbc1115e25544ab870d16f21f4a070c9cd13ba25e40708a99128504f6074813d146a04a453a85d9060a0904073413d823203a42c28b7f0c6e1b8c52382f90b822e72091c0e901cd04660748144821f276c64189b881f3082c18083050d2247ec52a838101f103fe21184150bd103a607486eb116d03a627f8636818f0f8c7b4405f91fa010c02f813d16fe291431b405f96fe03fc02f81e501d6043c1448119038e03a409e82cb1d9a0b5c26e86a51aea031a074c10f16fe04640e3805f05121584012858501d21a541a78c41007e10fc1be83e882330d3408c40e985120b2c5bf8119021e017c2b0802501fe03ac1448fc502460c0c2ef815321a21a5411c837d077240046ba86a701d105f66ae860c827b2dfc0be802e80bf16140878b7f005e0a2434a805f027a05f61a8882c827b0a241658f6b038e28d41068ff080bf03fc075813d021e172c0f2838306fa05f40a982d70d5243b406383e700be34f20bec0ff027a03ac087834f028a0aa40634153821e2dfc14481231d9a08340e3414596fe00bc375882c827b014c087828917560e1c1be8c7481ff03fc021410f83ca03c207fc47d1471039e5bf863681771c4c1bb87af062e140203cc05b135901c60878a1c80cb0c8c031c20b01cd00be020881900ca25cc16e887f170200bc0318079134202ec4f480710dfe03fc56d4125830a307a038c041103201944b98079134202ec4f482dd10fe2e0403880ff861643441488185083e307a038c041103201944b98079134202ec4f480ff0416182c2c082dd10fe2c0c56d8c11138e01c42418825071a16dc2ce40ff80822064305858100ca25cc16e887f170200bc03185eb0bce0dec60f859d030a0a441858adb0cf61bfa05dc063005e27c4032897305ba21fc5c08041103201e44d088bd1e5a02ec37f80ff024a22dc4e34125831e004207fc02f0082018c37f806512e60b743c1887e81a72c1c2f585e702a6111447c40bb80ca25cc16e887f17023cb405d89b5160601e44d080d3080e368c86889c7182203fc092804100c6279c01789f1096e133c6cb8c95127904960328973005e27c423c81f881ff010440c806512e601e44d0820b0c0a06140ca80fe81a7199405d89b500c6279c01789f100ca25cc16e8887192e222438c804113e6036c35a887d177622f439582bd069600e479087ab101625640928145127a04f4069833f11160d9c20d814f17be275a0a2c16f085d034e03189e700ca25cc16e8887192e222438c804113e6036c45e82bd0cca26d409e8145089a034c20d4145808227cc16e887d15f2018c4f3852705421b5a09ec04113e60b7443e8af900c604f44c5814f13d6365c9a0413d85ba21f4524827113d504964ac85c30cca01944b982dd11121c6443e8a4910fe2e0403189e7052241dc0c2816f127a008c092836f04d209dc0fd8d4505a6262a092c06313ce05bc49e8167008227cc16e88851512222c19e814f0836) (ReplayFast.packedGroup 6 0xee15d8975087e054c4be803b12ee079c34d8887192e21f4524888515c234bc43f8b0312f222c407086bf12d6072402d8aa308ba1894318896f0562028c47a844b12d2145c2dc806d0cf20f62158c43f02a625f401d897703ce1a6c43e8bbb01c20aec4ba897903923f044b8887f16062a8c4b78479116222145708d2f110e325c02d86330c6211741e183af075611641e982b10a2e12b425d8d90856311745c9806d0cf2059c62485fd0059072622b80a30392189415841c981c21afc4b582bb12ea079c34d887d17762214544897911622d242d481ad039214643e08c4712d10ac64b680e10d7e25ac15d8975087e054c4be81e70d3621f45248885151225e445886310c660d0428b851f1a7214647ca844707d207244b4896f0b5e0ac40dd8be30cee13e21a0c96d01c21afc4b582bb12ea10fc0a9897d007625dc0f3869b11121c644438c9710fe2de44bc88b106820634234813b02822eda234c4f50fc60a64642418d8d3621f45dd8633110e325c5f18c6508ee3aac72f86670b4213d40c684fc868310fc0a9897d12f218cc31882bb12ea079c34d8887192e03844b883e912de2f8c23b8a970681115e4b680e10d7e25ac15d8975087e054c4be803b12ee079c34d8887192e21f45dd8885151221fc3bc85d112f21b347cf8971039216a423986250c620fa44b78be3089613841ca84770a2e13d41ea87650f46045c0f8444b81c2079c34d887d0d7e25ac52486e91f2a0cb415b89688393038435f896b12da112c1d582bb12ea10fc0a9897d007625dc4bc81e7116225c4042896f0aa62e7460886130841021634d8887192e22145448be308ee0ed420087f10fd202141f287e50391112e15d8975087e054c4be81e70d36221c64b852b01c1108628884b721a2074c55f827c88030ed43f587f109fa064c1f243e98aa614445ce90d11822184c13e43d98fca3122104c5532242304437486131b1e082464343af89662b2c2bb851712da310c49842bb81c240ec37787f9087d030e37680c3230500ee0708421007509067c6914682ef18ec454403b807625d407086ef0e7240ea082c59d0b4616f4412403b83ce25f44bc88b101c200ec4b686a1110a21f44438d2f15c22eec64b8fc112e2016c3128a810c1604142c085e70bca1ba41bd815125f9016e22e8dd90ce609bc0bb83af00da147c22387210ae2016c0b78eb11f3905de22e923f1bb20f4c1e68eb10a9d01b622e856f1bd2016a01dc1e70ac625f44bc88b101c2090400c803b07b2253413a817712e201b4350888510fa221c6978b411776325c0ec81db1f7e06cc2d38beb04420aea0bbc24103ce25f401d83d9004a253400c897902ee06d44b480c1077632ea1ecc01901c2112c0f380230b7a24c40b786a110fa221c5dd8b6f192e037405183d9192a145c59a43d98ac625c40368fbf26e215ba01dc241003203840f383d900761a84011888712622dbc64b816f01ba028c1f48b4b12e10fa60f38c950a2e43da120c0e103ce112c20086a1110e325c01d85bd04821314498816f0ae2113c1dd83e88483221c64b887d1776158c4b8806d1f7e16641d5896f07d2133c2278c17126100ee0f385630d42221c64b83c30b0e038401d806d0482133c54b8930848325c42b1806d03ce1a844438c9710fa2eec4b7824117c631942708eab147e033c228ce5f1b9900ee4be894d04ea079c35088890e32221c64b88851a5e038422588b10d9a131422b803b12620a7c22a82af220630cc23b87ef12d6078c7da8ff68803079c225840108a21a6c4428d2f08ae113c1dd83e688af25344be8d3b1bb217bc3128a810b022232228c0e103ce112c4b8869b10fa221c5dd8c971f7e0eac1f3844f18c910062b185bd0801112e0f3838d074e13844b7443f808225ea210c1532079103e338840f0ce5098625e8ebf084200fa10cd08b04c22b0a019c523043100c60198030819b12dc066443d89ce1452089c4e7022504462738110880b139c202443b89ce155a017c505005d10c6278802e8217042c017410d821a00ba213c4f3005d105e27f802e881b140c01744038a9a00ba1fdc53b005d0fce27d802e87a3152401743c1880600ba1dfc3fb005d0ee623f802e873f11ec01742ed84ca1c8a10cc62f0e5100c601882188007000c1764215842a328a0bfc4c519a50036006817e873734b40ff43978b221ff2066c0150199073e05a81ce87170a24474438388f217721bec5b70c3100f601e83d08017002c2504363801a1f42007c00f0f950d4e00687c2863b011418e4007801e001a049d01501250c8e2c283be86070b341cd4301851223e20f4c47503d10be65a8826c85eb2d14136426595e609b2020c03d0d76010212ec4f7005d0716060847d1616070c75f81c5196e0bbc12e82650d220e042f642ef81820b4c16342e98d6a08aa173c1ff05063a540fe42e58d7201e216fc0c1196d0006000876085bb000445342d7800221da16ac00124350b0600082c08057000401542c38002337a154c00123590a8600082e6853f0004174429780022592141c00113f909b600088c8848b000437f42418002137a115c0011429088e00082e4840300044cb41ff800228620fec001138107ee00084e283f300044f141eb8002274a0f3c00112fd0796000894883c300042e7419f8002283a0cbc0010b8d06060008a0682fb)) (q (ReplayFast.packedGroup 6 0x105c179809900961adc00b404b850e082c18e804b02210bce07384b501ce0d2428485130e1609146088417090e131c47382c3026e4e7434e887d110e22245248b6f192e1c6435b91a51386252c4cc8a11135e325464082710a360bcc233434981ce11e42c2871b00fe142420b84870d3a221c64b8a2707921adc686856a82bb142420b843b1822144c3858245058605ec246847f01920d74089815c858716143278d8521420ffc3ae40e7891a11e46088509090e134489982c3013223b41938355227212ec1c6837f06f20d2484684ab050e145c34d887f10fa221c5bc8a49192e039c65f863486ab134489982c30132304419388ed0a12144c20b84870d4221f44438a49192e289c1aa86351ff2320c1ef4355863a0d548b942c3891a13448998509090e0a343508887192e0b0c1c28285013e0aac0c28c6907b725044dc89f51a3628121c2c2c3099501ae1ee806a8587121c24684d1226614243508885151211e4608828d00fe124c1618385013e4c8c03586a1110e2dbc4428d2f07b635f449b845d128d0f6e64a8b2b18a10e1626882c30926121c24691330a121a844438c9710fa29244428a89004e30440fa835f0756065c1c291a90c6a0f7c39d8c8b078b117464089428587121c24684d12266142435088851512304420b828d0086027c991806b0d760f12021c487226614243508887192e21f45248027082e07d4107883f0086146425c41f5a26612342898c11082e0a1c6ca83db0586065c0e581f5044e13663808cf906ab0d5408844d1882e133635b8ef28997188c263c48d0a220b5460843c98d3a221c5b791a5192e147428f851b1ac2252c4cc8a1102de320406c80df014a0f241408af4833b067415542d5850e46cc0cec19d05a9130e28c851d13c90f164de8ead142501ae1a489f9136e27ec4fb8c8b078a01aa107c20f1355121e243822b096b0a146b8422b81e208aa252c6b700e1121e284848703a61c2c1418245094a026460884790d8612d42678440896b03840ff81fd094e07e4254cb4d033d129e89c84bb06f60de490587cc894b121c0e9870b048a0384141848d0402079460884790d8e1b0c60281f9094a03346b844a5840207940ff848b00f20cbc0b781fd004e346c41d871921b60dd414b8269033a2394250c197167207d2245c5850969121e899846a88ff1c2c3638c11050e182416183db05a911ee2a98d95173a363c869446b877a01c2193c32711d5116631888a888af147c2334139866e04e216dc8890e3220bc16d444b977614643e0443f81c20d24350887f16f2039c21f80ac81cf26e4073858a869327e41a489f4887f10fc5058aef140110fe350888515c2221c5b791a5192e34bc02d86270e750e160ce9141004e0d7c1c2908d05360952213c1eb18d2272a20fc3c1151905462f381510bc9106610686590bcd102665685ab0b5206f43e44403877a26021f0c0b5016600aa1ecc6bf00f10f4625787e4877b1adc20b431f88fa07e20ecc2cf063d006e00d81d8876f0e9c0ff819f19ee168c14b818518190d5e3ba87ac82b31aec115400180023472085c5b702b2042c2c1859d083e0df20acc5b702b209721a0c39f21090b86365840d21a10b1e2c183a30b39097e017825e8233046419082a7054a4c4412b42bb8b0611e434a41f388fa37c40f98a6c85631bb48c182e119f909e62138c4e83a708ac02081d284bf103402342578e02142c18d423d864233e45ab9311054e0aac16692288473100c1e8803e83bf0ba403841d38d6a01c20abc371028305b40b385008083010411540ed859e0a1443f887d16062eec242849f00fe028c8e482c701da077c0e340a78462038204fc09f0bde00ec14280e1068213941ee80ad057614640e98239110a21f4443815715122eec5b78c97059a3e7c8d2823d0be217f42fd83b707b2282c4a2814117be029a11ecfbf1f3e14645018a01128217d42f983b311dd08e6350834083a717bc27283dd06820a14167869902af038443e8bbb1f3e028c12b82c4815b369c070409f818600ec04f8357029602b412f8cf90c4502b62f7814b0682139410c835721fa00940be823d050a1ba428b80ad0596028c25282390952106434a80e70d4221fc442888716f22c0c5448b6f192e46941eb815707c205dc1bf8497182201fc1098279149d02b628b8219035a0d043508885110e2a2464b88d707b215ac2ea409f818600ec6c784990bde03840a583bd0c4a197c21284490812139415884751a62074c25980a31822039c1a08285064e027c24986a1055621fc4428887030a2de45a08a8916de325c56085a9087e02b44fa443f87b2163c1e283c70ae2037449f42b185620d0434c887f110e22245bc8b03192e1c645d6815707862f841ec9067087e284c4a389fb0bee15c45f1808b089910fe2f88a0b13f2021457b41578562039c3318aa30dfa055a204c3410182422c6f98ab9035a0ac40738699163e22145028a031e5228021decd8f02960ef204fc2cd050a49441538329033a304404f43d99f0e17c41e9c94702de27ea1decf950c450ede2f889f9128a440c4b043af877a12ca1a0c22b03fe17c40c042bb93be17c44ed42b198f227420f3c429076e1fac3f887a30eaa02dc03d84eb0d7610241fa41d188ba19e446c862b18b907262fa85f302da1e3416881d080db0edc048874b0fe1) (ReplayFast.packedGroup 6 0xd8434e8887192e21f45dd8a49110a2a2443f8b8101c23e7c05186bb15ce03d45008a0301ee263c1448351059628ec16281c705a6235a07bc8b7093a2b3c3e087030b560cb431286c30d8e09f207ac063002a142434e887f17022b9c086803b02d607d41b080e110fa2eec7cf80a3093a0f0c24080f701ea0a241a882cb14760b140d681c7039a0b4c0bd8b4903f71a7443e8bbb11121c644438c9710fe2de4234835b02ce2eda0bdc69d11121c644438c9716de21f45dd887f16f2250c066860f02de3eec37c8bdf0e26134c0048377048e2bc207ac0f700c60054284869d10fe043443e8bbb01c207d401d816b06c2221c64b80f5002a1a7443e8bbb00c60384567887f17022b9c35d8f9f110e325c524888515121de45bc83c305d600ec3668481019a183c0bd801319b6063c23785fb0fca0d643ff84af00f607c207ac8b7093a0eac7cf80a3248e133c3618df719b6304436380f512bd03de03180150a121a7443f8b8115ce038435d810d02d607d41b0887d17763e7c0518887192e29244428a8916f20f0c2408a0b02f603dc144835105960b140d68b490c4a11a47ca8fbb00c2251416981c6821b142400a869d10fa2eec03180e103ea12741d5803b02d60d847cf80a3110e325c43f8b810786432c4638a050d763cb450988b7141a2b3c0868947099e1b0c6fb8cdb18221b1c4b180f5830a2d2c2b3820b0046057c22788e501ea07bc1f641f58a121a744448719110a2a240b580632196038428b849106c2146428f851b0d76277c4ee81f501ca4b5c4c4830b05123e5402483e283eb1a744428a890786111c3f683b50b5218942c2819d980230420c8c8890e32221c64b87e50bf6094c417816d06323e0c79d417d86321f920b5c06321960384284816b03fa0a0c0fc84a903fd05ae0b5850900c6432c0708a2702fa26e45c38a0482fb05ac00a850900c6432c34d887f17022b9c0708a270d7605f44d98b8713c105f634d887f110e325c43e8bbb149222145448b79219603842408fbf1f3e028c8af8b87137a26ec0bd898505120d441658a3b058a06b40e385ab05a611a47dd893682f730940598469024505ae00a850900c6432c34d887f17022b9c0708a27110e325c4428ae11a5e2de401d84910a32147c08789b31e5a11742b8816d13ba016c27a82d102bb17ec631414d959e0f4423740cd82da2d2a031c46d08f2033400a83bd00c612dc03280cf0a260e0a031c0150a120ef4504813d10fa2eec43f8b81058219944ff88cb130203341e189e5082e130c35d8a17116e18145088acf1e5a04344a584cf19b637dc60886c7030a018c4b3410d910e325c0b7906502d611342b740cd88da033400a8509082e0ef44c0806501e2285c47a810c8227145c28f84b3075616a423980ea821b01c44ff89c302de1a744438c97008621f4524887f1702282446589991e5a284413890650ad6033c28f846705a202241e440e784960b72066c509082e0ef403889ff1386279434e887d17761f7a064c58507f21792062c41f021a193a05ec6bf10a9027e1bd837f0bd5026680a8622802b438400a404b93fe0cd44d1404388a6146c2b740158086005404c84cf08f21102012c4710826195c2f44019928e124464a4015802a12d400a8509091a11e42888c11082e010c243801905aa0674066839d02ba125c00986a110fa29245dd883f0d7e24d47b0899e803300542848c11082e010c243807f0b0a0064012804b019a4232025c6a1110e2dbc35f823e804b0a1c02483e31801006600a870b0926125403f84170a12010c243824502ba0eec01280190cfe0faa012c69b110e2dbc51386b71766252a00ac043090e1344070848d004a0264267801520fe061423c8497071a2bc45f0402589a21234899804b004a0a1415382cd05560614146809f090e1a844428d2f18d20322025c02509a21424246913301c2010c2438c110a22131c0ce839d017a118c1d580cd0d42221443e8a8914922eec41f820f009620e205ec0c501c1012e7df8c8b13bd0096268848d2266010c6088511092a124c01280bd019a11ec31140258a1244cc991802500950326502895d0de22faa062c405088611149bf40bd89a21424243814d00fe0384350888716de289c35d894525ba277a039c32d19f2239a02ec9ff1296130c64a404b82fa3a32021c4870a12105c60880e70c26012c8998043013223b419384a70d4221f44438a49192e0174143807280bb121c02591330a12039c60886130086129c3508887192e21f45248099064e23b420b805d00e70f7c31a8ff919060eb202ecc110086012c07380990a26105c02481110639010e07384b500861424243848d009644cc350888716de469464b887d149222145708b411a5e144c0bd802701ce3044309870b08f2105c263819d0d22044c05e8073032e031402e81cb01923b941508635055a06141148ac10bce189402d83de819321f452482270bd6179c1bd805f092e028c00982b71b3a0324625899a8193221c64b887d1492312c68d89aa818b1a4406283e325a6445a039c1910146017c8508073045212841d640bd83f6032424b805f1449010e243848d009644cc28486a110fa29244428a891a5e009c0738c110c2611e424985850e3607d4021908d017a0d7c14d83ab070217940cb862504aa0e6c1d685a904a1012e60880e70a26)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3428480030026010c1d380530032182c2c08c1f19ee04140c285e70d3618941f1887f110a222409b8b811a5e2d0438c8ae51816269c4d189ab12a209d45f58dd903aa11540d981b503c623da029cd1d0c2a304411a88dc8087004c00a801b0076000c00c804300a6019403a85810d3621fc5c08ae5110e325c4428ae11a5e182c07089a71336016c31281d70a2e2e1a032c69b10fa2eec07086bf14fe269a029c0190036054c00980e88033188c009c015003600ec284800300ca0e9c0408089183e0f8c0c280130d26423c0244013a196182c2c08cf7074e307c0c2803b0d3622145a081050c4202241f186db0832071c04e809f10fa2eec697887f1702189446d85d101c2161c5d58c1102ea0e041098ae7052a0c64210807f1d3a133c009801900a637645f5845b11e1027e4fd895b1cf63c4204ec289229e0b2a040c09f0006006c865806501fa005407085871822144c109809d0d3a22145448231014a277c81a808115d9029634e8887192e21f45dd88851a5e14640669365159e159c6d3845b0d7623144b08ac511e218cc5f5409d807607a4077809c813f000c00d90cb00ca03f428489fb13ee225c4ad8f4b131a020614482ba80cb000c00a801b00ca0202044c5810339020623c801b01c21ccc284801b00861a74608821321962214697887d1776221c64b808114922b840708089014a027c593805b170e189431385171f2a1ba44c9873b065a12ec68840a58d3a221c64b887d1492221469780e111862834505845d170e346c29585710a2e147c4a181c9097637c489b84ad13220da46854089811222ec4ee89e113be17cc129805a813f432c056408993ba27840aa89de8103038428c8fc11d790196865806303c2228a031cc1107464c4a021c50906c2006e2368003003618541a1841700c6006c33280030112027c23a869b110a21f44438a8914922dbc64b83bd1196270c508806502de010c0788a170b021c444cc82710102029419c80a9056d029602a88690811020604080a501b1027e34e887d177635bc35b89c31f822792044c4170a12289a031c0150805006e2848003048a375431086228007018c070801b00060f6203dc3311d89000e00d806301c2000c56e402589fa12bc0558a948007018c07086bf002a142403180e10076006c01286230ba2054c34d887f16f22eb451388890e32221c64b8b6f10fa2eec4428a8915c234bc3bc8b810d9a12044d389ab0c1e009c4cd8089133e01ec28c80cd159e07ec002818f03263814189858d001205ac001872d1cce19b417f4089896e08241dd86590f9901ee240899f011214647cf80cd1f822b3c03d846f0fca17ec3ff835903e1009e02d8633004d02264cf85191f3e03347e0814c804b006c00a8e510049009e22e815d08b205aa012c623003711e403180250112018c012809f116e006c361802706f212ec2558abf144901ae0728a8b04e1009e25d88b70d86223c60886c706462e7407c401b80c6432c04f819700d6142414181ff03fa005401d802703ca23d4111801b0f7a211200dc2010302067c07a85ef1a3620cc3c8810d052e06d413a801a821b095485e81ab03ee072c9a8826304f903d666c858d189a0a5a04fc06b0082018a035c063004a01ac044c4b7011222dc1f486d919a5022628890d10aa6432c0708c11080a11ec1ce83bb08c501ae03580632196142434d887f16f22eb44438c97110a2b84697802501c226e44fa8a01140a016c378809f07b501ae00a8509004a018c865803b01c2022404f806b0e65027e25d88b70d86304428986c7041603e404f8323173901ae34d887f16f22eb44438c97110a2a245708d2f00d6369c307815d08ba08c402d84590c6605aa044c06301c2022447a80f48113018c86580150a121a6c43f8b79175a222438c8887192e221454480250076038408685d1022626dc4df8985126e26ec307816f20ca039407b851f0a3602ec18c808909d20482089c69b10fe2de45d68887192e03843668113144e051c68d8932828f117434d887f16f2183c4438c97110a2a240a3845901ca05740b5c1410ae1051e34d8887192e0f12089c69b110e325c5b7887d14922214544887f17022de44fd899507a6251c50682710086419485f856b0a3e16b4089410d80c6038407ac733002a018c01d850921961a6c43f8b8101c22de45d68f2d087e222438c8887192e22145708d2f16ca0e446d38a2701ea145c28f851b0462016c31286270dd20cb44178633158903d61eb85f103a1009628480f505ae018c86581ff03f20a0c0c0816b002a00ec070819f0082009440d8831093e028c086820105120d4451d82cb058a071c1698a9703c9043640d849d159e127c42588310f7622dc13683c309021f4c61282710166073c19681390246063c3f186250d860a641a2827c804b1424031816b01ea07e40208181033e0b5c01281470401009600a803b219607fc5bc860f0a120a0c070826d004a3efc68f8bbf0c6620cc07b4025802a00ec86588b705060eac65081e5099e1b0c6fb8cdb052e304428985110d8e0614011820b004a23941f683e703de125478340f580c6432c00a803b01c2142434e887f10fa221c5bc8a49192e07d41b080f513b6278430790c513ba04344c4814785120d440a3410d917609c407bc56b0ace14ac22d814081eb142400a806303ea) (ReplayFast.packedGroup 6 0x282c54485ab00622bdc5c08b0316ca01a44bd8e0f163e1cd43f580ab067e0cf436985a1119902ae5d183b480d3004c122828700862494211804717c601fc7ec40538002454a019c0130582462c43f8b79175a221c64b8b65159a1ad44ef8a031416148c755803280870c84365401b85c200bc59f40138156010c034801300a628249c589810002275446585d10cca1a7c43f8b031702006c4d78e111e5a1f54078872a814b3cb4395409f86b6078c12780e680d301a400940898002495203ec65b0579014e37d8adb14fa2f3a00dd015002702ac00983f317a2005a009c01300fa027c00d860b0b0202b40688d7500a6031c03ac47d0e21014e090860b097a014c5e7850f08fa03e2029c58121a20e940b4401b80fa004c00d84cd0681006e009809f0036285c508828b15ee0eac35d84bd0149006e8c5809f002612f48b1869b10fa2be45248bc9242d00662de8f0103424e6409886c5167e04fa009c0ab015e01f404f83c30ac6000400d88cb13aa286c4f2869d10fe221443e8889170234bc5dd8719002626bc00c8a1107e62b3c06a896704ea01d4069805317d6376420780891eee117c198861081ab16042de8303028d01d6319869d10fa2eec56788890e3222145a08d2f10fe2c0c13a80d300a6106c3b8880501be00dc187807506ee08840b881db1e2203542d38f5681bf0af406f80f11a75006631180138002006c4ea89e50d3a21f45dd88851a5e21fc5c08b03143601f42c3809f0786158c1f980190ba2004c50880d113022b3c312812112ce09d45f58dd9081e117c40387a51bbe1802090c5bd0dc1037e7a18606815f02ac03e809f015e037c090869d10fa29247fd85bd1ad1051e5b58deb130104865e880df80fa02bc2c0860b0ba2161c04f83c30ac600041f980ad003628444ea8a1b13ca26644c0869b10fe221443e8b03170234bc5248bbb1c1e08441388acf0836201442e80d10c4a1e54078860108be48fa068c581062902be05780198032285a057c00122c61a6c43e8af9149213b42cf82f50a621ad43698703132501f603e80aa814b0e7c1fd84aa80fb01f40528bd100fb027c021807d00021a6c4428a890242006c4ea8a11015e03442d483ab028e260420e847d038503465088a0913aa232c34d888716de22145a08d2f10fe2e045818b790786158c3188633028e26043078e0f010203444b38b171c0202341c440d1839a07144a58163011a037c6d18008815f006c5048a11008601f400089d51196027c34d887d149222145448d2f10fe2e045bc81210786158c4cc80e5029a0b746608cad0062259c0aa89811c1e0574044808104d204dc19c82b701a2028c057853f001e1c3401f858f0bde08340c2823b179d057634d8885151232b4697887f17022c0c3fa85fb00163c920aac00113aa2c0c171821c829b006c504809f008601f4000869b110a2a240908a11133203944ea88cb11121c6443e8a491a5e21fc5c08b790786158c318814d01020ce412d86b3149a0adc1ba821b037602bc334800f0b15053600089d5097a383c4c0832103ba11f45e78575095a082c0f98ed50e01051e00a834f069a0982090c01b1435044e1ba906106e10436214842b091d01f600d807d0149034e188837702362f8a040c41b01fa00dc040409d861a085203ec2eb003601c40008a09143627944ea869911121c6443e8bbb110a2a24697887f16062de446580430ba2027c1e18563013a01f450882dd15ae00c4086896704ea06cc04480d30225043603889e513aa1a644428d2f10fe2de4018887d17762a2456b899905d6222438c8b811606232c1e18563039a04344c08121022641a474182d1057a1e1c3a081bf0a5e3eec7e88c91129601fc05184d505a624b2090c26f1f1a0c64044411383c63d0407e407d8002027c021801b1436282404e807113ca275434c887d177629244428a891a5e21fc5818b7911960f0c2b18a1105ba16a40728cad15ae1f0401890690422058429b8e8300f90276175807113ca275434c88890e3221f45dd88851a5e21fc58188cb0ba20f0c2b18e4f013a26645088633022626041f9810d1b46259c13a80530836078c7a08080822718cc03889e513aa1a6443e8bbb1c9e222438c887f16062de4465860f1d0641a407e82bd0e8214bc0298c910cd202c4386410d86420b8c928405386b6014c1ba409d94922c0c03888cb0ac6284431990690422106c0408e831e822604196828701390226207808881fb119c20d82d10fca315207ac33d04de4b5c08e840f0d4503c6208848281071a6c43f8b8116f2106c0418789204205f47c740ef861221fa074c001065a4a3400ac2870029034e1ad8f408103201404040ad850e0c8413d80d2813f027c055c01b00e1027e000801b13aa027c27040a5935e1afc1f9409f8086027c2c0860b071a16740f09313179d027e00d8001040613844ea409d9aae2f3a04bc41b0e261f9433840898c0e19ca040c7e500eb117c389867480cb14cc05a8c9080c7025c32340538a5e04ec64840438032285c00dc6b707e5006635d83f2802b2b0c11e4013979e1214001c1a30dcd000600c80e10026000c00a8001003601043058581074e04142f383e31baa33dc32c81c70db618941db8201013a0f6200dc0030036006400980010c160b1c03181e08037004c115401988d6004e00a801b0076)) (q (ReplayFast.packedGroup 6 0x1af443f8b791422315c28b88851512232c33280151296022c4b38dab229202544f2839f015626643588d78812b221c64b887d177614941b983e50282202c2174015851a21fc5bc89d51412284462b88890e3222145448b03119605bc5b48015015e1a8c16889e50482141c78d408b850e0c8416c9199054a0254206812c802b0bac146839f093221fc5bc89d51412315c28b88890e32221c5b78b03119605bc0678015015a0d3c1a6808b007e122406c820301460eba067ca09142205bc057887f16f2315c4448719110a2a2444388cb1332469c06780b105a2073473880591af102be444871910fe2de405740cf82de325c5b7808b0ae2035c20540b18d460d2c89240ad851a0bac00a832d015902be2fc9072810721fc5818da3110e325c4428b411d0608bc0ca803905fa0234591880b0e420a8a019c16f11aa3c6a018c6b70d32456c0008013006234545668887192e3aac43f8b8116062de4006866500661ad4462808320d202bc4bd8aa31e5a26f43958cd91ada2fc40a78944815f004c00080311a2a003433280330c462b3435a8a0b20d2020c1cf88c5110e325c75586b911121c644428a89051a03a400a834d047202ac7c380ad8d5a1a8c1b84083802621f457c8031000200343328d15159a1ad45059341118a221c64b8eab177621fc5c08b0316f2277c9b483731b46020c4bd8f2d0e562b14058823681070004009800d0cca00c4019887f10fa2be44438c97159a345431186b514164d045dd936913be2c0c6d180a31d560a2435c88890e32221454480830dae16ac19681ad047a0b3c1644083851a282c3688373118a1ab456286a305e100ce68a869910fe21f4443888916062be45248c970e32188c1fb86b51d562314501928d1326282c6d186d70d5a0d1c3218e71069600ca018c6b722b6000401680311a2a1a744448719110e325c43f85230d9e1ad4462897b01b6282a018d15b005a149c29480010026145c041839f1a2a00343328031015a1b4c14686b5118a282c34c8af7110a221c44483ab15122dbc38c84b301561ae405189451f0e41a406c86ad06e2022c35140ad801a19942c9915b0d3221fc43e88891606292438c86b5118a264c50586ad20aa09c46d1809780aa00ce0a087ab022500c614685290a4e145c31c8dbd0daa025c0188a0b0c8a1a644428a89006602ae84580c1035a288a019c69911121c643568887192e21fc58183e5101625147c3906506e210bc0198ac4812f1b5429485270a46025c4c98a0b0d3a191443e888914921c6405580cf049a2f8a055c69d11121c6435685270a520f94405805510c2221c64b89451f0e419421785ff1539025e36a85290a4e00c6320863f0d3a21fc443888916f22c0c64b8719006101f662b807c810722ac0164031900a315c01882bd02d60504230837100670e4c5be40318bf2087c2c6402d80263b72006c01305821adc00682a90066004c12280f8801b004c1228033001a2c1456d813505821adc00d832b046a10e2006c0330ba2004c12282c1000203c434d887f110a21f45b28b79160634bc57c8bad1dba0484055802d006228044bb8e8301061b5c4669341067e025c22a84670b421c4c00683171645020e34d887f16062e0474188890e32221469785270a521b4c7bc808304de227420788f08107020c7588482812f116c79d408394ce1c4c91f8317097d00c60008013058200cc2e880f11dba091409080ab005a1a6c43f8b79175a221c64b887d15f222146978b651c0a035424c80970d3622146978e0510fe2de45d688890e32221c64b85270a52037c29485270d3622146978e050d7221fc5bc8bad11121c644438c97151225e45a48b9b006203d41f2816b0fe211741da402d8d6e1a6c43f8b79175a222438c888716de21f457c8885151234bc5b289cb139a25bc05780ad1c0a183c5a48b9b073e261c1d5802d26821b5c19f80d3010500b628b85270a5212cc05180c1127205bc61b80dd0e2621cc01640ab9dba1a6c43f8b79175a222438c8887192e21f457c8b8113a22814506897d169202ac24c80db1d564d0436b829d20d20cec85f834b0e561e2c098cf21037d036e57b8b8116062de429390691546036c85f82d10fd60ed2055c9d10d3621f457c8885151212444f093411ea202aa090c013058200cc12281210c5e1adc35c80f9134d048600982c10066091435b86b9135603e6017840d21a23562055c69b110e325c43e8bbb10fe2e045818b79092227845f48eab1b4642fc22680aa81e300cc009824503b9039e30585e70bca20941bd8c1e812f1b5c4668eab067e0cf422a809681ab00cc009824505821a6435b8b65018e035434c88851a5e381443f8b031666221c64b80e70dae3aac19f833d012d039e34c88851a5e381443f8b031666222438c8887192e14a469c80df81b61b4c38993b481ab149c069c4551199034617c88b0818f00bc2068ef51ab102be45c89c50d32148c7f2887f110a221c4448b650dae2de46978c970e3223340ee833d1c0a11544b784670c1e036c16840ad91720cec0d4869d174614a4442888903ba34bc38c896f1c0a20bc05d87130ae502ae0a0856e8067004c160803305d101a67558e81057900ce01980130582091435b801b0c4500ce34c862300260b04314887f16f22eb48c5803309323b7443e8af900a61ad450188851a5e) (ReplayFast.packedGroup 6 0x2e0464b87191d06022c36890691e5a2d24168872b053a0142045c5230daa036a044c07d066a267419a807d134e1a644428a89067e0cf404586d10b52020e34c8887192e3aac9448055805e10348cb8096805b0034001801500fa17443328083005a022435c869911121c6443f89a512d622d4356882f20d20152044c089010600b40068003002a004c03e869d0d72025204bc41b04ca41a415e409591121c644438c9710fa2be414689a5116a1ab4834808b26821b5c75586430d46055a045c28524a60e7c5374089801a000c00a807d2419020e0068003002a022403ec605018a103414490d1060e019e105801b805e011a00ac0030ba2003433280130002006c46589d513fe28244cc869d10fe21f44448b0314921c64508801511ce26bc356882b24c606ec031809d0067368c019406382da0c441b8403386a61cac63440158d3a21fc5c08b0316f2232c2e882eb002a260474190bf0e7e41a41a5401b8002006c01988e724aa1a74444871910fa292406886b9130626944b589a7056a1ab40dd801080670004009801b0d3a221c64b887f17022c0c5bc80d100061744006866507ee00cc36886d325060cf419d857f130e263c74190bf09de2d24168872b204201463c381308067004c1fb8003001a006c34e88890e3221fc58180d10ba2199403180510066263c4b48da30d5a3a0c02ac72b0fa900ce001800d0c0a1a74444871910fa2eec5248af90ba219940198a9f056e09c403385270a520f5402a87530f56044c0b7807c80a31a74444871910fa2eec5248af910fe2e0458180d1140226444bc8da300660ad415b8e831ef20b44395874f0f0e21947908be501061b5c1a38051012a0702041c52900fb3a945f1406380260fdc001800d0c0a0314000869d10fa2be403180678dae0196312841e80c7145c29189c5073e014e1e0825c80370034001801511ce0004009866524aa0a3476e86b91306269445a89a70d3a39c443e88871112293457c8c970e3206f483486ad00361b5c7558643028202c200dc5270a52025a00ac605018a0c84380802f081a4aa2001c1df0006363435d80038c46006c00a834105d6006c009800313f200044e78a17118a003400a89df0a46282c029897b0d3a123c43f887d110e0ecc1d88b8115f2325c4de934126ca01f423389610f36377c10287370b65014e2068c9503b2251200dc6230006004c0068665142e27e494689930d3a21f457c8a49177600cc4ef80151416006c73889608067148c03286d7091e393c6a7806700c5000e00a801300661ad4001834100a6022c8d04053802a00cc04180038c461ad402980331422279400989ff1196003400a800313021a7443f888510fa221c5818b8115122eec64b8e8306e6026c5f489c300fa259c8a4936508ce377c1688f7f09c101f62da861500fa44b42ac8a8f08ca1a1c13f825e81371a7443e8bbb06e621fc5c08b031d06221454488cb0a2e149403e89672292119c22387211bbe0b442d984e117ce0e3c0d78187003e2c92001c02f081a2f8c00180468117003400a86150b6e022c348859d074200bc1be408b873e313c00a4083873e42aa019c053002a003400986b513fe00cc4c080830c46126450889990d3a21f45248271110a2a24465808b0036259c38a8e7119820ce431d84470b661d4464a8095800a02e200dc01b073e1854085823908621b1c285802f081a1a441be408b9422266428b807d12ce1c546608143086e026a041ca110d3a21f45248bbb110a2a2430a89e50c46020c5f489c30b6a0ee4627869119a9020e50889990a2e01f44b381b523d61c5203ec6150772042a019c69d10fe2c0c00a8623050e00bc2068279090a011c03f831c80631f14230401583be1a640188a170d760052011c16d023e10bc1bb8371100a090c20d4015910e325c43f8b79000200c44ea801313fe282450b88cb001a199400a8eab006626045088c570cb60d2c16887ab00fa188c041896717ca252c01189990512053c17789c3035a2fbc2e982dc8047259c4448719110a2a2433291a704ee309c233863b02ee2bdc65689c30756170c26280230016085c1f5407d93aa21fc5bc88cb110e325c755807d0e9a315c32d887d177622145448b81160619944f28c9117d20dcc4e1844d0ade059c0b7814101060bb44a5863d12ce266405b80231692170c1698fab16cd00ce00a8885151221fc5818b79000200c44ea801313fe282450b88cb001a199431186bd1b461e9c508803313ca02540b7894b011602ac4b389991b564524660863b028100ce5048a1110fe2c0c6d1828d110e325c75588890e3221f45dd888515122de446583730066252c04589671b56452415e86a305e2106a019c87d177628441b98a0910fe2c0c6d18887192e3aac44487191196327c04f803281570e7c055821904710256175887f16f227545048c57051a221c64b8eab11121c644428a89119615bc05780ad016211342be8998802b222438c8885151221fc5818b79000200c44ea801313fe282450b88cb001a19945088c570c461af400a90191d06196c03e834b01061eac4b3905313862fc44a5809513ca053c4cc91a704ee309c20d863b08662bda04ac87f16f22c0c741807d0ec6196c62b82fd110a2a244448525012a041c31e84731692126c0dc8f7509f1005600989ff001a00044ea8a090f4e))) (q (q (ReplayFast.packedGroup 6 0x319c5a08185034208c435d8a1313263c3c4b04017800603840008cca8027005c009814b0036008c00180e10026005c0068699002a28ec35f887f160612144438c9710fa2eec4cf85191696099c0af80ed1269008e000800301c2005c00a854a802f000c070801715ba005c006800300260a3400080230006038429e800301c2054c513869910fe2c0c4438c9708ee12145998da310fa29244428a890ef22c7c2e886cd005a12641b2852b0e7a0394042846707aa16a401486bf0eca1e8c312832d022e1ba428b81f0805b1a644438c9708ee21fc5818b3310fa2eec4428a89005a0d9435f899f0a323e7c059818d024500b65818485163e0d9429582491ec23efc7cf80cd016601b2011c54b01c1005e00680030026054c14680e100020c84143804907c6005c46089f5140a272c4c7869910fe221443e888711122f8c5818a8914922eec64b871908ee14ac0118499046605cc3748a01065a19dc01484011a36093420440298cee0a042d7402389062f8c08789db078614647b080cd09de114200bc013002e11f42454017802e0034001801302a60384146801b0d3221fc442887d110e2de45818a891776325c6d18b33090a11dc03f8c67030a008c4ca84a3131226442958eab1cbe2f6c3964023890a2ccc6d18bbb163e1634011802913c214ac2fe808504a62bda014cbbb0a323d847df8c65019a2b5c72f844b01222d243a486670061008e58f8a0d13ba14ac2fe85191f7e07b4034401b801a0d8400140178006004c0068001130e005c00680011392000c009815313a21a644438c9701c214ac444871910fa29244428a891a5e21fc5bc88b906420a1c02483e3051a08cc0b986e9065a273407286ad01ee1fec28f841b0ef6006c2fd87e502d619b408e401b884e049c0cc401782a61a644438c9710fa2eec4428a89130e27444e488b901c2271428c87cf197e3e7c05989cd03f6048a009c0130c460056142800300020c841a8803d0479004e00180130dda188c190828700862ddc8eb812904ad004e00180e117c2003400180e10002369c34c887f110e22245bc8b03192e1c6451386230d760c8414389cf132611dc6d18be300fe14ac633818504ae31a45ed85ef008604a45dc8045034e46644a28f8716d21ebc562400d80061bbc1b6800327161bbc492862309ca03841908bcf045a1362001c015094a005c0098023001a000c30280010d3a21fc581801b13aa120c1c680290b02167460f85b7104a468463a859702560c02014c69d10fe2c0c4ea898109062f8c74188cb170217443328a091b461c3c0528c68802f005425280150002006c4ea801313fe008c142800d0006181434e887f10fa2c0c5dd8483071a005c2c0859d0b6a28444e18fc102b6279200bc0150036005c0008013003600544ea89ff0d3a21fc5818a091b46222438c8be300fe232c011828506420a9c167805d129605bc5b480ac8047005425280290006008c2c0800d0002006c4ea89810d3a21fc5818b8109060e3460f83a9030a16dc14880e7061600d2014c015094a00340018023169e00542e886650026000400d89d513fe26644b3869d10fe22144438b0316822a2464b848308ee0e3460f83a9030a28442da81b513862c940ea83c7079609ac2d8804b0acd008e00a800d0006000401486bf004500a625285d10cca1adc46589d514122604077813c804700542528015178a0054001801300020c841438023003627544ff8c9517c6252c03f8c67233248a41838a2f025203fc21e4023801a000c1438321002a174433280130002006c46589d513fe282428d851f0d3a13845f18b1f110e22241ca807f192e1c6463382a700460614634872b0d5a419c039816f24520b644a5401b8d6e0056001800d00260054016807d003600bc014803300f100be03e802e806700040068003002a00b403e801b0026011c028869d110e325c43e8bbb15f221fc5c08b03135e268c4b59253133e4d944d39341006501461cf8baa808f01f42c08605083e0f0432885eb27120bdc5b580358cf62b6a019c99d1d06269c45a899f23fa13bc1b985b508ce2dac16881851e5500b601682a9001a000c00a802d0036004c019802f005100ce4738003001a260c4d38e7112a200be2db8ffa803716045828ffb1ae60efc1bd8e0900350056001800d002a01c4017807d05c900be00a807105ca00b62068003001a181406283b9005a00bc5ad8585230d00be8688067060900b630280c500a500560068003002a01f42e88665000200b446589d5141226bc34c887f16f22c0c5c0802f13023cb4707830d0526021c3868da30e5500be009802d13fe00044ea800314121a644438c97110a2a24006801500fa26bc508803306660cc40178eab010601542b3842d0b5100be03e89af06620ccc5048699110e325c4428a8910fe2de450885d10cca00bc20680470426012c2d4843300b2106c02a87a5100a00d40b685ff17de10ba025c43701d500ce14280c713aa1a644438c9710fe2c0c01986c7152e252c16785e3054d00ce504869911121c6450886ad00fa26bc031828d110a2a2443f8b03119618142e8866500ca0b742d48433005e1034023804b00aa06cc0dc8032809704dc161402d801a000c00a807d055e17443328013000200b419a804b1a1e0cf445a899d011225ac34e887f110e22244d38b791606) (ReplayFast.packedGroup 6 0xb2c4ae9223035a377c0ea8187051e0092003c52b090614647cf8be909de1d5c0c980068043006c00a800d0022000c01d80e10d3a21fc5818da31d062ccc4438c97110a2a245a08b8116f20abc5138bf108ee2a8c710848301961aec7968c690e5614ac1c4872d12be0afc011401b8002005400880030036054c06189cf0562203a00dc001139a00544e4800d0d3a222438c8887192e22145448011055e000c01d80e10d9a274400d816d105e0c642b5852b25ae147c35f81e280370004001800d00760054008869d10fe22146978a8910fa2eec4438c97139227444e580e116f22b8445c89cd0c1e009c00d89c519962dbc2a5802f05a2008409b83e300de29d406490d0805f101c70290d10c4a01ba010c35105121c7c27a85ab035a3fdc16580a3018224e414f816f01ba0734010401b9396273407085191f3e07ec05185ab035a311c2a54011801a005400180010022006a00cc5a1110e325c4428d2f05a2006427a856d005e19ca008c1530ba200ec070869d01a221fc442887d110e2c0c5448a49192e00c4741801113ea263c5028a0108ee14ac1388e2108ce00cc53385b301ee298c0dd8519080216ba019c3171646062c27e401180621a7443f8b031b463a0c4438c97110a2a245c08a271e5a2f8c23b80391c42120c008870f10c631a42ff852b0e5a37e44c88337036e2932018c69d110e325c4428a8915c234bc43f8b8116f227244c389cb139a2744796802700621a7443e8a4904e2222438c8887192e05b4066882f063215c41bb852b067219ac2238af70fda0ed2018c69d10fa2924138887f17023cb44438c9716f214ac07b851f0032106c2d081910ae20fbc1cb836906d619dc149402f86d20dac16d402d8a56120c28c8fbf190613bc3a240299a9e192a00dc00d002a000c01d80e100021a7443f8885110e2c0c5c08a89192e00a400b8b331d06289c31186bb0036280c5058e21142611dc7968da30a561cb2014c69d10fa292443f8b0319962ccc51386bb0052264c50189df04e2038a014ca270d76231450189df163e2f8c2708e210d3a146404783950196221c2478b23192e0c5c63282fd021a3d4a00ac00301c200a40018041000600540498434802b000c0708015005302f437787f8802b188c001801521d20cb4377855d0a82003401d80e10002006c5ce842508921a7c43f888510fa2de45818a8914922eb46658e830d76284c4c98a031416183c15b80e501fa028c05484b10982251200ac00d000600ec2b180e10002026434f887f110a21f45bc8b031a5e2b845448bbb175a332c74186bb1426264c50189df1416208c51980e5159e0202009c38d02490036009800301c20f6400684d70029003600a8003002600340a58040801b000c070801307b2000c01e8153002607fc0c0819f040200040f5800d050600541368321050e01241f1823302e600b414b802915462a742968258805b000c01e82870642012400a83e3046605cc0a9801303fe060400081eb001a0a0c01a81e5162a00a653681fc80371bb41fe40198a36115a00ac001002607ac00180e103f2006c142802905060b5c00a8019033e00f40a9860b147607fc5a681c703fa00bc0188ffa80333c0400c807f03fa2ef40cf401580060384009801b002a0f62014c003003600a404986228037004c00180e1005a00cc1ec80130506000c10081f905ae32840f28321050e006c2ad81ff052e09d401e860b0b02012407d83e3030a067c08a81b516ae07541968b748067004c01682830006038400081eb04020b5c0c0803300860a5c01e815303fe067c0da826d00d601142fe80f7106631ac3c884830b123c42022c19f00d607e40da827519423b5c318889b016a0f8420d81890e3a0282021c01303f200b4141800301c2080416b8ca103ca00f41ec803585b2000c070800106420a1c01a80490bde0f8c19480c9087900f600981d2806b004c16c8181000207ac190828723320a9403f81850fb900ce009800103d607e416b8c09033d00b6009800301c20564014c6ef06d9006e00180010291004e0018013181e006c142802902a6182c2c08bab029600b47b5802f1ff60784018c0310b360e9477a80fa80630a145d5838711bd00be190803d071500b60d081448047221c64b887d177621fc3bc8b0313ba11dc01140298026006c31182850006303c000832106a200f402b8119044a0c6c5f984d700c1008e24285191f7e3e7c63282671612079a00dc0030026038400d81530b02008c01484c90d32221443e8b41149213841c68c1f030a068431a86bf1306269c78789508053000c07080230026006c3058c0f02a6161c0148ffb0d3221fc43e88870ef229245dd8c97144e2f8c270838d11be307c1f881a103c23fe41e18f9f18ca14645a5813b00ee28fc275811b07321afc081876b0fcd00a600180130036182c2c08321050e106402483e3007e0ffc2f240238002000c009801b181e054c2c080e1117227244c389d1139a1a6c442887d110e34bc5708a49192e008c2648ffb133a48944279301034216f460f901113620e341e685a700b5008e00080030026006c4e68c0f02a6261c4e8869b10fa2eec52488851682272445c80e1138a3efc7cf8519159e112c69992310e1205e44ce895506420a1c13a8c7701f5006e31180170026000c07083211a3a2f8c34e807f110a)) (q (ReplayFast.packedGroup 6 0x385c3dd87d71062312c70a807b06de14ac223841b04e61d4403485191d49001600b80090b02182c001800d00760384000800703d60804010801b03fe158c13682eb08320014651808d010e079400587bb0fae206c418886f08ee14ac0088037042609cc05d836f02be0cb419b8139088e1d943d187510206004c24c8d8f0172067c87f86e50dd20ae401f8625036a02fc17d82e7052e04240b24013806e038429585d10ac609b40fc82d718ca067c947818b07ea0a441ab84ea8023001c00180e1000207ac29584770ba2003401d801b0012161c00c8499033e09c42238751003a02e40dd82b88017000c000800703d60024006803b16062e0424180130521001600b8021000e08040ff800b0f761f5c418886f000e000c070800103d614ac23b800d00760c5c2e8801b04da00242c38011000a006424c8015033e116c140857106ce0ad2008c0070006038400081eb0a5611dc004800d0076182c18b801b04da161c00e8a83102e1edc5b381850022307c22d857106d600bc339401d800e000c070852b08ee067c138802a8033158c13681f905ae319407b845b1a8a353c478867080170024001800d0076001c00b831705d6174400081eb0402008400d81ff0ac609b42c38b031506120c242838d051e067c00c81fd071e0b441a588f100161e7c0dd8183040a013c27a8c5d1092102200cc0090b02182c2ce800d0006038400085bd020a31d42cb8415173a3fc421e4017800e074a00ac00505a202ec3a7813908ce05bc05c81b705650046168834b0272119c3c082b50362066a003c0070012000c68e8135061618540a9800d0076038400080110ac610f434e840717ae21fc5818b8119963a0c71086bb052203cc1b189608023001c00180e10012054c37686bb002a27e2003c001001a000c01d80210ac61a744438c9710fa2eec4428a8910fe2e0458180090b0e038400b8be317e211dc0438483071a004415780190ba2182c2c08c1f0b3a0614605829106162b6c00e8023000e009c4cf88df126a030420a843d025204bc02f92fd0bce209416f8fe8804f0a241a880248047000c006803b00421a7443f8b8100122c0c070801709060e3400c8c1f030a302c2c08011055e008c03a89a6803b009c14489aa8033000c00882af001a00ec010869d10fe2c0c070801709062f8c0438887192e11dc5f88b8115ce21f45dd888515122d0400485871b4e14ac00c86bb000e19f44ef862301820a241a882cb217606b44b085af195e0f1c2004019814e000a008c00d000600ec010869d10fe2c0c070801709060e345f18087110e325c23b8bf117023a0c573887d177629244428a890012161c36680190ba2182c2c08c1f030a302c148830b062e00740088029000e260c4c4847d02020542014c52b062e2f8c043847704e216842d98c650ae232b41b3854280231a744438c970a5621fc581848317c6021c5f8887d177629244428d2f132200b401480111d620b4200ec003001a00ec010869d10fe2e040048b0301c2005c241838d15ce006460f818505220c5c2e88be3010e221c64b847710fa29244428a890d9a26545068271003a32b42d281a50015007602584ef0ad6159c216814080331a7443f8b0309062f8c0438887192e11dc5f88e8310fa29244428d2f1b4e14ac11886bb132609c4233841b006601a42d08ac50a3215c475884110a860da41f74017801a0004001803b0d3a21fc5c080e10032005c00e8291030a152c018c0090b02182c14481450d290076001800d00760384000830b061a26741448b95009204a408840198012000400180e1001a00ec010869d10fe22146978a89110e325c5c08ae7130e273435d89cf0c16274457080191646061460f8b6b003a00be3128a24803b16ac02d91f90b7a26c200cc00100060384006803b00421a7443f88851a5e221c64b8b8115ce21f452489cd04e227445708319062e14ac07b85170a32147c4e285a10032111c23e85710e4205bc1b583671272103c1f78e71056a05fc208801d0b4e0f3c4d840278006002400689ab14260d443058581183e1674012c133040d008600180e1144e007e00480030dde038400ac739017900463a7846701723b42007c15302b1002600880030012054c02040098002000c070800d007600440c08015050607fc00781eb004a1e3c3eb881b106221bc013801b050607fc070852b08ee067c017826d0e26008400482fd05a2079439084f50e620b9c00f814f052e06540ed402f8bf60e5461d8da2801305bc0468dff162a1c9c38381950011009e14180e10a5611dc13681f905ae1afc64690091f3e319403c81e50146116c1448351058a0b2c38982d3035a0a5c0ca81d4804b000c00080e1001a00ec0088181002a0a0c0ff800f03d62c0c5c08e831506120c3ea80cb0bde074c148830b061a01e41448b9500ae012402683e31519003e0cf81eb04da0804035801b001e20c423b852b0836008415e80fd161a368a010c60f15fe3cb2007c1eb003601ac1368b7916061aec10a87d50c1e2a0c241830d0fca003c0658799037608140c1401b811e0c6465140118006038400a800d0036004401d8021004a054c5f0402581c21a7443f8b0313ea2fc44a08e21110e325c23b8be314022ccc444871910fa2eec4428a89168234bc5c082af140a1afc4d2828906a2001c4ed80c12176) (ReplayFast.packedGroup 2 0x301c2001c007800700060384000801f0506005c1ec819f00121604305800303fe038414483511756355c00283250016157c0fe8b4d063d002e0018351051200c40068024800b0a245ca804907c60452000c00703fe000c070800103d609b4006803b0402008400b800500f20c341978ca30016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115161 : (runProg 6 (evenMask 217) (s2115161,get4 s2115161 0) p2115161).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h61 h64 h97 h110 h115 h122 h123 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u81 := (R u97 (R u65 Z33 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u33 := (R u97 Z1640 97)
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
  have good : Claims4 f s2115161 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1025 u5 5),(R Z4147 u115 115),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1892,(R Z2778 u62 62)⟩,⟨⟨Z424,Z3860,Z424,Z424⟩,(R Z1210 u96 96),Z2117,Z2903⟩,⟨⟨Z587,Z3988,Z587,Z587⟩,(R Z1476 u125 125),(R u110 Z2362 110),Z3317⟩,⟨⟨(R u1 Z804 1),Z4062,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u97 (R u65 Z1679 65) 97),(R u121 Z2519 121),Z3495⟩⟩,⟨⟨⟨Z164,Z3722,Z164,Z164⟩,(R u6 Z1076 6),(R u70 Z1950 70),(R u126 Z2797 126)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3884,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1306,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z656 u46 46),Z4006,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u126 Z1514 126),Z2387,Z3353⟩,⟨⟨Z886,Z4081,Z886,Z886⟩,(R u97 Z1725 97),(R Z2591 u122 122),Z3528⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3778,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),(R u71 Z1997 71),Z2821⟩,⟨⟨Z510,Z3925,Z510,Z510⟩,Z1360,Z2256,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R u7 Z703 7),Z4025,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1545,Z2414,Z3410⟩,⟨⟨Z921,Z4110,Z921,Z921⟩,(R (R Z1797 u67 67) u115 115),Z2691,Z3578⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3816,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1153 71),Z2034,(R Z2857 u115 115)⟩,⟨⟨Z556,Z3963,Z556,Z556⟩,(R Z1422 u96 96),Z2273,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z743,Z4043,Z743,Z743⟩,(R Z1584 u96 96),Z2434,Z3439⟩,⟨⟨Z981,Z4128,Z981,Z981⟩,Z1839,Z2742,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3692,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1034,Z4152,Z1034,Z1034⟩,(R u6 Z1909 6),Z2783⟩,⟨⟨Z433,Z3864,Z433,Z433⟩,(R u121 Z1255 121),(R (R (R Z2143 u44 44) u46 46) u58 58),Z2909⟩,⟨⟨Z609,Z3994,Z609,Z609⟩,(R Z1480 u125 125),(R u126 (R u110 Z2367 110) 126),Z3321⟩,⟨⟨Z849,Z4067,Z849,Z849⟩,(R u97 (R u65 Z1685 65) 97),Z2560,Z3501⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3754,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u70 Z1089 70),(R u7 Z1965 7),Z2808⟩,⟨⟨Z480,Z3899,Z480,Z480⟩,(R Z1319 u122 122),Z2214,Z3098⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4010,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R u126 Z1526 126),Z2392,Z3375⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z4085,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,(R Z1745 u66 66),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3548⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3784,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1126 7),(R u71 Z2003 71),Z2830⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3933,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,(R Z1373 u123 123),Z2261,(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨(R u71 Z714 71),Z4029,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1553,Z2419,Z3417⟩,⟨⟨(R (R (R Z948 u67 67) u81 81) u115 115),Z4115,(R (R (R Z948 u67 67) u81 81) u115 115),(R (R (R Z948 u67 67) u81 81) u115 115)⟩,Z1806,(R Z2695 u115 115),Z3599⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3824,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1163,Z2049,Z2863⟩,⟨⟨Z563,Z3971,Z563,Z563⟩,(R Z1427 u96 96),(R u61 Z2292 61),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u32 Z751 32),Z4048,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1595 32),(R (R Z2457 u44 44) u46 46),Z3446⟩,⟨⟨Z991,Z4133,Z991,Z991⟩,Z1848,(R Z2750 u125 125),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1053 u69 69) u81 81),(R Z4157 u115 115),(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,(R u6 Z1924 6),(R u126 Z2787 126)⟩,⟨⟨Z442,Z3868,Z442,Z442⟩,(R (R (R Z1291 u25 25) u28 28) u58 58),(R u110 Z2150 110),(R u121 Z2943 121)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3998,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u32 Z1484 32),(R u126 (R u110 Z2372 110) 126),Z3331⟩,⟨⟨Z856,(R Z4071 u115 115),Z856,Z856⟩,Z1705,(R (R Z2567 u52 52) u58 58),Z3510⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3759,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1097 70),(R u7 Z1973 7),Z2812⟩,⟨⟨Z487,Z3907,Z487,Z487⟩,Z1339,(R Z2221 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),Z4016,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1536 32),Z2399,Z3382⟩,⟨⟨Z903,Z4102,Z903,Z903⟩,Z1754,(R (R Z2619 u52 52) u59 59),Z3566⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3791,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1132,Z2013,Z2836⟩,⟨⟨Z528,Z3945,Z528,Z528⟩,Z1405,Z2265,(R u61 Z3226 61)⟩,⟨⟨(R u71 Z723 71),Z4034,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1573,Z2424,Z3425⟩,⟨⟨Z954,Z4119,Z954,Z954⟩,(R (R Z1823 u44 44) u52 52),Z2700,Z3612⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3828,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1174 32),Z2061,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z576,Z3980,Z576,Z576⟩,(R Z1449 u25 25),(R u110 Z2306 110),Z3295⟩,⟨⟨Z761,Z4053,Z761,Z761⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3469⟩,⟨⟨Z998,Z4137,Z998,Z998⟩,Z1852,Z2754,Z3651⟩⟩⟩,⟨⟨⟨⟨Z141,Z3716,Z141,Z141⟩,⟨(R u6 Z1069 6),Z4162,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u70 Z1944 70),Z2792⟩,⟨⟨Z463,Z3880,Z463,Z463⟩,Z1296,Z2170,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4002,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1493 32),Z2383,Z3339⟩,⟨⟨Z866,Z4076,Z866,Z866⟩,(R Z1716 u33 33),Z2580,Z3517⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3763,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R u71 Z1988 71),Z2817⟩,⟨⟨Z496,Z3917,Z496,Z496⟩,(R (R (R Z1346 u25 25) u28 28) u59 59),Z2252,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u7 Z688 7),Z4021,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1540 32),Z2408,Z3388⟩,⟨⟨Z911,Z4106,Z911,Z911⟩,(R u97 Z1773 97),Z2687,Z3572⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3805,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1146 71),Z2023,Z2847⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3955,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1415,Z2269,Z3245⟩,⟨⟨(R u71 Z730 71),Z4039,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1579,Z2430,Z3433⟩,⟨⟨(R (R Z976 u28 28) u52 52),Z4124,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1834,Z2730,Z3616⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3832,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1190,(R u121 (R u97 Z2098 97) 121),Z2889⟩,⟨⟨Z580,Z3984,Z580,Z580⟩,Z1465,(R u110 Z2356 110),(R u126 Z3302 126)⟩,⟨⟨(R Z790 u96 96),(R Z4057 u115 115),(R Z790 u96 96),(R Z790 u96 96)⟩,(R u97 (R u65 Z1670 65) 97),(R u110 Z2472 110),Z3486⟩,⟨⟨Z1002,Z4142,Z1002,Z1002⟩,(R u97 Z1884 97),Z2760,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1027 u5 5),Z4148,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u97 Z1895 97),Z2780⟩,⟨⟨Z425,Z3861,Z425,Z425⟩,(R Z1213 u96 96),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z2906⟩,⟨⟨(R Z601 u5 5),Z3991,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1477 u125 125),(R u126 (R u110 Z2363 110) 126),Z3318⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4063,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u97 (R u65 Z1681 65) 97),(R u121 (R u97 Z2522 97) 121),Z3496⟩⟩,⟨⟨⟨Z187,Z3724,Z187,Z187⟩,(R u6 Z1077 6),(R u110 (R u70 Z1951 70) 110),Z2802⟩,⟨⟨Z474,Z3885,Z474,Z474⟩,Z1307,(R (R Z2195 u44 44) u59 59),Z3095⟩,⟨⟨(R u70 Z661 70),Z4007,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u126 Z1516 126),Z2388,Z3359⟩,⟨⟨Z889,Z4082,Z889,Z889⟩,(R u97 Z1727 97),(R Z2592 u122 122),Z3530⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3780,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),(R u71 Z1999 71),Z2823⟩,⟨⟨Z519,(R Z3927 u115 115),Z519,Z519⟩,(R Z1370 u123 123),Z2257,(R u126 (R u110 Z3198 110) 126)⟩,⟨⟨(R u7 Z704 7),(R Z4026 u115 115),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1546,Z2415,Z3412⟩,⟨⟨Z924,Z4112,Z924,Z924⟩,Z1799,Z2692,Z3579⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3817,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u71 Z1155 71),Z2038,(R Z2858 u115 115)⟩,⟨⟨Z557,Z3965,Z557,Z557⟩,(R Z1423 u96 96),Z2274,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u32 Z745 32),Z4044,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1585 u96 96),Z2435,Z3441⟩,⟨⟨Z986,Z4129,Z986,Z986⟩,Z1841,Z2745,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3696,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1039,(R Z4153 u115 115),Z1039,Z1039⟩,(R u6 Z1912 6),(R u126 Z2784 126)⟩,⟨⟨Z434,Z3865,Z434,Z434⟩,(R (R Z1263 u73 73) u81 81),(R u110 Z2144 110),Z2910⟩,⟨⟨Z616,Z3995,Z616,Z616⟩,Z1481,(R u110 Z2368 110),Z3323⟩,⟨⟨Z850,Z4068,Z850,Z850⟩,(R u97 Z1687 97),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3505⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3756,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),(R u7 Z1967 7),Z2809⟩,⟨⟨Z481,Z3900,Z481,Z481⟩,(R Z1320 u122 122),(R Z2217 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z670 70),Z4013,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1528 u96 96),Z2393,Z3376⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4086,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1746,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3550⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3786,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1127 7),(R u71 Z2004 71),Z2832⟩,⟨⟨(R Z525 u67 67),Z3937,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1374 u123 123),Z2262,(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z717 71),Z4031,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1560,Z2420,Z3420⟩,⟨⟨(R (R (R Z950 u67 67) u81 81) u115 115),Z4116,(R (R (R Z950 u67 67) u81 81) u115 115),(R (R (R Z950 u67 67) u81 81) u115 115)⟩,Z1812,(R Z2696 u115 115),Z3602⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3825,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1168 32),Z2054,Z2869⟩,⟨⟨Z569,Z3973,Z569,Z569⟩,Z1428,(R (R Z2298 u41 41) u46 46),(R u126 Z3291 126)⟩,⟨⟨Z752,Z4049,Z752,Z752⟩,(R u32 Z1601 32),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3449⟩,⟨⟨Z992,(R Z4134 u115 115),Z992,Z992⟩,Z1849,(R Z2751 u125 125),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1057,Z4158,Z1057,Z1057⟩,(R u70 Z1935 70),(R u126 Z2788 126)⟩,⟨⟨Z443,Z3870,Z443,Z443⟩,(R (R (R Z1292 u25 25) u28 28) u58 58),(R u110 Z2156 110),(R u121 Z2944 121)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3999,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1486,(R u126 (R u110 Z2374 110) 126),Z3333⟩,⟨⟨Z858,Z4072,Z858,Z858⟩,Z1707,Z2570,Z3512⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3760,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1099 70),(R u7 Z1976 7),Z2813⟩,⟨⟨Z490,Z3909,Z490,Z490⟩,(R (R Z1343 u25 25) u28 28),(R Z2222 u123 123),(R Z3103 u123 123)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4017,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u32 Z1537 32),Z2401,Z3384⟩,⟨⟨Z905,Z4103,Z905,Z905⟩,Z1763,Z2684,Z3568⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3792,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1139 71),Z2016,Z2840⟩,⟨⟨Z529,Z3947,Z529,Z529⟩,Z1409,Z2266,(R u61 Z3227 61)⟩,⟨⟨(R u71 Z726 71),Z4036,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1575,Z2425,Z3427⟩,⟨⟨Z963,Z4120,Z963,Z963⟩,(R (R Z1824 u44 44) u52 52),(R u61 Z2702 61),Z3613⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3829,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1178 32),Z2063,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z577,Z3981,Z577,Z577⟩,Z1455,(R u110 Z2309 110),Z3296⟩,⟨⟨Z778,Z4054,Z778,Z778⟩,(R (R u32 Z1611 32) u64 64),(R u110 Z2462 110),Z3470⟩,⟨⟨Z999,Z4139,Z999,Z999⟩,(R (R Z1874 u5 5) u33 33),Z2756,Z3652⟩⟩⟩,⟨⟨⟨⟨Z161,Z3718,Z161,Z161⟩,⟨(R u6 Z1071 6),Z4164,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u110 (R u70 Z1946 70) 110),(R u126 Z2793 126)⟩,⟨⟨Z466,Z3881,Z466,Z466⟩,Z1298,Z2188,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),(R Z4003 u115 115),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1506 u62 62),Z2384,Z3341⟩,⟨⟨Z868,Z4078,Z868,Z868⟩,(R u97 Z1720 97),Z2583,Z3519⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3764,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,(R u71 Z1991 71),Z2818⟩,⟨⟨Z500,Z3919,Z500,Z500⟩,(R (R Z1347 u28 28) u59 59),Z2253,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u7 Z691 7),Z4022,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1541 32),Z2409,Z3390⟩,⟨⟨Z913,(R Z4107 u115 115),Z913,Z913⟩,(R u97 Z1774 97),Z2688,Z3574⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3808,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1148 71),Z2025,(R Z2853 u115 115)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3957,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1416,Z2270,Z3246⟩,⟨⟨(R u71 Z732 71),Z4040,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1581 u96 96),Z2431,Z3434⟩,⟨⟨(R (R Z977 u28 28) u52 52),Z4125,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1835,Z2733,Z3618⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3854,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1193,(R u121 Z2102 121),Z2890⟩,⟨⟨Z581,Z3985,Z581,Z581⟩,Z1466,(R u126 (R u110 Z2358 110) 126),(R u126 Z3304 126)⟩,⟨⟨(R Z791 u96 96),Z4058,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u97 (R u65 Z1673 65) 97),(R u110 Z2473 110),Z3488⟩,⟨⟨Z1003,Z4143,Z1003,Z1003⟩,Z1886,Z2765,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1028 u5 5),Z4149,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1902 u69 69),(R u126 Z2781 126)⟩,⟨⟨Z428,Z3862,Z428,Z428⟩,(R u121 Z1246 121),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z2907⟩,⟨⟨(R Z602 u5 5),Z3992,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1478 u125 125),(R u126 (R u110 Z2365 110) 126),Z3319⟩,⟨⟨Z845,Z4065,Z845,Z845⟩,(R u97 (R u65 Z1682 65) 97),(R u121 (R u97 Z2531 97) 121),Z3498⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3733,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1079,Z1958,Z2806⟩,⟨⟨Z477,Z3886,Z477,Z477⟩,(R Z1317 u122 122),Z2203,Z3096⟩,⟨⟨(R u70 Z664 70),Z4008,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u126 Z1517 126),Z2389,Z3372⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z4083,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1731,(R Z2593 u122 122),Z3540⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3782,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R u71 Z2000 71),Z2824⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3929,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R Z1371 u123 123),Z2258,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z706 7),Z4027,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1547,Z2416,Z3413⟩,⟨⟨Z929,Z4113,Z929,Z929⟩,Z1800,Z2693,Z3591⟩⟩,⟨⟨⟨Z315,Z3820,Z315,Z315⟩,(R u71 Z1156 71),Z2043,Z2859⟩,⟨⟨Z561,(R Z3967 u115 115),Z561,Z561⟩,(R Z1424 u96 96),Z2275,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z746,Z4045,Z746,Z746⟩,(R u32 Z1589 32),Z2444,Z3443⟩,⟨⟨Z987,Z4131,Z987,Z987⟩,Z1846,(R Z2747 u125 125),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3707,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1045,(R Z4154 u115 115),Z1045,Z1045⟩,(R u6 Z1918 6),Z2785⟩,⟨⟨Z437,Z3866,Z437,Z437⟩,Z1269,Z2145,Z2911⟩,⟨⟨Z622,Z3996,Z622,Z622⟩,(R u32 Z1482 32),(R u126 (R u110 Z2369 110) 126),Z3327⟩,⟨⟨Z852,Z4069,Z852,Z852⟩,Z1693,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3508⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3757,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),(R u7 Z1968 7),Z2810⟩,⟨⟨Z484,Z3903,Z484,Z484⟩,(R Z1321 u122 122),(R Z2219 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4014,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1534,Z2394,Z3378⟩,⟨⟨Z898,Z4087,Z898,Z898⟩,Z1751,(R (R Z2617 u49 49) u52 52),Z3563⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3787,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1129 7),Z2005,Z2834⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3940,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1403,Z2263,Z3211⟩,⟨⟨(R u71 Z720 71),Z4032,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1571,Z2421,Z3422⟩,⟨⟨Z951,(R Z4117 u115 115),Z951,Z951⟩,(R (R Z1820 u44 44) u52 52),(R Z2697 u115 115),Z3610⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3826,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1170,Z2059,Z2875⟩,⟨⟨Z574,Z3977,Z574,Z574⟩,(R u61 Z1437 61),(R u110 Z2303 110),(R u126 Z3292 126)⟩,⟨⟨(R u32 Z755 32),Z4051,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 (R Z1608 u28 28) 32),(R (R Z2459 u46 46) u64 64),Z3456⟩,⟨⟨Z993,Z4135,Z993,Z993⟩,Z1850,(R Z2752 u125 125),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1060 6),Z4159,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u110 (R u70 Z1940 70) 110),(R u126 Z2790 126)⟩,⟨⟨Z459,Z3871,Z459,Z459⟩,(R (R (R Z1293 u25 25) u28 28) u58 58),(R u110 Z2161 110),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z633,Z4000,Z633,Z633⟩,Z1487,(R u110 Z2377 110),Z3335⟩,⟨⟨Z860,Z4073,Z860,Z860⟩,Z1710,Z2571,Z3514⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3761,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1100 70),(R u7 Z1977 7),Z2814⟩,⟨⟨Z493,Z3911,Z493,Z493⟩,(R (R (R Z1344 u25 25) u28 28) u59 59),Z2250,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4018,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u32 Z1538 32),Z2404,Z3385⟩,⟨⟨Z907,Z4104,Z907,Z907⟩,(R Z1768 u33 33),Z2685,Z3569⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3801,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1142 71),Z2019,Z2841⟩,⟨⟨Z532,Z3949,Z532,Z532⟩,Z1410,Z2267,Z3231⟩,⟨⟨(R u71 Z727 71),Z4037,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1576,Z2427,Z3430⟩,⟨⟨(R (R Z973 u28 28) u52 52),Z4122,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R (R Z1825 u44 44) u52 52),(R u61 Z2715 61),Z3614⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3830,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1181 32),(R u121 Z2093 121),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z578,Z3982,Z578,Z578⟩,Z1456,(R u110 Z2311 110),Z3298⟩,⟨⟨(R Z786 u96 96),Z4055,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u110 Z2464 110),Z3477⟩,⟨⟨Z1000,Z4140,Z1000,Z1000⟩,(R (R Z1875 u5 5) u33 33),Z2757,Z3653⟩⟩⟩,⟨⟨⟨⟨Z162,Z3719,Z162,Z162⟩,⟨(R u6 Z1073 6),Z4166,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1947 70),(R u126 Z2794 126)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3882,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1300,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),(R Z4004 u115 115),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1512,Z2385,Z3351⟩,⟨⟨Z882,Z4079,Z882,Z882⟩,(R u97 Z1721 97),(R Z2588 u122 122),Z3521⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3775,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1110,(R u71 Z1993 71),Z2819⟩,⟨⟨Z506,Z3921,Z506,Z506⟩,Z1351,Z2254,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨(R u7 Z694 7),Z4023,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1543 32),Z2411,Z3401⟩,⟨⟨Z916,Z4108,Z916,Z916⟩,Z1777,Z2689,Z3575⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3810,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1150 71),Z2028,(R Z2854 u115 115)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3959,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1417,Z2271,Z3247⟩,⟨⟨Z735,Z4041,Z735,Z735⟩,(R Z1582 u96 96),Z2432,Z3436⟩,⟨⟨Z979,(R Z4126 u115 115),Z979,Z979⟩,Z1836,Z2736,Z3619⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3858,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1196,(R u121 (R u97 Z2104 97) 121),Z2896⟩,⟨⟨Z583,Z3986,Z583,Z583⟩,Z1468,(R u110 Z2360 110),Z3307⟩,⟨⟨(R u1 Z795 1),Z4059,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u97 (R u65 Z1675 65) 97),(R u110 Z2477 110),Z3489⟩,⟨⟨Z1004,Z4144,Z1004,Z1004⟩,(R u97 Z1889 97),Z2766,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3690,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1032,Z4150,Z1032,Z1032⟩,Z1905,Z2782⟩,⟨⟨Z431,Z3863,Z431,Z431⟩,(R u121 Z1249 121),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2908⟩,⟨⟨(R Z604 u5 5),Z3993,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1479 u125 125),(R u110 Z2366 110),Z3320⟩,⟨⟨Z847,Z4066,Z847,Z847⟩,(R u97 (R u65 Z1684 65) 97),Z2541,Z3500⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3735,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u70 Z1086 70),(R u7 Z1962 7),Z2807⟩,⟨⟨Z478,Z3895,Z478,Z478⟩,(R Z1318 u122 122),Z2209,Z3097⟩,⟨⟨(R u70 Z667 70),Z4009,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u126 Z1525 126),Z2390,Z3373⟩,⟨⟨(R (R Z894 u66 66) u81 81),(R Z4084 u115 115),(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1733,Z2613,Z3545⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3783,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u7 Z1122 7),(R u71 Z2002 71),Z2829⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3931,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,(R Z1372 u123 123),Z2259,(R u126 (R u110 Z3200 110) 126)⟩,⟨⟨Z709,Z4028,Z709,Z709⟩,Z1552,Z2418,Z3415⟩,⟨⟨(R (R (R Z947 u67 67) u81 81) u115 115),Z4114,(R (R (R Z947 u67 67) u81 81) u115 115),(R (R (R Z947 u67 67) u81 81) u115 115)⟩,Z1803,(R Z2694 u115 115),Z3593⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3823,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1158,Z2048,Z2862⟩,⟨⟨Z562,Z3969,Z562,Z562⟩,(R Z1426 u96 96),Z2276,(R Z3261 u125 125)⟩,⟨⟨(R u32 Z749 32),Z4047,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1590 32),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3445⟩,⟨⟨Z988,Z4132,Z988,Z988⟩,Z1847,(R Z2748 u125 125),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3708,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1051 u69 69) u81 81),(R Z4155 u115 115),(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R u6 Z1921 6),Z2786⟩,⟨⟨Z440,Z3867,Z440,Z440⟩,Z1286,(R u110 Z2148 110),(R u121 Z2942 121)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3997,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,(R u32 Z1483 32),(R u126 (R u110 Z2371 110) 126),Z3328⟩,⟨⟨Z854,Z4070,Z854,Z854⟩,Z1704,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3509⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3758,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),(R u7 Z1971 7),Z2811⟩,⟨⟨Z486,Z3905,Z486,Z486⟩,Z1322,(R Z2220 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4015,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u32 Z1535 32),Z2395,Z3380⟩,⟨⟨Z902,Z4089,Z902,Z902⟩,Z1752,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3564⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3789,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),Z2011,Z2835⟩,⟨⟨Z527,Z3943,Z527,Z527⟩,Z1404,Z2264,(R u61 Z3225 61)⟩,⟨⟨(R u71 Z721 71),Z4033,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1572,Z2422,Z3424⟩,⟨⟨Z952,Z4118,Z952,Z952⟩,(R Z1821 u44 44),(R Z2698 u115 115),Z3611⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3827,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1172 32),Z2060,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z575,Z3979,Z575,Z575⟩,(R u61 Z1443 61),(R u110 Z2304 110),(R u126 Z3293 126)⟩,⟨⟨(R u32 Z758 32),Z4052,(R u32 Z758 32),(R u32 Z758 32)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2460 u44 44) u64 64),Z3465⟩,⟨⟨Z995,Z4136,Z995,Z995⟩,Z1851,Z2753,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3715,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1063 6),Z4161,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1941 70),Z2791⟩,⟨⟨Z460,Z3875,Z460,Z460⟩,(R (R Z1295 u28 28) u58 58),(R Z2167 u122 122),Z3052⟩,⟨⟨(R u6 Z638 6),Z4001,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1492 32),Z2382,Z3337⟩,⟨⟨Z863,Z4074,Z863,Z863⟩,(R Z1715 u33 33),Z2579,Z3515⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3762,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1102 70),(R u7 Z1978 7),Z2815⟩,⟨⟨Z495,Z3915,Z495,Z495⟩,(R (R (R Z1345 u25 25) u28 28) u59 59),Z2251,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z686,Z4020,Z686,Z686⟩,(R u32 Z1539 32),Z2406,Z3386⟩,⟨⟨Z909,Z4105,Z909,Z909⟩,(R Z1769 u33 33),Z2686,Z3570⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3803,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1144 71),Z2022,Z2846⟩,⟨⟨Z538,Z3951,Z538,Z538⟩,Z1411,Z2268,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4038,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1578,Z2429,Z3432⟩,⟨⟨(R (R Z975 u28 28) u52 52),Z4123,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1833,(R Z2723 u49 49),Z3615⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3831,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1186,(R u121 Z2096 121),Z2886⟩,⟨⟨Z579,Z3983,Z579,Z579⟩,Z1459,(R Z2328 u125 125),(R u126 Z3301 126)⟩,⟨⟨(R Z789 u96 96),Z4056,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u110 Z2465 110),Z3479⟩,⟨⟨Z1001,(R Z4141 u115 115),Z1001,Z1001⟩,Z1881,Z2759,Z3654⟩⟩⟩,⟨⟨⟨⟨Z163,Z3721,Z163,Z163⟩,(R u6 Z1074 6),(R u110 (R u70 Z1949 70) 110),(R u126 Z2796 126)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3883,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1303,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u6 Z650 6),Z4005,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1513,Z2386,Z3352⟩,⟨⟨Z884,Z4080,Z884,Z884⟩,(R u97 Z1722 97),(R Z2589 u122 122),Z3524⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3776,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1113 7),(R u71 Z1994 71),Z2820⟩,⟨⟨Z507,Z3923,Z507,Z507⟩,Z1354,Z2255,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u7 Z695 7),Z4024,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1544 32),Z2413,Z3403⟩,⟨⟨Z919,Z4109,Z919,Z919⟩,(R u97 Z1783 97),Z2690,Z3577⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3811,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1152 71),Z2033,(R Z2855 u115 115)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3961,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1421,Z2272,Z3257⟩,⟨⟨Z739,(R Z4042 u115 115),Z739,Z739⟩,(R Z1583 u96 96),Z2433,Z3437⟩,⟨⟨Z980,Z4127,Z980,Z980⟩,Z1837,Z2739,Z3620⟩⟩,⟨⟨⟨Z421,Z3859,Z421,Z421⟩,Z1202,(R u121 (R u97 Z2107 97) 121),Z2902⟩,⟨⟨Z586,Z3987,Z586,Z586⟩,Z1471,(R u126 (R u110 Z2361 110) 126),(R Z3315 u96 96)⟩,⟨⟨(R u1 Z798 1),Z4060,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u97 (R u65 Z1676 65) 97),Z2486,Z3491⟩,⟨⟨Z1005,Z4146,Z1005,Z1005⟩,(R u97 Z1890 97),(R Z2777 u62 62),Z3661⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115161 ok2115161)
