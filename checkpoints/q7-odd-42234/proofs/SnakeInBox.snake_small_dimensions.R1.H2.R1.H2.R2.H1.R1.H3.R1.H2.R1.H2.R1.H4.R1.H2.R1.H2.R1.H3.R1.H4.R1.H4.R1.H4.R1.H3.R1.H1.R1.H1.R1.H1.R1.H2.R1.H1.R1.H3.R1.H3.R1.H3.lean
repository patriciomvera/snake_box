import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2470634 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1187973) (lf 155653) (lf 155653)) (lf 499757) (lf 16040845519) (lf 25233924152)) (node (node (lf 1695889) (lf 11275477032) (lf 1695889) (lf 1695889)) (lf 12752044182) (lf 68725718556749) (lf 141303956250849)) (node (node (lf 1286173) (lf 123157785346106) (lf 1286173) (lf 1286173)) (lf 16980091037) (lf 61029942616103) (lf 3424553)) (node (lf 1351717) (lf 13893181639) (lf 8389533773) (lf 3277151))) (node (node (node (lf 565253) (lf 15033475168) (lf 565253) (lf 565253)) (lf 7449468967) (lf 132505178579145) (lf 8523833435)) (node (node (lf 1712273) (lf 15704662122) (lf 1712273) (lf 1712273)) (lf 16711622809) (lf 12913288357382577569822) (lf 3416479)) (node (node (lf 14832378013) (lf 737364) (lf 14832378013) (lf 14832378013)) (lf 17114325151) (lf 1908841) (lf 3178809)) (node (lf 10847144904496058220550) (lf 119311039013061) (lf 69826438324303) (lf 3391851))) (node (node (node (lf 79791760605864921497911300) (lf 1187975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11216124826914795126800) (lf 14967054487) (lf 140754468700348)) (node (node (lf 85772108734596) (lf 126454038577176) (lf 85772108734596) (lf 85772108734596)) (lf 34638576050203) (lf 12986944728738600452128) (lf 3244303)) (node (node (lf 10805829783) (lf 128657893703776) (lf 10805829783) (lf 10805829783)) (lf 17248542881) (lf 132506789404873) (lf 3342661)) (node (lf 89464347790445215167578120) (lf 5436448837) (lf 131407411994799) (lf 3473779))) (node (node (node (lf 1679505) (lf 15033491552) (lf 1679505) (lf 1679505)) (lf 33538661834773) (lf 12765696388745191309338) (lf 1153061708313116862)) (node (node (lf 6789122479188201341064) (lf 138549740404776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570860085) (lf 9445746397716005126304) (lf 3162395)) (node (node (lf 10805813401) (lf 139654083887216) (lf 10805813401) (lf 10805813401)) (lf 5033746499) (lf 7449960547) (lf 3178833)) (node (lf 58827831894059) (lf 7449747535) (lf 141303419363505) (lf 3473789)))) (node (node (node (node (lf 286727) (lf 11275378728) (lf 286727) (lf 286727)) (lf 11879686309) (lf 62127843418185) (lf 136904835801273)) (node (node (lf 1433759) (lf 12483436602) (lf 1433759) (lf 1433759)) (lf 66524279119897) (lf 139103322218653) (lf 9482770506747171700960)) (node (node (lf 6241361947) (lf 136351925076026) (lf 6241361947) (lf 6241361947)) (lf 1564735) (lf 13208364209916567371814) (lf 3162411)) (node (lf 11342749859) (lf 1035941177416278150) (lf 1957999) (lf 3440993))) (node (node (node (lf 1613957) (lf 15704563818) (lf 1613957) (lf 1613957)) (lf 12819243183) (lf 8855446076609906966672) (lf 8255135803)) (node (node (lf 10109040946669330530323) (lf 16644186232) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 136901614280873) (lf 140202833862863) (lf 3547567)) (node (node (lf 1302559) (lf 16107044948) (lf 1302559) (lf 1302559)) (lf 140200551866543) (lf 66527500755017) (lf 3391803)) (node (lf 127005338443943) (lf 1663051) (lf 110620845065368920025317422) (lf 3285391))) (node (node (node (lf 7379454313395251101828) (lf 11275395112) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686313) (lf 15101272265) (lf 1720444884832075838)) (node (node (lf 10671562903) (lf 138548666662936) (lf 10671562903) (lf 10671562903)) (lf 94905178124558541550665754) (lf 123710025212113) (lf 3490067)) (node (node (lf 12819095707) (lf 139653010145376) (lf 12819095707) (lf 12819095707)) (lf 12685025441) (lf 128108608430249) (lf 3260743)) (node (lf 101716168335525) (lf 761933) (lf 140203773452463) (lf 3408249))) (node (node (node (lf 253969) (lf 15704580202) (lf 253969) (lf 253969)) (lf 11363464596172608782356) (lf 68725987057755) (lf 17249067261)) (node (node (lf 7969822190145161560200) (lf 12080283700) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570810909) (lf 6913024067) (lf 3178785)) (node (lf 1335331) (lf 46734143692867) (lf 7181459499) (lf 3391829)) (node (lf 129205167038635) (lf 6375989319) (lf 1153054011731804336) (lf 3383707)))) (node (node (node (node (lf 548899) (lf 12483338298) (lf 548899) (lf 548899)) (lf 3288719403) (lf 101553901283135817486237712) (lf 136904768684216)) (node (node (lf 1187857) (lf 1187924) (lf 1187857) (lf 1187857)) (lf 12416622761) (lf 53332690034767) (lf 3219847)) (node (node (lf 4093878293) (lf 13422510152) (lf 4093878293) (lf 4093878293)) (lf 1564859) (lf 131407277777095) (lf 3309867)) (node (lf 12148088997) (lf 12101532530700077023300) (lf 69826572574823) (lf 3260771))) (node (node (node (lf 319495) (lf 16644087928) (lf 319495) (lf 319495)) (lf 16040452267) (lf 186923151433748) (lf 8389369917)) (node (node (lf 46732801122323) (lf 17046839422) (lf 46732801122323) (lf 46732801122323)) (lf 16711622809) (lf 1144037465621381278) (lf 3178765)) (node (node (lf 6375612447) (lf 15033172058) (lf 6375612447) (lf 6375612447)) (lf 12819341489) (lf 66528037642281) (lf 3162431)) (node (lf 15503515811) (lf 12175256455500821782594) (lf 132507192090799) (lf 3441009))) (node (node (node (lf 237573) (lf 12483354682) (lf 237573) (lf 237573)) (lf 3959857203) (lf 14564270233) (lf 14093884496544365527102)) (node (node (lf 1253401) (lf 109962437656616) (lf 1253401) (lf 1253401)) (lf 104466222637226) (lf 123710025113761) (lf 3227927)) (node (node (lf 14966841503) (lf 138553901154406) (lf 14966841503) (lf 14966841503)) (lf 1153025970829459632) (lf 16712016073) (lf 3424585)) (node (lf 128104984289445) (lf 14027432133) (lf 9372022478413690945710) (lf 3506553))) (node (node (node (lf 385031) (lf 16644104312) (lf 385031) (lf 385031)) (lf 103916265447589) (lf 51133398294557) (lf 141304358904033)) (node (node (lf 50031738724379) (lf 128654940913716) (lf 50031738724379) (lf 50031738724379)) (lf 12685107357) (lf 13060772241828601151522) (lf 3195173)) (node (lf 6644080675) (lf 11953868503918561476612) (lf 15973834954) (lf 3539285)) (node (lf 837765199746654370) (lf 14027448523) (lf 1153054011328954544) (lf 3506559)))) (node (node (node (node (lf 1089541) (lf 1089620) (lf 1089541) (lf 1089541)) (lf 3154468903) (lf 123709085573321) (lf 8389615723)) (node (node (lf 663569) (lf 15033573472) (lf 663569) (lf 663569)) (lf 1515673) (lf 69825498701855) (lf 3285391)) (node (node (lf 12684861595) (lf 131954818023496) (lf 12684861595) (lf 12684861595)) (lf 1564847) (lf 130857454854310) (lf 3391797)) (node (lf 56627600613411) (lf 12101532530700077023240) (lf 69826572574767) (lf 3424615))) (node (node (node (lf 1368199) (lf 17046741118) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 1827033) (lf 17181941948)) (node (node (lf 46732801187861) (lf 109961363914776) (lf 46732801187861) (lf 46732801187861)) (lf 34638710399003) (lf 53332689952801) (lf 3293453)) (node (node (lf 4228112407) (lf 16643981402) (lf 4228112407) (lf 4228112407)) (lf 12819308705) (lf 16712016103) (lf 3547567)) (node (lf 22542605918217) (lf 1679437) (lf 140203907735759) (lf 3539313))) (node (node (node (lf 630813) (lf 1106004) (lf 630813) (lf 630813)) (lf 3959840787) (lf 136903761928345) (lf 140203773386943)) (node (node (lf 10330320810210796666888) (lf 126455112319016) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 104466155389082) (lf 123709890896033) (lf 3424537)) (node (node (lf 53328528777241) (lf 138554169589866) (lf 53328528777241) (lf 53328528777241)) (lf 1153024871049330848) (lf 132506789159081) (lf 3195211)) (node (lf 8560118009301034123400) (lf 1695823) (lf 62129856913457) (lf 3375485))) (node (node (node (lf 647215) (lf 17046757502) (lf 647215) (lf 647215)) (lf 12752191654) (lf 68725987057749) (lf 17249050873)) (node (node (lf 10404368998033204142098) (lf 139650057355316) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685058221) (lf 15570862244) (lf 3227943)) (node (lf 6644129827) (lf 56629748359235) (lf 8389533803) (lf 3490139)) (node (lf 3288703013) (lf 14966972619) (lf 203417839222834) (lf 1089543))))) (node (node (node (node (node (lf 286725) (lf 10200743941) (lf 286725) (lf 286725)) (lf 11879686315) (lf 1712209) (lf 206716307046456)) (node (node (lf 1302663) (lf 12080021521) (lf 1302663) (lf 1302663)) (lf 1515577) (lf 68725718556701) (lf 17249018097)) (node (node (lf 2214830107) (lf 126456320278586) (lf 2214830107) (lf 2214830107)) (lf 139100905971885) (lf 61029808365639) (lf 3457321)) (node (lf 29139809902627) (lf 127007486189767) (lf 8389533741) (lf 3318163))) (node (node (node (lf 1122437) (lf 15435874309) (lf 1122437) (lf 1122437)) (lf 7449600047) (lf 132506252353741) (lf 8523833403)) (node (node (lf 1812111379) (lf 16107044881) (lf 1812111379) (lf 1812111379)) (lf 12416622761) (lf 15101321423) (lf 3449251)) (node (node (lf 12684861589) (lf 15033172052) (lf 12684861589) (lf 12684861589)) (lf 12819325103) (lf 66528037642343) (lf 3211577)) (node (lf 10847144907794593103878) (lf 8560262138234951729288) (lf 69826438324271) (lf 3178861))) (node (node (node (lf 110512261243017) (lf 10200743943) (lf 110512261243017) (lf 110512261243017)) (lf 11879702697) (lf 1826967) (lf 2089087)) (node (node (lf 98966516703364) (lf 128653061865496) (lf 98966516703364) (lf 98966516703364)) (lf 32439015923739) (lf 1585320401457250336) (lf 3260687)) (node (node (lf 12819112095) (lf 131956428636256) (lf 12819112095) (lf 12819112095)) (lf 12685090993) (lf 132506789404841) (lf 3162439)) (node (lf 89464347826474012186542088) (lf 663629) (lf 140203773485263) (lf 3506547))) (node (node (node (lf 1417373) (lf 15435874311) (lf 1417373) (lf 1417373)) (lf 33538661720085) (lf 1810525) (lf 140203706269886)) (node (node (lf 7969822190145161576596) (lf 139649252048936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570860077) (lf 9445746397715736690848) (lf 3195163)) (node (node (lf 15100813469) (lf 138555109113976) (lf 15100813469) (lf 15100813469)) (lf 6644359235) (lf 7449960523) (lf 3211601)) (node (lf 58827831861283) (lf 5302214727) (lf 132507191877809) (lf 3506557)))) (node (node (node (node (lf 548871) (lf 12080021509) (lf 548871) (lf 548871)) (lf 12685025453) (lf 62128917192781) (lf 140754200363224)) (node (node (lf 1695903) (lf 13422362641) (lf 1695903) (lf 1695903)) (lf 66524279021593) (lf 123160135041180) (lf 3162371)) (node (node (lf 2214830101) (lf 138550948364346) (lf 2214830101) (lf 2214830101)) (lf 69823216705583) (lf 13208337187768711561254) (lf 3195179)) (node (lf 12148056227) (lf 1646665) (lf 62129856929895) (lf 3473761))) (node (node (node (lf 1105927) (lf 16107044869) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 51132995510293) (lf 2072701)) (node (node (lf 1220629) (lf 16912449553) (lf 1220629) (lf 1220629)) (lf 136901614280857) (lf 140202833862815) (lf 3383707)) (node (node (lf 2214846491) (lf 16643981396) (lf 2214846491) (lf 2214846491)) (lf 140200551866527) (lf 66527500754985) (lf 3440955)) (node (lf 15503532199) (lf 58829979623499) (lf 132507192090855) (lf 3309935))) (node (node (node (lf 237585) (lf 12080021511) (lf 237585) (lf 237585)) (lf 16174686381) (lf 16711950553) (lf 1720444884831944766)) (node (node (lf 10671562903) (lf 139648178307096) (lf 10671562903) (lf 10671562903)) (lf 94905178115550791936065562) (lf 141302345490653) (lf 3277077)) (node (node (lf 14966579355) (lf 128658296356966) (lf 14966579355) (lf 14966579355)) (lf 17248526513) (lf 16712081641) (lf 3342663)) (node (lf 128104984289447) (lf 14027432139) (lf 8855513644349823500462) (lf 3424633))) (node (node (node (lf 385041) (lf 16107044871) (lf 385041) (lf 385041)) (lf 11363446580124630417428) (lf 53332555816989) (lf 141304358969585)) (node (node (lf 1269787) (lf 12080332852) (lf 1269787) (lf 1269787)) (lf 11658617006051033448476) (lf 6913024035) (lf 3211553)) (node (lf 2617548835) (lf 46734412128323) (lf 61030076801099) (lf 3424597)) (node (lf 102816082649251) (lf 7449731143) (lf 1085498367650955440) (lf 3408255)))) (node (node (node (node (lf 9518817198302440767492) (lf 13422362629) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719399) (lf 101553901350691461298487312) (lf 1153058409375531192)) (node (node (lf 139273) (lf 737297) (lf 139273) (lf 139273)) (lf 12416622745) (lf 69825498701915) (lf 3227907)) (node (node (lf 6241361941) (lf 123158724870216) (lf 6241361941) (lf 6241361941)) (lf 12819325103) (lf 131407277777063) (lf 3178801)) (node (lf 12148121765) (lf 12101424440460528091144) (lf 62129856897103) (lf 3309923))) (node (node (node (lf 581639) (lf 16912449541) (lf 581639) (lf 581639)) (lf 12819226791) (lf 186922681532436) (lf 1711436586065559612)) (node (node (lf 29139004497941) (lf 92369177608216) (lf 29139004497941) (lf 29139004497941)) (lf 136901614182553) (lf 1843297) (lf 3195149)) (node (node (lf 2080595991) (lf 15435874394) (lf 2080595991) (lf 2080595991)) (lf 12819341473) (lf 62129453998121) (lf 3211583)) (node (lf 15503581351) (lf 12175328513094859710530) (lf 140203907735783) (lf 3457393))) (node (node (node (lf 368645) (lf 13422362631) (lf 368645) (lf 368645)) (lf 3557187619) (lf 16711884953) (lf 141304358887647)) (node (node (lf 31338296188951) (lf 11274977320) (lf 31338296188951) (lf 31338296188951)) (lf 104466222637210) (lf 123709890961617) (lf 3277079)) (node (node (lf 8191210140627843104918) (lf 139653412798566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1153025970829459616) (lf 16712016041) (lf 3457353)) (node (lf 128105521160357) (lf 14832771277) (lf 1974385) (lf 3539321))) (node (node (node (lf 647175) (lf 16912449543) (lf 647175) (lf 647175)) (lf 103366442524836) (lf 68725718605901) (lf 17249067249)) (node (node (lf 50031738740763) (lf 131953475846196) (lf 50031738740763) (lf 50031738740763)) (lf 16980091067) (lf 15637979301) (lf 3227941)) (node (lf 2886000675) (lf 13758963909) (lf 15973834922) (lf 3359067)) (node (lf 1053937981860438178) (lf 14027448519) (lf 1007715) (lf 3539327)))) (node (node (node (node (lf 73733) (lf 737285) (lf 73733) (lf 73733)) (lf 4228243499) (lf 132505178595529) (lf 8389615707)) (node (node (lf 1187977) (lf 15435874321) (lf 1187977) (lf 1187977)) (lf 2039993) (lf 69825364451407) (lf 3293443)) (node (node (lf 14832345243) (lf 136352864600136) (lf 14832345243) (lf 14832345243)) (lf 1564831) (lf 127558852591782) (lf 3424565)) (node (lf 56628003282983) (lf 12101532530700077006856) (lf 69826438324327) (lf 3457383))) (node (node (node (lf 1630343) (lf 139271) (lf 1630343) (lf 1630343)) (lf 62125695688745) (lf 1777863) (lf 140754468700348)) (node (node (lf 83417800140907063963435012) (lf 10201235480) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33539064487963) (lf 1585320401457348688) (lf 3326221)) (node (node (lf 6375596055) (lf 16912449626) (lf 6375596055) (lf 6375596055)) (lf 17248542905) (lf 15638257865) (lf 3178821)) (node (lf 57727649128487) (lf 5436448843) (lf 140203907735727) (lf 3359091))) (node (node (node (lf 9887797121271134814212) (lf 737287) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1482805) (lf 52233044189211) (lf 140754603065566)) (node (node (lf 10330428896601853558792) (lf 128654135607336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1548349) (lf 9445746397716005191888) (lf 3473689)) (node (node (lf 10625473221738958618640) (lf 139653681234026) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4765294659) (lf 136904835670185) (lf 3260747)) (node (lf 8560118009301034107016) (lf 5436465227) (lf 7584161873) (lf 3391869))) (node (node (node (lf 9961593105864873607174) (lf 10200743953) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12752191638) (lf 53332555767837) (lf 141304224686305)) (node (node (lf 102815008792731) (lf 109963645616186) (lf 102815008792731) (lf 102815008792731)) (lf 12685058205) (lf 1605796) (lf 3260711)) (node (lf 11208532131) (lf 56630151028807) (lf 7584178221) (lf 3178845)) (node (lf 401453) (lf 16040714443) (lf 2039929) (lf 139269))))) (node (node (node (node (node (lf 548869) (lf 10201636888) (lf 548869) (lf 548869)) (lf 11611234469) (lf 62128917192783) (lf 206716307046456)) (node (node (lf 1433735) (lf 12080783412) (lf 1433735) (lf 1433735)) (lf 31339638497305) (lf 105180088500219139439820828) (lf 17249018081)) (node (node (lf 1946378261) (lf 128655343566906) (lf 1946378261) (lf 1946378261)) (lf 139100905971869) (lf 61029808136231) (lf 3506473)) (node (lf 29140078370853) (lf 15503794375) (lf 1639371844128178220) (lf 3375457))) (node (node (node (lf 1220741) (lf 15436128358) (lf 1220741) (lf 1220741)) (lf 11879702699) (lf 132506252353737) (lf 8255266907)) (node (node (lf 3422724115) (lf 16107315312) (lf 3422724115) (lf 3422724115)) (lf 12416622745) (lf 17114603743) (lf 3482023)) (node (node (lf 14832345237) (lf 15435874388) (lf 14832345237) (lf 14832345237)) (lf 12819325087) (lf 62129454243913) (lf 3227961)) (node (lf 11342766243) (lf 8560262142083443769480) (lf 69826438291535) (lf 3309933))) (node (node (node (lf 6198790635083801870468) (lf 10201653272) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 132503030849705) (lf 14966907031) (lf 69826438225983)) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (lf 67623924883483) (lf 1585320401323032608) (lf 3293455)) (node (node (lf 14966595743) (lf 136354475212896) (lf 14966595743) (lf 14966595743)) (lf 12685090977) (lf 136904835915977) (lf 3211591)) (node (lf 89464347826477860678582280) (lf 6241755205) (lf 140203773485231) (lf 3252619))) (node (node (node (lf 1679533) (lf 15436144742) (lf 1679533) (lf 1679533)) (lf 93089501971846011145191444) (lf 53332555817045) (lf 141304359002361)) (node (node (lf 7969822186296669536392) (lf 102266661453876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860061) (lf 9445746396616225063072) (lf 3244315)) (node (node (lf 15100813465) (lf 139654620758136) (lf 15100813465) (lf 15100813465)) (lf 6644392003) (lf 7449960491) (lf 3342673)) (node (lf 10994520702001000833058) (lf 6375989323) (lf 132506789224625) (lf 3539325)))) (node (node (node (node (lf 286739) (lf 12080685108) (lf 286739) (lf 286739)) (lf 12684992677) (lf 62128917192777) (lf 140754200363192)) (node (node (lf 1695919) (lf 13422960712) (lf 1695919) (lf 1695919)) (lf 1405189058262794264) (lf 138553297830044) (lf 3187075)) (node (node (lf 4093911069) (lf 139650460008506) (lf 4093911069) (lf 4093911069)) (lf 69823216705567) (lf 13208364209916567142438) (lf 3244331)) (node (lf 99517413531813) (lf 44535120453641) (lf 69826572574827) (lf 3490145))) (node (node (node (lf 73735) (lf 16107217008) (lf 73735) (lf 73735)) (lf 11745452199) (lf 186923151433796) (lf 8389615677)) (node (node (lf 29138736029715) (lf 16912621692) (lf 29138736029715) (lf 29138736029715)) (lf 12416524441) (lf 17114587343) (lf 3178761)) (node (node (lf 2214846487) (lf 16912449620) (lf 2214846487) (lf 2214846487)) (lf 17114325167) (lf 57731273269289) (lf 3522875)) (node (lf 11745419427) (lf 58829979639883) (lf 140203907735787) (lf 3342703))) (node (node (node (lf 368657) (lf 12080701492) (lf 368657) (lf 368657)) (lf 16174686377) (lf 15101272217) (lf 14093884496544365527102)) (node (node (lf 1253527) (lf 98967321215016) (lf 1253527) (lf 1253527)) (lf 94905178124557991190806554) (lf 123710025212065) (lf 3162391)) (node (node (lf 12819095703) (lf 131956831289446) (lf 12819095703) (lf 12819095703)) (lf 12416589985) (lf 16175145161) (lf 3375433)) (node (lf 128105521160359) (lf 13758980293) (lf 9372026984762365821102) (lf 3449251))) (node (node (node (lf 647185) (lf 16107233392) (lf 647185) (lf 647185)) (lf 11363464594523139899412) (lf 51133398294605) (lf 141304358969569)) (node (node (lf 50029859676187) (lf 123157382692916) (lf 50029859676187) (lf 50029859676187)) (lf 12685107381) (lf 7181459523) (lf 3244321)) (node (lf 2885984291) (lf 46734412161093) (lf 61030076801067) (lf 3473749)) (node (lf 129205167055019) (lf 7449862223) (lf 1153054011731607728) (lf 3441023)))) (node (node (node (node (lf 1335431) (lf 13422862408) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 123709085573325) (lf 1153058409375531192)) (node (node (lf 270353) (lf 1187930) (lf 270353) (lf 270353)) (lf 16711622837) (lf 53332690034719) (lf 3252619)) (node (node (lf 10805813403) (lf 126457259802696) (lf 10805813403) (lf 10805813403)) (lf 12819325087) (lf 128108608413863) (lf 3309873)) (node (lf 6641602578041397330052) (lf 99135754491495030974873608) (lf 62129856897071) (lf 3359079))) (node (node (node (lf 1122439) (lf 16912523388) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 1531274456545656852) (lf 141304224522429)) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (lf 1531963) (lf 53332690051153) (lf 3244301)) (node (node (lf 4228112411) (lf 15704342618) (lf 4228112411) (lf 4228112411)) (lf 17248542909) (lf 66527500509225) (lf 3277119)) (node (lf 8486285992611741450374) (lf 129206509478091) (lf 132507192058063) (lf 3482023))) (node (node (node (lf 630789) (lf 13422878792) (lf 630789) (lf 630789)) (lf 3557187603) (lf 123709622395033) (lf 141304358887615)) (node (node (lf 18143619751945) (lf 11275026472) (lf 18143619751945) (lf 18143619751945)) (lf 855787295844155546) (lf 141302345474265) (lf 3326231)) (node (node (lf 1318945) (lf 131957099724906) (lf 1318945) (lf 1318945)) (lf 1153025970829394080) (lf 15638012073) (lf 3490121)) (node (lf 6789194545579406164104) (lf 14832738501) (lf 7584211025) (lf 3187075))) (node (node (node (lf 385055) (lf 16912539772) (lf 385055) (lf 385055)) (lf 103366442524820) (lf 68725718605853) (lf 17249067233)) (node (node (lf 50031738707987) (lf 136351522422836) (lf 50031738707987) (lf 50031738707987)) (lf 103916399665309) (lf 1900740) (lf 3309861)) (node (lf 3422871587) (lf 112163609419908) (lf 130857655943338) (lf 3391835)) (node (lf 3020251173) (lf 14966989007) (lf 1007667) (lf 57349)))) (node (node (node (node (lf 172037) (lf 1089626) (lf 172037) (lf 172037)) (lf 7449468971) (lf 132506252353743) (lf 8389615675)) (node (node (lf 1319057) (lf 15436226662) (lf 1319057) (lf 1319057)) (lf 12416524441) (lf 69825364451359) (lf 3326211)) (node (node (lf 10805813397) (lf 138551887888456) (lf 10805813397) (lf 10805813397)) (lf 2089151) (lf 1071984270166769830) (lf 3506485)) (node (lf 56628003266595) (lf 114912455614661) (lf 61030076833871) (lf 3506535))) (node (node (node (lf 40134926082057) (lf 1187847) (lf 40134926082057) (lf 40134926082057)) (lf 62125695672361) (lf 1777815) (lf 140754468700348)) (node (node (lf 83418980732527781374738436) (lf 10201284632) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 33539064422427) (lf 12986944728738600452128) (lf 3162383)) (node (node (lf 6375858207) (lf 17046683738) (lf 6375858207) (lf 6375858207)) (lf 12819243169) (lf 15638257833) (lf 3195205)) (node (lf 89462576903014139050622984) (lf 5167996997) (lf 140203773485287) (lf 3391859))) (node (node (node (lf 1286289) (lf 1106010) (lf 1286289) (lf 1286289)) (lf 31339638579221) (lf 12765696389844770185290) (lf 140754603065534)) (node (node (lf 10330428900450345598984) (lf 131952670539816) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33539064504365) (lf 8302034753247350751392) (lf 3490073)) (node (node (lf 10625756950164884652048) (lf 136355548954736) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5033730115) (lf 9150666052579047833768) (lf 3342667)) (node (lf 1400875) (lf 5436465223) (lf 13577312605488242360368) (lf 3416479))) (node (node (node (lf 1302673) (lf 10201735192) (lf 1302673) (lf 1302673)) (lf 12349390998) (lf 68725987057741) (lf 17249050865)) (node (node (lf 10604478619) (lf 12482936890) (lf 10604478619) (lf 10604478619)) (lf 16980091061) (lf 15570862244) (lf 3375401)) (node (lf 11476967587) (lf 12027628456416746422278) (lf 8389484621) (lf 3277149)) (node (lf 4094009381) (lf 14966972615) (lf 25233924200) (lf 1187845))))) (node (node (node (node (node (lf 155655) (lf 11274616837) (lf 155655) (lf 155655)) (lf 12684992683) (lf 53331750395977) (lf 141303956185273)) (node (node (lf 1695879) (lf 12482723857) (lf 1695879) (lf 1695879)) (lf 66524279119913) (lf 139103322218701) (lf 17248952545)) (node (node (lf 4093878299) (lf 131953878499386) (lf 4093878299) (lf 4093878299)) (lf 9298010295745849426076) (lf 13208364209916567371846) (lf 3522857)) (node (lf 10773096719422698307588) (lf 15503843527) (lf 1639378441197944876) (lf 3408225))) (node (node (node (lf 1351813) (lf 15704342533) (lf 1351813) (lf 1351813)) (lf 11879702695) (lf 8265082710607389065360) (lf 8255266875)) (node (node (lf 1812127763) (lf 16643981329) (lf 1812127763) (lf 1812127763)) (lf 16711622837) (lf 15101321375) (lf 3514795)) (node (node (lf 14832607389) (lf 15704342612) (lf 14832607389) (lf 14832607389)) (lf 17114325179) (lf 62129454243881) (lf 3359035)) (node (lf 11745435815) (lf 8560262142083443753096) (lf 69826438291503) (lf 3342701))) (node (node (node (lf 7379382255801213173892) (lf 11274616839) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16174686383) (lf 122060287819926) (lf 1720444884832075870)) (node (node (lf 1252017190627065862) (lf 136349643374616) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 94905178124558541550665770) (lf 123710025212121) (lf 3326223)) (node (node (lf 10671579287) (lf 138553498501216) (lf 10671579287) (lf 10671579287)) (lf 17248526521) (lf 136904835915945) (lf 3227975)) (node (lf 89464347826477860678565896) (lf 630853) (lf 140203773452495) (lf 3375481))) (node (node (node (lf 918828892453732484) (lf 15704342535) (lf 918828892453732484) (lf 918828892453732484)) (lf 11363464596172608782372) (lf 53332555817037) (lf 141304359002353)) (node (node (lf 7969822190145161576584) (lf 109963242962996) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723570810925) (lf 7181492323) (lf 3277083)) (node (node (lf 8264866511433774596240) (lf 139654889193596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1613893) (lf 7181459531) (lf 3375445)) (node (lf 10994736874783114616866) (lf 7449731147) (lf 1153054011731804368) (lf 3359103)))) (node (node (node (node (lf 548883) (lf 12482723845) (lf 548883) (lf 548883)) (lf 1433647) (lf 101553310987325458780586000) (lf 140754200232120)) (node (node (lf 927837191354318982) (lf 688145) (lf 927837191354318982) (lf 927837191354318982)) (lf 1515701) (lf 1826911) (lf 3195139)) (node (node (lf 6241394717) (lf 13422461000) (lf 6241394717) (lf 6241394717)) (lf 1432179320012783646) (lf 13208364209366475784230) (lf 3260715)) (node (lf 11611218085) (lf 57729796874309) (lf 62129856929839) (lf 3514795))) (node (node (node (lf 188423) (lf 16643981317) (lf 188423) (lf 188423)) (lf 12819226795) (lf 1531274456545656852) (lf 68727731888189)) (node (node (lf 46730922074131) (lf 17046683665) (lf 46730922074131) (lf 46730922074131)) (lf 16711622825) (lf 17114587295) (lf 3227913)) (node (node (lf 4228128799) (lf 17046683732) (lf 4228128799) (lf 4228128799)) (lf 17114325151) (lf 66528037642313) (lf 3277117)) (node (lf 127005338427555) (lf 58829979607107) (lf 132507192090831) (lf 3375473))) (node (node (node (lf 630801) (lf 12482723847) (lf 630801) (lf 630801)) (lf 8855234388183685070992) (lf 16711885001) (lf 1720444884026638398)) (node (node (lf 1302679) (lf 102265856147496) (lf 1302679) (lf 1302679)) (lf 103916399583387) (lf 141302345490641) (lf 3211543)) (node (node (lf 14966579351) (lf 136354877866086) (lf 14966579351) (lf 14966579351)) (lf 855787295642878112) (lf 16175145129) (lf 3408201)) (node (lf 101716705222821) (lf 14832738507) (lf 9372026984762097385646) (lf 3473785))) (node (node (node (lf 253959) (lf 16643981319) (lf 253959) (lf 253959)) (lf 11363464596172608667668) (lf 68725718605909) (lf 17249067257)) (node (node (lf 50029725442067) (lf 126455917625396) (lf 50029725442067) (lf 50029725442067)) (lf 12685107373) (lf 7181459491) (lf 3277089)) (node (lf 3422855203) (lf 11953832472922519257092) (lf 109412288176132714901618730) (lf 3490133)) (node (lf 129205167022243) (lf 100949364644900102929465414) (lf 9445818464106941382832) (lf 3473791)))) (node (node (node (node (lf 10872733828) (lf 688133) (lf 10872733828) (lf 10872733828)) (lf 7449485359) (lf 132505178595533) (lf 8523849851)) (node (node (lf 401425) (lf 15033171985) (lf 401425) (lf 401425)) (lf 1515689) (lf 69825498701903) (lf 3260675)) (node (node (lf 10537361557) (lf 128656283091016) (lf 10537361557) (lf 10537361557)) (lf 17114325179) (lf 130857454854342) (lf 3375413)) (node (lf 1368103) (lf 12101532526851584983048) (lf 69826572574799) (lf 3408231))) (node (node (node (lf 1237127) (lf 17046683653) (lf 1237127) (lf 1237127)) (lf 16040583343) (lf 1531274456545656852) (lf 17181941980)) (node (node (lf 46732801155093) (lf 102264782405656) (lf 46732801155093) (lf 46732801155093)) (lf 34638710399019) (lf 53332690051105) (lf 3260685)) (node (node (lf 6375596059) (lf 16107044954) (lf 6375596059) (lf 6375596059)) (lf 12819308721) (lf 16175145191) (lf 3350935)) (node (lf 1384489) (lf 13826097355) (lf 132507192058031) (lf 3506545))) (node (node (node (lf 368669) (lf 688135) (lf 368669) (lf 368669)) (lf 3959840803) (lf 136904298930329) (lf 141304358756543)) (node (node (lf 31338296188949) (lf 123156577386536) (lf 31338296188949) (lf 31338296188949)) (lf 103366643761306) (lf 123709890961569) (lf 3408153)) (node (node (lf 53328528793625) (lf 136355146301546) (lf 53328528793625) (lf 53328528793625)) (lf 1153025970560958624) (lf 136905372803241) (lf 3162443)) (node (lf 8560118009301034123428) (lf 990906280989769924) (lf 7584210993) (lf 3219847))) (node (node (node (lf 647199) (lf 17046683655) (lf 647199) (lf 647199)) (lf 101167217803412) (lf 53332555767885) (lf 141304224751857)) (node (node (lf 10404224882845128286226) (lf 138550545711156) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021045) (lf 1900708) (lf 3211559)) (node (lf 6644097059) (lf 1630279) (lf 15772237994) (lf 3440987)) (node (lf 368683) (lf 16040730831) (lf 811059) (lf 1105925)))) (node (node (node (node (lf 303109) (lf 15033171973) (lf 303109) (lf 303109)) (lf 4228243495) (lf 123709085556937) (lf 8523833451)) (node (node (lf 1450129) (lf 15704342545) (lf 1450129) (lf 1450129)) (lf 16711622825) (lf 12913153249393756454942) (lf 3350935)) (node (node (lf 12684894365) (lf 139651399532616) (lf 12684894365) (lf 12684894365)) (lf 17114325167) (lf 130857387475110) (lf 3522869)) (node (lf 10846892702916925472774) (lf 128107132035271) (lf 61030076833839) (lf 3539303))) (node (node (node (lf 79791760533807327459983364) (lf 1105937) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11215841098488869093392) (lf 14967054535) (lf 16980345020)) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (lf 34638576115739) (lf 1585320401457348640) (lf 3211535)) (node (node (lf 10805829787) (lf 126458870415456) (lf 10805829787) (lf 10805829787)) (lf 17248542897) (lf 136905372803303) (lf 3227973)) (node (lf 89464347826477860678582308) (lf 630859) (lf 131407411994831) (lf 3424627))) (node (node (node (lf 1417361) (lf 15033171975) (lf 1417361) (lf 1417361)) (lf 33538661834789) (lf 12765696389844770185242) (lf 140754602934462)) (node (node (lf 10330428900450345582600) (lf 136350717116456) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33539064504349) (lf 9445746397716005191840) (lf 3522841)) (node (node (lf 15100813471) (lf 138554572243056) (lf 15100813471) (lf 15100813471)) (lf 6644342851) (lf 1925227) (lf 3359055)) (node (lf 58827831877675) (lf 6376005711) (lf 132507192074417) (lf 3441021))) (node (node (node (lf 1433745) (lf 11274616849) (lf 1433745) (lf 1433745)) (lf 104465954029718) (lf 68725987057693) (lf 17249050849)) (node (node (lf 12483526811) (lf 12482986042) (lf 12483526811) (lf 12483526811)) (lf 16980091053) (lf 1892455) (lf 3408169)) (node (lf 11476983971) (lf 12027736546106338197510) (lf 8389484589) (lf 3342685)) (node (lf 368677) (lf 16040714439) (lf 206716307046456) (lf 1089553))))))
set_option maxRecDepth 524288 in
private def p2470634 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x201c336882302ba0fcc41b84930032202c128826b0e2e1c6435586a10fce1bfc32881bd0386176410b824080331fdc00c8a01136119b640380d100a61fec00f801d003613fc1f988370cda207c24989891016094413587170e321aac35087e70dfe19440de85910b4e09024c4c29b0fee00644d889ff046606d40bd86fd84e609dc17d80c08cdb007c00e801b089619b4405825104d61c5c38c86ab0d421f9c37f8a071312070a336c01f00360a54308860f0a42281c0e186fd0fcd0fce14d8a02873f112c33684a509c6111c1f9860b073e0e220ddc29f0376208c0e5c1ab04f906ee02887fb003e00743fa81cb106e05742498a0d1016094413587170d561f9c32885a5037528363fb80191362282e0d280169413008400e8432940f1a0432485911055072e14f81550cde0c7413f8357039618324eec2a70c191a6600180d30266031402880010fea031c36786d10d221a5437186c101ee277434c8822936f124c32546998d3226dc40349ff851e09ea4dbc7f7003227fc4db8a018362005a34cc1ab13da202c128801f003a06ac34c49dd93ba280440349dd852e2774502c83714070c7413d4a018a5627fe00f801b058b0b140e149cd939a1c0a4fcc021003a1d9c4df49dd8ff61fd430087c70d561f9c325864907da06ea38fc2f70c711bee0c884f68df327d4133469993da27e2217c6790c7106ee2d3807a83431aa438f40038376201c0cb80d302660314028800300021fd42178521018e1b3c36989ed0d221a6440586e30df603dc07c819f03420944314821913ba20bc37c866a93fb09340ec49fb93e61da24eec521032e007c00e8523105609344ee89f9901627de13589f58e3227ce35089f18f9218024f7c2ff00cd10be0dd8807032e034c09980c500a21fec00180010fea031c36686cf0da61a3434886990dd21b8c37d80f701f2067c314821f13da202c12889ef105e0a7c335827f0e2e1c7435586a70fce1dbc0ae831d085e192c41b49ef803e007430187c90fba1c6413549ed852209f24f5c6a70edd27a633c860e938f19bc33c89c693cf09ac4f2c76f0f1e1c724f1c74f13c31f743b449df8c4620da4eec2a30322075a4edc64913b31f1c4ebc7e90fcd27560c8827293a7141c4e8c9ab0f8d273e1bd8506939b1ed43e749c7906e185c4194727883a138237cc7170d561c9c4d8880b04a20a6c13f83090c1a0b1c33c82e110650af632487e70d561f1c30041e58f8a1be20ddc1e50a4206ec0cb80d30266031402887fb00021fd44db882f018e26c436786d110161a4434a86e30d8203dc07c82510cd618a438b86ab0e4e0af403d821f058e0b8441989c38cf226e614d860c857b065c4db82bd105d26de29589c7104526ce335880a8eab0b1c3a4c6ab0e4d0af61ec87fd0fee0a6c13f831b0632023a0f2c1bb032e034c09980c500a2007c00d80010fea031c36686cf0da21b4c34686910d2a1a6437186c10df61d2407b80f90c52079441789b1101619ac38c86a10dfe0af40e3466b84a2140600f801d04d50b0e14d860e857b065c4d8880b04a21fec3fa821300f60b0c4e186ab057a0c2414d827e858708e40aa82db05c220cc14d867906b10af611c81550e4e1f9c16382db05360af41ac41e58ff6007c00d87f503ca066c03d82c3038e0b164dc870285871c4c37486050f961a8c3c4805300a21fec0ae82410922101425d8465102d07960cb8021003e006c00280030fea208c0d181e500f2084c409837f038e0e5c1328704858314e430542bd8cde1a0c41b882b0b2e1922132c6a70ea907961c289b68377065c0698133018a007c00e821903ca0b0416182bd058a06ec4e689b30a42149c29685010a5620ac409882f1362202c13287170d561f9c22786490c1619ac41b49b38266079415e82c301a603144d949cd8266086400180010fea068c37d86990da6031a4d9c01f003a006c0e386ff0e061a8435287190f9e26ca4e5c2a713931a0c30649c78a4214d440989bd870a146a3a3c7c50e8d06ee099821903ca0b1415e82c30582034c0dd89bc938b139c2fc49c3803e007438b87c7136709944d9880a93830a3c4da49bd8432065c06280530ff6007c00e800300021fd406386cf0da21b4c34886950d321c2c36086fb03ce01ec0d183d90b3a26f441789b11016099438e86a70ede008400e89bf8866205a4dec7fd0fee18143e382810d561f9c3248837065e0cb404749bb8ea626e635287cf0c0526de29d851a9337266c38c442f8042007425b842f102d26d617e8358936726c4302882e93630a5413e49af8cd21c3e17e863883cb014c0288003000203dc0f286e70f521c3a4d6c25105c2099a4d5c7e90f2926a61ea8066934f16042c1805a934b0f3c31b49a387fe08dc04749a18cd218da37ec7e90df9267e0be84fa933b16e4333865a93371f743e44999917e02dc476479b8f6a1e6a430c0ab086120864308821002d265e19382d2932b19a431c4993864e198a4c8c6530c71263e30d8930931b02c4218498b8d561d9a4c4c5210c15261e3108930930b17142e1808e93071afc4c0c05b0d221aca4bfc58b0a111a2e345801292fb004c02d868b0faa1ac24bdc2ed05a525e6009807b0d1e1f5c35f49778d7e01ea4bac6a30fbd25ce3dd87e90f8d25c629185fe92df06ac28d496d830213ea4b5c5230bf925a6477852311e5) (q (ReplayFast.packedGroup 6 0x6ac0ec49ef860227ba527c3d109e9293614b827894932924525c4870c6d292631b8639091227ba4c2c387130928f61ea8374946716dc2f74a27813a028444c844b09c5288e1428a13807a037a508c4931271283e18e865e941311542714a0785fa09d238cc3830a2d106e20d871893e709341a849ed831213da4efc7c90bf9271e0d2827c937f1fb44d9ca2d0bf91d4e3da87528d4b1d4c35287cf0bf926262518381088d26162da85168ff706c413e47f7831613da3b7c9e10f911d3e10680668e6b0a8430746ff8556183a36ec9d70fb11a86229861088371f7437f40519316191a001c07b061e1b0c3d487348003000c41780c5000201441418289101619344ff880f130a277a028c003105e180400080c5141e20dc4c285f5003e00743e486a10e3209ac5114001800620bc000828913e6008400e8769137d0006001882f018a202c4ff831d106e1ff43fb831b0632023c147827d0612000414588070356208c028841b0bfa1f1c35587e70c92164441586cd83221a9e2a784f680a30cd44ea4001800620bc062880b13fe0c7441b830900a21fec00e801b00021fd430087c70fa21aac35387e70dba192c06f813b1466031c0ae86cd0faa1ba21efc3df14791c1e1518a1c8d8f090c1a746a380420074503469f85da09ca288c07b0d3e1b1a1cfc2e10591050e20684c281a71dc40d0826e8007031400180d3138e1442069c9c701a6207c22581431421034e4e385f50042007c00e881708661dbc353871d04d6202c15386a3130a20dc3268a268007031400180d3073e1446141860d0a2227b44054511850618342908511089e204c40b844b103e0344010801d00361c1c21b87690d421d3c1cd840d1056155c29f89888e0f118c23c870710651446141860e873f008400e86850cf219bc40f8833106e205c23c84370ed21a843c38a33097d000e00180c514120e7c225881f102e144418486a38d461dbc353871d0536193450989b3101d1a8e010801d086e118c23c86371065144628883f3106d1446225881f102e008400e8511086e1d9c35587e71466192a288c01f003a118c23c88330c760b6c17e82f31016203c13782510e360b24351872a873f282416141438ffa1fdc25284470c16197c32d89a30a22050c1cf4a438b4a191a504c0c50042007434286790cde1a0c40f8833106e20ac504844f102e204c23c840d086e1da43508787097628ce249881a9413008400e801b1412204c206881708f210dc3b486a10e9e1e1c1c984bb06ee123c2234a098aa2264614d86108e0f0bf431d46a98d521c1a380c7cd0e01000e07589910005106e29085290a462754409882b0662106c2f849f9863a27fa4f6c28513d925d64ba871a93db154c40346e392ea1daa367c5510c211a5616d89d48c9b0c4413d405383561462002c5510c15000e0018133018a00043fa80c70da21a5436080050c9a1ff43fb87fb0fea014c1458289100e202c4f681ab034e27fc411831d063620dc04783d900f6169c32487e70d5627e2348c5c70cb51936184864d050609ea326c00100a204cc3fa80c70d9e1a4437180f705720c2400180c50c9a288a4f1c3850a2d014e00e801b14650016028813300021fd406386cf0d221b8c07c80f700060314010801b105e001418482b91426202c3268283050a201c02988231486183430785210ab6155c22588131056207c40b840d1412278c1cd4a438d0a19e43378683103e20cc41b882b092611a42c884bf140b191c4eb87848c9b007c00e801b01be09bc02aca390dad00164178051026600043fa80c70d9e1a4437180f901ee1b4434a86c10eb2000c0628021003a290c141864d0c1e112c40f881708ca10dc3b387690d561a843b987e70f0e281402a87fb000a1fd4249845d097a0f6c03d83b30b461942523c233011d291635187888c9b1fec3fa86850cf219bc341881f106620dc415849308d212fc3c286ab0fce19342cb859900f5262e4c587e69487008400e801b01be1b5c36c86a10d461c643b487890cd6202c5098a431476112c40f881708ca10da521c31d0d0a19e441b881f1066124c23484be948314fc3054a3f892e130c51ec3e10c8d28ee153860e94731f7438c4a378a52180a51ac4250ab217c2519c60101be28c63e88a2f8f1e1b724edc9710b22276a287c59b0a1d28b635187ca8dc31f5437043ed8c960fb43244a2b80f603e435f8a298fae1b8a513c623101d28961a382d2944727fc4054a218c0227643254a1f8b2e191a50ec24d06ad286e16d8638943306442aa84f6942f139c3e7879b0a11285633d863694270a5413d47038d4a1c0a001c00301d626464c88985142320dc507c621103526163fe87f7062e0c7c190880f011e187431384ad1066209c33489850cb526464c888370c46185c4078833141b0bcc1694991903618a430d880f10660bcc334865f132219723edc2f30c71000e0018309018a1f6c14d827a940f11e421b4a01855e18324fbc71713631aac3f386468fb7000c18480d302660314028801f003a00043fa882f018e27fc367880b0d221b8c07b82bf13ed1a66301866d8c6617663e481bb8fba1f6a00cc44b0d0a182a001c699105e000c0698133018a014400087f5018e1b3436786d10d1a1a4434a86e90e261b8c36080f7003203e2029c29f0395006602980510ff6007c00e801b0376) (ReplayFast.packedGroup 6 0x1b463e286d08d5f1f1435747598fae1d62385c7d70e151bc63eb86f08e631f5439847098faa1c22364c7cd0d911dd63ee8b028ee71f743ba47298fba1ca2362c7e90d890fbe3f483ee8e731fa43b9472d8e721cb236fc7390dbd02a63c780a88ebf1e3c3bc45f98f8617e2364c7bf0bf11b163dd85f88d871f042fc44f18f2213c235dc79309e10fbe3af83ee81531b24054407b8d8a01ea35bc6c300f5016e35d805a8d6b1ad402d469d8d6e016a009c69d00251a6e34d80128d2f1a5c00946938d26004a0efc62703bd2d2630089448a1f139c28743838a760e0a500c55314012d1e14c8b048483025c120415b812a056a0aec09502b902f600e80bc847f025c11f4187803e061a063c02f018d067e018819e834700c40d1437d80660df21bfc03306fd0dbe010836e86e300841b8440f8132103a01fc01b007d104e04c84128823026420840418036010205dc01d01752d1630b8648953b154454e4b438cf21f6a4dac67913692aae2298aaa947b00a451e438980760e22024c0350091109e05084268853028421440c1804a0302061c0250185093e04f824e808b00d40224047806a011a0b3c09d02cd268e01d89a286eb00a41ba41b5807206d20cac0270329045604e8114968319f43ed4b3f8086039a4e2c3870a3d1ef63ee87bd13892cf62f483f70be1282e1888a0a967728b43004b39808603a23d0c18f03b51c6e3e6871a8d7f1f743d046b38c2e2cd42d0807b0d7e1f5c359857f0afa016a59bc14b05a51af635e807a966b11fc599c2e90c652cc624c864a965f02cc1748268965b044c13446b980b61e0c35c47b588d224823d9c7b30f6a1e2a595c24d0ab217a2347c68f00252ca60628377088d1cfe3e2873e8e7b1f5c39e461388b2184a593c155069d269e3eb86b3134d2c960bf82d096470dcc27e4421884217c2590c59b0c8d2ac62498ab0963f07bc168413f85b606041334115827e04540b345578aae183258ec24d0bd12c6e2a986109633156c54e4a0b90b20a5c13c8819141517be34384250bdd2c5e14b82ed13a92c560338b1386e613d2588c2ed069d2c3e11685728e871f543a14b0d835609e2585c1b105010e0e1c1851a95e31f7c3c4847f15e218ca584c23103e51be62fa86f88913121c2448066960f0d1c19a8278960b0c6c064827a96071ef42fc4a478072291a580c32705012bfe2dd83290cb92bf62a584fc95f708a42f64af9865e12bc32f46bd8faa1af257bc25104cd2bd60f785768ed71f343b546d98f9a1b62579c66f0c1d29063418a408ea31f343a84af1821a12fa577c6730cb52bb618e866295d7064427d4ae98c3e1922573c5bd0cb52ac63108ab095cb27643234ae195c2192a54aca950c8d2a362c8850689ab13545464ae38cea22c2570c9d90bfd2b7e1d4857095bb19e41614adb8fde177456cc7b50f65135626a84c70142027402e8061091619fc2714acf8bfa2a5e3b7842c944f0204030817d0ed30edc2bb44d5898e01740308acf0966135451388a9091a1354231889108922234226876910f927060c8853d09f11da64e08a97114a14bc3b44a979382028404f85f10c72148454b82fd11091da630187c90fba1da42168367152e2b5e4428801108213ec0c5801695ab1f2430149b5813e027415389b48d831b0403d49d393a617f2569c5d90bf92b4629b84f493830a244e08884959f0174030848a958f14bc56384ca959b15342f84acb8cfa17b2564c07b0d861ea4377815a958f1f2c3024ac58cd2283a3c6c78f0f192b0e3e48970958314e427b4abf8cde027c04e831d05360d5a55dcabb11012af630e82e10c652aee528889c95730c9c32e47e78b22191a3d7c7e70fd21eba55bc6dd0c652ad636e8646956716442918ab1937e191a557c31111112ab60dd87869557027404d80cd15530a840734aa78b16139c28344c780c2017426384a509151bfe22986fe954b028404f867d0be1131e030805d098e122a53ec61f14f92a8e29784cb15431f2c2fe4a9f870a151422783a4953b113c3084a93816e09aa265c40d0975131e4588891091e118c26384cb112a2a4c454860f0c160b0444e8a3b110a18842a588a50b220a8443e80b700a210c254ac7ed0f331f343cc4a939122131c54a888508c62a4c54c887d153702dc4fdc9fb08612a6604e809b019a0a640734a97816e295c3014a93813a026c141828915252a5626589c115192a4e43e8a91819a039a547c05d1002033406049c1813e02744e04a8d80c201742464a558cd22952545c31d0cb9291630e86328f9729143e54a8985b618ca543c5350c052a162168a8386ce13ea540c51309ed29fe23184e094fb163432342a9855218324b9c5f912e6180a53dc1b10a3d29e60d8851a94ef199c31c4a758b36141a539c29504e529c629085fc94df166c2844a6d85061802535c4630c7d29a6055827694cf20f43fe8091015e02d44be4a6585b609ca4c1c5890bd51a3e3eb868e8f2b260c03d43b18ade0efc1d846ab8f2a1aac3e385fc94ab027c04e8a5494c702cc13446b18d62016a530c311069d297e2ec860094bb0c5c1aa4a5b816e10c2346c2890c011a2e346868a94b317f405b8a578fa227ac2184a55863a0d5a3d5c0b704d1078e03d85a90d8a1e0c3d541df83be078c22f845d01e203d41d783ab12f91d5e3ea875694a7108c2f84a51852e))) (q (q (ReplayFast.packedGroup 6 0x24ec30087c90f8e1f444f08a3913ae1e345a589770d7a1ba43d1889514b610b421880b913020f045d4489588f611dc4c047a3850e1d1e1288b92896f077c14384b70c021f243e387d113ae1e343238747127616245c2893514fa166c49b8b9b12651d1e325830b061a2d74323877313c209442328bb114de1dd422e842d086212fc00580730ad60ef405c875a896f077c143892d0c021f1c4eb84b70c8d1cf62338980896f16245c28927171629f42cd89250a6e2e421c9cb53072624b449d896309261cf43258bb1096d1cf623287ed0ed6296c25bc73511910e4e1288b530f4622542498499092e248440d885b112624e45a589770d821af439e87470e6a22f414280b7096e279c52d81850ece1db43b886c50ea6068413482df0d620b0c2278911007a0db4203839b072614b41b1837e896f02dc1428251096e11ec23b86b105ba061413787170e3a1b144f58a2f0866288c1af836e96970c2c32485890b462d2a44acb530c8e162444a893916ca2d2e5c28934912b2d4c32385890c960c2c1868251112a24ac43788a708ca2ec453787890f0e1b243b9845d0ad62e144ab489596a6191c2c4864b06160c34128889508ca2ec4161845316962e143c4878711861b243b9856b08b92ec62328251050a02dc52d87670ee21ce40d0845f057209a24f3c285133f02dc4f38a5a912b191c2c489b9112a2e1449348958abe166c5d88b8a8f471fac3b987ed04a20ad43d1892b1272119424986c908ba0ea42b38957170a18e431b8577024e081c118848b03e20f544cf47a38fde2b643f682511766124c24c84971242216c449881d112a2eec29085390a9615445dc8933126e24442c8840d0bba07ec11d86390d7a27bc3d183b90b0d2eee36c876b0c16114c22788bd122202dc51184b714b52ee63f585390f7a24ca5d9c7f10f1a2ecc5c3854b0aa218dc49b891108c6132a5dbc477173d2ece3f8878d0fda1dac5d9846514b60b0c229844f097622e42068b870a9623125d9cb870c6e152c2a88bb2976b132c4624a1b94362bda5d9c4631252132c4874bb18a7e24920efc25111c2234c46a84650926077c46f838f0c8e16245c288db16ee29f446c88dd173714dc4f189851736179a1c7c7ed0fe21dac516878d086210b42fe86010d1a12ec25f80ab071e0a0c459815511a211445c6c0cd01c5077e46a849311a611940ef88db17621d9c4eb8b8d0c8d2ec65d9860f05622ec25d9c453176310c405b88b28e6b114c39a41df908e201c43f825116ee23645d887ed0fd61b243948773175613bc0ef845f08ba03c407a80f307560eb434986b50d820b7418582c6976329f446e853f13712ebe1ad837e975b226c4318794975713b43ba4ba982b613125d3c19b033225e25d2ca1b04d12e8e57285fe9743119c5cfc40709752e761b384f49737293c2134b99850e17fa5cbc299172b033413d4b9385ba0614133416b838e07140b581a2972324a42f4851909ee092c0d88194971f23c45c6c58917092e2e4938a7d12512e162b886370c7226945c24b898b2228142654b878c6e18e427a83d5170b049c2454b8382f613da5c0c0b716ff11942184b7d830213da5bdc54b09ed1856158861496f3152c3054b7789ce166c3ba87eb0c8d2dd629c89b896e714e428b4b718a6216345584b6f8a7613d25b6c23b0bb92dae1868b6986161e525b3c2870c012d963238a7d0b3624dc14d893316c714fc3064b618c8e29f42cd88f30a7e23ba5afc0f512f92d7604c809509852d6e44a80150f052d661b780130e812d5e128877496ab04b4053810301ed2d4e311862912792d460ad8b4f8d3a1bba3adc15b07661d6c3774b4d88c618da5a5c84310f622fc53788bc96071ba40ad4a6f88ca12ec25f83df0d6e1bbc0ad8103021628fe22f84310ed61dda506ca2912ed21e625f8a3f08ee1e5243ac6230c4223fa438c94508d224e21fac3f507fa0e92436c82f128a21bc453895d118e12fc25d815902ae21a620584050f292196145803d038d21764a48469127906be0d7851e90b307bc2b948558af22312428c61b0c3224d2426c4e714dd2126465894911c6247c206803d0731211630e86171219210604d8048907f186c30e88fe906b093c1018572905300dc01c827e902b00ec01c851e90231f140bf82788fbb05f43ee48018a6217fa3f4c5450c211f7610281948faf19fc5244017905a005a3eac8190fa91f3641a87cc8f8b20c43e247c390721f0a3e0c8290f811efe40a87be8f7720343dd47a9900a1ea23c9c8250f251e4640487908f1f20443c74783903a1e0a3bcc31114191cde4008778811f1ffc39b4035804600d2015c7f9005501260118048808b008c02240478046011a01fc093007d01060498040807f00b401f4041805a010200ac015011d005e43680168fab216400b47cd90ea005a3e2c871002d1f0e43c80168f8321a400b47bf90aa005a3ddc84d002d1ea642280168f27219400b47919092005a3c7c851002d1e0e42e80168ef3210400b4737907e005a042c085002d020e0418016807700ec00b40398072005a01ac035002d00ae0158016810f021c00b4037806e005a02dc73700b5004e39b80128dab1cdc36a407b8f0601ea34dc7830d3513c63d484f08d6f1ea435b469d8f521a7234bc7a90d2d1d6e3d4875a8d271f1434947258f8a1c92379c7c50de5) (ReplayFast.packedGroup 6 0x2fc63e487c70e52275c164845b0c952f1e4988b4912460944170846f157a2f1c3ef4b499262248c2378abd0fbe28b45a44b93856a04fc4228b9296072d745c284bf0d7a042c5814bef89262e1425d897713020eec22e4b9384a20b845c986dd1036216c449892108f22af43ec874913ae0b1c324864b07da087424c8bc28dbb11a42498abd0dba192a508c479157a1f7c3ec8a2d13ae1804508864a97272eec5c9892108d2124c55e87d913ae191c4dc85390a9624942c88928972709441708479157a1f7c3ec87e30e361ce44eb878d0a022bdc5b2874704d2060c0588b930926191c22e86c907ce15ac1b28bef10770ecc3ae805b1076004a5f7c3bb09752e4e0588479157a1f8c3c687d913ae1f7c3b5830b061a216c4498b9297772eec490892b0eff11a43be413387ce0d944bc40a78266029c07c477d94be2af209cc139025e03723bdc135179d1d5612882e1157a0f243aa84850212044c16482690e361caa20dc251157a0f2420d8485021e044c597805501bd1216242869d0ef9106e0c2874703f6106c0e344f18792094417084850ef61dfc3be86e100b61d1c0fb857f0e2e068416587d301f217fc006800f0a5613c43624bed802a1e425f5c0150f892fa6300886e97cf2cd44ba8b2e8eab09443aa4b9f88fa2e7a5f2c16d03ea061a5f1c98116a225da5f0c54b13712f7e2cd894e97bb06141364bd586160c3412882e1092e2f525edc29b15392d4624b8b8507be11f45a884c2803715a40f34001803a006c00080da97b31ae45ebc7a50b092f564bb89810afa2d2a5e6c30b061a2f325e9caf70e8e2f460c1897c979b18043e48a390e8e26044bb849717992f3e128874704d21a7405186e701f12f363f687890dd62f344bb49f593ea1e8a5e6c3df02b6130a5e5cbcd050e0a145e58964979b11e455e87df145a1c6c12882e10c0209a44b280b717971cd44654bc986da247a5e3c71b04d202dc5e0456d84a21f7c3ec871b0d921d2416482c702f215b40f38057030a03e4058826c9787094417086b70d7a1b9c5e18abd0902120c35887558e8e07dc3aa8716978709443ef87d90e361d245e182c8978b05b40c34bc384a22d9413480b101f12f0639a88be977f0a1c12882e10f921f1c0dd8a390e522af43d18af716ca09a41e4818301621ac435a86930d8a1b8438484ed01f22ef60f382ca87c312fc32384bb02aa0f841a983570d7a082c37483070202056a5ddc479157a1f8c3c687d913ae1f7c516871b0ed60c2c186825105c22bdc5b287470a0209a40c180b10c0221bc4538b9386d62e1624b8b8486d71af41b58976971723cc2c888ee945323c42c688f290f31af44bb889513f602d4057836b8d620dac34746ad878a10ca203c9430b1a25021c8c89514b5090630087c914721d1c5b287d10f1a1f1c4eb862303061a5c5c9830d061619140de4221836200e210bc4b5072106f65c5815b10f100fe12886010f9228e413580b701621d1c5b285010fa21e343e389d70f9e1c0c39486490c96126424b821717221af44bb86ad0dd21c4c3588a29112a056c07c84c5059a101c2058173007e09040de4217842e087411081bd059a06fc07c85350dca1abc01f4bb98126025c0e34bb383ee0b2a35dc77508660d7c35d4b918c021f244f08b908d2f18043e389d70c96125c24c86490f9228e45b2872913c2060c00f82510d2e1ca44f081850306007c1288477112a1ae44bb87750b46169c10e86bb06be0b1c13184328d2f2e3c34b842d174b0d7c3ba46978d2e1a4c37386c101f22e6e10e82cc972718043e48a3916ca1f1c4eb89e10c8e192424c849706162e4635e86c112ee1ac444a836b0d262e3e05889fa86d70dac2164b8b8dd21bac35e8895170b0f7c25d4b69955621f2002c44f00092d9612882df017209a25b0c6f3030d2d3601e81c48adf0efc2b74b4b94521c2c0f382cb014603e2515c03d0735140e29b84f6857f056c26041df843a28aa09fcb53027e23e446688f703be23d415f85fd0a4214ac29a88ef11ce0e1453c84f70c7208340ca42bf91d223b4475846509261f243e3877313ae117c22e864b0c8e0afc2c48775170a15ac47841df91d223b447584650926140c3f8878d03be26e2281c8ed11d6124c4dc8b61171e191a0efc5510a96239c26588f2827f077c4a388d70a06251414389f5169a248c46b8287027d27ae24e849b175627aa09fc2510c021f244f0842d06ce18e409f84fa93d713bc34789eb12ed2ca630087c90f8e27843b989d7085a117c22e864b0c8e03cc1de83e716d127ae18585a30c9121262d585168a07077c49188d7128e140c39a88bf016e212438e89eb169a10c250dc53909e921261288ba48a070a0c142860f08a622fa25cc5390a960e4e49f85911285077e5a981df11c6259c497893d08ca0e4c4b282870c021f244f08a39085a286c25bc36712d90e4e497846511c622bc43b883704a21cd44658285016e267c52d839303021d9c3b68771091e1b1456c87530dbe068413482db096e113c48f803d1446055425c84f70a42182429c854b07320d644a989610a0608e42ee44b79196238c30585210aa2152c48f8961007a212459480da87271194128899f14b6060c0c2876713c21ce4362878708be117425d80f101ea0d941dd897c83bf2d4c0ef8393050e12dc2498499092e248440d885b1126)) (q (ReplayFast.packedGroup 6 0xa1449c83bb0db901c64a288df0c4601c4508892a8eff00fc3bf88d7050e2d223bfc03f05c21dfc143828910fe211c4698479157a1f7c3ec87e30e361d244eb878d17762f1624988d49777188c325830b061a09445c284bf16062c5435e826d0de21ba40ad805702062f14165477f807e2eec3bf88d4977700fc3be862300e22ebe36e89208efb11e43be4b8f8bb22af2038c623177500fe09980710fda28b401f894711ae251414385ff0a622e3a596c4fb150b1f742bb438f8fba13da01fc13300e20e3c49587eb0ee61fb43b5862304a200fc49c84650eea11741d4856712ae15dc3ee8a84871f1fb45168b6711a600fc46a8465071d161e35c87a50b0d11ae2358b2c96771fb41438b3a973700f451180dd015a031a5c7c67d12852cb6078845e857f21a415f43eb8a6a00f41f549eb818a036a44ac5dd03f608fa39ec03d07322ebc1cd446784a22cb2038c623026601c442f8947112e235c4a28923050e119c32586470cfa250c29885ff0b2e1f2458a8897103e235c51c87a3050e2d944c0885f0c4624c42368b2888cf248c46b8897103e217c31182511262126c24e89f506ca2d9c23387c908da116c3948981162a25dc5cd86488d7714ec4f1449f86122e5a233c8d7050e225c40f885f0c4609445b38b8f0f92278451c87730eea10b44f58367128213ec0c087dd15ee15dc2b983a90b12118415c864883bf094413482c9058e02c409b81de837b1adc3c0849e80e3188c1288133007e192c323830d061601c4470887f108e235446f88d308ca19f446e8a7d0b2e2c543ac81bd07230a2454d40718c46192c185830d0c8e01c41428391125a205c447885712562484346867d06ca1f243e8892914721e342cb8697162a2604434846709750e46311864b17620e4449c847b08ee1aea038c6230c96191c038892d102e223c42b892b12420a1c33e89290a62165c2ff8b150f921f4451c878d0f462254235873c912b215c44788170c46192c185830d0c8e165c35b86ef04a2298c58182df04d101c6311864b00e2119423d84771036216c4498939050e2d9c5168bcc80e3188c325830b061a191c128807112c624e443788a70cfa257453e8597162a21e63ac81bd94de1e243c3876b0d921dcc216845d06be0ef41d9407196ce06f43e8878d16b900fe2498499092e206c42d889311aa24ec490893900e20d945b389f5007e1f441858b150f1a1adc44a86ef0cfa056c49b886909891aee05b82850c46192c185830d0c8e094434683650f921f444f08a390f1a19ac1358b5d030621e435c8a430b421aea596c2df1659298e0ad88690985279e58a83c9130121b638581e680e3125c24c8879061601c201fc28716ce1f2451c866b007d0e4614286230c960c2c186864704a202dc5d48a6312c621bc33e895d0b2e2c541c8818513cd0e464178285016e2ea4068886d0f121dac1c84bc1830609aa531c285016e2ea4311868d10f21f443c68b848d2f094416f8a6280e302dc14284970932188c128868d10f21f240388a390d2e09aa5d4c099012a024c26280df0db21e2243cc0b7050a094434683650f921f444f08a39145e19ac135818310f200bc01680da88171f3c3cd850c84830b2c0ee8572837b188c325830b061a0a1c1b289f516ce1f243e88a390f1a19ac0de84bf097621cc0ad867d0dd621ac2058980807f0a1c3118241007d27d6143860113362d921b2c28713e904fe4348ba882670ad409f8845026623e41b288e897270b8c0fb82c6969f16645b64b15861a0c2c4bb47bb897e12ec0ad83c3169d0fae1ef83eb073115ae145860087c3192c185830d0c6612ec5c282e307861e521b2c883101623b4466847911d6124c1f088f50ad61fb43f587f103761dcc3c6863308be117410083bf05ca0aec02d86c90eba0d942b383b307b612ea2b5c8eb11da124c3dd864687c3124c23c88831096202c58a856b0fda1fac3f8876b03761dcc3c6863308be117417280f501e60aec1f086c8962b124c23c828b0c0227ec3e480b503762ca417186328ad7124c325830b061a220c42588b514de0a643c381bb0ad50f2e1e584268ad70c2c1868309116a11e4441884b101618cc16d82e305ca0d4c1a88161162a1e243f6856a962b22144068a2d0bfa1484298853511e6239c1258b148f7726e42a5853917151d6e44280150f7515ae5c286bd17c61ba41e18ba8826704fc09988e3125e2f2c4a443e186ca12fc25d815b07b61ba43ad84ef0d1504ce15a813f108a18ac099856b11ae21fc42388d508d21b7455e8309061a0c2c3ef87d90fc61dac4eb878d11a6124c1418a5b07c115ae099813f050e0a142b58bc1056a211436e8b93127115ae0998285050e15ac5e0cbc1128915ae0998285050e0a0c09f830b061a0c2415a88450c560eec3da8abd0fbe1f643f1873913ae1e345c984930c8e15ac447885707c115ae249876b061a0944364845d08be0f9c2b5836501e21d6e21684bf09760f043ad4b938e6a22f23dac4790f690eee185830d04a224e4438886f114e124c55e87df0fb21f8c364873913ae1e3422e845f0c8e0f9c2b5836501e2144435b875d0dde0ecc0ad83bb098104ce128813f05c20ad44228b9311ae21fc403884711aa11a424986dd157a0c3418587df0fb21c6c39c89d715ee09a432388d301621b2422e817102652e4e09f8b93178d) (ReplayFast.packedGroup 6 0x6ec3c68a6b11ea220c40588ed119a14ac477880d0b6e16d43ad88e9025211e4300863305160b8c17287ba8bc323b443685e114d61f1c4eb8a6294d717f447a4a6391ea188c441884b101623b42fe87c90fa228b40dd878d15e20f844f1c47911d1178618488f50c4623b440685890bc2191c3f687eb0fe223a451681bb0f1a11e43008633097e0a0c16d8b26901b233447a852b11de148440685190362205227cc217026623dc33c84f892eb2b6c32445878ae61f7456044f9842e23dc47c81330b0e23d447688e9119a220c425880b0cfa23cc436840d0a6a17f43e8878d0f8e275c3e787030c462edc265864b0c8e11ec27c859716d608f40ff88648b0f085c47a88ed11ee23a446688f90266161c145867d11e614c42fe87c70fa2275c3c6886d0c46220c425864b061a0c2c53788ea8b0f085c47a88ed11ce23e409988f70cfa23cc2c3886d892623aa3f4c4eb033214222c3c6010f8e275c311864714fa16242c888f111de0e3e29d838f0ae513e6311864b0c8e130c186830b0b2e043c5d84217826600fc10b88e30b0e259427c868312c20a144658283178e210448f892f12921034465858712ca11e455e87e30f1a1fa426244c1955a130227cc4f903421f9442e8abc89f3238c2c38965129224bc23c8abd0fbe0b8447189ad03020ad4422876b04a209a40588b65115e21dc41b842d0d920d9c1af84f917a615445e447ab955a1312276c4ed0b09161e4a482870efa24ba10bc03f0266259c33c821686c712ec09884c4842f00fc4b381330cfa00fc4b387ab1292238c4b28b670f8e1f3c3a987c91472278449789f506ca22bc41b8251042e118c1b186270b0d0d8e4c688af10ee20dc1b188af106e161e21683c70b0d20e613584b7086d085e47189f506ca259c45888af106e20e410b86270c7e27bc1dc8586842f238c4b0853113ea085a1b1c6c5085a13bc27684e706ce1a4c4a984f50d6a14ec5e44217850e22c44578877106e20e4128863f05b627bc1338269077206040588bd309f61b141b1836706e610b410b891e8f5700fc099867d1292238c4b2892f16ce1f244f08a390fa21e343d5896110da21e6232893c90db232c26584bf123e05542288299019a2184071486986e613ea3d5c25100e20b6c33e89610a6229ac52c477b93362d9a25cc215038900fe099803f0d06015c099803f0cf2251c31189430ef61eac324858d128216242b984b9071d1eae49187eb03762af40bcc46f1261006e0bc801a8ef704cc01f80570cf2250c4a388d70536248c3bd849f117d1dee18682e1112e207c128828500e21c740d08a2f0fca2af424084830b061ad434e86d10dde057454e8b9b122515b635c871105c209443bd421d92ee16344364057807e04cc43c805711a611e455e87d90fc6275c3c686230d0623745e28647099616242c888d113c6236202bc879007e04cc02b86230dba0b843d58499092e21a423c8abd0fb2275c324885b112609443ec8749058e087403d86b70e221b9c2b648698c462eba3d5c6230c961fac0dd87b51579077627b84fb0aa20dd209fc975157901c614287aa80af1a0c02b849300e21ed4490889310b6124c49b8abd0fbe1dac218858304a22af4170830d0172125c18586b70dde1f7c38d8bdd0fc61e3409f407185c2094414281dd00e2215c23c80b7157a0afe4ba826883bb223c23c80b7175101c63118251050a2f9c24982e100e22af43ef87d90e361d245ee89ad04d21d1c43440718c4609441428be7092e11f423c881717aa24a202bcbcd0536188c53187d913ae191c3f1878d17ea298c3f1878d0c461f644eb87df0e360c2c186805700e21ed4581405794c61f8c3c681dd0c461f644eb864704a20b843ef871b17ba1d243b58bef00ae0afc5a8c0b908610afe311825105c21c6c5ee830b061a2d4456484be80af188c323825117ba0c2c186892914fa165c58a86b70e161bbc15f80570baa13025f7c47f17dd2fd642b884310d611e42c884cb10c6116442941dd911e11e40ee4bef88fa11e45b585971251298e185830d0c462af459a847d08f2205c44788571252160c5b5869d0b2e1bbc32387f10f1a298a5e6c30b061a0b843118251050a2f9c5e687df0fb21f8c38d87490e72275c3c68bdd135a09a43a38647030602dc4478857125229f42cb8b1516d62d2c2398bee979b188c128828517ce0c2c1708abd08fa11e42348817111e215c49485790b062dac35c85970e22191c3f687eb0e361ca43bdc9ad0ef62f325f9c58116912f7600e801f04d92f562c18b6a90d3060c5ea41dd81320254260410b83ba16242cc81e70e221ae42b9889e82070264434405780ae0944085810304da2f36165818303cd2ec65ae8ac9098521e601f813310f219e44704879807e04cc33c887912591a8615086a090f31a0c4af893b0926119443c87f117621e3446484cb05622a7448e487988ca124c341895f115621cc43c47e982aa1fa25d8c7ed0e361dac1288285016e09ac0c08a8308650dfe01e837e93c715144f148798c460944325864714fa0c341858bb10b2e21e44bb47e9819a114c073445988b21fa2554c0cd08a62aa25e5c2a1178f1164367437f94560e641b4837e97771ce43c24b49850a1a5c3a3898094230e641bb8b728eff055c3ca43bb8a721842038c25105ba2f7201fc623007e1dfc46f894500e2)))) (q (q (q (ReplayFast.packedGroup 6 0x126c24e845b0fbe1f6438d874913ae26b43a382c7160619240c1821c88b7127424d82e10c46094455e858308b611cc23a82c913021cb44bb87f316051916278810b1271175e170862304a21d244eb82c916060fb409b8bc28acb13c408583090aca0a0c5a545a18af2255a2b2c4f10216229c437882f0aca06843f28abd0b0624e424d886c8acb042c170825104d202ac49580710bad042e170862304a20a1c29888010f921f3c3e381bb14721ca456c89d7157a160c5ee82671606119c2c0857903061594163810b0c911596233825105c22f74311864516761ac42b6870908b62ef2278c2e10c460944259895d10d620ac451828716ce0d943e487c7037628e439489d7157a119c1e486b90f4a16140b58241858e1594324416b8f9206ec55e8623079228e414384670e520c341858b6b09362efc27840f5805204cc07a85a102d609043bdc285034509060b5824105c209443b1c92b0def01c40d1c44d118d05ae3118287100209043e389d70c96191c53e8b03061a16440d1816a8b43188c4ae886b1056228c1438b6706ca1f243e381bb1472275c55e864b0c8e119c1e48b6b0d7216845eb45d7904a231a07ac02905c2188c128813309661dec2eb864b0fda1fac380871b145a06ec3948abd0b060b1c16485810af203d414382198dee24e207ac10904a20b845ee8623135a09a440081810306229c4c086b10d3a1d8c38486cb09ee079c290807500f208ec4ba8219179e103c0e2846f007a03d22ebc3090bae0a0c1438b4b850a2e5446345d78616188c12882410a021d1c2eb87ed0fd628b40dd872910022af445384670b0215e42b686f788de24aa2ebc24106160c34311864714fa16442eb81a38dee068a2ebc5970b221624128850102d621bc4a78b150d7621045378bf3118d05ae2cb85910e8e0944280830b0a6220043e487cf03761c0c55e84670b02175c35a8b6b03ca00b40b5486d88e611d45b546f7914e223c400846f171d068e4d681830e8e229c436880103461f2437b825105c209a40dd8729157a119c5a5424185c2188c128871703421d244eb87e50fa6192c3238a7d157a160c40085890b2e255c2c0882f10de229c5b58109048121b60498097114e14c440089cd038903d607a80f101791dee4ae89290ef60a1c170825104d201c405588c5104b0594404c299171900a6014813308131a1420447d78dd6057221fc68516e9102622582c2805300a44708133101222043eb4029805221044368133104a10fc2048962887f04cc5cd843e973f02dc5114b9b891e2c9c4f34b3b8132025c2ee4b27813a028426a84e09607188c1858adb8b321922556c8bb1523059414c835294c70a1453788c6898f04b40ae443f82662b6c4208623056a0a1c40087c713ae191c2c48591098e298c4f3809d0142135444e84e1087e2ab2531c37113cf009c3eb44c78c460a1c40087c713ae191c2cb864b06160c3453e87c90fa228bc259891710ce227c53786bd0d82230c37486d114c50dc6548809d0142131c272402990da04cc1b88825005220c44548a4912c500a6311828710021f243e389d713ce04cc247844915222c0c013c027005213ea581c7d7026502a612880b101ea02a2548c09d0142138a508c89110321f5a416c3c116d520964af882d114a1f5a1b8c86d0c4604cc548882514221f1c4eb83710c8d2096099882515b722a441887d6904b188c14388010f8e275c32385890b221aec412889d0fad2a46311895d12be2a4459d864a952320b44528309152223140b2845505320d4c17f89ef0912107c2724a9195b628e45484adb8f922d9a548c62313c22a4459d864695230a1c34b8747114620ac4358a9116d624a405b86ad13f52a462c485a50b4225341c7895490db04cc4368a90955b147c0d981b10ae61f740f884fb00ca0dd2548c8410cfe258c4af8409942224743e487cf0f8e1f4451c875313ae28bc5568a91050e1d1c2988833115621cc31184b3007a1a5c56d84090c92166449680b7144604c435b86ef02b92b6e1ef83e9073110265b58409078e28aa556ca110fa228bc3e389d70f9224744af8963115621cc42086230966192c323830d0616165c35b86d30dde298c548c8c914df059414c844d1521298e51c82870d2e05745cd486d8266298c4364a6b871e2492531c6230cfe258c4af8a110f921f1c4eb89e793ce19241b8c58906e1279e18489e7172e23224f3ca390f4614c41438833115621cc34b8a6313ce29644964a63893624ea436c86d0fda28b433f8a1192c6257c143880090db188c32385890cfe257c1b8c5910d762542099c1330bc21a0c10b88f911da21b41b849758b3208ec4ba49e38b061eec2c086b08f7711fc172863286e313e410b88f30bc223e431188ed0f760dc432587f10f1a278c265477f881a132c5cf84c308fe1dfa1b8c21711f2233447684f90bc223cc3dd86231106202c184829b1422191c3f687f10ea21e342c1858106e22e5445a4371881a14cc01e8a2b09960e641ad847f08f20dc439f86b49423085c47c8309119a23b427c85e111e61eec5318a111169298e14d8b949423188c2c1830b1096220c18685970d7a202c5088751101928462c888ef0b121034299803d142120363c48af1173e1ac23ddcbdb11cd178627c862b042e23e447681330d1221b42f086230c961fb43f587f1145a) (ReplayFast.packedGroup 6 0x13ca3ffc79b0f9e25c23fcc6c50f8d1fce17982d08fcb0bb416847d38456093a3e2c623061a2cc23bdc67f0c7118ee33f863a8ec707b42b9474f88961a1451d474984461e523a3c5bb0e5b0cb432e472b8d8a1f6238ec6790c6d0c0e31c863706060c144d4470b8c7218dc27b81270e9d1bde169820705b11ba62fb82668d030c9c168467b91320054410456d852a09e21ebc03313020f5a279c2e108de10ae13489e508610fae337873487af0fa409e897686d72cd42fa8b2e834702b412a826882d71a0c5f040a789ce25fa024c4f307ad008e011802902660124343816b014e068a1b2c015006d029e453882f05c20c34311825109660a1449580b700e21c5c38e81a10e9228bc3f28abd08de12042418449123600f451180db02ba1ba437586e11302029c5d9416b85c20c2c186862304a22d9c3e481bb14722af45ee816b06ca1cac23784550856222c4298bbe86cb113445d416b8c460b845b387c904a228e45ee87c713ae0d9414384b30eaa0dac212854d0bce223c42b858902d6191a024c02902660ad4011862b07d61a1c1b883090ada19ec02488c68cf715b40148133056a008c31583eb0d0e0c2433d86f7108210ac34088b88def0a1c396467b8ada00a409982b5004618ac1f58687061219ec42088bb0d030a640b2835701d2082c09183068cf700a409982b50c561a1c21288bb053205941ab84e50416049c183456d80460b8412882850dee15b449545d78936290a2b6c133004612cc2b6836b86ca205c1b5456d805204cc343837101a2011440c80290d0204ca1f5c023005204cc1f585d70e160c2433d830b061a0c243118b670e5611542b6472b8f9206ec55e846f04a20b8451c8bdd108621ec5df45d787d60c2401481330e56175c33dc6870cf5175e0118309005204cc3a3856d88561a1c2eb442b850e0b84185830d0c46094454385350f921f3c1b289f5037628e43948753157a2f74134846f090210ac3ba8587179e15b42b482ca8e8f0a1c011872d94be04cc014868706e2109455e846309ca059440280450d011cae1f580230e170b8412882850def1d5403881a10fca2af423789388de30dd427e46ad8b561462340c68706e2188c212854d074e0dcc2f385f10b12092c033816309ca138c231848f156a2af21f5c02902661a1c18483eb155919ee54888c68baf2a4445c43eb850a0fac0d087d30c0224aa20dc52b0bfd0fae0998029050a008c1708251096626b45ee8747030209041b5c2850c4624ac4478857121e14d401e86010f921f3c3e3816b03761d4c4eb8647157a106c1f5886c8483153427b4023805204cc011868117c106e63408b78804700a41288133004606e416d824112c60a1c4968755089a2322120c241115220c433d8a4884830904143825105b62d9c3e48a3904d202c44fa8267030614044f083650cf60c2c186862305fe18dc23184d509121fe43ff881d1652126c1b545878132024c1cd888a8483090450a45658936191a120c48709aa20644f741b9861209441208873115620cc4b18565050e2d9c1b287c90f9e1f1c4f08a390ea61e6c4eb8697125a02dc1358a9b0d5a060441988ab10e6188c28185d712a2290c2d283e90a1a11240dc891d0c460e641cb83df1059008e014862304a204cc2c38023106222a44b1867b04820b6c4f784870846136c272848f069205942f688c70b1227dc03840238612094415a82870de20b6c3aa8023115a2324343804982ca0a641ab820b060e049c09184e501d21094024402588461392011c67b06e2094414382db0eaa285424389ef004600944028165053203a2378c28706120944378875504821592378c28706120b7c16e82410aca2d9c3e487c70fa2278451c89d7145e2a6c23186f08d5b1ab45b546f18612159405b825104d6060434386230a0625443788647091e136c26f842502aa288c48e46f1906622ac43982510b4a2dac35688388baf148427b458782662844496456591921a1c548445b849617b2120c67b0c7100a6099802900aa21fc403884711ba175c22d88d30aca090422588de8acb0b8431182510f921f1c51681bb13ae2af42c1864b0902120c4c0872a84831a3445984550481116e31188d308b6237c2b286490b1216342c888db0b0e236222dc84710fe0b8431182510e5a116c3ef87d90e361d244eb82c705922c0c32483ed026e16344bb86f10e161bdc0fa828904da22cc055882488b7211c403887f08b62352395c6230e561fb41648b0307da04dc4bb4755816e1a344cd82688e5b234c311864b0acb1fac0dd856483eb05b40fa81e68def2f9413345d78812237c18485d70c8b0a0c1448b951165175e4698a5f0acb2af423788d489e305c40c3424191a2087629785fc80ab04cc2048054821702dc06d40f58c461cac3f6824080ab00a409980f509e2042c10e80550ef6175a02ac10b00aa229c437882f05c209442b2845a8baf042c02a88a710de20bc32287d90bae24aa322c10b00aa229c437882f05c2188c12884b30eaa175c38b86f680ab0b8412880550acb1f7c38d876280ab0c34453882f05c209442598abd0b06160449584830d3a1bbc224844d02ba246c46380b700e20154511421d89e2042c454848f043a0a0c14288c714c62e54066804906360c6422387c50702005210ec56509e2042c453886f105e0b8431182510c8a)) (q (ReplayFast.packedGroup 6 0x22342a688a50142226440087c9016e2a641b387c713ae148427c88ad08f2296254cc9e10865291604e8057111a0176228805c813b02745228880813b02741418057111a027c04d81910aaa076a522ca451152027402b888d051621f42288a98948b0274141873780ae2a74446409d80ae223404e823d854e2a7204ec7371152148430287c9047a06ec44880a11132027c04e8b11051e0c744448a55069e22b416d8a44951f0a3c18e8278847b015c446853b0a9a1484454807d00fe02040508899113a229445885910479299e05582748e6f1fdc39b4a2783161bf24dac49308d212ea030c4d51341015e02b838b00c20dd2135c0ad04d5221656d8bd68df322842b986db83de1cda11ecab116b5015e02b84f4842f0c9c13c405f8df218ca02bc057114a152c2a785371152220402f8283050e0a2c442887d019a066427d817b1785017e02f8ad683330334149827c80bf015c452854b0a6e153c290825b1122028444c88a9113a180c3e3807f00fa017c04084fb032a2d6c513846511422964273862510fa2abc36240578a422f8445485530a72227444881990f621fb411e8881010201fc03e875b014222642068b69042e00f436d875307320dec55f88b117ca164402b86470c92177409e8215164d08f6448889d00fe0a5455586fd031606d45e18a8f04ea0a540508899136a2afc58388ad116211e42c88bee83332f8445485390aa62fcc0cc828311222274050889900fe2aac37e818b136a2afc0da8bc3115a22c454784790b2209d45838bee833314845f088a90aa614e45f987510e021b64050889911222274440840d16d20a54555803d14560db41b486fd0302062c0e381c3178608f40cc80c514ce036a5f9c6d91122085e440808100fe01f43ad8bf301422da405b803d01b6031455f829b0c9a085c4444be18a4226cc3f684f9115a15e445085830b02028444c840d07161fb427c88ad0ba613ec5f088b1181215cc0be8736981313ec2fd85bd0aba062439b4be18142226403f807d0102302c05088990fda185c50f8789107a02443fe8af10986191c4c08a6317c1287e24b8a1e89f302842e984d500fe020431589a1181a18fc60482fd05e6173c444853d09f1303626a89a11162028444c807f00fa02044508a7d1817124c5ad4c0980fe017c2b9863f09f605f417981f0980f152c4e54c05813e026c29e8a509807125c5214c0183222ffe151827297fb0acc3084bfb834a09e25fcc0a1113211e44484bf7863a29325fac2f30c7d298604f809d052e2982557caaf172d2c461478b1097e70a145b44bef8c2e027c04e835706b20c2416d8be7956e19225f2c07f00fa02043108b5a97af16642ee4bcd88ea11cc4c04b27907a024400140a181422242588c31116210286050809b14dd2b8e241863281d312041b6842c80bb027404d805d018603a256fcadf08b92aee0bf82d88e930a5c5864371813e026c29085230a622aea050c0a111521a145e64177973a10b2050c87d17ae22b45f38be506e2028430b8ae2814321f45f38be509aa2f5c456883d01420274048807f00fa1ff404081770892137424784a511622d6c237860113f61f243e380b513c206ec3b989d7085a278c22f845d0c8e192c1de874882ef21f45f38be5111a05dc03e807f01022d6a0bbcbd7115a11bc30089fb0f921f3c3e380b713c206ec3818885085a278c1b3836d06d2080427a84fb14ce14840c08191110200f40e1817702ea1b121b8c4d517ae22b441e80a1013a024403f807d0ffa02041b884e1164e112424788b1111a2d6c30b846f0c0227ec3e487c7016a27840dd877313ae10b44f1845f08ba191c325836d0e93080409a83e70e912f9e16d8bd7115a01fc03e808117ce18043e481bb13c62d6a5f3c87d05060a2414588851102064437e4be590fa0a0c144828b110a27544404bd78cfe2f5a5f0c59912ed2f7629e896e97af135431b4bd593b22ba25e9c0b708652f460ab84be979f035c25f4a5d813e027452e4bcd88960dc2593c4a5164d2abe1288aae9793118c4fd4bc184a62f02588c09f013a2c425e3c311178a045c4bd4bc5851e09d212ec43104ba18025e1c27d13ee09ea56dc21515b52efe319858105ca1ac23f8c75f0fe12ef633485c90e592ede12685f08f53109434384e4860721f400a87a8804f009c1814365804e0d92385c0270e1508860138220810b009c0424083804e020a01bc027006d20a60138828810f009c0434039804e00e201dc0270075205601388148913009c24446fd804e1bf24f7c02713dd019e013806697670f341db4205840a07c25d8c52313652ebe0138039006e0a3c13e4ba985fa20725cdc29706222c325c7c31d171b0a5c13f476f8ede10ca4d6c0cf04f504fe09f89ac96f317043b14b4b8a86014a598c0cf05012c3e0da8235161d2ca62cd8ae8956b10742f34aad8cce197a548c66f0c19291623c8a4494c704bc098864a949302dc4d44a1585322846066864c93ef08cc0da49f58c3218ca209c673151509de148827687bb0f7420949f386d225f24f2c6190f79278e237861b0c6526a62378430933710342ee497f87d2141a4bac18517a120e62c68ae89063192c1f681bc905b08c416c4821814603da40ec67d0c71206624986210c96117c18480eb05a51cbe33e89f285d71a7439782ea900f18744f14805816e) (ReplayFast.packedGroup 6 0x24a2620c9d9150d30fe47e892f005223a23e0c5790f812bee11b8afa986b27645a24c339866259a514cc3512cd0f3651488f886eb0f341ba4c3d9212259401488f49877242c4b3802911ed30e60008802986f04cc4864c3592b630ce2bc89608cd719ac4074c3192b2166c4a84c2f908a188c485422f846e08ba1cfc6870bd90c7e197831e81cf09441cf40e58ede17f2061c0e501ce04740614c2d89ce1422615c579128130a65d58c27851e09ca5efcbdf12ad215642a88c2952b187c54a45a18b422572612c9bf0c95308e47b8821904223ca610c3d106e9307e0a6814705b130764a8846f126522b634388ac98370a2451b459f8336167c2844c15894e128c3e1c0150f850096343802496bf090c52ac31906ad02fe0338bab017d03fe08d848d01fe0f3c57a49d193a2180a504c4251411096612c86c48ffb16f433147bb832214f427b46598a7a146232bc0f116bd195625784ad00fd194e0a582d914aa081c0f945c991ae14c44a144458caa06be25685c90cae194c3fe81b305021eec22281ae8b93195425684af0b92197419680908b93195425685c90cb21ff232aca0f0caa198c60a8bef961600e41404655865a0cbc32a8bef010e024260cc0cd053209fa60bc0c904fd30560678be496630cbc5984c13819e0c6c1404c09870e0c6c18c8c0898230c4416949eb8dbe27ac140483d907a1d22607c9ef0c71303608e816698170c6c040828f06320d9413e4c09802a00ea602c5c10b7e0d925fcc6f30d692fce067832f17e32c2c0414b0d8b6619cc330429185222c325f7c1b1002a171c4e24bcd85f6059a1eec5bb17990e5e1cb83dd07352fb62e1866294630a2c01e86051462036a162c28b007a0b1204dc5190366026a5f5c209049d2f962e385c906c92f8e42080e697c3089c1274bd7853219325e9caff0cba2f362dc8364817f02fc13a498988aa06640668b95168e26240404bad88de11825d5c2fb05f2019a5d3c46513f52e4e14f861096ef189c31288fe952b166c54a884c90db1f240dd82e104a21cdc55e45658c521f243e381bb13ae2c0c5bb886d0b2e1592436c30d0b0618a443686bd177d2dde3e389d716061f240dd85830c52192c1f6849d0d7a25dc5e68bbe863f0c7c00a4aab89ce2aaa5b4c5c90cb92cde0d881a50ab92c9e17882ef00cd2c4629d809a95af0eac3ca4ac989f605ec1404057862209e2013c057004d1c2e02b870a802b015c00a448980ae12224f3c05713cd27be02b89ee808b015c022404780ae011a4d1c0571345019e02b8066957f08041754aaf8cd21f6a555c7f912e12a9616c8a99823203f254bc05717d529d632e88050501298602b8bec907b015c13e851b107a146252ec579129529560a88b36949b291c4b3861b1279291e30b8621127507c62bb8571046207c2522c057002a1e3a4dec05716261c2a458c549137922b60b284e2904315e4478413788c2117409b8820915316e432d48a584960d6222dc05708b61222450c0570bd2179c1258423091227bc32043cb87e20f2a44ec13311c922660d38a4c912306cc28c47b58eea1fac32843e7841a0b420f1c9d70e72192c323845d04460f9c0f1436580ae0d920bcc7b502f2248a446c1a704f108be11785729113053c402487d865a21f2440c4ad0b86196a43ec5c50cb9219602b80150f9920f60a689a2902b010c0ed4805846a01fe02b807e8ffb015c257801500721eee01b82808047096c0114055836e01523aac2890ea900a63218028807f096c01f47938c2e2f8a011c1b70045015632180548e6f188c5f844f384a213ca014c25b00511c6630e8b928dbb187436e403f8c8600fa37cc61f16ed1ba60188ba68db70944402463d812a2b222f0c8231759175e30e87ba88d718a423544d58c4a2eaa1b8c53510c90dae2738a74840b18842eb40a18b7a147a00dc1f70035027e0be8204813b015c00a879281371c64048c057002a2052040c057148d01fe00a803880fb11e454b860480c3065427d405d8dbe1dc202bc05711520a6c02e405f85e618f202ec0570e6e22a202bc89100ae2234040807f00fa02743ad805d00c2220402b888d0aaa017c4568aa5114a020403f807d013a1d6c04f809b180a0a5c1b8889d14aa076c0ec8605116206040cb87c90f9e164451c879b0a121ba416d84d480bf028444c847901221f240dd836b00bd13e60c0836709f9017e040807f00fa02743ad8abd1112015c4468555013e026c14b8a6103b60b6c0c0805e86d7020403f807d013a1d6c02b805d1119024602b888d010201fc03e809d0eb6180402ec2830512017443e40618122018445680a11132224423c84f506ce2a5c040807f00fa02745b3875a80c313e444481b700c202742fd80a10bc10246040807f013a06dc2fd8057111a02842a6853b114a02442e785e111120dac45684f985e6135626a863e86d715e437c409189f2015c446854d114a020403f807d013a1d6c14380a1113220043e48a39037602443fe831d053221f403088ad0af2160c1b58a450b02228444486b5107a0d1c36d82d0907b015c446854d114a020403f807d013a1d6c143853b113a20043e7879b0f9228e44f08521107a1ff452e865d05b616240d187e90d2613a4283835b17a62242522c08100fe01f404e875b17f22af227cca45112221f4040807f00fa02743ad828700ae))) (q (q (ReplayFast.packedGroup 6 0x159c5d64d3b93c210b41e3898d107a1a2a1f2c61b001e028c5d6845f07ca0eca69cc967092624ea69bc56308b9217642e89669a0f341c2f44a339a0e28ca4e5c53f139534d64d4805d80ba037a0d3c1a717ed34ce30f8621126934c648088fb0996241a061c0cd01850d065548341172934be0c980669a5b0de41bd89789a5705e449d894708ca24b241ec2530b0a13bc3ba45478a8e20f2694c05317ba0c6c4d14d2786360d4a121c373074d00e601c819881030234044824303b202041a7426b851209541354d2587ee10042714d2385fa10ba2adc55b0df5348627d8193031607c41e780669a3f14dc28b44f989f22a4a646c0f902da0b2a5dfc583191a2efa533c28f14cd34764ac895f0a4630b268dc0f905952db62d98aee8b1f163c5b646598356196268cc52f0a62234268bc36d0f29345649f852312851f0600a87c09a27241c4b589029a2324fc294891298fb31f449447a18f422454297894c9a1f037443d45cb8b8a15ca0a4c5cb02912cfe1568b3e878b343c481415782ae040a1e0c3c5078212ea0a4c1490cc5201e35e8806996f171465b47a18a4614a448c424984921e824c1c403130534362918d0c9a1f23bc170895098a30d4c62883569a1b14bc48a49b98cde26e241ec1ab053e20f2685c8fb120e14cc46744598556116255bc617156e191a684c20303e50ff61fe84010a2d1bde37b82d89a0f08ac113851899fb33f44944d059232163448b4d0399f602044d185189a0300e401d851a99ff2c4c0334cfd8b1a249a203c407129133ee28d88050a2d33e628c83ff0a352f9e30b8be699ef0c5c32f4cf5848e17a2679c0b704d9047e1238319023d32e665c892499e3209c433889f0f29155e15786830aad10a612281a703b10f4605b80de87470e941d183d1085133be66b894d11b214cc48a488d864622324e3c0cd138d33b601b803904f9047e1ab8351023e059a15fc2bf0c6533ae34189b899d3064c27b46138aa2184a4cdc52513352c0603f836516011bde37b81f299cf0cac32f447b88f6056425f4ce58c8e162442c4ce38aa61bea670c61d0c46259a66fc9e103762a244304cdd940230fa663c16b120d1efe00a87be902b09240c78814997702e423d84308d67168c3594bbf8b062efa162c53505892f1e259803e8ca7054432949bd8a9a26f25aec5d3198d0bd617a8bc687c32d741f041e38c42078a5dfc61d177d076e14781da8047190c0114c75851e32ea189c31318e928c629a8a308ca70224329445b8d0e116a02ac25b00a90676275819c98b3021c62c459f89ce167a4dbc621136d26261498988975b186c5d648a18d0e2282663c4ff198d312e1288c4a81cf18740734b5f852e2d7a412c44d10492f061438bc0995719f46554c15851e281a252c4a5182930be3218c2e8e57094423c861d0e562af240ac2ad1029336e1e3836e833b16540ce850899b3164c4bb47178146079a213c5f1167a109a313c2690c4e1c5a0edc19117fe0d2c0ed4cd799ae14b429288dc99af246429388d099ab1a144ee4cd387aa13d23dcc6a90f71334627b84f506ea1856626809f0aed115e34284570c29045e10680668183045c0604bfd88a62ff2430c86104e90f4e1e985f0999f04cc4814ccd8f6217723dbc7b70731332e62b89609993257c2c889668b9f022c2e74af3854e2bca663cc470b16256a662c18b09f5330e00a80169983289c5e14cbf8cde283a65ec17b007132ee60581ac9973249c2cd892e84130824106835484ef064413b4cb7865a198a65ac0cf06c9172e04580890b9532ce32f8237196532b6124834e948b1d6c1708a449923187464846278c4e32b2659c32f10c932c62d68412995f0b6c179826904a224321b1c5950baa0d8c4bb41f985ba07e457b43ed91ca0a2445b41df8c960fb40ef411d823a047c13a425984b21a2a656c2510d8932ae17f864099532c9c18983549643187c5904ca7852e32965fd88289947240412888ec9943026404a84c4993f240455e88ec993b28544724c9b8d7a130c208c7610821326601980310a152b8e1748ae2992f1a1c504c16514113256605827a827700f409d4c939206166c4824c8d890612043584c59810602141478c58827704ec6464c9185c209441634c8f850e0a2c45a44b9833612e2646c13101b9322e14280da9913311c3244c87882e17b2642c31105a1320e15280be8ec716c43b14c81889a22b21f3c3e7032931ce1898c7298ff0b9c3194bd58bfa166c5ea466d85b619b263ec923081a243a63dc675141d31e6273850a98ef10042e64c7585a208941a84c73848e0d52638c24d052e0d3a637c1e5033d31b66238646989316ec3398c4898d7123c5d14c6398c624a2634c1ef05b106ce0d9827898cf16442864c6585362bca631c95f08f2250a630c8450c6519b6422866c98bf0a5c1a84c5d81920d9262dcb950df9316603f836504fd2b962478ae498af241c01488f298ab241401488f08f6f09943db4c539216240423c88fc98a3082c1834c4f858e04d407c41fb83f617720f3c2cb0592086c0f34c4b8c3a312a414c2971051039605b80e48ff31fe42fe4c4d8ae208c42bb45cf8112173a625c2e1059506b613d8279006e06b41b24c49848e17b2623cc470b2216344a54c47929a166c4aa41e983d215da622c909157a23d2336c66d0bf9310e48789230996) (ReplayFast.packedGroup 6 0xeb61d68ad685ff135c17f4a9f890e27ba54bc2471595295658280149497053c5e945cd8b9a24824c5c06500c6122c6554677811602242e844d3921a094447c44279316296a1d0cb77120a18a449a420d8cee152c106860d068618e20efc1df0c6d08362a586770be2182c31b863909a60f4c093842700ce0e841068afc914b19bc55c47a981da197a08fc089023d1b562a68b128c8b05040b343b58e8e1fc2070c0e1119a0a2445983b5119e04cc272c31d172d0ed646683110c890d2e2f5834b0bcd050e10e87cb02850386466828305120384343867511c600a446784e5116605941018b2705e22d1c5eb827901fa0b640bf822d036a0ed437b4203869e1b5410182d08dab2f8413c40e19166059446680e109ca0d5c1a9820b17c209e4272c31d0622238c01488ce81c322cc0b280e105fe033427242ff85fe1222272c8b302ca220436a8015083a038423188cd11c213941a98309063a0c4447188cf185e2af43ec89d70c96123c64044e591c222cc0b288810daa005420e80e108c60b6c2728309063a0cc4471839f0b122f9a272c1271166059427283568dab22cc07081650636032436a835306ae049c272c20b149503860b28881114a139400a831b01920d4c1ab820b0f52115442080e10246292e5eb83068f5305943d48be289cb059427248a582ca220436a801509cb107422684e485ff0bfc45246d582ca0c6c52586d49103091c52a47f18952283a255c4890955142e0b2845509c905d6275877502ea142a0abc4bf02ae12ea1fbc88110fa2be400a41c9839213da0eeca9703b90aae37f82ab06810e8e2278551153e0e1435d83f707451c7e3f8845e8c77124c5c442a98aa60aa2013c71f0c6e18e401381271a4112ae17e863a873b0e7461044a9895212aa596c67914012c061a983590452093a0eec6390c6e049c033820d03b92a5e31b8a81934a0f5459644ab89560052530c29d182d27f60f784f513fa2ecc57a4a45997a2a0250ec5af0b6200524fec57307f615da4e2c5bf138927ce14b864c93d31d9c21842b38566114c58d49b5895e0052403c499100d268e4978923124231f44da4829905206dc304c4530c12289c29c843d178521965f0835682cf04740b34829871606dc42082a7103b28ec1a08819854e1f5637e87cd831602123e1c9a9085a03a405a80af13e5169e2d3830b0c911f0627487748f7f0bf43bd43b5980a15c45bc83b500291b8e29d83fd19f517362498922886b1b8c21a45c18b7e170400a41d183a20d6228cc51919f217323c7c8750c8d021e2c6895c810b020c043808500291e0e55a80148eb72c9c18a83548e83059422a8b3e8d5b06ac2a186ac8e1716dc2da80148dab19fc4f783528cf7258c55b89648b0b080c127442f85262e520a6c6590e9206ac5ee89a3029a09f21b2c6470446192a197c2ad14390c0e2a98a9085ef18dc27a81df87aa1c2a076c32f0029028615389e8813b0bdc217406193ae1ce440c40358ee6275c40c402b8cde21f44408af90da9005600a80170f9a01fc3e18035175e19a431b863913de0bfc1ea8060802f00ac04e807f0f86005401d80910142005a048c07f0f86005401d802b013a16cc68f407f80fe1b5401a8a61002a1e3c0488309004631643ad40918daa2a5c07688650b0a1f1c4eb8617005602743248589012103b6076803514c21b5454b8015175e190c4f3867b02661e3c179881d002e14c4558878281db162401580910139023e1e0842c80570054015807f0f1d00ae01a801500561f345d7875b06061f0c5e389e70cf500ae18187c3006a298436a8a970a5600542fe87d500fe31d4015407f86ca01fc3a0402b8c2e1b5454b87c903761d6c571803514c20a1c3e389d70e5228e400a808f00561e3c522802310da077c07647bd948616941f4850c8f4f17dc12982550d261ba436085a70a111d0618882808ab318943de4303802a15643e686d5152e00d4530852b0faa17f43e489e116b60d9400a807f175e279c3a0875b0cf60a645c083028ab300543ea8b5b08de2c0400a878f0daa2a5c2c287c903760d9455e89f90eb503be18e8a7481db1b5454b8c350b0900d636a8a9701da00d407740ed8daa2a5c30080358f8e275c01a867b0ab21f0c00a8829061203b23b7cb850c7a12fa2acc36500fe2e3a01ac035198609342a787a6894b306c05b876e806b005401a809d0a7a340201ac36500fe1f0400a80350c421e0a01ac0350f7e1b5454b821d0f8e275c2c8801513f900d636a8a97002a00ec01a836500fe11242238b5b091e12944588621013a156455980168ab310942ac83a48f832e3c3e140a180fe02843e045ef849a15642f74a35849a1a1c51a49fd8c920c2441447a7802a00d403f81d9852e07623c8c29b0e830c7413f46d5802a0a6c67645858c0203be2fe85210506005401a807f01de02744b5852b198627f43c840ef850600541b280ef03961e42077cb6718ea1d6a076c015136e1e0a06cc625007a103423284cb08ba117c3c483ab075a1b643a8837f0e8a1d2c36a857b1302056407780b501da031c06c44ed88ca18045e7843087ff0ffc1d240bb926e32c449a400f8376278430d89e3085a080408883c70d621a7402d86cb0e821e9c2c2800f0176098469d84ed0ee9003e007836e8b0b278421683c70c361dcc1b485851a7602ec05280a30eea)) (q (ReplayFast.packedGroup 6 0xfac486407791fe1194158859110ea124c5c4864711f61fb43f586130ed606ec3b9867900ee242a3abc16505320d5a1f2c54d0bcd04ae41f890a80ef203c23284310c3618cc088842d078e221c10086b90f4a1ac43ab86e1109e117c22e80a306ba041407b8077025615e425f8787107a2afa03bc61b08be11741f280f700ee0eca383c24d0ce60c744fc8a3f0e0e05045e64a3f863a317a244ca5313de140c320818f0911285e24180b5816a27ea506c49914c612fa503c49917a1280e29e88279a521d22007c9e1001e26a2408c3190636024659e80908cbf12a432f46658cca197202ec05d08611e9e4a3840d12bd0f8630b83e0820b007408246cf8c2e1e9a2d3c5fb004505260a5814889e7188c2d340ff81fe0212162c8e1058a24721f6c8bb117a278c46443dd91aa11bc46941d791922384518891c815302a450141d58702114422341ad953a009a072c5590a562b52054c085019e02a4193821702fe2a9459240a983aa02140668a2701520fb445b88e511fa02dc4fd88fd11fe11bc232890b13ce2402054c0cf019a110c062808502d20c74331827917f606b42c48be507ba170c0cb80a911de23cc4b488f1142e25aa054c3a103ae094414480e5140a02a43e489370ab22552072c9250eaa2b141e240a985120944502852315561f243e88867126a249c46d88270f8202a405b8a5901ca28c42368b5883af22d446088b3118a230c1288c8f1555075621e8085019a289c0ea8443019e231c49588f503ae242405b8939158a0c744b18bfb09e60a1446f41d7864e204454c41d58d9e009a0c4c18903aa075c2aa8046940b25c42ff852b11b927f6236836d159d269e33a887d0fe1267e4cf88ca86830d04462499f917222fc4b68bb4930f02ac4d4497d892624ca4b6c8bf092622f248bcc1d124910ee1ac843b06a51fee23c8a5a8f4f25ac55987c90f8e125c0dd89d71606201a3cac68d11811c763fb80848c1704841aa44dd82ca115426e425d84ba23cc17e863f04ba23cc3df892904ba23cc503846301560bf44ae8943086227ec3b389e113ae1ce43c387c90bfa182c4ca89608c1709744798a0705fa09cc3058907024a118c4ae85f50f8a2e140c9819100ce237449b83b9051614d4249846b06ca1c72305c0ab0e1e19fc334894312c20c4423185f512f603ac49b8929092628fa12ec95d04a2241c3bc80eb0fb619fc334894312c2182c23185f5126e24a4249845f0eee1dac516825c8c170944305471d914621ac31e8c9a8c172fd448345cd88c62fd221dc22917d50d063508bcb05621cd42a98841068110e6342873487b703cc3ca410588be1174082835d12f90dfe3f5864a85430a8406687fb01090cee0d5851c83f7214456b895882fb34cc4ad86251279030e2bc8934804f004c04282a1004e271c420402788a60a840614013810a102400988bf124624c447680b7004e24fc2a388d7050a14e427b8cbd02fa146c21d860b0c2219e41a3833b128e0b442798900804f021457e816b0812004c4a184391292164449188ed117e02dc4c38085026624045a18d2b128e10c43b3876b13ae1f7c32486330af20c2416d8b1f1281004e21c8013125e02140b58b3f127a232c5c089e10f0e247c4b0840d03ba12ec2628491092a009c0fd895306fe256c2bc89670cf22dd20fdc159125e2e043b6875315b2247c4b0840d115e21dc41b8a85133607ec1608afd11c50b0611d8d171455009e21c801311960774497808502d62cfc49e8b8113c21e1c48f8961081a13140ac84bb092a12444578877106e1624160895316ba16544bb8027134e3322160c439002605ac4b0837f12b615e44b38679058210ec5b9437f8872004c497808502d62cfc49e88cb170227843c381dd123e258420684bb0ed61f7c0138d39157a243429c89fc802705ac204801306fe162467e83db124218842e68c430f0e1dcc56f437f924218842e683db140a310a009c085087205ac59f8409002622f41bf83db88c61c74695437f922224dc042837f15fa23521bfc40d14b627843c384c502b212ec24b84990eda1d4c56c87671356224c42d881b0a660a1401e839914560d6c1b3836d07b61d2c1bf87a712da267a1edc05b0a2216640fd4013810a10e40b58b3f08122d6c24984650c4205a448b83db108621ec40188c51166132c20687890f0e1e2c3b5877315b232ec216898d08ba0da41b680130d161d7458986b087b7124c2328621016e2e043b3877113c2275c39c86df0f0e117422f8ca1097612fc26583db025621ac46e8285007a036c0998365141a2d5248bc62108ca124c45c8b810ece27844eb8787123204cc53e8d3119ca245a5adcafd01092cfe0b488831096202c47988b511d623a447388f9081a1884232849309961e243c3878b0ed61dcc56c842d086211741b4836d016a02bc009868b0eba1ac45898afd11992c4e299857b03f6165c1d94b05926e231447986db120d2a6616c8a9905a122a625688a895af189449d4a858a4227b466b46078c0e250243cc5c30b8a005218fc31f070e29ea303cad7124d10e633782c3087232fa0eec879125d009e59680270cf20772013ca85004e181c3ea4a85965a13d427b8cd106ea02745424afd8aa627b257cc49316412b5e4618935170223c2565c8c1126624fc5c088ee8cab23fc47e88b71702239226bc65518ed) (ReplayFast.packedGroup 6 0x3e409a807481cf06ec30e82e1092218cc1e485830af210143948a3904a22bdc1368289003a044c34e86b90dce1b2c388871701621dd403a893d00370c2c186801b1a3501d664880e700ea006a10cc1bb0c3a0b8423d84910ba618cc1e485830af210143948a3904a2278c23a8219125e205c34e86b90d961c4402a85d515ee09b414487168bab06ec30e82e10c6611d410dc3c9080a09442ca41f58c3a0b8412882c91896086c0fa45958b2a1dd2248c4910cea1fc4170861d037617542ed83b70c65176e248867510f917562ea8579105621ac49b81bb0c3a0b8431983c9080a1874170825109aa1dd22eacb330921135630e84ef0afe13521edc86f105e25e20f0c54f163903c623d882f10de10143948c9101ce078407883da892306ec24844d58e5213542b48657059516560ff8bf909e111ee21c81bb05c211ec49e89e3125d11ee30e82e103762da43158d2b0c6501d603a80f8887328e40dd82e104a211ec49084910d0a10e445e807114022352248c62b1a562af223dc1bb0c3a0b8412d82b508f605ac321862b0c6630fc0d08d2a88f706ec17089e2880b1014447443b8a9e093434388110ead10160dd8abd08de224a1cbc03d14560f0c1cb4391848e1a1c0b28afb06ad0dc60cc89f717290a9605088e3050e25920e9c2610861074620284910975035606a896712c2160c2c08965129222bc41b8877125e21740e987890fbe074415287c90f9e27843cd8391087614ec4a9893d176a26a424a842d02221ad44c0873f0b2a0dc221dc92f09ea0d9c56743918a42148c298895311c60e144b742a58bfa25ac290853112a6238c37d8b9b1451074e5168bca83a325244b08965125e21740e889e112ce03542c18581115e20dc25d84bf0bb617540aa85fd0f9e1e6c0e988f9054a232c23d86b50e7e10b41b8c38b06ce336c5b7835f06b6141c4a942a58376278406a885d0d12286415282c106ce13ec21d82db17690b06216892e83a7252449789e103a507463c387c903a212ea0e9c39111962f2c3e884310f1a02ac25f815508a220220e8c5db0bf9056e4f08cba81ab25944a4891f12c208743e78753081a14bc344896703a20d9c1cd87d10f1a1f244f085830b0222bc41b81d30c622a8c2628131021a1a74377815b01aa10dc49741d392c2259448f821d0f9206ec5da41d192ce160c2c0885d1292259448f821d0fa21e343e787530e061f240dd840d12ce22bc41b8aa3098a05540988a4d0c660b6c086869d0dde056c497852f115e20dc43b84f509f606040e888e3007a0dc41cc83e9058107460e981d0979717f44b585210a62254c41388e29787095c3624bbb8d3a1ad4373869306ba04da5daca4d10ba18cc4b34baf8366317413d4bad821a044406f4b9d91aa23ac02a88fe945328a448643d78afa0f5a20fc9370926250a1dbc93508de249a121c41f04850aae27b861509ea2ecc1b9808d013f027c1db40a1855615440b580a109ee13d41b98b9d0fba0eda5cec23d05572e3c42082ab004d2e3e14d8b8f0faa23e25c7c25b002528a655e88f8876f15cc2bb83fb076d270e1688323864a0c8c00a41a18d0a2802050c92f12b602844e18c3281431024290894912c2154c2a88a2911c6247c0ee840d014223e433c87350536232c01e828514b602dc3b6877100ba1d4c0d08155073632bc21d8a82814328a42a98609014103de37380f708c12a461538a9094bb0a6c2278a5d0c212d7649b858d1269297652e8539188d29765ae8a5d0b120c743324b5d92c214e45ae4a5d8a7229725aecb5d12a529765ce8b8f14ba154c2c4858b16ba229403b83eb16b62bce3048af2973b311c4b08589063a19bc32e4b8f92a2257c2c58958903333244a8444f889e009c22988188fa7112c0bc472d8b5615ca127c31d053205943ab83530416093c3e9872c8ba319d42e84717817a003438b4b798c42165c24d8ba296ef11a463f4b75926e0d045c088f296e7030c49b4b69889631925b1c579126d16562ca8cd88653197432d832909512d6e49a8927118623c446d82850db51f0e23787c28cbf22f405b89208ba32da432f43ff87fe17425aac47f0d312d0e14b8b3f938e02124dac4ad13692cce34383b487af15fc5908b2907ae0daa589c4751665178e0af86870bc6108c3ad4a7b94f6021219dc54306751c1e18e842f0e0d2bf62f48b3d0ba12ad601e805c801f11bc00740178d0e1c2c55a801695bf1a1c25184a7002f1c2c67a801683970a7406681ca95af2eac1988c86954b1a0c5b14a8586320c6c00a4a69981610ba521c68717560d4c1a881630496019a4e4c4a90cc1104e2d984129323051c07e497f915a3124254483d948616944bf45d994c605722a2c5fd0bb22b8a21fc5a5139d0cbe0b28687065d03663438bb680ef036403b83f3889e15144c840d980ee10fc0b589071392243448088fb11fa01dc15088b707e613fc40788870a8e233c685883d120a23fc24980d91776132a4e4c0770a7226e21f9c8fd07e6119447f483d8a72334232ac539173901de14d8a9d198e23ec03b83f38812240203bc90311fa23fc3d2890d0056241414d890311fa15e448588ff0f4a243403b88b70606233c01e8d2311ca195414280b70ee21b7c06d80c507e51e9623288750c75184e14f8302856306045344077856201dc2a589c880ef240c48388fd00ee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c42bc80f98a06228a07ac16d115603d40d681e703ee229c04980990bfa1f3c56c875301f20ddc1cc8385111503e6424851701f2228a11fc897047b17f43e8878d1942086e234889283ef0a9c66a861103ea1e243a8823d14360d9c2c341f5912e1f4c65041e7835a03d40fa88a719aa079a0fac1ad0a62228c3e6850283072df40c141e7835a272c45181b70a66222c22c8045074506b60d680f509ed06b60db87dd035a03d427a41ad8ae615dc2df8bb2830714c40c1880082db03d427b82f7030213d41b386790cfa229c451853102da220c14381858bfe060e4e68bb882db0bf431f8463159e223a089c2870e1e220a07cc589167503d629d888b0a72229c29080f511060a1c07c40f58a7214ec445852101f214e4453828b01ea21ea07cc8a70126026430187cf0e061d4c5dc84b7073503d607a8283168e03e4084c51f180a09f207cc1b1007103d628a83770a76222c29c88a70a4203d44418287012602644dd839881eb1484049809907321d4c3e786030516066443d40f195b608fa073c5290bf90366038828715a902865d58bc480ff01c44ef407580fe01d45c980a080ff154c0504075814201fc03a855b11f101fe2298b8e80eb096c14f81ac80e328e4248802300e20a9403a8b65125d01d651c82e104a21244011807108f6259447180750f46006c43b801f080a278430e807f01b21dd426a8bd881b30f1c23982c080ff1244011893c80e3124400d802312c201d40c086a680ab10744564023803601540388075003e101439481bb0c3a0b8431981ff079201fc0118c9117b215a430e8b56804701d400f81bb0c3a0b8431983c9080a01c402a807f08f60944011859480ff11ec00d895d0e5228e430e82e10c56094412d82b5020211fc0848467128a0b24141868702ca0c24628405580e21ca451c81bb0c3a0b84128825b0c66015403f847f08ea042423380e705920384184824d043224c203fc0e701e9015600d8055030624da038c075003e006c23d84050e5228e40dd861d05c20944038895d118a0154319818305121d5459781a303fe0f2434e86b5090a1b9c379868d030e1f1c0b689d705961f1407c407180e201fc01f81b7030606ec30e82e10c6600fc0db83c900ea07fc00f84050e5228e412888bd12620a2459781a30d1a1a7435a87c70de61b9c4eb81870f8a323203fc1bb08f601c430e82e110e218ca038c47b05c20944089807f118e28e4038892a80ff11ec08980f101b2237c343829700fd044e07880d9147206ec30e82e10c66039c089846701e9044e343825b050601fc07040f58c3a09442028075003e06ec170863307921652073c075037607fc30e82e10c660f2400f801b080a28e4143846701ce2f62078c4b300ea007c00d8405147206ec30e82e104a214840788633079207fc08985a7050e119c2ff8bd9145a03d2089c113117a060e03a801f0ba9044e03a81bb03fe187417086330792007c2028a3904a20a243aa8b2f0baa1212078c47b118e03c42a788de81e311ec03a89390a42101451c861d05c209441428b2f0346153429b80f11236253c1e3803d07860efc089837b093616941f7874d0729044e23d807514720944170861d127210141428b2f034603c42be8185003e21bc0c18537129e1f04349870d0e52079c079868b0ec21a3c2a6891b007a0f1c29084b300362c5437483db192208440e2870504ca0e5a078c86f003e25d429b87c1129d036606c811308f621bc1ec8075003e006c20281bb0c3a0b8431983c903fe24e423a8b6b01e22f62089c52107b201d40dd81ff0c3a0b8431983c9003e101451c862b04a20fb41448755165e17fc42b892116d61cda06cc6870966036459e824d00ea06ec0ff861d05c218cc1e4801f080a28e4315825107da0f7414487550d1a169c597886d0909036620e868708f628e41708251118e24ac0388bb711bd02f620e80d88147107420085e680ff0934542835702be28d403f8047085101d651c825105c209b400e8af70036101439481bb0c3a18cc1e4811300ea1a745ec86e70d9607d414487750ad20b1c1658135014602f407c41f584a211ec1708a3904da07d446380b7125507d6068849108f625940dd861d05c218cc1e48a3904a209b400e8113080a01d44c0872300362f6457b828d01cf11ec394861d04a21dd40118569192101d651c825105c209b40dd861d0c66044c57b849108f61ca40fb8719059604d405181f508de33cc07c86e50e4a01d4073896480eb28e412882e10376187431987290e3207d4679807515ee18ac12d828701c20fb4184832f02f107d651c825105c2187439481bb0e320c24319807515ee18ac12d81f5050e0a2407088bb065e34aa10cc6870ead07d623d892a81cf008c14640bd93c602f203ac01b05c228e457b847b12ba0a24462825104da06ec30e862b0c6602ac4128c62803706ec202847b01ce20bc24885d312562efc38486e10c3a2b8c4b2821905c21ca451c825100aa086c13680b100ea1dd400d82c881cf08640dd84910ba618742c182e10af218cc39480e70bb624bc02a821b0212312c0fa816d16c21c3210dc01f03761874170821b0c65176e073801f0376187417086330792160c2bc84050e5228e41288ae3177e1ae437087090dea07d403a8269050e061c006816d189d01d60dd861d15c61ca412880b10eea) (ReplayFast.packedGroup 6 0x20603889f08087059414b84550aaa1d040218b39102a0324121806702460494040801508320fd426e405380aa21fc14b809d1106014c0498095013222ac0898601110e1f443268a11145e07da04cc0bd112e014c30080990fa1044e029840513e102f6034806b009a01b4025804f00aa21fc14b814d0bc2279c45580bd00aa329443f40bd80a6015443f830906220c745428845115e276c451854f017902663c6809501320634261409d8126015443f8a19111602743e78753013205b40d3839a813b1804029c053013a22aa06fc1910305014e06f88a300a6225c089823c813b014c44b80df1146063408980950132027206fc053112e037c455867d031a025404c84c30f1228b42fe8521170d06362478ac5115e124c44940df81be220c144887b00a6225c141818d115e185c4478a1108f2221c170809501321eac319418d80aa21fc1268095013219cc5078a3f1126123c16d84690c36130431940df81be014c02a870710fd037e457805510fe0a0c02980df031a22ac30b88970436014c44b828300aa21fc650878703761a54319418d849a305417e867d0e5e0d6418d8c0c81bf22bc029889700aa21fc1268283047e22ac0c182fd0cfa1cbc0c68a851906105c06f423f847a05b602a887f0a421bea06fc5ed0be216242908ab11125014e14180df10f60a24441805302da228c08988a3012e02642ee89b30f6105b6029805510fe093434383b502da22bc45582090bfa14840c88a531851082630b8687049a1f1c4eb86490612290c0f3c54f14a5014e02a887f0b12014c451824d0bde222c02381e70a4214a4528889a83cf015443f8053114616242f785fd0f9e1d4c2c381a786ce2baa0b6c183031a12aa029c05510fe16240b688af02261a94029416d8cea0c740d389c881bf015443f816501be228c08985fd0f9e2b643a98b3b0b12014c4578675063a2d7c4e440538b12015443f80930132164444d81ab0a3e014c1bb85490732222a089c05510fe148c501889a81bf015421d887e813b2a842614055813a229c0b6828b10f60a1c44182830226190c034806b009a01b4025804f01be178429581b7033210bc534837114220c240bd888703ce338445585fd0f8e275c3258649091e164411f88a3089a01520c2c859010905b60b6811300d201ac026806d0096013c06f85e1013a229c29581b71146164459d87b1145a28120c1c2fd184d05b6034806b009a01b4025804f01be178404e88a70a5605b43e787030ea62ee40c0806900d60134036804b009e037c2f0809d114e14ac120818282db0274453806900d60134036804b009e037c20d85e0822722bc0b688a3030a22ac333809d114e044c0c288ab115e223c4498209112e119404e88a700d201ac026806d0096013c06f85e10a56025404c86030fa21e3425e848f158908260c289e71155061604e88a700d201ac026806d0096013c06f85e10a5617f4457809d114e0614441826505160822132c18511061f3c38188af00d201ac026806d0096013c06f85e1013a229c2958097012607140cb8a8e83ef031468741858f9e1c0c0b688a3115e01a4035804d00da012c02780df0bc20274453852b012e024c14380d9038a221c0cb8327050219cc5258cf682db0274453816d1156224c457806900d60134036804b009e037c2f08185112e11a465087cb12d506162bc89a7113d05b6457806900d60134036804b009e037c2f0809d114e14ac04b80990cd226bc441828712e21f3c56c85dd0b122a2a04ec16d11560834451806900d60134036804b009e037c2f08185115e164404e418582da22ac33c888f1126025404c8b691a46225c441846515ba283c0c2848f0f1212f204ec16d115601a4035804d00da012c02780df0bc208344518527012e02640fb809d11060614666409d80d201ac026806d0096013c06f85e11126223c5ed888b02da22ac10688a3013a1e944f3889683ef05b456e88aa8383124c636416d8382220c3a7889702d6228c034806b009a01b4025804f01be178429380970132224c2348ca10f162b642ee81f70ea21c040b588a300d201ac026806d0096013c06f85e10a4e025c049809904ca222c2c3839906ce14140b684fa84cb07dc380816b114601a4035804d00da012c02780df0bc2149c54e8551050613dc0c08bb883ef05ac451806900d60134036804b009e037c2f08527012e02643d885dd14ba164401588ae83832f6c12d8026830b1b64049809508a621ec447828507a105b60c081c081f329cc2b6817b036a023411689c281eb17f42328a5681bf03e40c080f5012e024c04c81f711160614453853901be228c52e853302da07040cb851b06ee1edc59d40df830a229c10689cb1156220c13680df030a229c0fb826484db0a0c55242659396220c10688ab1116025452081f508a61e24447887b0db22e7a104c87b019a27e20c2c1f7111614d407c8181030a03e4143828b110621ec01cc18b007107de1c280f90a7632f428d41ad841206520b6c7b9167503e60b688831582229c14380f90a4214ec2ff87cf0ea6060e541858681f303e4143818281bf14fc049809508ae21ec44780b701be1b5c4f089a9112505b60b68ac1114d05b60d6816d115506b60d681e785060bf413941ad8c021f3c3a984fb09ee0d9c290853b0b0d05b607a804d00da013c035804b00d2)) (q (ReplayFast.packedGroup 6 0x34ac34189370cde293403a844f07762e2449943db87ba151c1ed43dd858619bc03a868317390f6e1ed82c30cf224ec03b86851a5623ac55e87df0e3619bc03a84390fd6094417089210d0624dc499859109ee00a43c7818117fa33cc4b643db858619bc03a86830aa62e721ebc7dd07cd0f462bc893a858717ec161430593ba182451d42c39272113c1614275863a2b141618665136a110411a8790824b04941828274879331bc0b643bf87661d640c6432d9a5e30a2076c32d01d90eb630a84fa8753261438588910029021e52e80868747162432c8c4686c3023414b8a850d8d0c9600a83250ded021e043895680df1e24037404d8ee606ec69585790c66117c22e85830b02041c1b083e300b601321cbc1a101390e560a6809c8097012c5ec4005800a012c5dd400f800a012c007439180960f5a1b1c005009620c2181c00500961b3a17bc04b000a0eb2001c0050096000a082c005009604120abc00502ad0bae002804b100d0b2e025800512e90b26002804b1a590b1e002804b0f850b060258bbe855300145ac4259800a0962152c00500960d8a14ec04b05d506f60258005037909f6002804b0cad09b602580050ac909960258abe83c7001402581e2847f012c406423d800a012c3bf422f80962d22112c00500962e4210dc00500962c520fbc04b000a2daa0fac00500961e4a0eac0050c79040e0028102839f00141f041c5800a1a6a0e1c0050d250686002868a831b0014025897682db001402586c0829b012c00286bc8257001402585108227001402586b680f70014025807a81ef012c34e40c980961ae202dc04b00b502f602586b48143012c4c0409d80961ac204dc04b000a1aca018c4510061014e029812a812f08942c24095907e18ca037c00506ca2bc43b74031884a22b41c8802f8946129c00a4023945a1a32002c0050046211a016c24d0a861222004c54303562d2c6948a610e1500160188521001221bc29a88530a6221ac04a8857000a210c30086d5005a00bc3e88a2f01b601bc05580a110950016002886300621484004886f0a6a214c298809710d502661c286bb148a146a04bcb470e16026a04ac00910de0a2c1438843109601ce36a8ce9190500c6004886f000a218c018828b050e210c425806d84420662019c9bf136d00c6004886f0bfe06dc42b8031005a1f3c3e88703145e070c0c0806d109601bc4218a15109e00cc43b800510c6140c014406f805a00bc085406d805a00c43e78703038606043e481bb051e060c439885b10ae29944f1406b870a1aec29d85c717e633ea019c005088a218a011c0051406218a005c31d0ba1002614d800510c6001e22783ba800b0024003800b000a214c2968a01108d002e0048007006200cc03584e710ce008c2868589001621dc2c8886b0a962dec2f4860d039e301c00284f509ee0dd43ee857480d73264011c79f0d5200240038031005a008c42582a9108e01ac0e181810dfe0a5437e406b800e002415482830c1a182430740238f3a28bc42b8009000e00b401787351402210c42380b7191500264378007001221dc0118069941e01563a389b48047002443b886b0a4625ac00380330f9e1e6c55383f710cd002e32d865d045e26d2004c009019a008c0428055108e2104005828304f60c24537885f0046214c29485fd0f8e275c4db885a80470024066808500aa211c295802303aa00c42478a9507f210042b8886680ab0a744e340238012002c1418a851729006621283e48013210c00488470516002e2958007006200b401986030f9e1c0c3a9879b038a0154286823910d616242f485ed0a9a214c20183988013210c004884b051200b4017868d0fa228bc06d80b710ad0026005896b0011002e3e7879b00aa0026366886a800f00644378009000e002c33a88770d560152005c0070012006443780310066217c00587c90f9e1dcc3cd80551932143455388770be61624433866910b621cc2348571075211742478aec801701a4003c00710961c74025801910de21ac33e88730ce621dc30b868710be002401887f50a9a214c42d849308d217f454a87c90fa228b40dd878d15e218cc5d0820117b10026003884b003221bc29085290a56214c4238191054627545918baa800f01ac025802310ee216c33488730c3619d442f84690ce621ac039800b001201bc00387f50f9206ec3b9849116ee15e459a858110761a7407b406b804621dc339886b00d300644b5886e80470064437802305120a1c4218b43108d015601880330a46319a011c031006601ac43586870cfa217c439861700d21f243e787c700461e6c4eb884f0a1e0154433406b803221bc01880330a461644205897080d300645f44055810a01a4672401980aa00644238031006619e443986170d061a14435885f0b22149c286879b0fde191c034c49310b50156337887680332cb4439866f10ee185c2a9885710b611bc00c8683055e217c4358a9d09262e244294053907e18a449d404f8be6186c2838932809b1d741d9404b80a6229c02a887f055e012c18188ae8097014c453805510fe068404a88ab00aa21fc02988a7055e012c2ab88a28097225c02988a700d201ac026806d0096013c04c85e100aa21fc04b8591153a2c6c44581f50f66266a04cc05510fe014c2a388a6812b015443f8053165a229a049cb830109) (ReplayFast.packedGroup 6 0x53416042098b120822201c2db05da1012039c0271272100c46a828b117a24c41fa840905b60bb40398921080b11e4202407391aa009c039893888130fd401389390806235414588bd050600e4139440595a60252201c3f50c5634ac0c88bff05b6009c49c8b1714061b3404a8933126e2ec43ef43f9822a31c21fac8eb004e24e414488bd050e2d0c46a4341940624ca039c5210a6214d449b8073122105160138939068217c42f381450b6624cc2fe852b049a23520a2c3410be2179c1158401002a05140a8848f0b1224f455b82db004e24e453683528683009c5388938832b24f433883408123096c0ca824d0d0e31cc3ad809081db2ab44ce80ec82b3056441f426384c618c452b426f8f9201c447f89e104de18c450a865f086109be3e48a390c5629340dd863302f209bc05588250cbd0fce013860112710fbe49883bb93ce24ea1dbc70b16210e6618c8354870b1f443c682a7170a000a037ca2d054e01ba1afc4691545073e30b87890fbe1fb457884bb0c66073c1e18264868322a457f8015136a339a0d1c5370bcd068613b80ab086505663158a4d10a219c42d6815882df009c49c8921016e27841448a39086205bc318826e82df009c49c89210d1a1f3c3cd80b713c210c4241881b0902160c05e86f308660d9c3158d2b030205bc008836906b60d7c0c389110a6215e41db89a709fa24f429d8a8d122d05be05b89e10862120c24082891472160c05e873f0de60284375809d068209a40d1816f03410d0634687d1145e02dc1448a3913c210c41a0848309021fec219825f0eea05c41b781871446131c51843418bea18bc134431f85162d32182c3850a820b5653c808485671f2400d826d11d50a9e3e8878d0f8e275c50642a1851e108c20e8a8514850a7e3bb87730ed628b43c384ec83c31a1c0f0429b86ca000a14ac8f1016e230a11fc015083a128c64041758e16341c00a40078812001a026c5bd0ffa0c7c0424007800e0fac003802b000e184c0b5800710aa26e40268c650c1201dc5ad857911e62c1414288dc800f05ac00341058926275c39c864b06ca300c22f81350005001e003805199c60a545ed844f10822072003c00708f204143ef87e30ed61e3402882a107e60a6a028c1050fb2275c3ef876b00a2001c03a862b149a009c5ba849302ea1f9c565410580a20fe40ba800708f218ac526863304022f6c013800700ea041411f891880a3001c03a862b149a11e414f8b19054e18cc10082b30a8e009c249823f122a246447388b90b2201445c0423f800e01d401384930c56293423c82d5105625341a08b750ece27843b589d70f0e08fc6018365140e053216ac4cb0f121dac5c48aca854f0acc3f1878d0fbe1dac14dc075004e2dd44cf84931702132c473427f8fba0b520f4c0b7001d076e4ea89c106e62eaa003cbdb02d6250c1828006809b2294337829b19ee015c32684011111001e4a18075004e001c02686430d42154c0bac133142a01da026c46f03b62664218876b0af214e43ef8a1b128213dc64f837515ea07a42a38194800f0a9c026800707e901361538453122618441dd8027127e05e42e98393131e207c026849b04fe1db43f087ef135203a421686330c92160c088839902ea0a7412984eb0d8509fe013817907de09fc21843ef927e14942a988d70ba60e4c3cd87e90b06009c0bc8175085a09fe3b583ee82eb154c46b881f06d20db4175882911d901362a988d70a4a009c4c7881f0c56191c3f687eb0ed61e64414804d135203a4216817511da160c13f43f587ea2f6c0edc91303b6009a1fcc29b000d0fd64a48305805630aa0edc46f07de1dac182843113320a9c0ed88d71052113c30843ef927e174c1c9861b103e1f7c3f689e30af2160410286490b060b6c4a08309073201dc1f6cb1f01090e6617281f6860b280439a846f0ed610c41828998820b186c23783ed0ba633bc3158493020a230448a88d9081a132c01e87890f0e1d440268398820b124c237861b0b222e2432388b911a21fb43f5876b0f321dcc21684310fd216042c180af02090fb640f88230c76204a1f3c9e704150f961b2818c87bf0f7c0a684108737103c02d8764841705ac5ed891d12be102410585470735082e4a3820b149a259c4a88d2b1a722e221cdc5390d42257c5ed891d11c214cc20487a7119200f41f287530caa0e6a1f2c78b04162f6c48e895f0812251c6958d390995082e4dc855104150f8e0bd81b484170f8c675820a87c7152c105c3eb041509fe1b482ea8417184c10588f715e62a42105c91d1192184c470803d11c20a143378b69128e009c695892d170202dc3b8805d063a0a6c36f815501b60d5c1a980c504162f8413f43e1940204ca1eec14d0b0602721edc11913210bae05880b9072d07e61c982eb083d03c60fc80f0865322f447f82890d2d0bae2c8897c85872d4c43a890c855f009c2fe893882b30ca452640f996060f22013c0f9055e2c640ac80f9162e009a07ccbdb02b20a6c188844f0776009c17680f882b30b0c1ed815903b70a9c54e855317fa011c0ed415985861a14498866f00ea0f7424c849707b60a9c54e89110d0624dc20680770cf234ac49d881b11aa210429983e105d605343f1878d098a16042c18155013a056455488bc87c32d3c3d78b0287bb0b0c342893107b60a9c54e89110cf2))) (q (q (ReplayFast.packedGroup 6 0x4ec4758027127200b44888a3511aa0a1c04884631242051450481598cbe27ea0a2c0271272279c49d80c3005a244451a88d5032a14ac49985b3127a02442318159084a1a1c2c4848f0c8e27640a241958122118c0168911146a04ec47581950f9227840de89e7127605640138939027623ac0168911146a235414384250186162464b845512fe123c5d1893c837b248421280450cbe10dc1b384490a9a0e9a0cac027127204ec475802d122228d45cc88d48123009c49c813b11d600b44888a3511aa0a1c04885ff13ce24ec09d88eb0f9201c447f809113ce24ec0ac8027127204ec475802d122228d446a8287084a1a1c06185890892065463584da812300b448884250d0e142c45e89e71276056451a88d50186162409d88eb004e24e429589330b661c2c49e815f09c22b94346402d8d0e030c0138939027623ac04885210a6a14a446a8933049a00b438585f11276178c0398320812302441dd40fb849a079a048c091126a1a1c0618589004e24e409d88eb0966206c039815901f624cc2d98537002e24f4094815f174617fc24787c90fa206ec0388a2f0afe23fc18a85e309c217c4231824d13ea23542be82db05d2248405083530dd605745cf8299117903ee0398027127217fc273815900e6030c2c48027127204ec47584b30f921f3c3e380710f36275c47f8c2d0a0e0dec0ca8ba315d204f410f81bc81231a1c2e980c30b12009c49c813b11d6206c2af89e70b5a16ac50e893b127a2934499815f00e614a42ff8ba30f92123c0dd807111fe0c542f184e108c618cc16d82e905ce012c1aa8b1f0772177c125809109ed030e09d88eb004e24e410480c3126e279c49d82ff03c22354197893501f624cc29583370f9201c41f688fe865f030c49b81e111aa279c49d8027127203ec499852b066e03ec4998209018624dc17f81e111aa279c49d81590d0e04ec475802712721f243e787c700e21e6c4eb88ff04fe24f433089c918921344639427f8a56167c273883d16522c8409e800281f70824061893705fe078446a89e712761a1c09d88eb004e24e429b80170bce17a4212842304962444033853501b223fc07d827f0a050bfe4f3893b018624dc09d88eb05fe108c59388ff00e21f24197833780e6009c2ff8938865f04ec47589e71276030c49b82ff08462c9c47f80710f9210944888209004e24e429a88d5065e1a3445e42ff85b6030c49b89e7127605640398687004e24e42f385ed0a420d24123869908c600bc27040c38776105c49e80c30276206c11482b3030a23fa114c07307e5082609d83f5027623ac013893905fe24ec1048229126e10741918321810223fa114c209063a24f417f893b061204ec40d85d307e61f1c15989d711fe2d141918b5d07e215c2104c31d05fe24f4114893707e624ec09d881b05660822114c229073d0bfe17f831d127a009c49c877b0cfe0c2417989ef06660b0c24384e1091e288217fca850cfe10546074229804e24e409d88eb067e08a419882ff066e0c5c19088ff002a107420c8937122214bc31c893b00362b5219bc9e7127a0bfc1b1893704520c2419b893a86ff16041ca4363845204ec47580271272093420e84250bca235400a891111420c5429a893b01b223fa17fc3bb05fe24dc09d88eb004e24e41b1831711fe006c4f8436385fe24dc3158229061224f419bca4d066e009c49c89db0cb224ca19bc027127224dc46a88010f8e275c5a2883516b90bfe1988229067e0c2409d88eb05fe123c254893d062223fc1618337127601c41bf433788b6190217fc24d11aa0cf419b833f004e24e409d88eb09c6138417f893b16ce1f240388209862223fa09dc13b126e1a1c10483b51279082609d8937082201cc013893905420d8c2ff8405049a08241cf440588220ede14780950fa90d8e09d893705420a3c3438027127214841b188d50a6a14ac48889330daa28cc1db831b14850d8e09d86cd126d0a8e12682a306a108261518208827704ec47f82918622069a09dc0271272104420d893d00e6102c49981db0bfe1f4451787c713ae18ac5268439168a192c2c48363080a24442278291085e235409d88bc889f302453d4363883624f42088027127218ac526840b126610e403981db0bfe1f1c4eb8b0309660d8a21dc7ed145a0fca21cc28f004e24e4039881b06120c3414881b313fe235440089210f921f1c0dd89d705820f6465a440b882218ac20d8a4d127a009c49c80730966276c184828f034e23fc1858073004e24e44b887c713ae1f3c3cd840a883f0304608441b8822105e4d380c283b7009c49c85310a5e235448882a303b510463df893a881f1b3446a43e987d206f2205c2b50c2e01cc013893913b616442918309061a1e3c13c81bd032e1ef2202c98905eb02141478a26834f27fc17a899112f50256013893900e6248430087c913c2069c2028095108218ac5378d2a834f009c49c8921012a244446a85351082100c5378930812b009c49c80730c021f240dd81a708160b6c17680948817009c49c8073124218043e489e1034e10165338430834f18ac4c48d2a834318043e88a2f175a2d520a0c28f150a0d3c0b38141192901ce49083f5004e24e4039828b11aa280c49986cd126e25ac3e489e1034e0682039c073050622f42028b3f08132104537440587ea262403942c19606) (ReplayFast.packedGroup 6 0x347c371853d126e24445ce85cd154505065de89b4823f00ec0268933026200b40a0813311fe0c443f987dd0a0600b402689330076009c49c813101e224f40a0813311fe0c44179811f0c021f1c4eb893714fa0fb449a4141809a0d02078c0f1023f00ec1fa40f1804e24e401d804d1266123c30087c713ae00b4098893d023e24d40be81410e92235409988ff142a2d04042893716ba06c429880f0828305f401389390076013449986010f8e275c49e802d061219242c48b5d150a0e1c188833b026623fa098c669177a1a443d4411f891e0134499803b11d600b408f893d00fa23fc05d803e823f19a457340bb83562714542874880fb0bcc18883ec809b01f4188804d1276009c49c802d126201f415a84ff017624dc291896b0f9e1f1c3cd89d7023e24d42c58c2d155e24f40be8a7d1912300c24c804e823f013449d807d05e60fb205dc04d12762d0403e40a78a121434274837c80fb013449d807d0cd2268423180bb1222029c49a863913de26941ea83ac814f009c49c802d126214a42fe87d10f1a1f3c3cd8ad90c8601a449b840d0b162a9c05384cb133613141bd8213026212840898780817701f447f804d1276042449a83a101750426334863913de26941b983ac8177009c49c8109007623ac12880ba8213013449d8669004e24e429085230a5624dc46a824d14ee10844f7407d809a24ec01d88eb11fe094427f8027127200b4161813300fa24442aa82ab126a02ec29189370cfa09344c58b2b15fa108411b89ef00ce182c32040bb89ce1fe203ec03b004e24e401688ff026606dc161893d12620e2c294807d0bfa24d43e787c719a22b644eb854f09e61f14601893700f616442068715112901f60138939005a24c429485fd0f8e275c3e7879b0f921afc273893d026610fc2cd884d06d62ca427987c5036e086c1e4817306f21d641d8404d807623ac02688ff00e21f24114404d809a2482027c21f00050136026862b009e293430c80ba809f009c49c802d126200ec47580730c021f2423c81bb009a24dc319806904c6009c49c80730c0200ec13788ea809b16040138939005a00ec47589210b0601cc4b887c913c206ec3158d2b009a206c08f88d5009e18b4084404f9036009c49c802d1262148c2c1807312e21f240ad80a113c206ec026898d0fa21e343e7879b147213fc03e869904ce0254165835b009d047e016803b11d618ac6958159055a2842084c9e10eea10c427584e905d502562c982a4809b17d40e986328077042404a8145149a24f408f8937005a24c40138939127601cc0ed85ff0f8e275c50f87c9037628b401d893504b6206c4908d2b054e073c160848f009a23fa08fc095021224ec01d89350d5a0eda04ac1091276047c19b87d10f1a1f240dd803b126a00b4498881b012a24f405d831d13f210bc0d380cf117a23fc43c85d70b062bb424789b5041e34ac0ab4095926602540bd8936812b06f414781091276050418c86cd012a0f8c37e4141821224ec08f802d126206f41478027127210bc36686fd07c624840468227080605020bdc109148e24ec0398027127200b4498881b0606276c47f8309034d04265d48937030632f408440698ce601a208fc933004e07e449c403b837a065c08f837702f600ec49981e1041231e201dc1b1007505ee08f8377037a009c49c893702f606ac499852304122a9a0bdc937023e06f41e8802d03060bf40bd819317c207bc60489f6823f06f4110811e83df0a3c21789ff0c8a0d3a08fc933037a065c0f7822b126e0a3c0168279055e1f3c3cd884d185a24f42c4867315de047c4da4279804e24e4066842f13f20c245ea893c8457029c104c79b0f9e0aba0f7c027127207bc49981f983c2148c49b41ef8a420b520f0c027127224cc295840e837b066417a4109851e015c547893d10ea00b40f38a850612304c2e981bd055e1f1c4eb88390c92192c49a81f9070e0422078c8bd10720c240f080cf03ce23ac15787c90f9e28e456c80f10f3607ba078c027127222f4016893110720c240f388eb051229f424c8a1f103606dc14b805711fe0ca4581814d0e2603c42ee857b020507be0168931004e24e453e8499143e20e446a828b0c0a1f3c3818bc70006083c56d821f0b3e005418f8933070624420f3c28f04f107861848280835f1a040b7c99303da26d200dc01b158505160d78ac512760c743fe8b0d16e501360268145149a2a220a2c085036207bc4e289c2827717a426785ea81870f6c16c4091804e24e45238ae0805b030c2c48145091e05bc49e8091005a19fc49d8a4700e610ec323402d827600b4013893902de24f40a2848f018616240178235045606f41ab835505062e8c16182f3149904ee0168027127205bc49e80c3028a10042478589027623ac0b2815f099a22f44028289037a2e8c161805f149906f649b8027127214c4297852311aa2444458893282df05140168937018612cc25485c5126a15e41f7414582760fd40138939027623ac016893702de24cc4b887c9028a24f433a89e7127601c467b88fe82df0514005893c828b00b409d89e71276051450a816e832b0a645d7415980e6009c49c8159124105be0138939027623ac0168937117a1a340b787c8828b01cc49b80271272206c47f8b9d056617fc4b88521104e24ca048c23702a2100400a402d8d0e)) (q (ReplayFast.packedGroup 6 0x18cc100809d0e8602843e8878d0f9e1e6c052831d03a2025405381970501029608188ed063a174c4058027043a10343e487cf0fa2004c0dd872915b21e6c3c6805111ee01d4262835f0c6620840e88155040216042478495021a32dc3fe866317da0274132801511de16240a680cf1336084c10a8153042205f407585f70599004e3e8878d0f921dcc4f08103004e279c4d088ed08c623a4562848f085a0f042188aa311ce042447886250026117422f80a5075e03ac010877904ae2392084caaf0211004e01387c90ab2004c47740e3855a0d6409180e284570944313422987861772113c199046610ba101c3110405088e31580511669088631580510c65001600e800484070a64101421b866a2b5a10bc2c50261083614c8a5483af075c098420b8a6a0c7a104c28b142507ee149837083f319d412741f58f2a01da00fc01f059507be68980908043008415441eb863222620caca85032907861478c9483b708d426b41cd8a7a34a20e4c1ff09e106f6688814e837334540a741b58b92053a0d3c969020503860708158833f087455181430f8e1f4423f847d13ae1e342c1836514c607d20bfc70b0cb105f6291850882f7188c3254007800e2f7a06ac00701a905e6003825c82e7001c33d416f800e31120b5c007187905a60038b3682b3001c46f414f800e25120a5c007105d05260038956828b001c4ae4141800e1a22098c00712c5047e003891a8233001c4954103800e23d2080c007118d030e003855c80ef001c4a7407591ee11a44764053864e014c1408075164a021203ac32700a60a0403a817f045a0b3c37b407580a601d403b832704f60a042898347157101de034832705b2052454c407580a627cc034832705b2014c13d80c300ea052403b4075864e014c13d8b0b00ea13da061c32701162a6203bc34714e901d613883d680a700dc193807503d6014a03acc1f1531014e02984a918f5014e19380c3042e0a0c0b4805300a226d44c98cf700ee033c06680150b722fdc1488347132e03ac4c88101010605e401386010f921f444f08a2f1872181c41086010f9206ec31982e70ee615e44a688dd01ca01d42304083800e168203bcbe5028e2892029c32700a601dc4c98085153207ac4da407780a60c9c03b8083020620b437b41039322018c08c8b090d01020e003858912c60c9c140827b032e201414185b90b8e257c4a887ff1a3901de0298327153205fc140805317ca254411880150b72100467b800712c6257c2918027019a232433a8291128e23dc2fe87c913c22e04496407584aa0132029c32701160224029814f028e264c659832505a6030c5834053864e0a0402989930ca6052c55d4053800e0c9c13d82830502065c4b189590b12020c0d28b0b11c2254429589d1185901460fd8a4d00a216f402988790656171403a8c6900ee0a0413d81b5039a072203bc053149a014443c832b00ea31a401b4075949a014443c8147010a293402885c300a621e41958af517662b22028c053149a05bc2b9402b82561eb2003c051000d004e0a08130800f001c08f802b0416083433c8b2d04ea001c0098c3e805723a4009807700ea00ac1f5861316b615e40b5892880eb004c03b80710f0e12cc081838b00ea268c2ab803e823f001c491844b000e047c0dc8928823f2da434280130ba63372003c0070416047c003820b0cf20f9c00983e100ed040e009807717b6243c003820b07ce05140818b2d0265040e5ed890f000e040a0a2cbdb121e001c105811f8cf209d2081cd230415030e0bf80c3164903c617880fc80270c4450a8bdb034e004a048c077121101ce03a8964809b0ebc1d583968023067c0b98011076100b612a81c2804f013449980f11276024408f8935004e24f45b68b62804f03c449d811f126a009c49c8073009a24cc30087c713ae190c0818937005a168c5a283090a6e0ea401dc0cf17e100b60168931004e03c449d893900e6013449986010f9206ec01d88eb023e214459a881b126a15f42bf8643020624dc05081450252054629b83a8828b026c24b818c823f01344998091007623ac078893b004e24e403986010f9201c447f8145020624dc2d58184820703c449d8581009a24cc0168103126224f424c80f1127600ec4758027127201cc30087c9037629342c187c713ae287c59a807111fe1f3c56c881b014206345cd8a1511aa14c45a784b502b1040e078893b004e00b449c80730c022934498893d020634ac1534103804e00b4078893b1272293403986010f8e275c49e8365007623ac3e481bb0b0624c459a87d10f1a206c08f8103014211f425d4145862e1ff208fc0f11276009c016893900e618043e389d7126224f45268a1f07c9024602689330122051449e409181220544016804d126600ec475811f11fe1d2401f411f812205440a5811f18d2021208fc0f1148e0244094848f005a24ec039803b11d624c440d893507e6026e3e487c70376275c04d8646812300b408f84b108020134499838707b202340788a4d127a123c013893b00e624e4498881b1622347c1fe8911126e14840a18aa301222e8c087812f08fa088c1ee411f809a051449940f1809a24cc08f80f102a21d2408f80f1029601344998141007600b4099877911fd03c60268933023e050449e80f1004e24e401d802d126212c41c3840107fa) (ReplayFast.packedGroup 6 0x29bc080805d0e3a040a046c07308c61a1c290854f108229bc080808d0472009c069805d82b2047c01e814900ee139c0988051016e0a140768091062226a402e87670eda0554362870306a6071c12f8146811b153c0ac884114de0404231868701a602dc14280ed01220c441aa8155011903b609882e101d9034e081828f0f9a09ca051c06b009a00662a68687084a17c41238a35192e011400c8b3308920ffa003c06b009a1a1c07e80a3000e10942a684490be20d242714007824e04d416d884114de040400382ef05f202440768102800f049c09a884114de040403b8159023e14b45998073000e2a7c098846305b6052401380d3028e1bf40818307016e015c4d481970ece26ac6164147807a14b40a58283051e040c05b89a9085601743b3877104aa094c4d586df0b3e0dac06d812d0591034e09a884114de040409882db0302051c0bd8283051e040c05b80d3135105ee0338423026a2104537868702f60c44199830709c610f4660417b82b2047c4208a6f020200f4343811706ae02dc142815500b9051e123834306620f8c0f38057060d04d65a182970a9e28d407d80470492019a07ec06b009a1a1c09a80fd060a0ea418d815f019e1d2427089ff1616108c0d686f081fb04d402686871666051c07e8b43052e09340abca35008e10a457e414786320cc457e40fd826a013434380fd0bce17a420e8247068604ee4d6801481fb013408b8b3305b619dc07e8247046a08640a3810101da024207ec06b009a03f400a413585b601ac02685370a9e15344208a6f0202017c04880fd150a045c076c159029201dc27380ec822f1a1c081828f0542316c0f3815707c503f6343841d09c2136c1998345087a09ea076c0b7050a08aa059c04d083a1a1c2da81a28147049c29b850319a6045a035c04d13ce0134098806b0a9e056405180270632091c10c81010d0e03b40ab82a10992040c14280b281db04c4035854d0a9e0564051804d004e047c18c82470432040401e81e702060a140598463023202dc21889eb0ee102ce081810100be024436d8118814700bc026406b82620134343814915be01dc0518a8500d616242cd813b00e6091c076406b809a1a1c0518a85029204c456f807709ce15f42bf8051091e052c2538015048e08642f885e90202109415084c909a216ec08f810300be2d7c440835500e602440ac828305b601c429687970fd601ac32881f7016608aa02fc05f004d03ee34380fa80bf013407e805f00a61a1c09a8a030a9e09340f58afc826b2c9c211805f026a040c098868702020564142814702ae00bc27084db02aa112408f8119007a02dc69a4157848e08d42f64147964e108c188868700ae0a041a2802508821382086c537002d03f602683110d0e304416880fd0496091c0f98b25021a0a041a68147002a00bc39340fd86221a1c1aa816302be03f209ac3110d0e0a3c176869f06a2064c0c5824703e61f92079c425159902360808119156a047a043c54f0d0e09340af8a530eb501360a4808d028a15ec0418131009a01cc0438669158a0c7454581db1831021e0138119029e052c0808995135e0bcc081809117021d9c5628739010d02fe36a8ce9017d0236026806900e502263fb81fa810f009c2328625091e26d422f845d08d6083c07982f6809b055c0268103010a062c2818083030604c2026c08902ae05240468091009a020c0a28087026215ec5fa802708c6096c0ac81190c3e053c0a5849302f6148429d811f081a132c3c487870f161e143b5877315b2275c65d845f08ba163c327813505ed05ee27b84f50fba077c1ea86350916046c16b404d829201340468091029e05cc08c861f029e06a43f687eb0d921dcc2b3817a8353046430f86470ac2158c2fc875f02f705ec22e8026811b00fc044c1a902ae14f40e6808d0112340c3a441cd8c8614f40d5c1ab0a3106a60ab81a90a7a261400a81cd0356033c5c641a98a7a16dc0d482450a3a17ac1ce84f482f7118c23c805f026105ce249802682af0524026807709ce187c0a786c90fda2be401340998a760262026c149009a04640ab8091042204c40418027029e04c423c825102060a64034842f00e60c24249817302f508460488251020600e601c818282e717d43f687eb0ed606ec66f843113ea09840814157942a0132075c493039d013617a80eb0262053c026847902310136075810304a202440298101029e0524013807304aa094c12881310afe17d40a5849302ae013422e87730f0e1fac5038b850536192a0abc1310bea2c4c17487d902e61ce469b40eb81d602441288103135e01cc14782fd0bea053c5d4863f010e118c08c8861004e048e3b38493136103ae0a782f30ef218fc31c80eb08c619a433e8073010e009c2fa84930e3e191a086c31105a2015c1898351164a342202fc67d00bd0426142810081db19c44e440cd9a32237429a8918814b085c46440558cce0154076406b89ce16744e7401380d6004c03488f280d7269c59989e71845004e05288e70206174c03581a70bfa174c05288e700d6069c47780270f92004c4f081bb00a223dc03a8633019a04444d488e8819b004c47b88ed0f9206ec2e9802700ea2084028863304021f443c6880b0212033406788b510f22bb424789b5041e055a084c80b002623dc47687c90376009c2c0805100ea)))) (q (q (q (ReplayFast.packedGroup 6 0xafa030c2f100f90156343824d052e02340bf4051849a150c528403980a2008e4f38022806b0a64018402380462ea4011803500d6001a01ac0230cfa1f6c01c8055113a0184011805500d619f43ed8027007200d4033406180c223b2035c67d007218e431b8a8113dd019e02e806712b6238c26980e512a5019e5e388cf1926240c2958ab080c3008c33e8061137a019c31b8035011e06f42d78463041a081a030c023128219f43ed8ca30072235c02e8027006a039449f40358cfa0552011c0230092008c01a89af00e6060c0c9818b182a02ac14782fd029e18fc2318027023201ac03089e8807300e405ac54f0169027e0d685fc811f16c462683cb152d02360af831b06ad01f619183548073037c4f38035804600d433483f7009100d60118049006a008c0a78119004601cc081816b05e62854013806102021d9c5c04035804601cc0a78103028a02ec03b859100fa02443118b43004604640398101004e048c5c04023804619a456284ad095e110c077402393ce008c4b08949006a24bc01c88e30a62305405580f5004d00e606f8035804e00d401189e7186e077c3ee896111c614c44a4892f08ca2a0c5674035804e008c4b089e7129223e450189530a4624bc2328a591686232a011c023007200d40134059970a12ec25f83df00b2075201ac02313ce02344a188f31252124c232808f12aa0a640bc86f9129a03f446e8c5716ce0bcc01a408f93ce02344a1892908ca23cc2af808f0bfa2d9c46e80c101761e82046c02301a2279c07c8133021e0494046809f05e6080c0ef81610fba2fd427d837309150236066808d156201741e6410f81f218840978493021e04845598023142a00a2097c9e70266008c092ca151201048629d838f16de13dc2df83730fba1da2087c0cd0352162455840f99686008a060c555016b27b4042408d8926188406680d30b32165c682852f02862b1c612812f021e0752011c0270046231404680df11ba0a2c60a80ab13ce250c5d38928811b009c4f3802312862314479868d0f9227845c089288047009c0118c1501821de40c18193031602ac14780df13ce1884035808d092602d455886470a621fb4469876b16fd02d62c68cfd11b614c407a408d8c42207c4a088bf080e248c46b81b512020a2c2b589fb17461f1c23689d70af602d441c406b85fa18fc0f88125079e122a011c02713ce008c0e386010f8e04cc046809f05e601ac0da853100c2234a04fcc5512022dc4467406b8046071c30087c7011a0bcc0358ab100c233f2035c9e70046071c09981ec804702344f381b70746008c50181db0742048404f81a711e223bc47285fd09ce2acc3e787c700d6126424b879b13ae095c07c8c2c813f0e840c782510346027c144868d0eaa04ec3e487c705ba0b7c15b830d061628e435f89d7152619ac50f822503ee05c4035856f1295027e461809f1181042e144810a834709440e681b2831f0e84482890303de148c27387cf0f8e1e6c4eb81ab185904861d08941117e23b40dc893f12020a242738ab313b60c3418583e913a5027e273806a804702341d189e70c42280c0ed809f0926068c5588ab30fda069c01188c0813f250445f88ed127e328c1448aaa811b009c4f38621011a071c099860103da1f1c24989d70c8e0d943258ab30b120e140d4846514d502360f9855509ee13d40c78373011a33fc31f811b02421de41b0809e83e702ec4f387a1041e118c0f9420f8c42081c2498ab315462452103c8bf11da296449141f3852e18dc31f833519490136542804c83db279c45f88ed1246240405b8bc917e9078e11383e30331077e18887f2835716440d5864683b70a5c17983110ef204543f98361195a2fec0f941cd91760a24474406188ca01820e3cc8f01c10706096822f0fad06ce4928aab124d06b6232808f892618843e487c70fa20a9c4f0877313ae078c3c6808f085a11741b2820506ba0efa01ac7c9006a1f1a047c477011d049e49188d31972249429580d280cf18dc31c81270ae615c410389a500cd06ae24c84970c9201ac10f8251000506a62b985710fba0dd427d41a38c4207020bdc36d06d2005c04e41558a6e077c568414988e22d42014c903005223ba0a3c92511de1d54460413b988e0af209ac8cf168622da027c13d009d045e114839b0bb900ae01585a881fb14f432c8749046e06aa05ac49b03ee11c405a401180222132016c253005903b6658804881a718842498ba2816707b42e540a38c8e260c25d406f8f8e275c249846900dd02361808cfe80d7148c3fc405f8a4e148c0ac405d84b60a1c070401b92aa006c482404d836604ea024c0070033013404189e70261005e5e18258800f0464035804d0d0e001c00b86410262006427082a1083a040c542835305060a64080805f01221b6c0134019800e013434380170c8204c4035816302be0594080805f0122043400c831d06322a1419e833915fa10741cf854f07f603b4081827300920cb200cc6870032040c151811680330594080816302aa1a1c320813100e21b5c09a8159173e006408f4017809a279c003804d0d0e04c402e80b30a6e005c542815f18e20d4c147815f0a6e1a1c18280cf161628f40d684fc80bb001c026868701462ccc046805d0be22bf426c839880bb0234039811f00ee118c3438239049a056442080270a5a) (ReplayFast.packedGroup 6 0x202c09788ef11ca23a4237806f11ce14a44fe811303de0b8c172804a809f00d400681290116009c259804f04a202040bf8117024601bc07c8529146e06a43e484eb094e27840a4807d024a11340658389088d01f651b87d1145e1f2451c80b7094a2a4c134836d03fa028406486eb0dea05745cf818680df057c343806e809f057c34385d301de013c037c425094e11242714035806a02440068027020601f407984090a9e01ba079c11902621b6c080407d8a9a01be05c8048806b0034079803500de04bc08b80f90a5217fc3e4846300fa29644fd812501562092037c03501e6118c01385d300de202c47c88ef11ca239c29481ef02260b8c172804b13fa23a2037c105006b03cc231803501fa23e4486813f0302090201ac00d004e01bc09780ef04a2045c2a680b9028615643e4868d006a0492037c00d01e601bc47788e51016153423180b911e2044c2958a351199044e2ff81ef0f9e1f1c172879b13ae13cc1c8406f8102240c2a680b900de17fc346852b116e233c156803081e703cc01385d30226202c47c812f11de239447385290bfe1f243e787c703761e6c4eb84f311d227f44f182e305ca0e44025411381e6009c00684b3022605fc08b80ef01f209442948123146e06a43e487d109ce278451c8a2f0286052405c854f108203d45378125016e129401e820906da0704085411381e6041601385d30102013e481880f11fa23ec51b8529009e1f22079c00d01371124212868709b600bc12380f28013002407a409391a6249c29581ea811b1a1c2a7824d011a02e2037ca350f921f3c3e380710f36275c48188cf042a2412015c52b0a522342003c041000d0036006853702a2024c609400188d21f443c68a2f0f8e275c516849300de05e40f68219031e0004015809b039d010639687dd0a05003600681330082040c0398119000e053c0988479029604143f687eb0ed606ec0ad822105ce044a082c14f026211e403b820f004e124c082814103da1e140018193097d0106006804112a624bc07e8949106e077447c88e30c0214ac10887c903de278410081d3022627944ad4041801a04cc2e98115008224fc476810f103e235c29585ff0f92009c027c46f14b2003a020c00d0266045430087cf0f8e1e6c4eb804f022e03d4107852b042e0104300404f801a04cc08a86010f92278451685d308f21a8c0b6804f02e6073a027c7c9037611e4110820113c21a8c2e982230226013c50a87fb1181013e3e481bb044611e411082db04021f1c4eb87d10f1a063c4f086a3190a1f740278437142a062a027c7c713ae1f3c3cd8367078e13f40258521009d062e3e389d70f9e1e6c05b8295042a22ca0b6c6010f9206ec23c822104021f1c4eb89e10d461f3c3cd8133119e333c47282150446089a08ac12312462494469852b0bfe004608a8026801b003408c807b029e04c423c81030a9e02445be813e801b003449780fd1292077447c877d0c0224343e481bb0021044e2e9855f044d01f6091807111f90036006807b8622329a020c5d30abe06b2008c22105b60c4450a807c801b0034476810f01022402006c041001a202c474812f11de2394478860108f21f243e38a2d039e15fc2be81bb13ae125c2eb81f7165100360db818b0102045c0a1812309ce18043e487cf0f8e1f4451c86bf0f36275c517820f0f8a13cc008807b022605b429486f50da61abc00680f8831723f40ea80ef1206241430084e70f9227840dd8c6103a6062a020c5d30abe010440588e9025e239430084790f9227840dd85d718c20b8c113c04b078e10b2020c55f0ba608ac0408227024500360db838b008209440db8b43024a1d540858a9305ba031c00681868457157c2e988fd044f18040d6c1ad004d085e027814283d717fc3e787c70f36275c10a41158f8e275c4db849308d207b410b404f96522c84027884c812f0c4450a8c1105a2045404b835480b327cc0f58cb4807300e402c417b807205ea00bc039002d01be01c806e814b00e4589402380460292112c0230919067e01c819e843b00e46124075804601d2029c02300a5026e01c809a843300e415341a18072068210bc0390709041601c8104842b00e413f421380722e9206ac02301a9001601c8004842300e42a2420f8072300a106c0231031080e011885c83af008c0eb41f380461e9a0f8c0390f6907be01c869883db00e41b241e580460f120efc039057d076e01c8ae283ab008c62941bd80722e8a0dac023187506ce01c8aaa81ff008c07f4137807204da0d5c039143d06a601c8972834700e456d41938072298a0c7c0391709062e01c8774830700e44ed417f804620ca0bcc0390c8d05c601c864882c300e422f4155807211720a1c02312b1050601c864a8277008c0a04131804604c2097c02311ed049601188c88247008c49641218046257a08bc02312a1043e011894681fb008c4b340f98046247207ac02311c103be011890a8147124c05140e5942a232a06fc03908d20412008c0230072254441e816d03ca04ac3ae895918622be400840b98d0e28742f385e9083a02e205dc0391109028e01c87d10f1a1f1c4eb8469014501860b180608173091c00a40a79336029a03cc03900f22b6c08b408f8072176203ec3f91821014609288be80130144004804680d729bc5a1884080cf00e417484830172)) (q (ReplayFast.packedGroup 6 0x1f243e787c7037628e40388ad90e061e6c4eb85830cd6240c4678027014a160405087330966001c00d80458a4616440c181bd093a0c3c05d819b00f212e41c6850c808720044b888d8802f00a400780171206079412880710f9217fc6868043028d005e00389710f9201c400b801b921a269c2bc801a8053001c4a688f30052017450287c9105601144944029800e23cc00780470512231402187a1005217f2023c007105623cc30087c900e2241c50580458136009a01ac9a700a500a63e48071142a241a012c0c9017a1bd4012400f801e04bc01a8125021e001c08b812112d61f244f080271702048a012c18704d6070a007c035000e00940138013063a00a400781b90083248c2378206801f009c00788c103ea1f244f08b811249003e020802708d2071c02f81ef05b6003c0298b1f035e2c3c5988878801f071c013846900be07bc170800e8083071c0138007129a20ac50287c9013624a201cc297111a014c18e8059136a2fb2014c2970152009600380d5004a2e2c0d3804511d900960208047026600d40e3800701aa009440f8393127e06e446b88bf037a28140c1813d0f921f3c3e381bb15b21c0c4eb8583004e2de405280030346087c1058078804b01040238035038e04cc003813b01aa00e4014809705b6009423c89248073071c003805f140a16440c187c90f9e1f1c3e881bd03762b643cd89d7145e126424b85830446160461c80390005011e01a81c70266001c06a894d128600445024041800e035401a80410512231446085230b2222fc022cab1004d010600380d5008a010400b893e8083011401a8047008207d2023c5230b22034c0134045806a001c4a188c50d1a01060408010807f28540da403980b6068c10f874b014d00d62728b43026600d402e8c9c806b285400380d51686315c667849f030500be10983b2802f060c004c309194d001e0178017000e015407080090063323c08481028013005c004802f805e012400b8a03008100be00b8007140601740098007002e280c02e81c7050604cc472805717ae06c401b401780d2005c0178103000e0a0c00e8101050a05640468048805f005c00382830d0e00740e3824d0a9e02340ab401d806201aa00bc017003a001c141810302020a140ac824d006a021200ec017003a040a010c0d1029e04c450a8091007e1b7403881b706160c343f5828d041e0534390401d80e628540488b43007d005e003802f038e153c1268027003a202c47c812f11da23bc45a80750926028c0e780e70ed6073414f89a902aa10b406b80af077a0d7401084bf06de13ac3c2873b002e037a00ec027000e00bc0e3824d0a9e174c14488cb117e04944608803092611a40e680a30136039c3c387eb097e07b400e4035834a0622017ca15005e2d0c44e402f800e2d0c02e401d832600e200ac4691245003e0ea88fd153622da003c069000d00362378a9a80131a1c0b28299110200240458194801314dc3858782800f0054013800d003a00bc0048119020204c408186db0122021c0034009801a009c00a801d00de174c004880b025e239c474846f0c0227ec01287c90f8e04444f0800f085a03a4132820102f60b1c277804a8013007429b898500120c8c01d402594be0882004c01d00de174c29b802501f2048c0778251005e049401a87c9150e002201ac0b713c228e427c8432804b0204300880f004a23f2017c537130a2a14023401d8d0e14dc4c28174802b0034343801d020604c401a8027002a047c08c8a15020202dc4d487710dbe01243b18061005e057c0438315009e13840ac803d01b6031407f8152804b026c3e4401d803a254c0068027006a005448f852911f203f4497846f14b2039200ec035004e007409788ef10160ad4006801511ce14a42ff87c90376009418a80470089009609788ef001a005447385290bfe1f240dd880b056a0094022c8e9116a278c4fe802d942e099200ec045006a009c00684b3003a04a40438315094e011c03e812502fe045c07c80f50246306c05b85290f921f4452c84a5147228bc2388369178200b45cf407d810e057c34382b50ba618043e487cf0fa206ec3a98a2f014a30e404d89250126157c03e804f14fd026e4f081e9135101f648788d3117614a40f782e700960f1c1e18a2a809f178c0c24047894e057c343844d0196320426f81530846046c112401d808a00d4013800d096600740bf811701f214a40918a370f921f3c3e889e114721e6c5178149142a011c09280b7094a0da402780f5173e00f45e0810b025a00b60ae807d005a1bb2027c54f049a02e40a1884d032e076200ec035004e003401286010f92278400e88c11492249200ec01d009e018650e8184809f18043e489e1056a013c0c589a8804b1a1c2268165047e091c6398ca905b6294c012852108c607ba00ec5d3141611bc30089fb0f9200740f44045801a00d400ac06f0a9a1a1c04d80e3002a011401880f3164e0d0c1e94015813611242a684250d0e0e941218381044a0054123806081e71a1c64b816518e600ba071c09b08921a1c07d824d0bde08940b18d2500c1013e15a8a0b012500d60278091020600d4013800d00de057c34384a701e6113464080cb0812137c211824d01c60892027c035001a013c4a980fd11f2243403887c900de28dc48f404f806a009c00685d3009e) (ReplayFast.packedGroup 6 0x27fc0f3842f018a065c0eb82b1004500060048445000600243dd8021000203342ff80270f9206ec4f0800b003d000600180090a6e1fdc00e80090a6e104c2e984ff0c021f244f08027002a05dc000401d8d0e04340af8003051e349c00185371756293c1a585b50039007e40b801e800324bc0008922802b11bc00a401f925e007c47e40218006002429d871c803f09b4494401d806e0782004c009002f000c14780a88013000c004811701fa009c00e820d0242148c0698017021d00760018009022e009c2e986cd01ea14ac007812301fa043c04f859b01a500260048953004e00744b089710f9227840dd892f0017278c16d800a803b000c00489530d9a238c0078003125e14ac10181ef05b62f1405589fa8037000c147854d017d0026004852100331c7400140118056245429a88d88013000c2ff87c713ae009c0048011002f0a3c3ea8013800626240354011827600441848003051e0034196806503ce2e5c4ff80cf0dfa059c0c8886480232d144db83928013009c2ff8009001f000c147801d0fa900263e481bb13c2000c366800f024e278c16d8008801f000c14786cd0faa000c147842f14d2078c2d7821b04e50036001828f00c60bec08e8c011601001e00280068017000c004c9871789001e23480ea800b096c001c0070016001400180111406003a003c00b000e000c0988009134e020a005c00d088a000c0068007000a280c0ac800b0061003e0188158801b0034001811909ca000c0a78131004e11a40028103020200c45c081590ed600e43ef816e801b000c03b80030232001c0a280730b2200140818027029e04c423c8021092604042138178800b003c2228003000e04c4041800f134e000c006800f000a0c5c0138003023204c40a78469000e01dc0a281030296004c0ac805f142a040452d87670eda27843b589ab15b21e1c3ef81d100361d1404a80b3136a198c43c8129031a08ec0cd80a68027001401c800e800b009c00181190262053c234800700ee0514081809104a204fc002872b00ce02c4274801302b2160400f40138006052c03b84eb09d2071437a81b70391003e001800f0012001c09880830622061401d85c0801f00240038003140605aa006c007003100260038003001204c404180070622021442c8b1f18d2173c0784009800601cc003814500ee1644081813102d6024403887eb0011002e50a816a800b094417081de8007000c006800b00090036001800d025e003c501805c801f000c003800d0242004c07a88010fa228bc09781b5000a00441888125013203e401e8123021603145f7400d800a000c00680130022071a006c003000a280c0078011001a22d440588f9119a20043e481bb004e09b42c088e9005a278a006c003000a00440078a030966009c00b800d125e205c46988010a6202643e487c70fa2160448781bb13ae28bc01e8583014a02f407b86d10dde023c10480dd015a031c24e81390439005e50188031166232c45d88010a6203645bc846f0f9216040f789e10ee60ba4173857900b603dc3ae86e713522b3c09b8261005d004650180990811003e0018a03000e23cc6658a15118a009c0068928800b000c2228007000a0484087812f001e049434687c713ae03540d587d1145e1f3c3a98ad900060a2427f8a0301ea14c404c80f903e600f405d873d0e9604ac24c81390281003e0018445000a000c00381cb007d00160018445002604cc002805d193a071a002c0130266001c06a8003001e202c47688f311ca233440085310f9e1f1c3e88ad913ae1e340d58a15116a0264473840d007a160c5a781a1047a1264002400f8c02003c00b8007002603340088041004d004600380130266004406a40178132000a007c0130266001c06a86010f8e275c3e78ad90f9206ec0688007000628540288c57119e203c298809911f610340cf8b4f0932003a009ca030005003e2c18223000b06ac1bf4003801e00a401a800501fa001c0908117025e004c092828912e21f1c4eb820d02e2148c0de813d00520ad400b80f50f9e1c0c56c87c913c2003c2598027040a000c0d1821f037e08a40ff812302920092014c005002e001c09780ef036a094402140178052001c0028121022e04bc0098125051225c43e389d7001e00d41068035002d00a6002812f01de09440148043800e00140908117025e004c0928289001e269c0d98142805300140978013024a0a240038121022e25c43e389d7041a005e07e8009801205c2009ca15000e00145a1800f03f206d2002c013000a23bc02e828916862302009c00500260c4450a8ca7038d004e00b88e5002e00a400988f91016148c013826d0bf9005e002801700f6017200bc00505120a1c014852300fe04d2002c029000e005c0218013034e23bc47c8b8b030606f409e802716f216042ff87cf0f361f243b989e103060ad450a8003116a23a40ce846f1352160c50b842d015e0012021c017142a010c4608027001a2492021c017142a003c01a82b5005212cc4b887c913c206ec2c1807b004e02942c0802511962924497402592e21f1c4eb87cf0f361c0c56c87c91472148c2c88183040a06f424e8003033a087c0be85f709d2140404e8731008a0094459401b8b0616040ed80a0802f005c014801311f2001c0d385ff101623941368026802f00a400780170086))) (q (q (ReplayFast.packedGroup 3 0x3004001401d978a000a00dc27700050016002829c802b2bac0014011851e000a006c2ed0005002e50a8001802e0002004c7d500050006001800105061f54004806d0005002600980030016002409d800d065a000c0cc81fb03c6022443481688017000c0c88b4300020a0c37e400980120004141804d01160542004c00300020024005812505161b3407a400b8026000c0048117003603e429480fd021e10bc1848033004d0026007800300020a0c05a8027002a1f5400180010506078c00d8273002219b2000c001088a0022000c0010042002400187bb01ea03e407e800b1812310418481710b1229ea005c003051e) (ReplayFast.packedGroup 2 0x9c249846902f2160c2c087ed0fd61e643b980c102b2017c55b87e9001e00342c88161020e001415c827d057613a40f8400f800e00040a24007800203b40078003801a002c0008073004e0464237814f000e1dac216836700060212006c0010295002e098800180020034005841f0039000e6628002803f)) (q (ReplayFast.packedGroup 1 0x14000800701860062000c0010016006c00f8015023202ac16d836708de10d44f14005800a0026008801300110016007800b000201dc0398591029e) (ReplayFast.packedGroup 0 0x84450012000a000c017004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470634 : (runProg 6 (evenMask 217) (s2470634,get4 s2470634 0) p2470634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h54 h58 h59 h64 h91 h96 h105 h107 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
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
  have good : Claims4 f s2470634 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3902,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u54 (R u6 Z1077 6) 54),(R u71 Z2004 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z303 71),Z3982,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2346,Z3307⟩,⟨⟨Z633,Z4082,Z633,Z633⟩,(R u96 Z1523 96),Z2601,Z3510⟩,⟨Z845,(R u107 Z1777 107),(R u54 Z2767 54),Z3754⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3924,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1129 7),Z2049,(R u57 Z3117 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4006,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u91 Z1411 91),(R Z2408 u43 43),Z3331⟩,⟨⟨(R u70 Z674 70),(R (R Z4114 u106 106) u109 109),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u96 Z1570 96),Z2647,Z3581⟩,⟨(R Z922 u27 27),Z1836,Z2820,Z3803⟩⟩,⟨⟨⟨Z164,Z3942,Z164,Z164⟩,(R Z1187 u32 32),(R u107 Z2203 107),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R (R Z469 u73 73) u106 106),Z4026,(R (R Z469 u73 73) u106 106),(R (R Z469 u73 73) u106 106)⟩,Z1442,(R Z2459 u64 64),Z3385⟩,⟨⟨(R u71 Z717 71),Z4142,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1623 96),Z2679,Z3641⟩,⟨Z974,(R u6 Z1918 6),Z2845,Z3839⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3964,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1275,(R Z2301 u41 41),(R Z3262 u123 123)⟩,⟨⟨Z574,Z4046,Z574,Z574⟩,Z1488,Z2485,Z3441⟩,⟨⟨(R u96 Z777 96),Z4164,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u1 Z1653 1),(R u54 Z2701 54),Z3689⟩,⟨Z1019,(R u7 Z1968 7),Z2894,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3906,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u70 Z1095 70),Z2023,Z3098⟩,⟨⟨(R u71 Z311 71),Z3988,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1391,Z2371,Z3311⟩,⟨⟨(R u6 Z642 6),Z4087,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1534,(R Z2616 u59 59),Z3517⟩,⟨(R u114 Z875 114),(R Z1795 u97 97),Z2806,Z3760⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3930,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1144 71),Z2061,(R u57 Z3124 57)⟩,⟨⟨(R Z391 u41 41),Z4010,(R Z391 u41 41),(R Z391 u41 41)⟩,Z1416,Z2416,Z3339⟩,⟨⟨Z686,(R Z4119 u106 106),Z686,Z686⟩,Z1575,Z2655,Z3591⟩,⟨Z931,Z1852,Z2829,Z3823⟩⟩,⟨⟨⟨Z190,Z3946,Z190,Z190⟩,(R u96 Z1200 96),(R u107 Z2254 107),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u91 Z506 91),Z4030,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1451,Z2463,Z3408⟩,⟨⟨(R u71 Z726 71),Z4146,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1627 96),Z2683,Z3647⟩,⟨Z979,(R u54 (R u6 Z1925 6) 54),Z2850,Z3859⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3970,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1292 u58 58),Z2332,(R u96 Z3294 96)⟩,⟨⟨Z579,(R Z4052 u106 106),Z579,Z579⟩,Z1500,(R u57 Z2502 57),Z3469⟩,⟨Z792,Z1695,(R u54 Z2707 54),Z3708⟩,⟨Z1039,(R u7 Z1976 7),(R Z2907 u118 118),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3912,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1113 7),Z2034,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z315,(R Z3994 u106 106),Z315,Z315⟩,(R u91 Z1403 91),Z2384,Z3320⟩,⟨⟨(R u6 Z650 6),(R Z4104 u109 109),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 (R u91 Z1561 91) 96),Z2626,Z3524⟩,⟨(R u114 Z886 114),(R Z1820 u44 44),Z2811,Z3771⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3934,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1152 71),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u54 Z3178 54)⟩,⟨⟨Z431,Z4014,Z431,Z431⟩,(R u96 Z1420 96),(R Z2432 u109 109),Z3372⟩,⟨⟨(R u7 Z695 7),(R Z4132 u109 109),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1615 96),Z2665,Z3606⟩,⟨(R u91 Z939 91),(R Z1874 u5 5),Z2836,Z3828⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3952,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u57 Z1223 57),(R u107 Z2258 107),(R Z3237 u59 59)⟩,⟨⟨Z527,Z4036,Z527,Z527⟩,(R (R Z1476 u89 89) u125 125),Z2470,Z3425⟩,⟨⟨(R u71 Z732 71),Z4156,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1635 96),(R u114 Z2687 114),Z3654⟩,⟨Z990,(R u70 Z1944 70),Z2858,Z3863⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3974,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1306,Z2336,Z3298⟩,⟨⟨Z590,Z4058,Z590,Z590⟩,(R u96 Z1510 96),(R Z2511 u50 50),Z3489⟩,⟨(R u1 Z802 1),(R Z1718 u50 50),(R (R (R Z2747 u113 113) u118 118) u125 125),Z3715⟩,⟨(R Z1051 u69 69),(R u71 Z1988 71),(R Z2911 u118 118),Z3885⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3918 u106 106),Z35,Z35⟩,(R u7 Z1122 7),Z2042,(R u57 Z3110 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4000,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u96 (R u91 Z1407 91) 96),Z2392,Z3324⟩,⟨⟨(R u70 Z667 70),Z4109,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 (R u91 Z1565 91) 96),(R (R Z2642 u113 113) u123 123),Z3564⟩,⟨Z902,(R Z1824 u44 44),Z2815,Z3787⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3938,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1163,(R u107 (R u105 Z2197 105) 107),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨Z440,Z4020,Z440,Z440⟩,Z1431,Z2444,Z3378⟩,⟨⟨(R u7 Z703 7),(R Z4137 u109 109),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1619 96),(R u114 Z2675 114),Z3620⟩,⟨Z954,Z1905,Z2840,Z3832⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3958 u106 106),(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1235 57),Z2269,Z3257⟩,⟨⟨(R Z549 u44 44),Z4042,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R Z1480 u89 89) u125 125),Z2476,Z3434⟩,⟨⟨Z752,Z4160,Z752,Z752⟩,(R u96 Z1639 96),Z2692,Z3663⟩,⟨Z1002,Z1958,Z2866,Z3873⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3978,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),Z2341,(R u96 Z3303 96)⟩,⟨⟨(R Z602 u5 5),Z4062,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1518 96),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3501⟩,⟨(R u1 Z811 1),Z1749,(R u54 Z2755 54),Z3739⟩,⟨(R u6 Z1069 6),(R u71 Z1999 71),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3903,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u70 Z1086 70),Z2011,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u71 Z308 71),Z3983,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1375,Z2348,(R u96 Z3308 96)⟩,⟨⟨(R u6 Z635 6),Z4084,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1525,Z2606,Z3512⟩,⟨Z847,Z1778,(R u54 Z2768 54),Z3756⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3927,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1130 7),Z2051,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z373 1),Z4007,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u96 Z1412 96),(R u107 Z2413 107),Z3333⟩,⟨⟨(R u70 Z676 70),(R Z4115 u106 106),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1571 91),Z2652,Z3582⟩,⟨(R Z924 u27 27),Z1849,Z2821,Z3810⟩⟩,⟨⟨⟨Z187,Z3943,Z187,Z187⟩,(R u96 Z1194 96),(R u107 (R u105 Z2209 105) 107),Z3211⟩,⟨⟨(R (R Z472 u73 73) u106 106),Z4027,(R (R Z472 u73 73) u106 106),(R (R Z472 u73 73) u106 106)⟩,Z1445,(R (R Z2460 u44 44) u64 64),Z3386⟩,⟨⟨(R u71 Z720 71),Z4143,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1624 96),Z2680,Z3642⟩,⟨Z975,(R u54 (R u6 Z1921 6) 54),Z2846,Z3840⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3967,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1286,Z2329,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z576,Z4047,Z576,Z576⟩,Z1490,Z2486,Z3443⟩,⟨⟨(R u96 Z781 96),Z4165,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u1 Z1656 1),(R u54 Z2703 54),Z3690⟩,⟨Z1022,(R u7 Z1971 7),Z2895,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3907,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u70 Z1097 70),Z2025,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z312 71),Z3991,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1395,(R (R Z2377 u106 106) u109 109),Z3317⟩,⟨⟨(R u6 Z644 6),Z4088,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1549,(R Z2618 u59 59),Z3519⟩,⟨(R u114 Z880 114),Z1799,Z2807,Z3761⟩⟩,⟨⟨⟨Z88,Z3931,Z88,Z88⟩,(R u71 Z1146 71),Z2135,Z3158⟩,⟨⟨Z421,Z4011,Z421,Z421⟩,Z1417,Z2418,Z3341⟩,⟨⟨(R u7 Z688 7),(R Z4120 u106 106),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1576,Z2656,Z3593⟩,⟨(R u91 Z933 91),Z1860,Z2833,Z3824⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3947,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u96 Z1204 96),(R u107 Z2255 107),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u107 Z507 107),Z4031,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1453,Z2464,Z3417⟩,⟨⟨(R u71 Z727 71),Z4153,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1628 96),(R u114 Z2684 114),Z3651⟩,⟨Z984,(R u70 Z1935 70),Z2855,Z3860⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3971,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1293 u58 58),Z2333,Z3295⟩,⟨⟨Z580,(R Z4054 u109 109),Z580,Z580⟩,(R Z1502 u32 32),(R u57 Z2503 57),Z3470⟩,⟨(R u1 Z795 1),Z1698,Z2712,Z3710⟩,⟨Z1041,(R u7 Z1977 7),(R Z2908 u118 118),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3915,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1116 7),Z2035,(R Z3103 u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3997 u109 109),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u91 Z1404 91),Z2385,Z3321⟩,⟨⟨(R u6 Z651 6),Z4105,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 Z1562 96),Z2627,Z3545⟩,⟨(R u114 Z889 114),(R Z1821 u44 44),Z2812,Z3773⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3935,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1153 71),(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z433,Z4015,Z433,Z433⟩,Z1421,Z2435,Z3373⟩,⟨⟨(R u7 Z697 7),(R Z4134 u109 109),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1616 96),Z2666,Z3608⟩,⟨(R u91 Z942 91),(R Z1875 u5 5),Z2837,Z3829⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3955,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u57 Z1225 57),(R u107 Z2259 107),Z3245⟩,⟨⟨Z533,(R Z4037 u106 106),Z533,Z533⟩,(R (R Z1477 u89 89) u125 125),Z2472,Z3427⟩,⟨⟨Z735,Z4157,Z735,Z735⟩,(R u96 Z1636 96),(R u114 Z2688 114),Z3656⟩,⟨Z992,(R u70 Z1946 70),Z2859,Z3864⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3975,(R u7 Z294 7),(R u7 Z294 7)⟩,(R (R Z1317 u89 89) u122 122),Z2337,(R u96 Z3299 96)⟩,⟨⟨Z596,Z4059,Z596,Z596⟩,(R u96 Z1511 96),(R u114 Z2583 114),Z3491⟩,⟨(R u1 Z804 1),(R u114 Z1731 114),(R (R (R Z2748 u113 113) u118 118) u125 125),Z3733⟩,⟨(R Z1053 u69 69),(R u71 Z1991 71),(R u57 Z2923 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3921 u109 109),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1124 7),Z2043,(R u57 Z3111 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4003,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u96 (R u91 Z1408 91) 96),Z2396,Z3325⟩,⟨⟨(R u70 Z668 70),Z4110,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 (R u91 Z1566 91) 96),(R (R Z2644 u113 113) u123 123),Z3566⟩,⟨Z905,(R Z1825 u44 44),Z2817,Z3789⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3939,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1170,(R u107 (R u105 Z2198 105) 107),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z442,(R Z4021 u106 106),Z442,Z442⟩,Z1434,(R (R Z2456 u44 44) u64 64),Z3380⟩,⟨⟨(R u7 Z704 7),(R Z4138 u109 109),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1620 96),(R u114 Z2676 114),Z3632⟩,⟨Z958,(R u6 Z1909 6),Z2841,Z3833⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3961 u109 109),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1269,Z2280,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z551 u44 44),Z4043,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1481,Z2482,Z3436⟩,⟨⟨(R Z760 u32 32),Z4161,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u1 Z1644 1),Z2693,Z3666⟩,⟨Z1003,(R u7 Z1962 7),(R u54 Z2871 54),Z3874⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3979,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2342,Z3304⟩,⟨⟨Z609,Z4078,Z609,Z609⟩,(R u96 Z1519 96),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122),Z3503⟩,⟨(R u65 Z821 65),Z1752,(R u54 Z2757 54),Z3742⟩,⟨(R u54 (R u6 Z1073 6) 54),(R u71 Z2000 71),Z3052,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3904,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u70 Z1089 70),Z2019,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R u71 Z309 71),Z3984,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1389,Z2351,(R u96 Z3309 96)⟩,⟨⟨(R u6 Z638 6),Z4085,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1526,Z2613,Z3514⟩,⟨Z856,(R u107 Z1780 107),(R u54 (R Z2776 u50 50) 54),Z3758⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3928,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1139 71),Z2054,(R u57 Z3122 57)⟩,⟨⟨(R u1 Z376 1),Z4008,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u96 Z1413 96),(R u107 Z2414 107),Z3335⟩,⟨⟨(R u70 Z677 70),(R Z4117 u106 106),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u91 Z1572 91),Z2653,Z3583⟩,⟨(R u91 Z926 91),Z1850,Z2823,Z3816⟩⟩,⟨⟨⟨Z188,Z3944,Z188,Z188⟩,Z1196,(R u107 Z2214 107),Z3231⟩,⟨⟨Z474,Z4028,Z474,Z474⟩,Z1448,(R (R Z2461 u44 44) u64 64),Z3388⟩,⟨⟨(R u71 Z721 71),Z4144,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1625 96),Z2681,Z3644⟩,⟨Z976,(R u6 Z1923 6),Z2847,Z3854⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3968,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1290,Z2330,Z3291⟩,⟨⟨Z577,Z4049,Z577,Z577⟩,Z1491,Z2487,Z3445⟩,⟨⟨(R u96 Z784 96),Z4166,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u1 Z1659 1),(R u54 Z2704 54),Z3696⟩,⟨(R Z1025 u5 5),(R u7 Z1973 7),Z2904,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3908,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1100 70),Z2028,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z313 71),Z3992,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1400 u27 27) u32 32),(R (R Z2380 u106 106) u109 109),Z3318⟩,⟨⟨(R u6 Z647 6),Z4089,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1550,(R Z2619 u59 59),Z3521⟩,⟨Z882,Z1806,Z2808,Z3762⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3932,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1148 71),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u54 Z3167 54)⟩,⟨⟨Z424,Z4012,Z424,Z424⟩,(R u96 Z1418 96),(R u107 Z2425 107),Z3351⟩,⟨⟨(R u7 Z691 7),(R Z4121 u106 106),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1578 91),Z2657,Z3596⟩,⟨(R u91 Z935 91),Z1866,Z2834,Z3825⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3948,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u96 Z1207 96),(R u107 Z2256 107),(R Z3235 u64 64)⟩,⟨⟨(R u107 (R u91 Z510 91) 107),Z4032,(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,Z1454,Z2465,Z3422⟩,⟨⟨(R u71 Z729 71),Z4154,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1630 96),(R u114 Z2685 114),Z3652⟩,⟨Z986,(R u70 Z1938 70),Z2856,Z3861⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3972,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1294 u58 58),Z2334,Z3296⟩,⟨⟨Z584,Z4055,Z584,Z584⟩,(R u96 Z1508 96),(R u57 Z2505 57),Z3471⟩,⟨(R u1 Z798 1),Z1704,Z2713,Z3712⟩,⟨Z1045,(R u7 Z1978 7),(R Z2909 u118 118),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1118 7),Z2039,(R Z3104 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3998 u109 109),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u91 Z1405 91),Z2386,Z3322⟩,⟨⟨(R u70 Z661 70),Z4107,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1563 96),Z2630,Z3550⟩,⟨Z892,Z1822,Z2813,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3936,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1155 71),(R (R Z2142 u41 41) u58 58),Z3200⟩,⟨⟨Z434,Z4016,Z434,Z434⟩,Z1428,Z2437,Z3375⟩,⟨⟨(R u7 Z700 7),(R Z4135 u109 109),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1617 96),Z2667,Z3610⟩,⟨Z947,Z1881,Z2838,Z3830⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3956,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u57 Z1226 57),Z2267,Z3246⟩,⟨⟨Z538,(R Z4039 u109 109),Z538,Z538⟩,(R Z1478 u125 125),Z2473,Z3430⟩,⟨⟨Z739,Z4158,Z739,Z739⟩,(R u96 Z1637 96),(R u114 Z2689 114),Z3658⟩,⟨Z998,(R u70 Z1949 70),(R u54 Z2862 54),Z3866⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3976,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1318 u89 89) u122 122),Z2339,(R u96 Z3300 96)⟩,⟨⟨Z599,Z4060,Z599,Z599⟩,Z1513,(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122),Z3495⟩,⟨(R u1 Z806 1),(R (R Z1741 u97 97) u106 106),(R (R Z2750 u118 118) u125 125),Z3735⟩,⟨(R u6 Z1063 6),(R u71 Z1993 71),(R u57 Z2925 57),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3922 u109 109),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1126 7),Z2045,(R u57 Z3112 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4004,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u91 Z1409 91),Z2398,Z3327⟩,⟨⟨(R u70 Z670 70),Z4111,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 (R u91 Z1567 91) 96),(R Z2645 u123 123),Z3569⟩,⟨Z911,Z1826,Z2818,Z3791⟩⟩,⟨⟨⟨Z161,Z3940,Z161,Z161⟩,Z1176,(R u107 (R u105 Z2200 105) 107),(R (R Z3208 u118 118) u125 125)⟩,⟨⟨Z443,(R Z4023 u109 109),Z443,Z443⟩,Z1436,(R Z2457 u44 44),Z3382⟩,⟨⟨(R u7 Z706 7),(R Z4139 u109 109),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1621 96),(R u114 Z2677 114),Z3633⟩,⟨Z972,(R u6 Z1912 6),Z2843,Z3835⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3962 u109 109),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1272,(R Z2297 u41 41),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z552 u44 44),Z4044,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1486,Z2483,Z3437⟩,⟨⟨(R Z763 u32 32),Z4162,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u1 Z1647 1),Z2698,Z3670⟩,⟨Z1004,(R u7 Z1965 7),(R Z2884 u64 64),Z3875⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3980,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2343,(R u96 Z3305 96)⟩,⟨⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R Z4079 u106 106),(R (R (R Z628 u69 69) u73 73) u109 109),(R (R (R Z628 u69 69) u73 73) u109 109)⟩,(R u96 Z1520 96),(R (R (R u114 Z2593 114) u118 118) u122 122),Z3508⟩,⟨(R u65 Z824 65),(R Z1768 u43 43),(R u54 Z2761 54),Z3746⟩,⟨(R u6 Z1074 6),(R u71 Z2002 71),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3905,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u70 Z1091 70),Z2022,Z3096⟩,⟨⟨(R u71 Z310 71),Z3987,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1390,Z2369,(R u96 Z3310 96)⟩,⟨⟨(R u6 Z641 6),Z4086,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1532,(R Z2615 u59 59),Z3515⟩,⟨(R Z868 u50 50),(R u107 Z1789 107),(R u54 (R Z2778 u50 50) 54),Z3759⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3929,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1142 71),Z2059,(R u57 Z3123 57)⟩,⟨⟨(R u1 Z379 1),Z4009,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u96 Z1414 96),(R u107 Z2415 107),Z3337⟩,⟨⟨(R u70 Z679 70),(R Z4118 u106 106),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u91 Z1573 91),Z2654,Z3589⟩,⟨(R u91 Z929 91),Z1851,Z2824,Z3817⟩⟩,⟨⟨⟨Z189,Z3945,Z189,Z189⟩,(R u96 Z1198 96),(R (R u107 Z2221 107) u123 123),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z4029,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,Z1450,Z2462,Z3390⟩,⟨⟨(R u71 Z723 71),Z4145,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1626 96),Z2682,Z3645⟩,⟨Z977,(R u54 (R u6 Z1924 6) 54),Z2849,Z3858⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3969,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1291 u58 58),Z2331,Z3292⟩,⟨⟨Z578,Z4051,Z578,Z578⟩,Z1499,(R u57 Z2499 57),Z3446⟩,⟨⟨Z787,Z4167,Z787,Z787⟩,Z1693,(R u54 Z2706 54),Z3707⟩,⟨(R Z1027 u5 5),(R u7 Z1974 7),(R Z2906 u118 118),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3911,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1110,Z2033,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3993 u106 106),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u96 (R u91 Z1402 91) 96),Z2382,Z3319⟩,⟨⟨(R u6 Z648 6),(R Z4102 u106 106),(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1555 u27 27) u32 32),(R Z2620 u59 59),Z3522⟩,⟨(R u114 Z884 114),Z1811,Z2810,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3933,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1150 71),(R (R Z2139 u41 41) u44 44),Z3168⟩,⟨⟨Z425,Z4013,Z425,Z425⟩,(R u96 Z1419 96),(R u107 Z2427 107),Z3353⟩,⟨⟨(R u7 Z694 7),(R Z4122 u106 106),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1579 91),Z2664,Z3602⟩,⟨Z937,Z1869,Z2835,Z3826⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3951,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1212,(R u107 Z2257 107),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z4034,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,Z1462,Z2469,Z3424⟩,⟨⟨(R u71 Z730 71),Z4155,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1634 96),(R u114 Z2686 114),Z3653⟩,⟨Z988,(R u70 Z1940 70),Z2857,Z3862⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3973,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1295 u58 58),Z2335,(R u96 Z3297 96)⟩,⟨⟨Z587,Z4057,Z587,Z587⟩,(R u96 Z1509 96),(R u57 Z2506 57),Z3472⟩,⟨(R u1 Z800 1),(R Z1716 u50 50),Z2726,Z3713⟩,⟨Z1048,Z1979,Z2910,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z3917 u106 106),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u7 Z1120 7),Z2040,(R u57 Z3106 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3999,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u96 (R u91 Z1406 91) 96),Z2390,Z3323⟩,⟨⟨(R u70 Z664 70),Z4108,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1564 96),(R (R Z2641 u113 113) u123 123),Z3563⟩,⟨Z898,(R Z1823 u44 44),Z2814,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3937,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1156 71),(R (R Z2143 u44 44) u58 58),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z437,Z4018,Z437,Z437⟩,Z1430,Z2439,Z3376⟩,⟨⟨(R u7 Z701 7),(R Z4136 u109 109),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1618 96),(R u114 Z2674 114),Z3613⟩,⟨Z951,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2839,Z3831⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3957 u106 106),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1234 57),Z2268,Z3247⟩,⟨⟨Z539,Z4040,Z539,Z539⟩,(R (R Z1479 u89 89) u125 125),Z2474,Z3433⟩,⟨⟨Z746,Z4159,Z746,Z746⟩,(R u96 Z1638 96),Z2691,Z3661⟩,⟨Z999,(R Z1952 u118 118),(R u54 Z2863 54),Z3868⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3977,(R u7 Z296 7),(R u7 Z296 7)⟩,(R (R Z1319 u89 89) u122 122),Z2340,Z3301⟩,⟨⟨(R Z601 u5 5),Z4061,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1514,(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122),Z3500⟩,⟨(R u1 Z808 1),Z1746,(R (R (R Z2751 u113 113) u118 118) u125 125),Z3737⟩,⟨(R u54 (R u6 Z1067 6) 54),(R u71 Z1994 71),(R u57 Z2927 57),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3923,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1127 7),Z2048,(R u57 Z3116 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4005,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u91 Z1410 91),(R Z2404 u43 43),Z3328⟩,⟨⟨(R u70 Z673 70),Z4112,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1569 96),(R (R Z2646 u113 113) u123 123),Z3570⟩,⟨(R Z919 u27 27),Z1831,Z2819,Z3792⟩⟩,⟨⟨⟨Z163,Z3941,Z163,Z163⟩,(R Z1184 u32 32),(R u107 Z2201 107),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨Z459,Z4024,Z459,Z459⟩,Z1440,(R (R Z2458 u44 44) u64 64),Z3384⟩,⟨⟨(R u71 Z714 71),Z4141,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1622 96),Z2678,Z3635⟩,⟨Z973,(R u54 (R u6 Z1915 6) 54),Z2844,Z3837⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3963,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1274,(R Z2299 u41 41),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z553 u44 44),Z4045,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1487,Z2484,Z3439⟩,⟨⟨(R u96 Z775 96),Z4163,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u1 Z1650 1),Z2700,Z3680⟩,⟨Z1013,(R u7 Z1967 7),Z2892,Z3876⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3981,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R u91 Z1373 91) u123 123),Z2345,(R u96 Z3306 96)⟩,⟨⟨(R (R (R Z631 u69 69) u73 73) u109 109),(R Z4081 u109 109),(R (R (R Z631 u69 69) u73 73) u109 109),(R (R (R Z631 u69 69) u73 73) u109 109)⟩,(R u96 Z1522 96),Z2594,Z3509⟩,⟨(R u65 Z830 65),(R Z1772 u43 43),(R u54 Z2762 54),Z3749⟩,⟨(R u54 (R u6 Z1076 6) 54),(R u71 Z2003 71),(R (R (R Z3074 u58 58) u59 59) u64 64),Z3901⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470634 ok2470634)
