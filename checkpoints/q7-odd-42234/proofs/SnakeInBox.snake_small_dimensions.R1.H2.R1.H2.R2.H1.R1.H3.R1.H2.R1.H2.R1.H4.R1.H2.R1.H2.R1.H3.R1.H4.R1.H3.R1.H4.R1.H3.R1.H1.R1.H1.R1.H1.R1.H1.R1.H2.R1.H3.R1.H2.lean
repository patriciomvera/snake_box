import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s1749267 : Store4 := (node (node (node (node (node (lf 286739) (lf 104465886920854) (lf 136903762026697) (lf 3440993)) (node (lf 963857191877664914) (lf 105565801250972) (lf 24025546790) (lf 109963242962996)) (node (lf 11208532131) (lf 954875284611965122) (lf 25233924152) (lf 11208532131)) (node (lf 11879686309) (lf 1712209) (lf 3162395) (lf 11879686309))) (node (node (lf 1417373) (lf 66524279119913) (lf 12839366271999003951132) (lf 3457387)) (node (lf 7969822190145161576584) (lf 1581121) (lf 7584194661) (lf 125357211287616)) (node (lf 10773348927599370633253) (lf 118211393167559) (lf 208914457788476) (lf 10773348927599370633253)) (node (lf 12819226791) (lf 132506252353737) (lf 3359031) (lf 12819226791))) (node (node (lf 46730922074131) (lf 106115288703145) (lf 14967038159) (lf 3424633)) (node (lf 6375612447) (lf 7121298999747529801888) (lf 131957301805228) (lf 2031736)) (node (lf 100616656707747) (lf 8560262138234951729288) (lf 3187075) (lf 100616656707747)) (node (lf 132504104607917) (lf 1531270608053633044) (lf 3547567) (lf 132504104607917))) (node (node (lf 1237015) (lf 532541) (lf 9445746396616225063072) (lf 98966247473176)) (node (lf 10625756950164884652056) (lf 55531042021443) (lf 1657386792527724592) (lf 10625756950164884652056)) (node (lf 6789194545579406164104) (lf 15906480325) (lf 3293453) (lf 6789194545579406164104)) (node (lf 103915996881045) (lf 118761685827734) (lf 3473749) (lf 103915996881045)))) (node (node (node (lf 1335443) (lf 31339772813337) (lf 123709622395033) (lf 3375461)) (node (lf 10330428900450345598996) (lf 4362592287) (lf 136904835899593) (lf 131953475846196)) (node (lf 24741763391523) (lf 1026937276964864197) (lf 141303956054201) (lf 24741763391523)) (node (lf 15906218149) (lf 62128917192781) (lf 3227941) (lf 15906218149))) (node (node (lf 148439304618014) (lf 66524816023577) (lf 123160135106716) (lf 3441009)) (node (lf 6241394717) (lf 11806208975238511067168) (lf 893005) (lf 125357748158536)) (node (lf 125906229436579) (lf 40136939708425) (lf 140753462083774) (lf 125906229436579)) (node (lf 1450033) (lf 5839167571) (lf 3506487) (lf 1450033))) (node (node (lf 46732801155093) (lf 136901614280873) (lf 1585320401457348688) (lf 3539321)) (node (lf 12819112095) (lf 9445602264933327044768) (lf 7584210991) (lf 131956697071716)) (node (lf 100067236438178) (lf 113813212455107) (lf 3350935) (lf 100067236438178)) (node (lf 1080969475564880044) (lf 118761551593620) (lf 3375433) (lf 1080969475564880044))) (node (node (lf 47832447000599) (lf 499757) (lf 195720318328868) (lf 1245208)) (node (lf 123708011454623) (lf 55531042086981) (lf 132507191877809) (lf 123708011454623)) (node (lf 8560118009301034107016) (lf 5436465223) (lf 3260687) (lf 8560118009301034107016)) (node (lf 103366241058964) (lf 119311441764553) (lf 3408215) (lf 103366241058964)))) (node (node (node (lf 1122313) (lf 66524816023607) (lf 9150593986187843141784) (lf 3506533)) (node (lf 88520954929301) (lf 106115691372719) (lf 136905372803241) (lf 117659958689846)) (node (lf 55528894275619) (lf 47834058006599) (lf 136904768684216) (lf 55528894275619)) (node (lf 3288719403) (lf 12396716473473078771788) (lf 3457321) (lf 3288719403))) (node (node (lf 13825851550) (lf 101717107974313) (lf 53332690001999) (lf 3391859)) (node (lf 10805813397) (lf 141300197744825) (lf 7584194637) (lf 125358553464916)) (node (lf 1026915284316102818) (lf 1477224663142137864) (lf 17248952545) (lf 1026915284316102818)) (node (lf 62126769446957) (lf 5839151123) (lf 3391803) (lf 62126769446957))) (node (node (lf 99516071190675) (lf 136902151184537) (lf 123710025212065) (lf 3391869)) (node (lf 1318945) (lf 5570601027) (lf 16175194287) (lf 1318945)) (node (lf 10920724719606218145828) (lf 6241787981) (lf 3514795) (lf 10920724719606218145828)) (node (lf 450611) (lf 47834326425623) (lf 3490121) (lf 450611))) (node (node (lf 100615582834835) (lf 4362575917) (lf 128108474179749) (lf 100066832859176)) (node (lf 864779649745649816) (lf 117111478853827) (lf 9445818464106941382832) (lf 864779649745649816)) (node (lf 3288703019) (lf 14027448523) (lf 3277077) (lf 3288703019)) (node (lf 11437260579666835947542) (lf 136904298930391) (lf 3539287) (lf 11437260579666835947542)))) (node (node (node (lf 11275534473) (lf 35737953542185) (lf 6510321741) (lf 3457383)) (node (lf 101715094446217) (lf 12953575583) (lf 1080992018976014504) (lf 109964048269376)) (node (lf 55528894341157) (lf 5839118407) (lf 25502253148) (lf 55528894341157)) (node (lf 7449468967) (lf 132506252353743) (lf 3391797) (lf 7449468967))) (node (node (lf 5570224147) (lf 106115288719513) (lf 15101321431) (lf 3539315)) (node (lf 14832345237) (lf 106115557105825) (lf 132507057823949) (lf 131955757547606)) (node (lf 3154436131) (lf 128107132035269) (lf 141303956250817) (lf 3154436131)) (node (lf 106114751783081) (lf 51132995624981) (lf 3440961) (lf 106114751783081))) (node (node (lf 117110136348821) (lf 1414164371881738266) (lf 8302034753247350751392) (lf 3506557)) (node (lf 35736342732825) (lf 1613893) (lf 1657386792662171728) (lf 35736342732825)) (node (lf 97318121824421) (lf 14027432133) (lf 3178765) (lf 97318121824421)) (node (lf 1482805) (lf 1540282755446259734) (lf 3342673) (lf 1482805))) (node (node (lf 118209782161559) (lf 106115557138605) (lf 129757741613220) (lf 1376296)) (node (lf 2617548835) (lf 117111747322053) (lf 2039929) (lf 2617548835)) (node (lf 7315267629) (lf 16040714443) (lf 3408153) (lf 7315267629)) (node (lf 104465954168998) (lf 136903762043033) (lf 3318163) (lf 104465954168998))))) (node (node (node (node (lf 548883) (lf 1515577) (lf 119311307448473) (lf 3473761)) (node (lf 963870386419851410) (lf 1564735) (lf 136905372803301) (lf 117659824472116)) (node (lf 11476967587) (lf 1026932878649893058) (lf 25233924152) (lf 11476967587)) (node (lf 12685025453) (lf 53331750412361) (lf 3211553) (lf 12685025453))) (node (node (lf 1679517) (lf 66524279119897) (lf 123709890928845) (lf 3285391)) (node (lf 7969822190145161560200) (lf 35738222010401) (lf 925805) (lf 131954281152576)) (node (lf 99517145063587) (lf 113263121064130) (lf 2105567) (lf 99517145063587)) (node (lf 16040452263) (lf 1008921229322191048) (lf 3408183) (lf 16040452263))) (node (node (lf 46732801122323) (lf 106115288703129) (lf 14967038111) (lf 3449251)) (node (lf 6375596055) (lf 9445602264933595545776) (lf 1957999) (lf 125359358771296)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 3195139) (lf 100617059377319)) (node (lf 132504104607913) (lf 1531274456545656852) (lf 3178821) (lf 132504104607913))) (node (node (lf 30238247673875) (lf 4094074925) (lf 1876069) (lf 100065759117336)) (node (lf 10625756967207516225564) (lf 46734412161093) (lf 132507192107241) (lf 10625756967207516225564)) (node (lf 8560081976655523119240) (lf 15906611405) (lf 3326221) (lf 8560081976655523119240)) (node (lf 103366442524836) (lf 999917878962077846) (lf 3490133) (lf 103366442524836)))) (node (node (node (lf 1597587) (lf 66524279136309) (lf 136904298930329) (lf 3391845)) (node (lf 10330428896601853558792) (lf 35738356211759) (lf 136904835899561) (lf 105565330604086)) (node (lf 29139809902627) (lf 1630279) (lf 140754200363224) (lf 29139809902627)) (node (lf 15906349229) (lf 62128917192777) (lf 3309861) (lf 15906349229))) (node (node (lf 1433759) (lf 66524279021593) (lf 123160135041180) (lf 3457393)) (node (lf 4093878293) (lf 11806208974138999439392) (lf 892973) (lf 131954818023496)) (node (lf 99517413531813) (lf 1477224663142154308) (lf 17249018097) (lf 99517413531813)) (node (lf 35737416622121) (lf 5704933443) (lf 3522871) (lf 35737416622121))) (node (node (lf 46732801187861) (lf 136901614280857) (lf 1585320401457348640) (lf 3187075)) (node (lf 14966595743) (lf 9445602263833815416992) (lf 909391) (lf 14966595743)) (node (lf 1384489) (lf 13826097355) (lf 3416479) (lf 1384489)) (node (lf 3691421747) (lf 120960574849172) (lf 3408201) (lf 3691421747))) (node (node (lf 47832446984211) (lf 499741) (lf 195719848296484) (lf 125354526933016)) (node (lf 106113677893785) (lf 11953868503918762827842) (lf 9445818464107210014928) (lf 106113677893785)) (node (lf 1400875) (lf 6376005711) (lf 3326223) (lf 1400875)) (node (lf 846777897163456660) (lf 136903762043093) (lf 3424599) (lf 846777897163456660)))) (node (node (node (lf 40134926082057) (lf 31339772715033) (lf 1810525) (lf 3359079)) (node (lf 84122774184073) (lf 106115691372703) (lf 132506789159081) (lf 1490998)) (node (lf 29140078370853) (lf 5302198343) (lf 1153058409375531192) (lf 29140078370853)) (node (lf 4228259887) (lf 114912858317001) (lf 3506473) (lf 4228259887))) (node (node (lf 1543675923) (lf 101717107974297) (lf 53332690001951) (lf 3424627)) (node (lf 12684894365) (lf 106115691323553) (lf 7584194605) (lf 131955623329876)) (node (lf 1368103) (lf 128106595147973) (lf 17248952513) (lf 1368103)) (node (lf 62126769446953) (lf 12470386349580669698066) (lf 3350935) (lf 62126769446953))) (node (node (lf 117110136283283) (lf 136901614182553) (lf 123710025179297) (lf 3416479)) (node (lf 35736342749209) (lf 13356277955) (lf 131957436039342) (lf 35736342749209)) (node (lf 10920724715757726105608) (lf 6241755205) (lf 3547567) (lf 10920724715757726105608)) (node (lf 3691405331) (lf 1540282755446358086) (lf 3162443) (lf 3691405331))) (node (node (lf 118207768879251) (lf 4362575901) (lf 129757943210180) (lf 105564391079976)) (node (lf 1008894837821505688) (lf 125907571876035) (lf 9445818463007429755056) (lf 1008894837821505688)) (node (lf 7315234859) (lf 14027448519) (lf 3211543) (lf 7315234859)) (node (lf 11437233557518980268054) (lf 123709622509721) (lf 3195229) (lf 11437233557518980268054)))) (node (node (node (lf 13423018121) (lf 35737953542169) (lf 6510321693) (lf 3506535)) (node (lf 119307280490633) (lf 12819292335) (lf 199018987487306) (lf 116561118134336)) (node (lf 10773132750418941878306) (lf 12027664488512367419458) (lf 25502253116) (lf 10773132750418941878306)) (node (lf 11879702695) (lf 123709085556937) (lf 3424565) (lf 11879702695))) (node (node (lf 10134659219) (lf 136902151184567) (lf 123710025162911) (lf 3252619)) (node (lf 14832607389) (lf 141300197728417) (lf 132507057823917) (lf 1835104)) (node (lf 3691307043) (lf 119310502109321) (lf 141303956119745) (lf 3691307043)) (node (lf 132503030849705) (lf 46734814781461) (lf 3473729) (lf 132503030849705))) (node (node (lf 810733705035423890) (lf 1414163271698956314) (lf 9445746397716005191840) (lf 3539325)) (node (lf 53328528777241) (lf 55530236715075) (lf 1657386792662171696) (lf 53328528777241)) (node (lf 128104447402149) (lf 14832771277) (lf 3195149) (lf 128104447402149)) (node (lf 11363464596172608782372) (lf 122609976533143) (lf 3162451) (lf 11363464596172608782372))) (node (node (lf 118209782145171) (lf 106115557138589) (lf 7449665575) (lf 131952670539816)) (node (lf 2885984291) (lf 125907840344261) (lf 3080313) (lf 2885984291)) (node (lf 4094009381) (lf 14966972615) (lf 3424537) (lf 4094009381)) (node (lf 104465954168982) (lf 123709622493385) (lf 3342687) (lf 104465954168982))))) (node (node (node (node (lf 548899) (lf 35737953558581) (lf 136903762026649) (lf 3490145)) (node (lf 1253401) (lf 4362592311) (lf 132506789388489) (lf 1474612)) (node (lf 11476983971) (lf 1026937276696404162) (lf 141303956185305) (lf 11476983971)) (node (lf 15906250925) (lf 62128917192783) (lf 3277089) (lf 15906250925))) (node (node (lf 1679533) (lf 35737953443865) (lf 123709890928797) (lf 3375473)) (node (lf 1270031589472165906) (lf 11806208975238779568176) (lf 893029) (lf 116561655005256)) (node (lf 125905424130211) (lf 117661570228418) (lf 1958111) (lf 125905424130211)) (node (lf 16040583343) (lf 1080978823360118984) (lf 3424567) (lf 16040583343))) (node (node (lf 29139004497941) (lf 136902151184565) (lf 1008928926440472734) (lf 3473785)) (node (lf 6375858207) (lf 9445602264933595545760) (lf 925807) (lf 131956428636256)) (node (lf 100617059360931) (lf 8560262142083443753096) (lf 3219847) (lf 100617059360931)) (node (lf 864788446912544936) (lf 120960776315076) (lf 3227973) (lf 864788446912544936))) (node (node (lf 47830433718291) (lf 4094074909) (lf 59930162274341) (lf 105563317338136)) (node (lf 106113677910169) (lf 55530505183301) (lf 132507192074449) (lf 106113677910169)) (node (lf 8560118005452542083208) (lf 8707854109071898132676) (lf 3162383) (lf 8560118005452542083208)) (node (lf 103366442524820) (lf 122060220711062) (lf 3539285) (lf 103366442524820)))) (node (node (node (lf 1597603) (lf 35737953558569) (lf 136903761928345) (lf 3424613)) (node (lf 10330428900450345598984) (lf 35738356211743) (lf 128108474212521) (lf 109963377180726)) (node (lf 55528088969251) (lf 47833655337027) (lf 140754200363192) (lf 55528088969251)) (node (lf 8707709976289488486564) (lf 12396644407632502292552) (lf 3408169) (lf 8707709976289488486564))) (node (node (lf 1695903) (lf 94298575369917379513745432) (lf 121510263619740) (lf 3482023)) (node (lf 6241361941) (lf 141300197744829) (lf 7584194661) (lf 117661971955796)) (node (lf 125906229469349) (lf 1477220814650114056) (lf 17249018081) (lf 125906229469349)) (node (lf 62126769446959) (lf 5704933395) (lf 3211577) (lf 62126769446959))) (node (node (lf 10182836931263069331474) (lf 106115288604825) (lf 1585320401457250336) (lf 3219847)) (node (lf 12819095703) (lf 4765294659) (lf 909359) (lf 12819095703)) (node (lf 31339370061861) (lf 1679437) (lf 3449251) (lf 31339370061861)) (node (lf 434227) (lf 990910679573102740) (lf 3424585) (lf 434227))) (node (node (lf 47832447049751) (lf 35738221977645) (lf 1603340847750348836) (lf 131951596797976)) (node (lf 123708011454621) (lf 11953940565911115702338) (lf 9445818464107210014896) (lf 123708011454621)) (node (lf 3020251171) (lf 6375989319) (lf 3178773) (lf 3020251171)) (node (lf 1499191) (lf 119311441764505) (lf 3473751) (lf 1499191)))) (node (node (node (lf 145138219417609) (lf 66524279136297) (lf 6510321749) (lf 3408231)) (node (lf 119307280507029) (lf 12953575607) (lf 136904835670185) (lf 125356540198966)) (node (lf 55528357437477) (lf 5839069255) (lf 1153058409375531192) (lf 55528357437477)) (node (lf 7449485359) (lf 123709085573321) (lf 3211569) (lf 7449485359))) (node (node (lf 5570207763) (lf 136901614297269) (lf 1576312652513787934) (lf 3473779)) (node (lf 14832378013) (lf 106115557171361) (lf 7315693645) (lf 1753174)) (node (lf 2751782947) (lf 128107132035271) (lf 17248821441) (lf 2751782947)) (node (lf 11215908654132681343016) (lf 1744981) (lf 3375425) (lf 11215908654132681343016))) (node (node (lf 99516339658901) (lf 7084382990303170461848) (lf 123710025113761) (lf 3441021)) (node (lf 53328528793625) (lf 13624729795) (lf 1974385) (lf 53328528793625)) (node (lf 10920724719606218145800) (lf 7315628109) (lf 3383707) (lf 10920724719606218145800)) (node (lf 417827) (lf 1540282755446358038) (lf 3195211) (lf 417827))) (node (node (lf 100615985504407) (lf 4094074925) (lf 129757943210148) (lf 109962437656616)) (node (lf 1008911880453079196) (lf 117111747289283) (lf 679987) (lf 1008911880453079196)) (node (lf 3288703013) (lf 14966989007) (lf 3277079) (lf 3288703013)) (node (lf 11437260579666835849238) (lf 136903762043081) (lf 3277149) (lf 11437260579666835849238)))) (node (node (node (lf 13423149193) (lf 66524816023605) (lf 6241820749) (lf 3539303)) (node (lf 7969822190145161576596) (lf 12819292319) (lf 199018987487274) (lf 117660629778496)) (node (lf 10773348923201055662114) (lf 113812943986883) (lf 25502122044) (lf 10773348923201055662114)) (node (lf 12819243183) (lf 132505178579145) (lf 3473717) (lf 12819243183))) (node (node (lf 1220629) (lf 136901614297257) (lf 15101321423) (lf 3375481)) (node (lf 2214846487) (lf 106115288670369) (lf 131957302001868) (lf 1867876)) (node (lf 3691372583) (lf 8560262142083443769540) (lf 141303419248833) (lf 3691372583)) (node (lf 132504104607919) (lf 1531274456545771588) (lf 3506497) (lf 132504104607919))) (node (node (lf 954848893111279762) (lf 1548349) (lf 9445746397716005126304) (lf 3383707)) (node (lf 53330676293661) (lf 46734412128323) (lf 13577312605488510795824) (lf 53330676293661)) (node (lf 128105521160359) (lf 15906513101) (lf 3244301) (lf 128105521160359)) (node (lf 11363464596172608782356) (lf 122060287959238) (lf 3391829) (lf 11363464596172608782356))) (node (node (lf 118209782210711) (lf 105565801316524) (lf 24025874502) (lf 100067638165556)) (node (lf 3422855203) (lf 125908377215173) (lf 25233924152) (lf 3422855203)) (node (lf 7315234853) (lf 16040714439) (lf 3473689) (lf 7315234853)) (node (lf 101167352037526) (lf 136904298930389) (lf 3375457) (lf 101167352037526))))) (node (node (node (node (lf 141841429446674) (lf 31339772813353) (lf 136904298930377) (lf 3514795)) (node (lf 13745439023113) (lf 4362592303) (lf 132506789388457) (lf 125356405981236)) (node (lf 1351717) (lf 1026937276964839618) (lf 141303956185273) (lf 1351717)) (node (lf 12684992677) (lf 53331750395977) (lf 3457315) (lf 12684992677))) (node (node (lf 13691617436) (lf 66524816023593) (lf 123160135106764) (lf 3408241)) (node (lf 4093911069) (lf 11806208975238779568160) (lf 7315693645) (lf 1638472)) (node (lf 99517413499043) (lf 1646665) (lf 1827007) (lf 99517413499043)) (node (lf 8781505959783715651750) (lf 1080987069898670284) (lf 3473719) (lf 8781505959783715651750))) (node (node (lf 46731190542357) (lf 101716973658265) (lf 1843297) (lf 3506553)) (node (lf 10805829783) (lf 9445602264933595480224) (lf 7584211023) (lf 136354475212896)) (node (lf 95668787273890) (lf 1486230763086635074) (lf 3227907) (lf 95668787273890)) (node (lf 1080961229026328744) (lf 120960776315028) (lf 3162439) (lf 1080961229026328744))) (node (node (lf 47830836387863) (lf 499765) (lf 195720318328900) (lf 109961363914776)) (node (lf 123705863954585) (lf 55531042054213) (lf 132507192074417) (lf 123705863954585)) (node (lf 8560118009301034123400) (lf 1695823) (lf 3211535) (lf 8560118009301034123400)) (node (lf 101167217803412) (lf 123709622509781) (lf 3359063) (lf 101167217803412)))) (node (node (node (lf 13020446866) (lf 35737953558553) (lf 9150562459341049888920) (lf 3457381)) (node (lf 10330428900450345582600) (lf 4228309023) (lf 136905372803273) (lf 116560447045686)) (node (lf 55528357404707) (lf 4899528771) (lf 140754200232120) (lf 55528357404707)) (node (lf 1433647) (lf 12396716465226540220488) (lf 3424553) (lf 1433647))) (node (node (lf 1695919) (lf 106115288719541) (lf 1826911) (lf 3359091)) (node (lf 6241624093) (lf 106115691389089) (lf 62129722662957) (lf 1736788)) (node (lf 125906229502117) (lf 1477224663142154248) (lf 17249018049) (lf 125906229502117)) (node (lf 35737416605737) (lf 5839151171) (lf 3277113) (lf 35737416605737))) (node (node (lf 10182981046451145187346) (lf 136902151184553) (lf 1585320401323032608) (lf 3375485)) (node (lf 14966579351) (lf 5033730115) (lf 16175194319) (lf 14966579351)) (node (lf 26940786647049) (lf 5167996997) (lf 3482023) (lf 26940786647049)) (node (lf 3557187603) (lf 1761367) (lf 3457353) (lf 3557187603))) (node (node (lf 10256777044239291965458) (lf 4362575925) (lf 130307766132933) (lf 98967321215016)) (node (lf 123708011454617) (lf 112713432342723) (lf 9445818464107209818288) (lf 123708011454617)) (node (lf 352291) (lf 7449862223) (lf 3227925) (lf 352291)) (node (lf 11437260579666835947558) (lf 123709622509769) (lf 3490135) (lf 11437260579666835947558)))) (node (node (node (lf 110512261243017) (lf 66524279136281) (lf 53332555767837) (lf 3424615)) (node (lf 101715631349911) (lf 12953575599) (lf 1117024664621449384) (lf 131953610063926)) (node (lf 55528894308389) (lf 5839052867) (lf 7315628093) (lf 55528894308389)) (node (lf 4228243495) (lf 132505178595529) (lf 3375413) (lf 4228243495))) (node (node (lf 1812127763) (lf 106115288719529) (lf 123710025162959) (lf 3506547)) (node (lf 12684861589) (lf 141300197728441) (lf 7315693613) (lf 125358687682646)) (node (lf 3691323431) (lf 128106595147913) (lf 141303956250849) (lf 3691323431)) (node (lf 106114751783085) (lf 51132995625029) (lf 3408193) (lf 106114751783085))) (node (node (lf 117110136316053) (lf 1414164371881738282) (lf 9445746397716005191888) (lf 3473789)) (node (lf 53330676293663) (lf 111063963566275) (lf 62129856946257) (lf 53330676293663)) (node (lf 10920724719606218129416) (lf 14027432139) (lf 3211529) (lf 10920724719606218129416)) (node (lf 417811) (lf 1540278906820018198) (lf 3211601) (lf 417811))) (node (node (lf 118208171548823) (lf 4094074909) (lf 127558718357668) (lf 117659019165736)) (node (lf 1335331) (lf 125908377182403) (lf 24830951474) (lf 1335331)) (node (lf 4094042157) (lf 16040730831) (lf 3375385) (lf 4094042157)) (node (lf 105015642742935) (lf 119311441666201) (lf 3162463) (lf 105015642742935)))) (node (node (node (lf 147339658756124) (lf 31339638497305) (lf 6241820701) (lf 3391851)) (node (lf 7969822186296669536392) (lf 864796144030826654) (lf 1941613) (lf 1572928)) (node (lf 10773348927599370608674) (lf 118210990497987) (lf 208914457788476) (lf 10773348927599370608674)) (node (lf 12819226795) (lf 132506252353741) (lf 3506485) (lf 12819226795))) (node (node (lf 29138736029715) (lf 136901614297241) (lf 15101321375) (lf 3408249)) (node (lf 4228128799) (lf 141300197630113) (lf 131957302001836) (lf 1966192)) (node (lf 96218610196643) (lf 7969930299079227113608) (lf 3162371) (lf 96218610196643)) (node (lf 106114751766697) (lf 1531274456545771540) (lf 3522881) (lf 106114751766697))) (node (node (lf 954862087519248530) (lf 4362575925) (lf 9445746397715736690848) (lf 92369177608216)) (node (lf 53330676293657) (lf 55530505150531) (lf 1657386792661942320) (lf 53330676293657)) (node (lf 128104447385737) (lf 14832738501) (lf 3260685) (lf 128104447385737)) (node (lf 11363446580124630417428) (lf 122060287959190) (lf 3424597) (lf 11363446580124630417428))) (node (node (lf 819742003801809042) (lf 105565801316508) (lf 24025874470) (lf 105565196386356)) (node (lf 10699336765825203077155) (lf 125908377247941) (lf 25233924152) (lf 10699336765825203077155)) (node (lf 7315365933) (lf 16040845519) (lf 3490073) (lf 7315365933)) (node (lf 855785096552431766) (lf 123709622493337) (lf 3408225) (lf 855785096552431766))))))
set_option maxRecDepth 524288 in
private def p1749267 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x21062628764905f094c417473b89161cea40bc239102d20fe06f821b054d20f600b80a08c63194c318483b89da0ddc2794839802e0d0a41bc2090dd118863168620906720cc27f4835802e028a2cdc6430b35187e329861e9067194431f45658aca00a2176c32f06620b341764277883609dc28e4831815a07722fcc4f503e5158600f85f90ac12076251851a8b53072c034820903e616a41ec4595903a13622a2c48b0a21150e2a18006836b06d400f85450b29171631d85c4905f1254206851286770cec23b46518ca6194428d482d89221432415c48b0a1920a6256881e904f206c309847e8cbb1364309c65d0c25209624a87d89047125428848218a7a0e84278481f89b6207628d875d8e6a189a25fc2fb08e512ee25d875c897b12f401284be8b8f192c2e345c18caa180420d85c10a390ab615b82ad03f1206e1c584c50946136240cc1e703c602dc02e4817852601d40fd43a386ba0e8a40ac20d1027074414281ee902312443e446318c6213da0ddc1bb09a213c2407c3eb078d1f7608b880f0fb91cb618a84f70e5a11f22b2c64b0ac9203e2ce81da901b1b0420086a68e0311f43808466901707340ed45e1877a1784235472385ce0cac39183bc901314ac285480788261642306c64305b2183423345df8c86177a402c6430c1915ee321857a900714bc28748018a721d422e6c6430b991706053844a8b5717042d547ff895a1e623fec4ad0a311fee1c580df089d1fe630c85ec8b7718ac2dd47f7895a1e2a367c6cf0b2118ae316862a8feb0c541c5832a8e4b13ec3b783bc8bc7178c39281dc8fe7130c3b247ab80d21eaa302c6070c091fc625185188fdf127c23a47ed84ce14722a5c54b0ca21e42320c4fd095a190232ec65d0c491fae02b80a28fd3190427e47e7889614743f2c7350bfd1f8e11f80a08fc3131423e47df8396076a3eec11708d11f6e1fc876c8fb30fd428847d7826e11fa3eac38b08911e9e09b84f708fe1cb639686308b4b190c2d246178c86185a2d4c5ef0c0e16a2317c7a703de18c432985a28aab155431784f68fa706cc0aa47d1845614023e7c06907a915461ea85510bdd1f360d984da8f970ea41de47c9849214323e3c3a9077d1f1628187c38de211a2307c2290a0116fe3cc82e70c1d154e2a985be8f8301a43dfc1d103e11ef611a81e28f770e2c26c47b9871613823dbc41307950b9617284668f6b0b6c186832c8f670ebc29f47b180d20a140f847af88260b641e544a7826e1202174c4a705d2119a3d6c03d03cd1eae18a83d68f53129428d47a783a213da3d2c0d9008a02222a1c64d0a85159e2b380288f4701a41eb46db862a0e2c26c86db0c491b7636e86128f4308740e6825f03b515662ac801e8f3f097439bc7790a391b3e39b84fe8c831b3c320479d87521e6e02483be8f330b9c2334541844613fa29fc5410a7d1e5e18a83d28f2b129428c4793852a0b223c8c26f0a391e3e173878d88ce1b3c306478b8a321de63bc86508f130b9c23385e10779174e2ce846884ff192c2e9427d84fe008413e478786ba0d642394785846e07e23c1c35f060d1e0610f877f8026023a3bec24d01de02823bdc13f02c917761e085dd0ef3152c3bbc63f09f5173e31685ce8eeb191427d477386420f8a3b8c49f08e51dbe390863e8edb092c287476b849614323b4c13303f917ae32185ea8bcf19742f347678366055a380c7010c111b96096848708e917ce37285f28ecb0c5423e476384821d0a2fbc64b0bed15ae12081c30581152601485490ad51d8611a85108ebf0b4c191475d8972009a2c7c6430b1d1d6e366851c8eb30bf423946cd8d9a166a3abc6cd0bbd1cae14a872a8eab06840184753846a143a2a8c5510c8e13fa3a8c2450a1d166632985988e9f0c2c196460b8ca6182a3a6c6470aff181c2bf474b85f20f122d0c5a10cba16d22a6c54d0c81160632585808e9316e42a6864109f91d1e24a871c8e8b12b4234434985ee0d2416b474383860b223a0c6450c3211fa39fc2ff004d1cf611a81fa8b23098428e454f8a9e164239dc24f0a191ce6280851d0e6f18fc39ac6530ca11cce1f585108e630fac287472984761ca2397c3f50a151cb62a586148e2f0fc438b472b845e07ea394c29503f51c3638681528e4f15442f1460f87821786307862d0bc11c96303859e8e47172c390c6530bb91c7e297850c8e3b0924288459d8dd6167238dc3f10e3314b4285471788720f7a38ac12d03c51c4e32086430c511c4611d850c8e1f08ec287470d8b22153c32285008ba315442e8470b8802142a384c31907a60dbc23e4707848a14e428647058a6a0fbc21c845e8ddf140437785988a6f14dc2854703839a099c0ed47018cba184a37fc2e708d51bf6296840b0a1d1bee02983c68df30fac1ef45c38ba6192c2e146f788ee11d41b084bb004d0c0623b847506c20c020d2c37d03491bd6250849c8de7129424d41a5834a00c2378c60b0ddf194c31f46ed8b4e186631686188dd7153c30746e980d207c2373c13703dd1b6e2aa86da8dcb19342c145678ace156e00f85458a8a156a371c4c508fd14fe29f80068dc3001c00f853f0c96156236fc65d0b411b762aa863d09f51b6e309847c8db312b436bc26f0a351b5609d813d0da7001c01485430c9a159a368c56700511b3e28c86cd8a9a1952365c2270ce1) (q (ReplayFast.packedGroup 6 0xbaa4a0c23f0bdd24fe03d88de927b00f40f2493b801204a440c49398af6163c046876902a51f7e10287de926f00f41e14157802608940ab465d8716131432e8840926b01e411981fc91ab08bc46a49339032241400488de8e0f120c383460784c2181a498c48b125124be02b892d848e079a495c2670a3524a6202892784a6144245fc8bf0c392496297884a8f130ea43c4492380f21caa490c14103f11efe14287be923f091c20180571069247618c88a4923700341834919839607ca48bc2710a351f0e3e184fa906f072c41b491582f205fc155479b84361e6a489c4a50f5211a412e810703c524460808130921f02a4153490d84de072c0ee490b84e6107c28e42e3883a0b8c1de43d3835a0f4a2fdc3a90e4915262a485fb08691d9e00982250ecd1dc628c82d90ee12426130851a920f09c4152490583ce00ec40c490382f20a920aec20102ba07ea480c4fb0de211aa47fc4a508d11e36256878c9197232c15348fd9036105431387350fe122861c582e709b22284233478f882a1e3a3eec2070fb923ee05180a10076020a47cc057078d229e1a188a7068923de11781e48c47070c27645d3822e174c31148f5892208f428648df91be07f2478c1e703c602dc47848f383ce078c23a8477016e0d84478c18b004d23be1f583c491db0d8c05d802691d70e841fd845685cb12d417248e981ba105c22543d38362159a166c2cd07a51b7636e88408393060c0e448e784de1482472c3d706da0f52471c0d108b92386034808882a3123c0a848df834207ea1c8c01306620e441964151880e142a08ac1af022a0542418c31505ce20c2468c01311a1237603e820091b703a416448d98f6e147246bc0c70591235614a81f88ed301843b448d381be0222468c30f06591e6e20a88c509ea1e6a467c4150f9506860d08146919b06cc137881e91971cd42db48c98462079a1c8c36907210e3e227836b071d214e0d984de84db09b442948c787da0f222a5c54b0b6d01b60e58205051a01b40f848c584de012420a88c490df10c44374255892209522f1c0490bc61e72462c1dd0b3619543c84889895a14822d4c137062a16a2289c5390a2509d613a88889187107428c48c1859e0d1a45fc5ab03e522f612886fc917701b41ea48b984ba20ca3a0c137042a1d0427e47a7898a1e9a42fc28910bd22de1fb83de916b050c14881fe8f8b045c3e2475187e214ee29d87509167094c28746078366181a458c0a3013e031c07a47e584de113c3f28520915f155432748ad896e09c42904119823211a2455c05703c91fe61eb87f909010c5e18b83190da522a631885e8914f0b4c19248a588620f622d9c2610b651c4e26c871309f9228e09684749143182c313489f84e60364155438d8a361464139827106a20e32175c34f05d5227611a81f891370fac1ee48998c26136a424c52f10910c360f8819703e5073e1d7830d07ad00fe01f81cf03b921c629c88708e7f0f1c1e480bb0e7d225e1f0837b0ebd22561cf84608ddf00f4377485990b2195a2a8c3a90aa11fbe08387ee912712b426c489186660b4c181488f822e1d12446c43b086e00c242cc62b09b10e361c6801f0bb10fce1f9885890af106c135851c8b8318042e088570ab1222e13488898966146a443c7e50a31221611280df055104d609a847e9107122417e847691030ea43cb487f889203042274867820e219a43ec03d079521ee1f483c48bdf10342f746cd8d9a07721e9c3af07a51f8e03c83f90fc5137e1c584de9063004c1964145828a07e2132c1cd04ca20c20b9c2690a3605cc12b487984c2037c1534877882a1aba43ac0b5014521ce1c18311065d031606284310da117d621085470be91bbe37781dc90af106442b487189061c42437c3830899202e01e880e8dc30bf41e242639016098c08586e090db0bdc1e2486b8c32157a289c48f0a250b762b282dd0da121a6023808e90c70c2c19542dd8ab20b742a1484d881a218a1d5c3f910990b761d582dd0779219e16c847888db0b9c236486585ce0f0a431c4890a1521861d483d490bf097c06b82a68663004c1984263839a098a1ddc3bb08d50eb61d583ad0a7d21261fc88489087210c27e485d87d6142a42dc3ed10b301e41ef4857870e112242ac07903f5098e13188538226076a428c1b30bb5213e34c823b0d19213611f850e9097101442445b3836616ca424c2510a1d211e11f850c908b151c2c248439086089c10e866e908719cc110867e8c47097c31141ef83a207ba1bac37506f60d0a329c28504c20a921c4c389070a159a326c05904f607921ecc06907b1192e115801302ad190e262849a8c77128c25286c88c73033c04046378c6e19c4107865e8c6f089410686628c6b19a4034869281730f2405c83c487a318c424083d103e518ce08b87028c5b079c0f281870261188e0e68219022e076a303c285041a0a922f7c4890a21176e06f8225055516ce0e88285041a04dc0f785a10549007e2d9801e8053188c01445478c46151a003c63b000d162631d85888adf18ec2b745d58c9a17521d9c64b0765158e32185628b63194c2d845878c0e17ba07fc62d01fd13de31c84f68ad318dc27b45638c6613da2afc63509ed0ece2ed83b281ff161c07f40298ad200a200fc563003d15762ae801e8a8f157c00f40078a8e001a3d2c21b0f49) (ReplayFast.packedGroup 6 0x27de0a181668eaf1d5c3c849f586860d041ac83a693e708f4411482b847a20aa4f8c61708f927be24a850a93db0b2416180b301e51b36366851c897f14ac40844b9897212fa4eac26f10a106b614581ad0551273e219844c9387106c20c83d28b77136c2dd82aa9317273c2ad493f835a136a493c40d11d3125449348cf85960674162483989161c723b8c2490916228a2b6c4150e421cd43b888ce8ac7123445142cd82d205940cd814883af185c4e1404d882a0ea42c886550cb2177c2f585630c0a233c3e382cd03ae0754474844b0a7e037c2b6804c8a2b124428a43a389e20e8c276451384a2103428944dd84a620aa1aec35d074d0dbe20480e708b50dae1b7836b09b912be20483a11071105e0258417077d0466257811882bb25240ae4607801224fa05bc8ed016d083610686068bdf17bc4c5418b837e275205bc18b016d230621c83f2910314cc440434f869e2302476c18b11d904e62ad85590da204e429f4943849a250a450c43301ae112a09cc4c9027211fa266c4cd027b04f423f44a189422282052c581014927ae479812d02d205940dc81488f670ec43d948f3825223ca4f4c4a70cbd1456129851493cf041c0f549e5825a24b24f1c24b0bdd27862d087b093bf08d428647b183a2083c3d841f5862a07d23abc7570f351c8e1d4831507161c8a4eec207043e198a4edc245100507d609b81f490b3216428c47ad820e1eb22f8c5a1102907d63d18069042607d42f846a38646033403fc00b00fd19ee3518697102a19ea4e8c12d11912676016899c86330c643f0435386a627421bcc37d06f20b5c00749d98c761e2a0aec03100ea05724d0c241134127260df82c09103134414b85288ddb205437684a68fbb074413387dc8d6f0ec421986d487a318f436f86450c3218fc10a813703a20f42358c6a90d62220435b429f805a00bc267829f0a5125fe12682c892ef0a5c4e448f980e6003a43fc4c909ae21fc36840e1817a03821d6c97b04b625fc4c7413f827e25da1c2c0b101660792180c2910709096e20188f881f70eb4180853e800300040ea80fb04ae096c14480a493af07342aa41f58b5607d24eac241025605821ecc31507b1274e1b4847c922f12dc48b408980c202224e8c35508cd243e32485530c7e1cd4139890f0a39241e0d78906939f037422749138c161cd448949cd822e23fa0fec08b00c207f24afc31f001d23c601288f08503257c140898c939701c400749c989a206f40d344ef899e13ba4e3c4cf0a5127161e283cb00ae1042168c2d111a126d61a989b4902f205c01849c38cee1f5c34849c1880a23e24dfc3550a3526ae2688533135526f6137881c937713143e645a98b521a222f0c3a90bc120a60d98828902b04dc40a46218c4216424dcc3ff11f10dee1bd8322936f128c26d49b586a20cc24c6c23103c519b63368697131a1e8a4b8c7970d19046e4b8811a93671a8c14286968e4b177405687249363074431849af8076003a4d6c12b03c5254e0e68952935706f427749a9848a07920cfc19f033a0632466c4a3098a23324d3c36103c50ac615782b108bd1bd629a86f4934b08cc0f349a384ce098433f49a186c2079244cc1b3098a128c44c499f8d3a1a6442086a2933b00bc14f499b845e18b24ccc24703c90ce609b86e286130ce41ac83088503008c0128280860b0ccc1698304932b1a2c3388261132916a633d86ab0d2e19b42d486b8932f14f42774127932601640938026932b06cc26284a3103d017e04f80a10162017a4c9c361132308bc0f1498f848622aa4adc24912b5263618a86aa90d70c54435498b8146151400e4153822e08640a949898a7a1bd24c3c12d048207aa24ec49d0c3e185206ac0d50896030c04648958a7a22524c2c29105911bbe37783ca93071f2c35a498186ae0b5a269c02b005a134a4bfc35f06c10c060eb8554824b0494180497d825607aa4bdc057118d25e6133881c80b70f2405c805a92ef06e40b048dd853a23724bac26f054d21a606c886892e70a4c1488030838b13c4275818503890e061c084f092e316242ae496f899e23124b6c27b01e5252611889489033009c17f83c480bb206402e802102611d3611580130a061d34045496b8456004c38649698302071a4b3c3ff084a0f1a4b2c12903cd23c609788f108f1258e0cd81c686c309ec13c8026816f203c47780b706c2009a4b0c495080208f4288495f846223c24aec88f0b3a18ca4adc12303c5240e26286b882ff05fc481495983ce048c0074957816622aa4aac21b007d228e09688a308ee0d844784607836605542c785b90c0d0e9622d845f06b60e921f2c3dd07ca0fdc03f478d807601fa1c1c31307060cba212c423084a009a370c2fd0dc211cc23b80b906c6062401347858016020237ac0ef08bd1bce39a84a3121113ce24984f28c4319542ef87ca8bab0e9422b438582861e121a3c3f107b9064620a87950cae188437a86f30c56195440284a50f1a0ba426c84db05c20e140c886d10baa0d1a380c2e7062a1c024a9c1d10cf92546107828510f1253e2628688929b21dc35d494b85ce1e32435c86b0fc125260a181f8928f0c944a2c34106860d641834943802e05a2462c1a3006101f603e83de885321dc28c4427884e008c21447c584421f1245ac21b118909b610c826c85d708dc45a42cf859e))) (q (ReplayFast.packedGroup 6 0x624098419f848219341b0819e875f117422d83a1081d0ea62978710873b074434843978a6210e42944305860a115a1cac3df08be031c018439388861104018424d849a1d0a1bdc48d0eb10dd614e803086e30dd44fa43658ffe1a520abc15710ce0cc21acc1c3092620821a5c1cb117d0d0e1d0833e865f0ebc3184325819e1bec040431386b20d7c22e430f84961f8c42a80c914090c2622b845f060b02d407842ef847a1512175c5010de223fa16ac1b30716004c06f844f0c02180c2c785cd0c561f4c197847b09bd0176080862d0076017215fc4a50d790ade31a86b4856706fc357429389221c72148c43908ad00b6016878c8373218c44d41a5882623ba0cfc9ad004d016e1f588970df100b601680cf0ebe226a005c3c900b600ec00586f906f60f820c5c6170bd616941d84167825e009a0aec30f06261b4a0a4c341068a0dcc3c383a6827f0b9c305872108da1eb41e04083819e1112039c293034901c600b824d00e600f43aa8071081a102420186c109f618fc39a894d00eb1e5435e407380e20fdc2018409081a0aca038c071002e093404f80570efa01cc24a808280e701c441e8017049a027c028877d05aa015c039813f01ca01d40a4803105d6229c16689eb0256009c1ce871f13b105264af83e2827f01cc0388773005e01c441e80e5049a005c09f849513e620bc15b82bf12b627e209fc071002e093404f805100ae1df4041813f13fa276209fc24d002e070c1cb816712860d0c080831d001d020e246849313b101ce038883d01a2005c126809f00ae1df4217807306ea12342498495037228243238605129a112a039c071107a039400b824d013e01443be844500ea257c00b8071107a03943be807280eb048c09f803080e70f842224071810627140388075091a0eb403b80730926093400b84bd0292003c0ae8123060a04fc018844107b905264e282d500ea01e41d68071091a005c006831f05220cfc1778361004e04ac0c5819f02910b56126805501d620d2148c30905ae0d5c1b8834a810701d403b8073138a093400b808302ba0c7c19f8981138a0934148883501d625f2148c24d00aa02444e4415d801e048c09f803106420cfc1c989a6810701d403b807900e6093400b8083012203ac0ae803112fa0bbc0078123027d05760178959001a0bbc0a4818b004d020e03a83ad00e21234182807900ee01cc4e2824d002e20d402a89c905de26bc091813f006211041f24075849a020c03a82d500aa0244192815d072a0e6c0188291139105764e2807101060c9437a8295087a0572192c2d5007a0c94038849505650b561928071092a124c24689c5049a0b5441a4325938a0c92041c9c501060c9602b83c904b60d7c4d0408380e21254249848d138a093400b808311f60b5607789d8810701c42468493138a093400b802d01ca033c41a805501060ccc19a832505aa0d9437a842686cb03344e484bd06c9020e06689c9010626bc1778981067d020e06689c9019e12542468493001a020c4ec42b38d8213ec31f87210d5e07de0df894d077d06fe1d486b483731b1c36286c3129a1fda041c39b067e1e0c22c4071938a093400b8071005a01dc03a80e513d6247c041800d128d020e03889c5049a039441a801700aa00b403b88a700ea0b340958027019a07841cd856b123e27ac3a389d880e327141268017010620d44bf81b900620c841ba831d06fa255c00480710292059c15f82b30a5106e64e2897f049a005c0dc894302ce048c0a1888500e6257a041c9c5049a005c02b805100aa02440fb89af037e0d0418e831f0062020c0dc89f683ef003409188f30ef600c44ab8321128906fe4d782ef06c2009c0df81f693930d844e48026938b093404a89c503c927664a689d90d8127162018409081a09744e28a0989f61b024e2c63f0e6a253428e475593a212344f541f78eaa059c16081f702911d56017802b0372059c3aa82c092ff093400b883506860d04075835912fb0d844be8026910b0524017802b1109255e00780830283048c0a08164910b0c940058082835706ac143888486ff0ddc1bf845e8a970164125840512ae028a0f8c26f0366152c15240bf817e02f40f848c3895212ac2ae44b18962230a389c4c50e250e3632a86170fc10c6631f86450e261cd430c8319071924f6072897e8c27184c3eb48b780ee22da09ec4c902790c36117893c80d715742ac8007138a01ac18649c58aca14fc03588e49177002c45d46a18d321ffc35048bb863e0f92365c43311751ab610886ca834f06a40d346a58d5a1acc42086a4907b093441e45c38c2e0ce2167c0df041e238215dc2cf0b860d3a15bc2b7057623ea36ac41313890ec618a80690f46073c3b284f50762131c24086e9051a1b52503c05703d50e8e0de83a293fb091c45140f584de27f2058c0f5016202d41e349c3871617fc313886f089a113c3dc843313852786200874692eb27844a848b3880a22ca309c61310a516860f885a112e927c6332869d0d3219cc45f868a8a4327c429049ef880227ba385c4890e1522fe18a8137042601a445f84a680bb01743164a05870a03d237ec24b0df9280e1b9845e93e327c432a41a782d6069a500c40b1166126428549ff88ee062423949fd8396081436649fb84a615124f6c1bd052227b2416c24f0a7220b24fcc14902cd) (q (ReplayFast.packedGroup 6 0x14b402e87190426054c248837f019210e434986b50d7e1a9c34f86690db2049432a40c98a52267406441538d7a04fc10986a70d2619e434f8153102904fe0fc805d0e32123c296850f04061af409f8684842714b435e805d0426143a0adc15b027f04fc33c42138e1e08f410986848477129416342138d3e0afc2e98678838b0734342415b8cfe253c236413f92ba1afa061c297053200c4213805d07320ac4401405d87e2017435a40878cce1a6434081cd04be086c2f1405d80ba021c14d829d006214b414a83f107fa101c2058447018604fc1cc84cf038a120c35786690d4e0afc35e82e708ce18442e888310cf104fe159813f0e6a1a7c1308159903a1afa09fc5e90c2a189c4cf86bf07aa277c11a84991276237c03083d7062a19d425189ba81870d9c159882b047a0fcc31d813f0bd21854061899f0d621a944848655100a119c17386a6827f18ec31881cd02b21acc35586c9027e1a220acc7350c162424350869a818717a430a86a705660c541eb80c303321522043c05d05060fc41fe82b3080e102c296808702b6168c2f4869304261cec0ac866884270acc29c81d105661b9c11f821303461c1c35f886b0ccd056e257869282b31ec441b8159087a19fa043c3f107fa0acc203840b010e1aa434a866b062a074445487a2810f1a4c1f883fd0816101c02e8283010e0e7415985a30bd2056c333868d0f62074434c86e9105a084c33a415b862a0adc1eb408787e2102c20383fd0566056c27b808703a218c41f883fd0816101c159823b02b5021e347868d0cc60b9c18a83d706ca172c30a832b065a1d9404384d70b7d0d96305836489ef0ff420385e90bda182c2e7861909ee1a3c34682e7062a1d9419584d708cd13de2f484af87e20ff41cec2b31361056e34b815b03a222a20adc66d0d7101761ce83f107fa0acc203805d02b60f5634286a7039a21aa15cc86b0d4d068e4ee8661042619f20adc05d073a0fc41fe82b3080e056c0d1823b8c2a210435341a38c620744349415b873a01741f883fd0566102c296889d13be08d439e813300c224140ad8101028e068c294842f07aa17b430c86e280bb1afc1ce83f107fa0acc203840b0a5a0ae402e8203046a08ec34f8685039a275c12f859703ba102633480490d5d01761ce852d07e20ff42058407057210240a582b3095e120c27b8685113a1cf402e893289ef275c30489cd0d7912be296850c88130fcc33c42b985660ae4204856909ee161c2d58693095e14e632f87ab0ce912be416869f0f6219a2204c95303a212fc33842b985661a4c09b81d10ad2157c2c38619057210bc1e0c529098611fa1cec3f10d690b4e09b83c081e30e743d38690804714b428787190932280401183a5049e03c20fcc407092a1c62004c53904760c9414a872903f211540a385290012139c46b41a58c161cd4233851905b206920a0c24708f5027e00b814107421024257834505a601444e5809e80fb10ec03e41998902066423e40d981b202b43bf45a1846622aa2c7c8cb0a3915ae1f5880089e714f40e184f28a87109447544f3874213ca29bc39909dd0c0612081c3052a0c0429b854303f203a44b745458152023a277c53309dd070629e8361058a0b0c07681c1004d150e21385288a6f14d43c940b581d202d2154c4c709ae262c43f424d81de14f412640d3851a034c154405f87f2017a274c4890eb112f624185368977120c29589de86bb0d743ac43f38a5623d2164c52d140108de07782390591083e49a83f3028622320fbc1c30a660a5439581f70ec6031c4b641f7852a08dc16141f587d21b820f8c2a103e9062e1da81f6824b083c0c5408183961682029c21903e100360068124801f014c007407b80f6003a028c051001d0026004808085ab089416a43798eba1ee2189c52f0e1d0c3e3cb86a6857325c41ea879700d2199a0fac1f50d7108fe31b86650ce6084c34541f58d2219dc2d9869c82b31a7433286730d1607d434c403b847e0d8413c81f90e560ae40cd8963084e24840ac85290626134c46283790076079a11fc1f90586066c0f1815912d101e628c83b708cd017e03c823f003a181c187805e8973015c4d241db8eb6076a246c413101511ee02b88b085270fac149437f924e2802092c48b02490dde235830586fe0ddc18240c988d603241d2446d8d12268c33788290d0d11ae1d2802301e1095628582550a1d055e1c581b310a618a42c785cd02ad11860e6856888b322fc341445583f607e422c863887830a141e0445388161db2194c4f50d4e19e433488bf0d25054e2d386190a9e168c3058137094e045c0a9832908d50b1e34186770ba61a7205ac299058d008e1d28023016a1752165c0ef0a7a0b2a192c02b13d9051624284b881670a540fc80b3084e14a426788c5028e03a408082c9132624cc274842308b902ce14a872b037a22042228145058610e422a8453016611444d5832509760624482442d837a0a5c1644183858a0a540c1896303f100860128021085911660048146888b06f44c2444381de1024230443f80aa21d21b8c37107b910f624587c8884f10f421341c7858a0b2c0ce81c6884f10fc018440f8192031c10043e5898e274c26c42df8a860b7c2ad43c183a218ba1c2c63507ad025647981e711be02544d7890505ee11da079c38501e50ec621288188313) (ReplayFast.packedGroup 6 0xee4318415980021cd4495849f002a0afc08e8159032b14c410182210cf2070c243853709da1344018829911b5056639a892b076a12ac133851d06aa111c2cc82650be904760ca86c0802b00540e68630802b1a7c39a82670a3a24ac1aa8001088e06542cc81cd0d8208743d081dd04ca05f41dc85f4800f0a544408529099e205a000c1a1032a166439a8267039a24ac28e849f06aa104c4a686bd0d82000435d82770946230c25586bf0ade16242ac80070e060774318803d076a1bbc01a82d905fa0f1c02786a7010a15042088645079e173c1d9800511a20472003c2210416087411186790d261a7c334848703860a54311883b127a134401840018e6a099c28e894d076a065436081a10d7a24ac1aa849f0d7609dc0008221043a088c33c869f0a661afc259855b0aba13ec2ab85c50c8a0dec00a85cf0d4e0e2c17640018e6a099c0d080010a660562000c7350d7609dc133851d12560d542cc870302fa15642c0855d0ade15842c581cd03ba0654360894d0d7a0ed420985b103b21a7c000811d029618c442180350c8a1bbc02785cf05fa001c35341a188c606820cac19503431cd415f892a832b1cd43f681a10d26065401186bb09f225341f58405101a1ad433489750d3e14bc39d834b0cf1068639a8267103a068443886be8343008c35f84830a560fcc286884704061aec34f819d8b32099c0e681dd032a1cd43c886790cd21024495827706aa25541f58263065e1ad20cac1950906065e35f873512f106562cc87350a22080c49587ef0e0506360ec81a30ce2082432f41838d3e21c434940078e6a18c40c182d1000d060e2ae88c3136a147a0bac935034221520adc2d9126d02e61f4897b10f60f2405c8019001e009c18f815a815707542aa40a7814e02ac047416b819a1a7a0b0c4890e5d056e1ad833e82a71d9c08ac1430b2501be02b80c880671e440e588ae8053089406f80130af216342db85cb0bfe21a4067808f01aa0cb4198844b006601bc1b683870ae615d42ad8029022a065c48340cf81be0894046407d87d6226c1f080cf00f9054624486e08133122417e87330132231a032c06700ca1b4a082c4a30209050e112801301be0e2c2bf85d10c0a023c19887fb007a1eba09fc2450e3d048e030872a820b0de43f840f1849610142a5847a816f24ec094896507d61ef401e8753016e023c29184790afa0f7416c85cf0e9d020e26286be805f11540fd802f010503b614a823901de060c11b40e7871a1fc2064c1e7025e1cfc0f2409789b213840ba81950369021e17e848908020d141a0837306b901fe3a6876912d501f63c6807f06060f2202ec143129206740b0812b0246009c17a807a804714b402e8023097a1c64287848900fa021c38b809701cd021e011852d00fa017425e86bf08a61c64244848b010e03240668681018619ba066c8cd0cf10326296807d00ba143c128869e810f008c296807d08a61a0c02e8719091619dc28782510d3a12f4043407d8a5a017401184bd0e32122406680e700fa0c4c29d82a10a1e122c06440e788720f7450183a4819b01f402e8023062614ec150871909161224296850f097a0abc07480cd0a5203241ee83df06fa084a064c6b50d7e254c06440cd8a5a0174011850f00fa0ad415e80ed062614ec4a982a10e32122c24484bd085e10e422885a9019a0ec41e2846f08e206340b580e70193131406440e78cee1a4448184a3093a0ce2066c5a912a60acc15c80f10ced0326194872d0cea1e9c427407d8046017438c84890a5a12f4066843900fa0324269837680fb10e4011805d0e32122429684bd00fa0d1c23583730611033634f802300ba1c6424586790046017438c848b0a5a12f406686b9120606cc4668683136e1d4c0eb8628819b008c02e8719091214b425e80cd0d5613140d988cd0d0226dc3a986290b861a32066c3150046017429684bd0dda021c06186890ea61a5a061c8991081021e46686be8047008c296805d0a1e092410187530dfa14ec09f80cd038a1a4a011c13f019a030c26186bd00ba14b4292871900461344267849109c61394273803108ae117c07380e90826095413e823b081e051c0828101031a109435782bf0e02021a011c52d00ba143c38c80c30a4a04fc164849909a6093c1828022827f01740a8853b027d054606686bd00ba14b4287815103f2080c0ad86fd0ea6054a066c43900ba0f7c0f8871b0a5a017406180cd0a1e10e426184d30c760d1c185833508ae117c209809706121d4434282670a4107c6296805d01861c6c0668439068e0df42698022819b10e426884cf09ca0e52061c05d0a5a030c29d86fd0ea603340f884390a520d1c064829f0d460f7a109c07f064507c6061852d00ba1d4c34980cd018614b402e850f0492080c3a986fd0a7607160e889f10cf20b4c19486b4819b14b402e80c30a761d4c38c850f0492054437e80cd0d7a080c0a940cd8a5a017421c8529068e0f7c19a80cd0611054e0a989b30d3e0a144ca41538d3e07c40a986bf095a24220a9c2610caa196c2d285530cf60a940d986710f82197a061c13f0a5a017428782030e32084c0e286bd02a622f4127849901860e5c11f869304be19dc15f87dc84bf0ca4230855f0aaa161c30c859704be18cc33a425f862a1e8c4f4423f8cfa1a0433084590cdd054e34286bd027e)))) (q (q (ReplayFast.packedGroup 6 0x195432b86590cb6041c0858113007a012c021828b051a177c31586050aa60b741c482ab089203441b585ef093e141c23a400380060004137805f0d26013c32a859b0fbe041c2ef852b0d7e0a8403686af0f960b6423b848b02d501b6000826f00be1a4c02786550b361f7c08386570c5614ac011888303421a9a001c04f0caa166c008866900be1a4c0e580230d7610644a68415083624c433c826d0005013e000852b137a1afa001c5470ae2072c102826f0b3616942f5890d0fbe01b4027810b000600d4035401180be1a4c0e5800104de14ac35f80230d76021406f88b50d5e021c35a82b701020a2c14680110a3a09d436b827708320e2424f855b09d2031436886a7089a0c4430085eb1149004601186bb01be072c102800104de14ac35f86550cb615ec2cd85a50aa602343ef81f313aa0aac0088107026619e40d4848b02c5021e01186bb0002017c34981cb116a1abc102826f0a561afc1f580870c0a26f432a859b121a1f7c01e8107078e220c20987fb0d4d021e102826f0cb2167c28e848d1219017e01186bb0542033435a805f0cd2021c357894d0ead021e150802300be19a4000852b0d7e1aec1f582ef0cf200644ea80870b7a050c353405f92820fe4177801d0162017a066c1610d5e033417e86a705b2000429586bf00461aec3fa85cb0e6a26f2066c1610d5e000429584f9019a19a404181570d4e20340a84157800214ac35f80230d760e2c1378595093e11cc0ab848b0cf10336000852b0d7e24c40664161879e000429586bf00461aec20a81bf0f22195432b86590bbe18ac302879b082e228433489410d4e0b8c3ea843107a6137c3dc84b3055100ce096848b049205940b4819b03921ef4166400180021a7c01186bb02c2120c2868203006619a406f826102ce1ad442e86af129a14742c78655050a177c349879b09761a120b3c0010d3e058413080230d7600cc33480df09061434101880909f225d4349882b097619e434281cd116a067435785790b6e17fc40687810bb6217c0d5886f008a06bc2b2855900ee10641c387e48067008c000869f02c2120c404876b108e10141fc86850d260acc4a6803282c3059c000869f00461aec33481830d2625d40b086b48307008c35d80010d3e037c13086bf0946020c4158679036608942dd416781061afc01186bb00021a7c26e884d0cf21a9c42981670c521a4c30b83ab10821ad20b0c0830d7e008c35d80010d3e058435386130cf2122c42e88fd0d5d00060c686a700461aec15080010d26060c38786bf11fa128c357865d07d61ad2000c18d0d4e1cec33c80230d76000409b86850e0e020c41386be83431aec35f808309461eea000c18d0d4e1cec33c8137040e008c00085a30c2a07bc23f84810506130c04183150a52120c35a839308820e8a0c6c73b0e1621340b084890cd21ad409f83a90d0a1a4c0c681cb0d5e008c4a682670bc502b60568544805b203c016805a80f701ec46f407d86be224403e4089901e23bc01e808900b5059e35f80830c2504c6202824b00dd026604c80868237015c4f240c980ae08cc1f680c88207121c11888a281d7059c4c940e585360dd206ec13311a9035e0bd80a3815e17d2050c4c9127d02764e588de812714cc14a852880ef12ac254855880d3037406b80a50ab1015617386ff08ce05f408d4051862a04dc03487f8804b1ab43674021838a009401083f703a900860e2802500a20d8429a80ef07ee0eb4038824300420682028c025038a03bc1cd8704804b07141d681c7004a09744a68738804b090c0f18051004a07141fb80710486015409882fb03ae0c7c16b8357067e073c0f24055838a0eb44a681c70252040c0808077072625dc02a4091894e19e203bc129038a0eb44a683f7038e0f7445b83210062220402ac63b0fd101460e28077048602441c9829700a203ac01381b7014101461c9829708820fdc1d6807104860b141608533036e0e9c0138055013a07ac1ed833d012623cc17980508127246c098409187ee0eb412183dd116e22ec1ef832111f200c44798881060e0e9c1a2809303c901de0e283f700e2090c27c807701d6039401380a307ba024419081ba814703ac0138243072606dc14b80a18a460b0a048c091066623c424b4077838a0fdc12181dd06420cdc05080a300ee01540188027036e0a5c16041dd838a0fdc1ee824307260a5c29182c480a3014447c809c839f024c1f0409187ee0f8c04881e4838b071c34981c5039d075e02881e4839f13fc0e8863f056618c20e3c1cf042a1a4a010c021038d0686077824308b606842218437073600c41b088ce83ab0e8421c8988839f01c433c41c58806015c4c7836105f20f220ddc881006103b629a800701d9068e22089c6834310ec1b7419784821c54243812d04f61bda040c205010103a62118894816b124c1d081bb084e0d6427981c3099e00c407480b511da1172095c2310ac5032e0e1824d02b20d841cf853d085a0a64213803108ba0d8c27740b380ae24bc0958966800f08bc0598007084e03bc22240b1880a216c3f180cb0161025611a80950ec101e628d846900f209ac13480ab023506561c7844a82b3090c165411d862a01a410486df0bce24643d181cf07b2247435b4015832e00042cc873504ce0734495851d093e005415f811d032a07740ac81cd0d5e) (q (ReplayFast.packedGroup 6 0xc33c869f001a123c353800b0d261d4c11a80110cd2006c35a83eb0d5e253417385910e6a00a200dc0df044a098400d8419083600b42dc8601054e0aac0d5886f051206bc2b3402d862a004c06f82250af6173430b8939019e21cc3da8199021a019200dc2610b221f9c2c78655085e0a0c30b87f30a51004634f8003001a123c00e86a70046000435e852b01e21f6c357894d0d6a0b9c310400b801a123c353852b00461aec001867900161bb433483150fb61ad2006c52b00461aec00186790ed6277c3348693001717c44a840038016000c011894c8017002c00686691252124435f80010d7a094c0208003082612b400886db0f761ad4314860d11dd0046006866912521244041400d801600344f786a700220924408801a802300344f786a70016004411e88f500371cc4023401180021a1435e800d13de1a9c00580850006104c0a5869300221afc1c5802d0d6a047400d86090c4a165c2bb85c906a61fd416c887d0412072c47081df01b6119404b401b81be0e2c3498209010a18d408e86090bfa16d42bb811906a621bc22681ad0f4a10cc2b340118d26000435e800d13de1a9c005808500061244416885d0d3e106420d86b5056e037c08e80810c9e17f4145828d122e21bc2b3400d8a56002c0068685010a278400d82490082004402380010d7a092402089e10006104c14988ef101e016c35f82d900b20e2c256846700ba18441c985d103710046006868513c20214001841300221ad4016c02d11dd004600086bd001a1a1412480410d26002c0018419083614bc25f869f0d7e037c092838b095a1804314886f0f72273c1e9400d8016003435a800300021af429586bf0a5e1a7c20c841b095a037c008823d0082270c39a86d8802309bc10d80df0d6a021434982b701020a2c14680110b7218a415581b107a60e242638892802320142f58119123a159a006c003082623bc16c803300021af425684670dd614bc32b86d90d3d000e001800b80461aea001c0030d5e00fc4f786a70086111c005869f049e1cc400686b48017000c357803f116619a44f786a7008a010c35f80110d0a000410d87fb01be18042bd800b008f011c35a400b916627bc1f587310016022411e807c808f111c006404580061abc01f89ef0d4e010c35f88b30cd22174285850d0d6a0ff4127823d0d761a7c34987fb024a1802021c0030d5e00fc4598669092220b447a885d0a161a7c34986b507fa25d435d403f8a561afc00086bd095a004434280030d5e13e4011852f0d761a7c13788e70caa195c32d88050b36185c315855302321d1423380a10222010c353880d008223a44b082030cd21a4c486803f107e011416f828d07ca1b42021c6bf0046206c35d404189f21a9c40688228023000c35780010d7a09244f086a70022010414980230e661afc35d852f0d3e010c3fd866901e225ec02b89c102be0d7c21580bb03d5010e25688868083004429586b50d7e000c35789e10d4e0c54073401180061abc4f086a704921cc428788110d6a0ff4006c0010d7a1aec35f84ad01061b6a001c0010d7a000c33480230d76004441786a700821a1440887db001a1afa020c0030cd2004441786a700021af402083f90a2a252c35f404180021af40018669002220bc35382e71306177c32a87ec80230044019c52b0d7d004601186bb000619a400086bd095a1e3c49386a6801b1c8c35a400380061a1412483b500021af400686a7092a1d1c20383f50d761ad4159871f097e1a7c35f804d095a037c21980110c0218a432a844f014222244568273071100462188433095a021440285df0bd6185c233846905d21f1c1708107007a010402388c902721a4c1c2810f027a0c5a006c0030d0a003425f86be801b00044a586bc8007012400086bd001a1a9c0018864801b0124001879d077e1ad427a88250406093c366826f0d3d000e2ef8655000620b43c8869e8007000435e87fd0d7d000600080030a5e1a7a001c00109f2008c29580030d0a0034353848913c6004400c8033101a0bf40a44033800214ac00880030d0a003435389e300321224019850900960b64021404b8002008c35d852b0d7e000c342800d0d4e278c33480110cf225343578033046a1a4c0278509044a06cc00c80df0912260c1e18371008e0c2c04886150c36187439a86050aa6012c28e404f844a06cc06f85e50e42154c2ff8851113e012e06981ad089e09c41c4404393fe11cc1a28787098100ce01186bb001a1a9c35784890fb21ad42b6800d0d4e008c35d80030d0a278c3348001002219e429586bf0b6e0984428401180061a1400686a713c61224000852b05421d1c124812d13c224ec19d8032801b000c3428771000214ac35f80230d76000c342800d026219a406f86790026089416a841300221414283886d00861a4c02580c30d69012e09880b700f5010e1128013036604dc08a81548023000c342800d026219a433c8013000214ac35f80230d76004434981370419004604a810702a50036000852b0d7e0a840018685064e003433c81b30046253408286ba801b003409688390066006c04d892c8007000429586bf0046004433480030d6a010c4de80990cae1a9c31581a08087000429586bf002219a400186b507f227ec33c81b300be1a4c0e5820504de008c35d86af129a1e440ed80f500a6) (ReplayFast.packedGroup 6 0x15c1ff87eb079a0be400e400980021b04101804f001a0024357801f0d3e010c33c822b042a19a434980ef00ae0ffc03784b90fd623dc0c38911003a0d8421282ad0736110a021c04f001a0024357801f0d3e111c10180010d8213ec31f8735033e0d3402185190a360974051817b03c604b43e186bc8087010c25186be8087013c00680090d5e007c021869e803f000436082270452007a021c53100021b040038693042e085400fc669016619e2004c00d009e080c00086c100121a4c1088217042a1a7c334867901de007c06586be803f000436080090d26085c33482110d3e13ec31f87350962222c32286190c56085433c800d0406013426684a3098a107c0da84da80130ed4027820300021b04004801f0d7a010c042822b0cf204b4482872a808719a40278009003e1af415081ed03b2080c00086c10086052c029822d032e107420f85ad09f61afc2ad863f0e6a222a021c009001a03b4027401f8012003402780010d82007c11580430d7e14f4003404383b2000436084ad0fee13ec20e863f0c7a182c39a8078803f0024006804f0cd203b43348009054207b41da800d009e076400086c10296083c038822d0d6a0acc35385ad05ce17ec39284fb007e18fc25b82690ca100261da800d009e076410180010d821a7c11382290cf219a402386b50566007c35e80430d7e002435382e70bf61c9427d841d0c7e18f430580ab00a9007e09689d1050200f423c82d90bb9003600f86bd009e003400086c10cf208ac11382150d26016c3578203129a1aec27d863f0c161c8401180510f160b8439a84b5096e18f433488570ab203ec07b80ab02ea0aca011c25d0045016e34f866900ae12e44cd80598202235200fc0010d82003433c82270d3e08ac33486bb009e007c12e836100461abc001805705fe18fc39a88d88047105439b401f809e0004360800d0cf20854349822b0cd2080c0f281e30b4200f409486af02ea062c3b78002801b000402786c1001a1abc4a6801f0d7a04b4011869304221a7c001863f0e421cd428e851904ba127c4c3815b08f1014e096879f03c5008e027801f0d7a04b400086c1001a2534011401f80021b0435d800d0d5e253402784fb0c7e191c30587210e6a181402988ad0f1612b425a851d0406097413982a300a2007c17385d90329014e000800d0d8213ec31f8735129a1a7c28c84ad0d7e000400686af0d8213ec31f87350e42182c4a6804f0406147412e805105ce1a9c0388669042e07dc3494051877a0f0c01e89e707750036000804f0d82003434982170cd2046c27d863f0e6a0afc02b851b04ba2662006c00d0d4e000435d86c100a21afc27d86450c56206a028c04f00021b0410181030d7a13ec31f873500a21a7c114866900ae22ac497825d020e240416c88d880a30144150804f02061af400686a700021b0435d84fb0c7e182c10182e50e6a07b40a581d9010a22ac116825d0b5e215c28d84b70a8d01460fb804e801b013c00086c1001a19a411482170d3e1a4c02881f70d7d014600086c1009e003433482170d2604ac35e84fb095a18fc30587350a3609744c6810708d100360388403001a096a027c685002b0004360801509f501363f8851d0d7e09740e182ca809700043ba86c080930004360821d09fa005600a863e800b0004360869f0cd2183c31f80150d3e01141e780010d8219a4307863f0e6a242c32286190b9e08a413084630e6a111c26a80010d821474419817d0ab2156c2b085c70bae162c090811f000a03f407c8135090218c426583b707220c6a023c0010d82089c1088679041e1a4a022c0010d821de420e85908087000436084ad09f618fc39a890880831bcc3bb403f8d5e10742ad40338c92154c31e86df051a02fc1534029805215940c786490aa60f3c1aa84ab083e151c2c280010d8217dc25186bf0a2e21dc4a68413086a14c42138551005a0a9c0c982aa805b03440708085075d00a6357841f00ed008e3cf898c800f0c04003401b845e0e7c1cc89730381005e08081468023090c503400d802e091c21f8140801709c448a88328013124c04f40039412000600486bf00021af425680230d76000c33c808300161a14006869f03661f3440f86290c4e0974402857b0e6a244c47f8429049608d408381a50cd21a4c0f486b5007a0b3a006c00b0d0a002404186bf00021af425680230d76000c33c89db001a1abc4a684290942064432a86570cb21a9c402857b0c56181420688ff136e19a40a6814f01a90036005868513b6091429780010d7a002404186bf095a008c35d80030cf213e4425880d0e6219a41c581a100261ad42ca88590c52189c1358269083220142e6861f0ab2119c439849b04fe0d3a005c0090d7e000435e84ad000619e444786eb0cae24aa004c0030cf20024342800b0d3e086400486850006003433c400b80121a140018679001619a410f800d80021af4319859d1399002e42480010d7a144c35389250d5e0b9c011894d000619e40048685022e178435a40098a56008c00086bd001604fc24786a7001219a449287db0d5e253435a82bf0f110026005813f091e1a9c01180030cf2021400686b500120ca40288692801b002c09f848f0d4e000435e80230ad61abc4a682bf05ce119c30886eb0e4e195c432851f007a09744d4400b80021af429580230d76))) (q (q (ReplayFast.packedGroup 6 0x17040b6810901fd003e00b8007000a1aec001863f0e6a215c30586a70d7a0afc03a80190f5223fc172894d048209a40074007802e07b400e80010d8200843348217003e140c31f860b0e6a065c0028006803f005c0f680010d8200843348217000a007c280863f0c161cd4003c00700ea0b64209887b1299007e00086c1002e07b40108669042e140c32386050c7a1b7c3228619003a121433c80050d761f5c09b84c3003614cc29481f5085e0e4c4a68449037a0e0200ec0050d76000436086bf002e002425180030fd218fc32284150c161cd430f862b0c32207412e871306721f84321881b06d219e415d82410e2a001a007c6790ab20434007401980021b0400484ff0c7e244c35e40178d26005c09980190d7e08bc00289230006191430c847f098614cc04983250725006637186190095005e46a8692801f182c00086c108ce1f1416c82db0d0a14fc4bd81d30cd218c403180350e99001e35e82bf08cd001601180010d82003c1da80070d3e002413080050d6a06fc001863f0c8a18f432488330e6a18642f385530b22005c15382890e1200a200bc6bf000e1a7c000800f000a000c31f873512160ed436085910a62002413086b5106612ac01f8583082618f42f381bf002e111c01688e510c203040144005800e1a7c35f801d0d260984298800900021b0400b88c10cd2183c31f86490e6a154c2c88413000a0a0c07282a70732238a002c6bf000e000400e8693001e1b0434f8531118219a4307863f0e6a0064353800904c220cc24f801f0d7a00140248685072e068c37284d10cf200c44b5813311b9007e00086c1000e002401d401d80021b04003869f0422003c27f863d0dbe18fc2d8873512160114130828503a21efc0b982590066156401b80a480330e8429880070d3e0fbc4038290801f001c34f800f00921a12007c0270d5e007c00086c109fa191c2bf863f0e6a1abc00f801d0d7a003c35380070d3e111c13085911212006424f8355050a1a4c372802b0cf219a425580d90be900ee34f846309fa18fc39a82bf1211007e003869f00021b0410e801e80570ffc119806e803318fc32480190e6a154c0bf851a803318fc4878735137e17d2007c0270d5e007435e848505fa0e841fd833d0616005c00480010d8213f4322861908fa130c2988019001e06142a1401d888e0004360800909fa18fc39a860b08c601d447f87a906a6035a00bc0010d82001c34f802b0d2608442138527002e13f432485530c7a1b7c31f85b1050a0072015c0270a62109c21c86b50a4e005c21780070d3e0004360800904c2012434289490cf200ac15984ff106618f424f82bf0bce003c187402b800e1a7c024868504c2002400086c1004e005c22383b509fa1ce431f864708261cd42bf89b9121219a424f835509560afc00785f501b21a9a013c6bf00470004360800700821a7a00fc01f0d0900760e882611026194c12b8133034d00661d0848509e1005e26180070d3e111c00086c10872109c35a84d10d7e002425186dd063213f2007c3a1090a13aa003c04f001e1afc29e800900021b040038693002e19e409b84fd0c7e191431e87350c321b7c2f3801b078210bc21c84270d6a13440de801902b219a415b85f90f9d006e14181ee802f003c35f853d016a1a9c223819700021b0400484fd0c7e182c35e82e50e6a0afc03a87a9002e23fa00cc25d06c2146c1cf849f132d005e3cc80d6801f003c25184d50a6a00043608009045e0a5401d88b90585003e00086c100120a8434984a309fa1c4c262863f0c8a1fa43a087350c5618641a8851b1116136c26680af03690036006800f12460aca007c0010d82002400686af09fe18fc390800f00021b0400686af004603b435d400f801e0c341df400f801a03b44a6400d845e0a8400480010d821934006800f0cd2016c4c7806f019203ac12e840305fe1b5439c400f80021b040048679001e1a9c0098017020e0374386401780021b0411781e7007a048c3a6400f80021b0400484ff0c7e1cd4117800f03c6264c12e82f90a36127c23c82be801f0004360800909fe18fc39a800f11ee09741b0851d05f21eda007c05903c20214006822f0c9a003c178801901d604bc0a280b9003625cc00b896912c600ac3c281fe80370c741a44019820e0004360800905d61af200bc22f12e60b0407980c70056005c0ff400d845e193433c800900021b0400688ab11ee078c3348019007a041c00e812701d6009c00781890d7a060402180470d4e0bc41e284130c821afc00d8997068601cc0e0404780021b04117807e80870004360822f00120fec28086a70c8e004c4b5857f026607f200ec1070cd2111c150800900021b041a6801d07f6010c35380130fa21914323854f0afe192c04580a7011e05dc05e884501c5007621181070cd208bc00086c100fe1d2c353400d845e19e412e827906c210941a6800d0cd2007401e8043078a0be4353834d0086111c1da800900021b043e880130c7e191c39a857f011e034407486bf11161ce405485f48087111c1da82a10012000436083e707f61ad435387d10026191c2bf808f0116019c39c80a9084217cc071401d8cd20d342128447076a08bc00480010d82079c08383c707f61a9c3e880130c7e191432387350a9e15fc325851b0e7205e405685f4801b09e4212836101de) (ReplayFast.packedGroup 4 0x1a1400786bd0022000c31f87350b222534209841910ae19242a986450b9e00244e883cb0cf20bf417b86a7002619a411989650139004e06f88790356004c00582890706159a008c0170d26002400786bd002a1a1400086c1000a1aec003869f04c20064334811b09fe20cc0088355004900663a48950802f002400086c1000a001c34f894d0d9d00460e882850c7e18f432485b10dbe154c3df825704b20a9c1528171006e01a2007c0010d820024231800f057e20ca007c00704c21a7a006c0070d3e001435d803d00ae234c3344007809e00043608005000e1ad435d800d0d7a13ec31f863d0c161cd436f85e7001201d43d488ff0032253412e81070022264415b869303a20cbc0f980f900350036007869311aa04cc14a822f000e001400186450c3211fc37184c30d7e065c049800d005d003e23180010d82001400386b503b21aec00480030c7e191431e87350dbe179c00c80170296074442b800f065e15842c58121003605bc09d80fe8037215c007855903a21ecc3658857001e01aa00cc41909521fa200bc001000e1ad400186c107a219e2007c4ab04d220ca003c0050d76005c00e80070d4e0024001863f0c8a18f42a686190dbe14cc0e884cd0c62003c0cb86790fae129c09b86e70996006c1e081f3051e10bc01c856502ba)) (q (ReplayFast.packedGroup 1 0x18642bf85530b22215c4a68419001e015c006866900c2037c43c800b05060a1c14485590402159409984cb08fd003e00286bb000e1a7c00086c1002a) (ReplayFast.packedGroup 0 0x436080050d76001c34f80150d0a002400880030c7e191432386490e6a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1749267 : (runProg 6 (evenMask 217) (s1749267,get4 s1749267 0) p1749267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  intro h44 h45 h51 h52 h58 h59 h61 h63 h64 h115 h122 h125 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u126 := (R u127 (R u125 (R u121 Z3132 121) 125) 127)
  have u117 := (R u127 (R u125 (R u121 Z3142 121) 125) 127)
  have u109 := (R u127 (R u125 (R u121 Z3143 121) 125) 127)
  have u93 := (R u127 (R u125 (R u121 Z3144 121) 125) 127)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3921 u45 45) u109 109)
  have u66 := (R (R Z3922 u45 45) u109 109)
  have u3 := (R (R Z3961 u45 45) u109 109)
  have u67 := (R (R Z3962 u45 45) u109 109)
  have u8 := (R (R Z3997 u45 45) u109 109)
  have u72 := (R (R Z3998 u45 45) u109 109)
  have u29 := (R (R (R Z4081 u45 45) u93 93) u109 109)
  have u53 := (R (R (R Z4135 u45 45) u109 109) u117 117)
  have u62 := (R (R (R Z4138 u45 45) u109 109) u126 126)
  have u49 := (R u57 (R u53 (R u51 Z2499 51) 53) 57)
  have good : Claims4 f s1749267 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1374 u89 89) u123 123),Z2263,Z3760⟩,⟨(R Z522 u67 67),(R (R Z1531 u93 93) u126 126),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z4051⟩,⟨(R u65 Z821 65),(R Z1741 u66 66),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R u65 Z821 65)⟩,⟨(R u70 Z1095 70),Z2011,Z3441,(R u70 Z1095 70)⟩⟩,⟨⟨(R u70 Z277 70),Z1390,(R Z2351 u45 45),Z3806⟩,⟨Z578,Z1587,(R u53 Z2754 53),Z4095⟩,⟨(R Z871 u2 2),Z1777,(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z871 u2 2)⟩,⟨(R u71 Z1153 71),Z2054,Z3572,(R u71 Z1153 71)⟩⟩,⟨⟨Z425,Z1412,(R u127 Z2425 127),Z3860⟩,⟨(R u7 Z695 7),Z1634,(R (R Z2803 u117 117) u126 126),(R (R Z4137 u45 45) u109 109)⟩,⟨Z926,Z1849,Z3318,Z926⟩,⟨Z1204,(R (R Z2141 u44 44) u58 58),Z3620,Z1204⟩⟩,⟨⟨Z474,(R u62 (R u29 Z1485 29) 62),Z2487,Z4016⟩,⟨(R Z761 u8 8),Z1701,(R (R Z2885 u52 52) u64 64),(R Z761 u8 8)⟩,⟨Z998,(R u70 Z1950 70),Z3378,Z998⟩,⟨Z1312,(R (R Z2220 u105 105) u123 123),Z3712,Z1312⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1378,Z2267,Z3775⟩,⟨(R Z550 u44 44),(R u29 Z1537 29),Z2687,Z4059⟩,⟨Z846,(R Z1745 u66 66),Z3097,Z846⟩,⟨(R u70 Z1102 70),Z2025,Z3491,(R u70 Z1102 70)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1394,(R (R Z2378 u109 109) u126 126),Z3828⟩,⟨(R u6 Z648 6),(R Z1612 u64 64),(R u62 (R u53 Z2761 53) 62),Z4106⟩,⟨Z880,Z1803,(R u127 (R Z3262 u123 123) 127),Z880⟩,⟨Z1163,(R u57 Z2067 57),Z3578,Z1163⟩⟩,⟨⟨Z437,Z1416,(R (R Z2456 u44 44) u64 64),Z3864⟩,⟨(R u71 Z720 71),Z1638,(R u51 Z2813 51),Z4149⟩,⟨(R (R Z950 u67 67) u115 115),Z1879,Z3328,(R (R Z950 u67 67) u115 115)⟩,⟨(R Z1213 u72 72),(R (R Z2167 u105 105) u122 122),Z3652,(R Z1213 u72 72)⟩⟩,⟨⟨Z484,(R u62 (R u29 Z1490 29) 62),(R (R (R Z2563 u49 49) u52 52) u58 58),(R (R Z4023 u45 45) u109 109)⟩,⟨Z775,Z1710,Z2895,Z775⟩,⟨Z1003,(R u7 Z1965 7),Z3386,Z1003⟩,⟨(R (R Z1320 u89 89) u122 122),Z2251,Z3718,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨Z141,Z1382,Z2274,Z3782⟩,⟨Z554,Z1565,Z2691,Z4067⟩,⟨Z854,Z1751,(R (R Z3102 u122 122) u123 123),Z854⟩,⟨(R u7 Z1113 7),(R Z2035 u8 8),Z3512,(R u7 Z1113 7)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1403,Z2387,Z3835⟩,⟨(R u70 Z670 70),Z1620,(R u62 Z2767 62),Z4116⟩,⟨(R Z894 u66 66),(R (R Z1825 u44 44) u52 52),(R u127 Z3298 127),(R Z894 u66 66)⟩,⟨Z1178,(R u57 Z2080 57),Z3591,Z1178⟩⟩,⟨⟨Z450,Z1420,Z2465,Z3874⟩,⟨Z739,(R u1 Z1649 1),(R u127 Z2841 127),Z739⟩,⟨(R Z973 u52 52),(R u6 Z1920 6),Z3337,(R Z973 u52 52)⟩,⟨(R u57 (R u29 Z1229 29) 57),Z2185,Z3658,(R u57 (R u29 Z1229 29) 57)⟩⟩,⟨⟨Z503,(R u62 Z1496 62),Z2583,Z4033⟩,⟨(R Z786 u72 72),Z1721,Z2910,(R Z786 u72 72)⟩,⟨(R u6 Z1060 6),(R u71 Z1988 71),Z3417,(R u6 Z1060 6)⟩,⟨(R Z1345 u59 59),Z2255,Z3724,(R Z1345 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1386,(R u62 Z2343 62),Z3789⟩,⟨Z567,(R u127 Z1570 127),(R Z2696 u115 115),Z4090⟩,⟨Z863,(R u51 Z1763 51),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z863⟩,⟨(R u7 Z1129 7),Z2045,Z3564,(R u7 Z1129 7)⟩⟩,⟨⟨(R u1 Z383 1),Z1407,(R u127 Z2414 127),Z3841⟩,⟨(R u70 Z677 70),Z1627,Z2791,Z4128⟩,⟨(R u51 Z911 51),Z1837,Z3308,(R u51 Z911 51)⟩,⟨Z1194,Z2124,Z3616,Z1194⟩⟩,⟨⟨Z466,(R (R u29 Z1451 29) u61 61),Z2483,Z3878⟩,⟨Z751,Z1693,(R (R Z2880 u52 52) u64 64),Z751⟩,⟨Z978,(R u70 Z1944 70),Z3372,Z978⟩,⟨Z1269,(R (R Z2195 u44 44) u59 59),Z3696,Z1269⟩⟩,⟨⟨Z510,Z1518,(R (R Z2592 u113 113) u122 122),(R (R Z4039 u45 45) u109 109)⟩,⟨(R u1 Z795 1),Z1730,Z3052,(R u1 Z795 1)⟩,⟨(R u6 Z1073 6),(R u71 Z2000 71),Z3433,(R u6 Z1073 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2259,Z3756,(R (R Z1370 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1375,Z2264,Z3761⟩,⟨(R Z526 u67 67),Z1534,Z2684,Z4053⟩,⟨(R u65 Z824 65),(R Z1742 u66 66),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R u65 Z824 65)⟩,⟨(R u70 Z1097 70),Z2016,Z3470,(R u70 Z1097 70)⟩⟩,⟨⟨(R u70 Z278 70),Z1391,Z2366,Z3823⟩,⟨Z579,Z1599,(R u62 (R u53 Z2755 53) 62),Z4098⟩,⟨Z873,(R (R Z1795 u67 67) u115 115),(R u127 (R u125 Z3240 125) 127),Z873⟩,⟨(R u71 Z1155 71),(R Z2059 u72 72),Z3574,(R u71 Z1155 71)⟩⟩,⟨⟨Z431,Z1413,(R u127 Z2427 127),Z3861⟩,⟨(R u7 Z704 7),Z1635,Z2806,Z4140⟩,⟨Z929,Z1850,Z3319,Z929⟩,⟨Z1207,(R (R Z2143 u44 44) u58 58),Z3632,Z1207⟩⟩,⟨⟨Z477,(R u29 Z1486 29),Z2541,Z4017⟩,⟨(R Z763 u8 8),Z1704,Z2886,(R Z763 u8 8)⟩,⟨Z1000,(R u70 Z1951 70),Z3380,Z1000⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z2221 u123 123),Z3713,(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1379,Z2268,Z3776⟩,⟨(R Z551 u44 44),Z1539,Z2688,Z4064⟩,⟨Z847,Z1746,(R (R Z3099 u122 122) u123 123),Z847⟩,⟨(R u70 Z1103 70),Z2028,Z3495,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1395,(R (R Z2379 u109 109) u126 126),Z3829⟩,⟨(R u6 Z650 6),(R Z1613 u64 64),(R u62 (R u53 Z2762 53) 62),Z4109⟩,⟨Z882,(R (R Z1820 u44 44) u52 52),(R u127 Z3295 127),Z882⟩,⟨Z1168,(R u57 Z2072 57),Z3579,Z1168⟩⟩,⟨⟨Z440,Z1417,(R (R Z2458 u44 44) u64 64),Z3866⟩,⟨(R u71 Z721 71),Z1639,(R u53 (R u51 Z2818 51) 53),(R u71 Z721 71)⟩,⟨Z951,(R (R (R Z1902 u69 69) u109 109) u117 117),Z3331,Z951⟩,⟨(R u57 Z1220 57),(R (R Z2168 u105 105) u122 122),Z3653,(R u57 Z1220 57)⟩⟩,⟨⟨Z490,(R u62 (R u29 Z1491 29) 62),(R (R (R Z2565 u49 49) u52 52) u58 58),Z4025⟩,⟨Z777,(R Z1715 u2 2),Z2906,Z777⟩,⟨Z1004,(R u7 Z1967 7),Z3390,Z1004⟩,⟨(R Z1321 u122 122),Z2252,Z3719,(R Z1321 u122 122)⟩⟩⟩,⟨⟨⟨Z161,Z1383,Z2329,Z3784⟩,⟨Z555,Z1566,Z2692,(R (R Z4068 u45 45) u109 109)⟩,⟨Z856,(R u51 Z1752 51),(R Z3103 u123 123),Z856⟩,⟨(R u7 Z1118 7),Z2038,Z3514,(R u7 Z1118 7)⟩⟩,⟨⟨(R u1 Z370 1),Z1404,Z2389,Z3837⟩,⟨(R u70 Z673 70),Z1621,(R u62 Z2768 62),Z4119⟩,⟨Z898,Z1828,(R u127 Z3299 127),Z898⟩,⟨Z1181,(R Z2086 u45 45),Z3613,Z1181⟩⟩,⟨⟨Z457,Z1421,Z2468,Z3875⟩,⟨Z745,(R u65 Z1670 65),(R (R Z2855 u115 115) u117 117),Z745⟩,⟨(R Z975 u52 52),(R u6 Z1923 6),Z3339,(R Z975 u52 52)⟩,⟨(R u57 Z1232 57),(R (R Z2191 u44 44) u59 59),Z3661,(R u57 Z1232 57)⟩⟩,⟨⟨Z504,(R u62 Z1497 62),(R (R Z2588 u113 113) u122 122),Z4035⟩,⟨(R Z787 u72 72),Z1722,Z2911,(R Z787 u72 72)⟩,⟨(R u6 Z1067 6),(R u71 Z1991 71),Z3424,(R u6 Z1067 6)⟩,⟨(R Z1346 u59 59),Z2256,Z3743,(R Z1346 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1387,(R u62 Z2345 62),Z3791⟩,⟨Z568,(R u127 Z1578 127),(R (R u53 (R Z2721 u49 49) 53) u61 61),Z4091⟩,⟨(R Z866 u2 2),(R Z1768 u3 3),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z866 u2 2)⟩,⟨(R u71 Z1142 71),Z2048,Z3566,(R u71 Z1142 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1408,Z2415,Z3854⟩,⟨(R u70 Z679 70),Z1629,Z2792,(R (R Z4132 u45 45) u109 109)⟩,⟨(R u51 Z913 51),Z1840,Z3309,(R u51 Z913 51)⟩,⟨Z1196,Z2126,Z3617,Z1196⟩⟩,⟨⟨(R Z468 u66 66),(R (R u29 Z1453 29) u61 61),Z2484,Z3879⟩,⟨Z752,Z1696,(R (R Z2881 u52 52) u64 64),Z752⟩,⟨Z981,(R u70 Z1946 70),Z3373,Z981⟩,⟨(R Z1291 u58 58),Z2214,Z3697,(R Z1291 u58 58)⟩⟩,⟨⟨Z516,Z1519,(R u51 Z2613 51),Z4044⟩,⟨(R u1 Z798 1),Z1731,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R u1 Z798 1)⟩,⟨(R u6 Z1074 6),(R u71 Z2002 71),Z3434,(R u6 Z1074 6)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2260,Z3757,(R (R Z1371 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1376,Z2265,Z3762⟩,⟨Z527,(R u29 Z1535 29),Z2685,(R (R Z4054 u45 45) u109 109)⟩,⟨(R u65 Z830 65),(R Z1743 u66 66),Z3095,(R u65 Z830 65)⟩,⟨(R u70 Z1099 70),Z2019,Z3472,(R u70 Z1099 70)⟩⟩,⟨⟨(R u70 Z279 70),Z1392,Z2368,Z3826⟩,⟨(R (R Z602 u5 5) u45 45),(R Z1609 u64 64),(R u62 (R u53 Z2758 53) 62),Z4102⟩,⟨Z875,(R (R Z1798 u67 67) u115 115),(R u127 (R u125 Z3251 125) 127),Z875⟩,⟨(R u71 Z1156 71),(R Z2060 u72 72),Z3575,(R u71 Z1156 71)⟩⟩,⟨⟨Z433,Z1414,(R Z2430 u109 109),Z3862⟩,⟨(R u7 Z706 7),Z1636,(R u53 (R u51 Z2807 51) 53),Z4143⟩,⟨Z935,Z1851,Z3320,Z935⟩,⟨(R Z1210 u72 72),(R (R Z2164 u105 105) u122 122),Z3635,(R Z1210 u72 72)⟩⟩,⟨⟨Z478,(R u29 Z1487 29),Z2560,Z4019⟩,⟨Z771,Z1705,Z2891,Z771⟩,⟨Z1001,Z1952,Z3382,Z1001⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z2222 u105 105) u123 123),Z3715,(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1380,Z2269,Z3778⟩,⟨(R Z552 u44 44),Z1540,Z2689,Z4065⟩,⟨Z849,Z1748,(R (R Z3100 u122 122) u123 123),Z849⟩,⟨Z1105,(R Z2033 u8 8),Z3509,Z1105⟩⟩,⟨⟨(R u71 Z312 71),Z1396,(R (R Z2380 u109 109) u126 126),Z3830⟩,⟨(R u6 Z651 6),Z1617,(R u62 Z2764 62),Z4113⟩,⟨Z886,(R (R Z1823 u44 44) u52 52),(R u127 Z3296 127),Z886⟩,⟨Z1172,(R u57 Z2074 57),Z3582,Z1172⟩⟩,⟨⟨(R Z442 u2 2),Z1418,(R (R Z2460 u44 44) u64 64),Z3868⟩,⟨(R u71 Z729 71),(R u1 Z1644 1),(R u53 (R u51 Z2819 51) 53),(R u71 Z729 71)⟩,⟨Z962,Z1905,Z3333,Z962⟩,⟨(R u57 (R u29 Z1223 29) 57),(R Z2169 u122 122),Z3654,(R u57 (R u29 Z1223 29) 57)⟩⟩,⟨⟨Z493,Z1492,(R (R Z2567 u52 52) u58 58),Z4028⟩,⟨Z781,(R Z1718 u2 2),Z2907,Z781⟩,⟨(R u29 Z1009 29),(R u7 Z1976 7),Z3412,(R u29 Z1009 29)⟩,⟨Z1322,Z2253,Z3721,Z1322⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1384,(R u62 Z2341 62),Z3786⟩,⟨Z557,(R u127 Z1567 127),Z2693,Z4070⟩,⟨Z858,(R u51 Z1754 51),(R Z3104 u122 122),Z858⟩,⟨(R u7 Z1120 7),Z2042,Z3546,(R u7 Z1120 7)⟩⟩,⟨⟨(R u1 Z377 1),Z1405,(R (R Z2406 u45 45) u63 63),Z3839⟩,⟨(R u70 Z674 70),Z1625,(R u62 Z2770 62),(R (R Z4123 u45 45) u109 109)⟩,⟨(R u51 Z902 51),Z1831,(R u127 Z3300 127),(R u51 Z902 51)⟩,⟨(R Z1184 u8 8),Z2117,Z3614,(R Z1184 u8 8)⟩⟩,⟨⟨Z459,Z1422,Z2470,Z3876⟩,⟨Z746,(R u65 Z1679 65),Z2859,Z746⟩,⟨(R Z976 u52 52),(R u6 Z1925 6),Z3341,(R Z976 u52 52)⟩,⟨(R u57 (R u29 Z1234 29) 57),(R (R Z2193 u44 44) u59 59),Z3663,(R u57 (R u29 Z1234 29) 57)⟩⟩,⟨⟨Z506,(R u62 Z1499 62),(R (R Z2589 u113 113) u122 122),Z4036⟩,⟨(R Z789 u72 72),Z1724,(R u57 Z2928 57),(R Z789 u72 72)⟩,⟨(R u6 Z1069 6),(R u71 Z1993 71),Z3427,(R u6 Z1069 6)⟩,⟨(R Z1347 u59 59),Z2257,Z3746,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1388,(R u62 Z2346 62),Z3792⟩,⟨Z576,(R u127 Z1579 127),(R (R u53 (R Z2722 u49 49) 53) u61 61),Z4092⟩,⟨(R Z868 u2 2),Z1773,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z868 u2 2)⟩,⟨(R u71 Z1144 71),Z2049,Z3568,(R u71 Z1144 71)⟩⟩,⟨⟨Z421,Z1410,(R u127 Z2416 127),Z3858⟩,⟨(R u7 Z691 7),Z1630,(R (R Z2800 u117 117) u126 126),(R (R Z4133 u45 45) u109 109)⟩,⟨(R u51 Z916 51),Z1846,Z3310,(R u51 Z916 51)⟩,⟨Z1198,(R (R Z2138 u44 44) u58 58),Z3618,Z1198⟩⟩,⟨⟨(R Z469 u66 66),Z1481,Z2485,Z3881⟩,⟨Z755,Z1698,(R Z2883 u64 64),Z755⟩,⟨Z986,(R u70 Z1947 70),Z3375,Z986⟩,⟨(R Z1292 u58 58),(R (R Z2217 u105 105) u123 123),Z3708,(R Z1292 u58 58)⟩⟩,⟨⟨Z519,(R (R Z1529 u93 93) u126 126),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z4048⟩,⟨(R u1 Z800 1),Z1733,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R u1 Z800 1)⟩,⟨(R u6 Z1076 6),(R u71 Z2003 71),Z3436,(R u6 Z1076 6)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2261,Z3758,(R (R Z1372 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1377,Z2266,Z3763⟩,⟨Z529,(R u29 Z1536 29),Z2686,Z4056⟩,⟨Z845,(R Z1744 u66 66),Z3096,Z845⟩,⟨(R u70 Z1100 70),Z2022,Z3483,(R u70 Z1100 70)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1393,(R (R Z2376 u109 109) u126 126),Z3827⟩,⟨(R u6 Z647 6),(R Z1610 u64 64),(R u53 Z2759 53),(R (R Z4104 u45 45) u109 109)⟩,⟨Z876,Z1799,(R u127 (R u125 Z3253 125) 127),Z876⟩,⟨Z1158,(R Z2061 u72 72),Z3577,Z1158⟩⟩,⟨⟨Z434,Z1415,Z2435,Z3863⟩,⟨(R u71 Z717 71),Z1637,(R u51 Z2812 51),Z4144⟩,⟨(R (R Z947 u67 67) u115 115),(R (R Z1874 u5 5) u45 45),Z3321,(R (R Z947 u67 67) u115 115)⟩,⟨(R Z1212 u72 72),(R (R Z2166 u105 105) u122 122),Z3642,(R Z1212 u72 72)⟩⟩,⟨⟨Z481,(R u62 (R u29 Z1488 29) 62),(R (R (R Z2562 u49 49) u52 52) u58 58),Z4020⟩,⟨Z772,Z1707,Z2892,Z772⟩,⟨Z1002,Z1958,Z3384,Z1002⟩,⟨(R (R Z1319 u89 89) u122 122),Z2250,Z3716,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1381,Z2273,Z3780⟩,⟨(R Z553 u44 44),(R u29 Z1546 29),Z2690,Z4066⟩,⟨Z852,(R u51 Z1749 51),(R (R Z3101 u122 122) u123 123),Z852⟩,⟨Z1110,(R Z2034 u8 8),Z3510,Z1110⟩⟩,⟨⟨(R u71 Z313 71),Z1402,Z2382,Z3833⟩,⟨(R u6 Z653 6),Z1619,Z2766,(R (R Z4114 u45 45) u109 109)⟩,⟨Z889,(R (R Z1824 u44 44) u52 52),(R u127 Z3297 127),Z889⟩,⟨Z1174,(R u57 Z2078 57),Z3585,Z1174⟩⟩,⟨⟨(R Z443 u2 2),Z1419,(R (R Z2461 u44 44) u64 64),Z3873⟩,⟨(R u71 Z730 71),(R u1 Z1647 1),(R u127 Z2840 127),(R u71 Z730 71)⟩,⟨Z963,(R u6 Z1912 6),Z3335,Z963⟩,⟨(R u57 Z1226 57),Z2170,Z3656,(R u57 Z1226 57)⟩⟩,⟨⟨(R Z500 u3 3),(R u62 Z1494 62),Z2579,Z4032⟩,⟨Z784,Z1720,Z2909,Z784⟩,⟨(R u53 (R u29 Z1022 29) 53),(R u7 Z1978 7),Z3415,(R u53 (R u29 Z1022 29) 53)⟩,⟨(R Z1344 u59 59),Z2254,Z3722,(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨Z187,Z1385,Z2342,Z3787⟩,⟨Z559,(R u127 Z1569 127),(R Z2695 u115 115),Z4073⟩,⟨Z860,(R u51 Z1760 51),(R u62 Z3178 62),Z860⟩,⟨(R u7 Z1127 7),Z2043,Z3563,(R u7 Z1127 7)⟩⟩,⟨⟨(R u1 Z379 1),Z1406,Z2413,Z3840⟩,⟨(R u70 Z676 70),Z1626,(R u62 Z2771 62),Z4125⟩,⟨(R u51 Z907 51),Z1835,Z3307,(R u51 Z907 51)⟩,⟨Z1191,Z2122,Z3615,Z1191⟩⟩,⟨⟨Z463,(R (R u29 Z1450 29) u61 61),Z2482,Z3877⟩,⟨Z749,(R (R Z1687 u105 105) u113 113),Z2862,Z749⟩,⟨(R Z977 u52 52),(R u70 Z1935 70),Z3352,(R Z977 u52 52)⟩,⟨(R u57 (R u29 Z1235 29) 57),(R (R Z2194 u44 44) u59 59),Z3690,(R u57 (R u29 Z1235 29) 57)⟩⟩,⟨⟨Z507,(R u62 Z1500 62),(R (R Z2591 u113 113) u122 122),Z4038⟩,⟨Z792,Z1727,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z792⟩,⟨(R u6 Z1071 6),(R u71 Z1994 71),Z3432,(R u6 Z1071 6)⟩,⟨Z1365,Z2258,Z3750,Z1365⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1389,(R u62 Z2348 62),Z3803⟩,⟨Z577,(R Z1581 u93 93),Z2753,(R (R Z4093 u45 45) u109 109)⟩,⟨(R Z870 u2 2),Z1774,(R u62 (R (R Z3183 u58 58) u61 61) 62),(R Z870 u2 2)⟩,⟨(R u71 Z1150 71),Z2051,Z3569,(R u71 Z1150 71)⟩⟩,⟨⟨Z424,Z1411,(R u127 Z2418 127),Z3859⟩,⟨(R u7 Z694 7),Z1633,(R (R Z2801 u117 117) u126 126),(R (R Z4136 u45 45) u109 109)⟩,⟨Z925,Z1847,Z3317,Z925⟩,⟨Z1200,(R (R Z2140 u44 44) u58 58),Z3619,Z1200⟩⟩,⟨⟨(R Z472 u66 66),(R u29 Z1482 29),Z2486,Z4015⟩,⟨Z758,Z1699,(R (R Z2884 u52 52) u64 64),Z758⟩,⟨Z993,(R u70 Z1949 70),Z3376,Z993⟩,⟨(R Z1293 u58 58),(R (R Z2219 u105 105) u123 123),Z3710,(R Z1293 u58 58)⟩⟩,⟨⟨(R Z521 u67 67),(R (R Z1530 u93 93) u126 126),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z4050⟩,⟨(R Z814 u49 49),Z1736,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z814 u49 49)⟩,⟨(R u6 Z1077 6),(R u71 Z2004 71),Z3437,(R u6 Z1077 6)⟩,⟨(R Z1373 u123 123),Z2262,Z3759,(R Z1373 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1749267 ok1749267)
