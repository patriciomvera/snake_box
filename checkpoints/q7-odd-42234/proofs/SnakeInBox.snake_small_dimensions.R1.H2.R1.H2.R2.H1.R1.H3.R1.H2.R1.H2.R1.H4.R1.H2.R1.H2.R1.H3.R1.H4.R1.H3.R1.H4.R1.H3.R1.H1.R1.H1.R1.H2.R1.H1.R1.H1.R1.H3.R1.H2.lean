import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 110016824881924623227781164) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 3178833) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064504365) (lf 138550948364346) (lf 33539064504365) (lf 33539064504365)) (lf 990909030104334484)) (node (node (lf 647199) (lf 1153054011731837136) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 3408249) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 121510733439131)) (node (node (lf 47832447000599) (lf 17249018097) (lf 47832447000599) (lf 47832447000599)) (node (lf 91882494582086001678942224) (lf 1187975) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119311039013061) (lf 9371950412022486253726)) (node (node (lf 14832345243) (lf 3195173) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552530086) (lf 17046839422) (lf 855785096552530086) (lf 855785096552530086)) (lf 13893198023) (lf 61029808365639))) (node (node (node (lf 873787397950718084) (lf 139104127590573) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113757855876) (lf 3227993) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100906021037) (lf 128657088397396) (lf 139100906021037) (lf 139100906021037)) (lf 999917878962176198)) (node (node (lf 401425) (lf 206716306915384) (lf 401425) (lf 401425)) (node (lf 4094009387) (lf 3383707) (lf 4094009387) (lf 4094009387)) (lf 15235375299) (lf 68725718605853)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840787) (lf 14362402902) (lf 3959840787) (lf 3959840787)) (lf 12175328519692063703115) (lf 17248755873)) (node (node (lf 4228112407) (lf 3457327) (lf 4228112407) (lf 4228112407)) (node (lf 8120639541) (lf 98967321215016) (lf 8120639541) (lf 8120639541)) (lf 132505178579145) (lf 7584129065))) (node (node (node (lf 1237127) (lf 69826438324303) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 3514795) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8523341879) (lf 131956025983066) (lf 8523341879) (lf 8523341879)) (lf 12691760790363645214744)) (node (node (lf 10134659219) (lf 141304224653501) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 11274616837) (lf 15906218149) (lf 15906218149)) (lf 117111747322053) (lf 14832803997)) (node (node (lf 50031738724379) (lf 3293455) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782372) (lf 17046757502) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5167996997) (lf 7181459523)) (node (node (lf 2214846489) (lf 3473719) (lf 2214846489) (lf 2214846489)) (node (lf 1531963) (lf 109963242962996) (lf 1531963) (lf 1531963)) (lf 14295916739) (lf 13355938164705535475786))) (node (node (node (lf 630829) (lf 1144045712696787118) (lf 630829) (lf 630829)) (node (lf 97318121824393) (lf 3309933) (lf 97318121824393) (lf 97318121824393)) (node (lf 140200551833759) (lf 136355146301546) (lf 140200551833759) (lf 140200551833759)) (lf 51133398278219)) (node (node (lf 46732801187861) (lf 141304358887615) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 15301640197) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 14967070935)) (node (node (lf 837756402579759250) (lf 3522841) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 14362484822) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480325) (lf 59930162274341)) (node (node (lf 11476967587) (lf 3424579) (lf 11476967587) (lf 11476967587)) (node (lf 103916399583387) (lf 125356540198966) (lf 103916399583387) (lf 103916399583387)) (lf 51132995510293) (lf 1941613)))) (node (node (node (node (lf 286739) (lf 132507057873069) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 3391829) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860061) (lf 119860189937736) (lf 68723570860061) (lf 68723570860061)) (lf 52232641470487)) (node (node (lf 1433745) (lf 1153054011731607728) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 3506553) (lf 129205167038635) (lf 129205167038635)) (lf 5033746499) (lf 122610245001371)) (node (node (lf 84022336846697872777953286) (lf 3195139) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 797232803100295312) (lf 11275395112) (lf 797232803100295312) (lf 797232803100295312)) (lf 7969930299079227113608) (lf 14967054545)) (node (node (lf 12684861589) (lf 3211559) (lf 12684861589) (lf 12684861589)) (node (lf 855784546461073558) (lf 12482723864) (lf 855784546461073558) (lf 855784546461073558)) (lf 16040714439) (lf 7584145509))) (node (node (node (lf 303109) (lf 9298240007368015970476) (lf 303109) (lf 303109)) (node (lf 56628003282983) (lf 3440987) (lf 56628003282983) (lf 56628003282983)) (node (lf 851282596235411612) (lf 139652204838996) (lf 851282596235411612) (lf 851282596235411612)) (lf 999917328870719638)) (node (node (lf 1450129) (lf 140754200232120) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 3506559) (lf 7315267629) (lf 7315267629)) (lf 46734412128323) (lf 12839492372788972978204)) (node (node (lf 31338296188951) (lf 3178761) (lf 31338296188951) (lf 31338296188951)) (node (lf 12148170915) (lf 15301927012) (lf 12148170915) (lf 12148170915)) (lf 120410282221763) (lf 1153043565163249824)) (node (node (lf 10805829787) (lf 3162419) (lf 10805829787) (lf 10805829787)) (node (lf 3825541145) (lf 116559507521576) (lf 3825541145) (lf 3825541145)) (lf 1728595) (lf 8121098313))) (node (node (node (lf 40134926082057) (lf 110620845065368920025317422) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 3424613) (lf 1384489) (lf 1384489)) (node (lf 34638576148511) (lf 15301656676) (lf 34638576148511) (lf 34638576148511)) (lf 14564384969)) (node (node (lf 12013723795) (lf 140754468700348) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 12214255621) (lf 3288719403) (lf 3288719403)) (lf 7822338331541218279556) (lf 139103053717661)) (node (node (lf 10404368998033204142098) (lf 3522835) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608667668) (lf 11275477032) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 6241755205) (lf 15369789635)) (node (node (lf 88521290514576) (lf 3391803) (lf 88521290514576) (lf 88521290514576)) (node (lf 34638576115739) (lf 125356405981236) (lf 34638576115739) (lf 34638576115739)) (lf 14430134419) (lf 131407546245347))) (node (node (node (lf 1679505) (lf 7584194641) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 3342703) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1144019321196232862) (lf 138554572243056) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 52232909905947)) (node (node (lf 117108525670547) (lf 140754602934462) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 15704342533) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 14967038159)) (node (node (lf 1946378261) (lf 3277083) (lf 1946378261) (lf 1946378261)) (node (lf 34638307581975) (lf 15302008932) (lf 34638307581975) (lf 34638307581975)) (lf 6376005711) (lf 130307497435301)) (node (node (lf 12013854883) (lf 3227973) (lf 12013854883) (lf 12013854883)) (node (lf 102816351084699) (lf 136351656640566) (lf 102816351084699) (lf 102816351084699)) (lf 12544200348022960848916) (lf 62129722712109)))) (node (node (node (node (lf 1335429) (lf 139104127639757) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 3539285) (lf 125906229436579) (lf 125906229436579)) (node (lf 8389107757) (lf 131954818023496) (lf 8389107757) (lf 8389107757)) (lf 12617969311018801217558)) (node (node (lf 1695879) (lf 679987) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 3375485) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 999920078253801626)) (node (node (lf 118208171532435) (lf 3260675) (lf 118208171532435) (lf 118208171532435)) (node (lf 3691421747) (lf 12214919222) (lf 3691421747) (lf 3691421747)) (lf 972891882211803272) (lf 17248805025)) (node (node (lf 1302559) (lf 3375401) (lf 1302559) (lf 1302559)) (node (lf 66524279136309) (lf 14630469656) (lf 66524279136309) (lf 66524279136309)) (lf 62127843418185) (lf 8121098343))) (node (node (node (lf 1351813) (lf 62129856929895) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 3195229) (lf 56628540203047) (lf 56628540203047)) (node (lf 1135011022027194524) (lf 128657222615126) (lf 1135011022027194524) (lf 1135011022027194524)) (lf 48934106603545)) (node (node (lf 1812111379) (lf 2072701) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 1089543) (lf 11879686315) (lf 11879686315)) (lf 55531042086981) (lf 14832853149)) (node (node (lf 48932092846101) (lf 3244301) (lf 48932092846101) (lf 48932092846101)) (node (lf 12282388627) (lf 15704580202) (lf 12282388627) (lf 12282388627)) (lf 129206509461699) (lf 1859683)) (node (node (lf 10671579287) (lf 3391797) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974313) (lf 11275124776) (lf 101717107974313) (lf 101717107974313)) (lf 5704933395) (lf 13282196226605524254760))) (node (node (node (lf 237585) (lf 140203907735759) (lf 237585) (lf 237585)) (node (lf 3825541159) (lf 3457383) (lf 3825541159) (lf 3825541159)) (node (lf 69823216672815) (lf 138553766936676) (lf 69823216672815) (lf 69823216672815)) (lf 16711885013)) (node (node (lf 7748434236364146507923) (lf 69826438225983) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3154468903) (lf 13422362629) (lf 3154468903) (lf 3154468903)) (lf 8412670172896167501956) (lf 69825364451415)) (node (node (lf 120407194837147) (lf 3162391) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 12215001142) (lf 103916265447589) (lf 103916265447589)) (lf 14027432139) (lf 1053967672365564066)) (node (node (lf 3422855203) (lf 3277117) (lf 3422855203) (lf 3422855203)) (node (lf 11584834534455804051482) (lf 136351522422836) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1744981) (lf 131407411962027))) (node (node (node (lf 1417373) (lf 13577312605488510795824) (lf 1417373) (lf 1417373)) (node (lf 828759099802173576) (lf 3359091) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 4228259873) (lf 139654889193596) (lf 4228259873) (lf 4228259873)) (lf 12765570287955625000986)) (node (node (lf 954848892909928580) (lf 141304359002353) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040583343) (lf 16643981317) (lf 16040583343) (lf 16040583343)) (lf 963883583378350214) (lf 17114587295)) (node (node (lf 6241394717) (lf 3490079) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579666835849238) (lf 15704662122) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6375989319) (lf 1062975421309026468)) (node (node (lf 8338730055520019054755) (lf 3457353) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 855787295844155546) (lf 116560715481146) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510330785941) (lf 68726792478797)))) (node (node (node (node (lf 1597575) (lf 132507057823917) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 3473751) (lf 125906229502117) (lf 125906229502117)) (node (lf 95509714816837451367415836) (lf 117661971955796) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 122610110881991)) (node (node (lf 927837191354318982) (lf 1728691) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064422562) (lf 3473789) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 51133398294605)) (node (node (lf 963857191810515078) (lf 3326211) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959873587) (lf 13422878792) (lf 3959873587) (lf 3959873587)) (lf 58829979639883) (lf 17248788689)) (node (node (lf 6375612447) (lf 3195179) (lf 6375612447) (lf 6375612447)) (node (lf 31339772715033) (lf 16107044888) (lf 31339772715033) (lf 31339772715033)) (lf 14027448521) (lf 8121016361))) (node (node (node (lf 188423) (lf 69826572574767) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 3211615) (lf 96218610196643) (lf 96218610196643)) (node (lf 4228341791) (lf 139652339056726) (lf 4228341791) (lf 4228341791)) (lf 66526426865737)) (node (node (lf 3422740499) (lf 208915598639164) (lf 3422740499) (lf 3422740499)) (node (lf 11879686309) (lf 1089553) (lf 11879686309) (lf 11879686309)) (lf 125907571876035) (lf 139103053766861)) (node (node (lf 84628054252200188107210760) (lf 3162383) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1482805) (lf 16644104312) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 6778806307)) (node (node (lf 14966579351) (lf 3522869) (lf 14966579351) (lf 14966579351)) (node (lf 101717040857256) (lf 138549740404776) (lf 101717040857256) (lf 101717040857256)) (lf 6107586627) (lf 59930565173323))) (node (node (node (lf 368645) (lf 1144046262788374734) (lf 368645) (lf 368645)) (node (lf 97318121824421) (lf 3441003) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200551866551) (lf 16643981414) (lf 140200551866551) (lf 140200551866551)) (lf 1794139)) (node (node (lf 46732801122323) (lf 1720444884026638398) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 14362001413) (lf 7449468967) (lf 7449468967)) (lf 47834058006599) (lf 69825364418639)) (node (node (lf 102815008776339) (lf 3375385) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571364) (lf 13422960712) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027432133) (lf 59930162520101)) (node (node (lf 6644097059) (lf 3440961) (lf 6644097059) (lf 6644097059)) (node (lf 105016045559987) (lf 109963377180726) (lf 105016045559987) (lf 105016045559987)) (lf 51132995624981) (lf 1071986469458690218))) (node (node (node (lf 253969) (lf 141303419347153) (lf 253969) (lf 253969)) (node (lf 58827831894059) (lf 3506547) (lf 58827831894059) (lf 58827831894059)) (lf 1441185969646010400) (lf 122610379350227)) (node (node (lf 30238247673875) (lf 17249067249) (lf 30238247673875) (lf 30238247673875)) (node (lf 7583703087) (lf 17046683653) (lf 7583703087) (lf 7583703087)) (lf 40136939708425) (lf 140202699612367)) (node (node (lf 85837127663781805736280084) (lf 3244321) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015777091751) (lf 16644186232) (lf 105015777091751) (lf 105015777091751)) (lf 14027448523) (lf 6913024039)) (node (node (lf 29140078370853) (lf 3342667) (lf 29140078370853) (lf 29140078370853)) (node (lf 4094124085) (lf 12483084346) (lf 4094124085) (lf 4094124085)) (lf 990910679573217476) (lf 68727060930605))))) (node (node (node (node (node (lf 286725) (lf 132507057873125) (lf 286725) (lf 286725)) (node (lf 88255274414894044026257412) (lf 3293521) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064504349) (lf 139650460008506) (lf 33539064504349) (lf 33539064504349)) (lf 990910679573102740)) (node (node (lf 647215) (lf 1153054011731837104) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 3424633) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 121510733373595)) (node (node (lf 30238650327059) (lf 1157564759124410608) (lf 30238650327059) (lf 30238650327059)) (node (lf 132503030849709) (lf 196615) (lf 132503030849709) (lf 132503030849709)) (lf 114912455598217) (lf 14967087321)) (node (node (lf 10805813397) (lf 3227941) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552530070) (lf 11274616856) (lf 855785096552530070) (lf 855785096552530070)) (lf 14966972619) (lf 61029808365607))) (node (node (node (lf 1089541) (lf 9298240007368016167116) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 3277145) (lf 1368103) (lf 1368103)) (node (lf 139100906021021) (lf 131955623329876) (lf 139100906021021) (lf 139100906021021)) (lf 999917878962176150)) (node (node (lf 663569) (lf 141303956054201) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 3408255) (lf 7315234859) (lf 7315234859)) (lf 8338874188302428700867) (lf 68725718556749)) (node (node (lf 31337759301653) (lf 3514795) (lf 31337759301653) (lf 31337759301653)) (node (lf 92484965266054652776169490) (lf 14630469639) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 113813212455107) (lf 17248690337)) (node (node (lf 6375596055) (lf 3178801) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 100066832859176) (lf 31339638497305) (lf 31339638497305)) (lf 16174948557) (lf 8121000009))) (node (node (node (lf 1368199) (lf 69826438324271) (lf 1368199) (lf 1368199)) (node (lf 819747502366670982) (lf 3342691) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8523341871) (lf 136354072559706) (lf 8523341871) (lf 8523341871)) (lf 14564384981)) (node (node (lf 10403094675) (lf 139104127525053) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 11275378728) (lf 15906349229) (lf 15906349229)) (lf 125907840344261) (lf 16980353229)) (node (node (lf 50031738740763) (lf 3326223) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464596172608782356) (lf 196625) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 6241755211) (lf 7181459491)) (node (node (lf 2214830105) (lf 3506487) (lf 2214830105) (lf 2214830105)) (node (lf 34638710399003) (lf 116560312827956) (lf 34638710399003) (lf 34638710399003)) (lf 14295916691) (lf 13355938164705535475754))) (node (node (node (lf 9887797121271134814212) (lf 1974385) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222821) (lf 3342701) (lf 101716705222821) (lf 101716705222821)) (node (lf 860289795624386718) (lf 138554169589866) (lf 860289795624386718) (lf 860289795624386718)) (lf 51133398278171)) (node (node (lf 83417800140907063963435012) (lf 141304358756543) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 15301910628) (lf 12819243183) (lf 12819243183)) (lf 98531217785703672605851654) (lf 14967070927)) (node (node (lf 981871590655615122) (lf 3162395) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1499191) (lf 14630469649) (lf 1499191) (lf 1499191)) (lf 15906611405) (lf 13134568224772871192612)) (node (node (lf 12013838499) (lf 3457347) (lf 12013838499) (lf 12013838499)) (node (lf 105015911276715) (lf 12214648886) (lf 105015911276715) (lf 105015911276715)) (lf 12544200349672429731908) (lf 62129722712165)))) (node (node (node (node (lf 548883) (lf 139104127639781) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 3424597) (lf 125905424130211) (lf 125905424130211)) (node (lf 4094074925) (lf 125357748158536) (lf 4094074925) (lf 4094074925)) (lf 52232641372183)) (node (node (lf 1695889) (lf 1153054011597390000) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 3539321) (lf 102816082649251) (lf 102816082649251)) (lf 6644359235) (lf 120410684874907)) (node (node (lf 84023517438318590189256710) (lf 3219847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961229026328720) (lf 12080021511) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 936859236700815496) (lf 17248805081)) (node (node (lf 14832345237) (lf 3227943) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 13422362648) (lf 1515577) (lf 1515577)) (lf 16040845519) (lf 8121016421))) (node (node (node (lf 565253) (lf 9298226494919463764140) (lf 565253) (lf 565253)) (node (lf 56628540153895) (lf 3490139) (lf 56628540153895) (lf 56628540153895)) (node (lf 1135011022429913260) (lf 119861129461846) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 1777753)) (node (node (lf 1712273) (lf 16711876792) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 3539327) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 14832853205)) (node (node (lf 48930482233367) (lf 3227913) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170899) (lf 835591) (lf 12148170899) (lf 12148170899)) (lf 129206375243971) (lf 1153043565163184288)) (node (node (lf 10805829783) (lf 3195187) (lf 10805829783) (lf 10805829783)) (node (lf 8120639529) (lf 117659019165736) (lf 8120639529) (lf 8120639529)) (lf 5839167571) (lf 8121098281))) (node (node (node (lf 79791760605864921497911300) (lf 140203907735787) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 3457381) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216705591) (lf 128658162139236) (lf 69823216705591) (lf 69823216705591)) (lf 16711885015)) (node (node (lf 14161207443) (lf 139104060407996) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 12214902838) (lf 3288719399) (lf 3288719399)) (lf 8412634141899923931268) (lf 9298154428528259072156)) (node (node (lf 10404369013426366930962) (lf 3178773) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916265447603) (lf 12080021521) (lf 103916265447603) (lf 103916265447603)) (lf 7315497029) (lf 15369789603)) (node (node (lf 1335331) (lf 3440955) (lf 1335331) (lf 1335331)) (node (lf 34638576050203) (lf 12080431156) (lf 34638576050203) (lf 34638576050203)) (lf 14698569923) (lf 131407546245323))) (node (node (node (lf 1286277) (lf 7584194609) (lf 1286277) (lf 1286277)) (node (lf 828759099802173604) (lf 3408241) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1144019320927797406) (lf 139654083887216) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 52232909840411)) (node (node (lf 117110136283283) (lf 1153061708313116862) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 15704563818) (lf 16040452267) (lf 16040452267)) (lf 118211393151171) (lf 17114587351)) (node (node (lf 6241361947) (lf 3293467) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835947558) (lf 835601) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7449747535) (lf 129757741859012)) (node (node (lf 15235080355) (lf 3342661) (lf 15235080355) (lf 15235080355)) (node (lf 7010609527555859234970) (lf 138550679928886) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 12544200349672429617172) (lf 68726792478821)))) (node (node (node (node (lf 1597573) (lf 139104127639725) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 3359063) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107741) (lf 136352864600136) (lf 8389107741) (lf 8389107741)) (lf 12617996333166656798742)) (node (node (lf 1433759) (lf 203416228479026) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 3391869) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 990912328639266970)) (node (node (lf 118209782145171) (lf 3285391) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959857203) (lf 12482723847) (lf 3959857203) (lf 3959857203)) (lf 1663051) (lf 14832836817)) (node (node (lf 2214846491) (lf 3408169) (lf 2214846491) (lf 2214846491)) (node (lf 3825655849) (lf 15301640216) (lf 3825655849) (lf 3825655849)) (lf 12396576851988690042896) (lf 7584145481))) (node (node (node (lf 1613957) (lf 69826572574827) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 3277149) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 131955757547606) (lf 1564735) (lf 1564735)) (lf 66526426882121)) (node (node (lf 3422724115) (lf 68726792364093) (lf 3422724115) (lf 3422724115)) (node (lf 11611234469) (lf 1106053) (lf 11611234469) (lf 11611234469)) (lf 97926090784102505085681668) (lf 121510733455565)) (node (node (lf 84626873552489231146975240) (lf 3260685) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12550824099) (lf 16107044871) (lf 12550824099) (lf 12550824099)) (lf 129207314800843) (lf 6913040483)) (node (node (lf 12819095707) (lf 3424565) (lf 12819095707) (lf 12819095707)) (node (lf 136901614297269) (lf 128654135607336) (lf 136901614297269) (lf 136901614297269)) (lf 6107619411) (lf 1925227))) (node (node (node (lf 368657) (lf 140203907735727) (lf 368657) (lf 368657)) (node (lf 3288670245) (lf 3228009) (lf 3288670245) (lf 3288670245)) (node (lf 69823216672799) (lf 139653278580836) (lf 69823216672799) (lf 69823216672799)) (lf 136903762026697)) (node (node (lf 1220629) (lf 210015244632158) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 13422862408) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 52232909938719)) (node (node (lf 102814874558611) (lf 3211543) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 12482723857) (lf 103916265447573) (lf 103916265447573)) (lf 13758980293) (lf 1876069)) (node (node (lf 6644080675) (lf 3350935) (lf 6644080675) (lf 6644080675)) (node (lf 11584834534455803985946) (lf 138550545711156) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 51133264076883) (lf 131407411765419))) (node (node (node (lf 1679517) (lf 141303419363565) (lf 1679517) (lf 1679517)) (node (lf 828759099802157192) (lf 3391859) (lf 828759099802157192) (lf 828759099802157192)) (lf 4094042145) (lf 12765570287955624935450)) (node (node (lf 954862087049461892) (lf 17249067261) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8781505959783715651750) (lf 16644087928) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 963883583311200390) (lf 122610245099727)) (node (node (lf 4093878293) (lf 3522847) (lf 4093878293) (lf 4093878293)) (node (lf 11437260579116744491030) (lf 16107044881) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449731143) (lf 129757741613220)) (node (node (lf 1351717) (lf 3539273) (lf 1351717) (lf 1351717)) (node (lf 846779546229620890) (lf 117660227125306) (lf 846779546229620890) (lf 846779546229620890)) (lf 117112149942421) (lf 68726792478765)))) (node (node (node (node (lf 1335443) (lf 139104396091597) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 3490135) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 103916399665325) (lf 119860995244116) (lf 103916399665325) (lf 103916399665325)) (lf 122610110881943)) (node (node (lf 1187857) (lf 15168323762) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 3506557) (lf 1417261) (lf 1417261)) (lf 14161600707) (lf 68725718605909)) (node (node (lf 963870385950048390) (lf 3350935) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3691405347) (lf 14227767303) (lf 3691405347) (lf 3691405347)) (lf 58829979607107) (lf 17248788641)) (node (node (lf 2080595991) (lf 3244331) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136281) (lf 16643981336) (lf 66524279136281) (lf 66524279136281)) (lf 132505178595529) (lf 6912811049))) (node (node (node (lf 319495) (lf 69826438324327) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 3277151) (lf 100616656707747) (lf 100616656707747)) (node (lf 8523341883) (lf 125358956118106) (lf 8523341883) (lf 8523341883)) (lf 48933972287513)) (node (node (lf 3422773267) (lf 1711436585126035516) (lf 3422773267) (lf 3422773267)) (node (lf 12685025453) (lf 1187973) (lf 12685025453) (lf 12685025453)) (lf 117111747289283) (lf 139103053766813)) (node (node (lf 84628054252200188107194376) (lf 3211535) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339638579221) (lf 16912449543) (lf 31339638579221) (lf 31339638579221)) (lf 1053962173263995074) (lf 7181492323)) (node (node (lf 14966841503) (lf 3359031) (lf 14966841503) (lf 14966841503)) (node (lf 136351858475188) (lf 139649252048936) (lf 136351858475188) (lf 136351858475188)) (lf 6107586579) (lf 59930565173291))) (node (node (node (lf 630789) (lf 1144046262788374702) (lf 630789) (lf 630789)) (node (lf 101716168335525) (lf 3457387) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200551866543) (lf 16912449638) (lf 140200551866543) (lf 140200551866543)) (lf 52233044189267)) (node (node (lf 29139004497941) (lf 1720444884026638398) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 14362386518) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 69825364418591)) (node (node (lf 120407194820755) (lf 3408153) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571348) (lf 14227767313) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832771277) (lf 7315693637)) (node (node (lf 3422904355) (lf 3522881) (lf 3422904355) (lf 3422904355)) (node (lf 105016045559979) (lf 116560447045686) (lf 105016045559979) (lf 105016045559979)) (lf 51133264076869) (lf 1071986469458493610))) (node (node (node (lf 385041) (lf 141303419347121) (lf 385041) (lf 385041)) (node (lf 58827831861283) (lf 3539315) (lf 58827831861283) (lf 58827831861283)) (lf 1441185969645944864) (lf 122610379350219)) (node (node (lf 47830433718291) (lf 141304224751857) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288703017) (lf 17046741118) (lf 3288703017) (lf 3288703017)) (lf 99135164195684672269221896) (lf 140202699612319)) (node (node (lf 10805813403) (lf 3277089) (lf 10805813403) (lf 10805813403)) (node (lf 105015777091735) (lf 16912449553) (lf 105015777091735) (lf 105015777091735)) (lf 14027448519) (lf 7449927751)) (node (node (lf 55528894308389) (lf 3375437) (lf 55528894308389) (lf 55528894308389)) (node (lf 4094124077) (lf 128655343566906) (lf 4094124077) (lf 4094124077)) (lf 8117540287063797563540) (lf 68726792429645))))) (node (node (node (node (node (lf 548869) (lf 139104396091627) (lf 548869) (lf 548869)) (node (lf 88255274414894044227608580) (lf 3342673) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 68723570860085) (lf 116561655005256) (lf 68723570860085) (lf 68723570860085)) (lf 1761367)) (node (node (lf 9961593105864873607174) (lf 1085498367919390896) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 3449251) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 122610245066955)) (node (node (lf 47832446984211) (lf 3162371) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030849705) (lf 1105944) (lf 132503030849705) (lf 132503030849705)) (lf 119310502109321) (lf 14967087313)) (node (node (lf 12684894365) (lf 3309861) (lf 12684894365) (lf 12684894365)) (node (lf 828762948696850582) (lf 12080021528) (lf 828762948696850582) (lf 828762948696850582)) (lf 16040714443) (lf 56631493189671))) (node (node (node (lf 73733) (lf 9298240007368016167084) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 3359067) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100905971885) (lf 136353669906516) (lf 139100905971885) (lf 139100905971885)) (lf 972895731106496662)) (node (node (lf 1187977) (lf 17181909208) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 3441023) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 68725718556701)) (node (node (lf 48929945346069) (lf 3547567) (lf 48929945346069) (lf 48929945346069)) (node (lf 12282405043) (lf 14630838362) (lf 12282405043) (lf 12282405043)) (lf 120410416455883) (lf 1153043565163249872)) (node (node (lf 6375858207) (lf 3211569) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119913) (lf 102265856147496) (lf 66524279119913) (lf 66524279119913)) (lf 16174948553) (lf 8120999977))) (node (node (node (lf 1630343) (lf 69826438291535) (lf 1630343) (lf 1630343)) (node (lf 819750800968704134) (lf 3375461) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8523341855) (lf 138553095848026) (lf 8523341855) (lf 8523341855)) (lf 119311441764553)) (node (node (lf 14161191059) (lf 140754468831452) (lf 14161191059) (lf 14161191059)) (node (lf 8707709976289488486564) (lf 12080021509) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377215173) (lf 16980353181)) (node (node (lf 50031738707987) (lf 3391763) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363446580124630417428) (lf 1187864) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315497035) (lf 106993846205060452603936802)) (node (node (lf 10625473221738958618640) (lf 3522871) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 33539064487979) (lf 117659824472116) (lf 33539064487979) (lf 33539064487979)) (lf 14698602707) (lf 13355929156955920744490))) (node (node (node (lf 1286289) (lf 62129856946225) (lf 1286289) (lf 1286289)) (node (lf 97318121808009) (lf 3285391) (lf 97318121808009) (lf 97318121808009)) (node (lf 1144019321196298414) (lf 139653681234026) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 51133398212635)) (node (node (lf 83418980732527781374738436) (lf 140754603065566) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 835589) (lf 16040468655) (lf 16040468655)) (lf 113812943986883) (lf 17114587355)) (node (node (lf 1286173) (lf 3195163) (lf 1286173) (lf 1286173)) (node (lf 34638307680279) (lf 14630920282) (lf 34638307680279) (lf 34638307680279)) (lf 8707854109071898132676) (lf 130307497681093)) (node (node (lf 15235063971) (lf 3178821) (lf 15235063971) (lf 15235063971)) (node (lf 105015911276699) (lf 128655075131446) (lf 105015911276699) (lf 105015911276699)) (lf 12544200349672429731860) (lf 68727060930667)))) (node (node (node (node (lf 9518817198302440767492) (lf 130307900350669) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 3473749) (lf 99517413499043) (lf 99517413499043)) (node (lf 4094074909) (lf 13422608456) (lf 4094074909) (lf 4094074909)) (lf 12617996333166656897094)) (node (node (lf 1302663) (lf 811091) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 3187075) (lf 129204361715875) (lf 129204361715875)) (lf 6644392003) (lf 999920078253867210)) (node (node (lf 84023517546408279781031942) (lf 3227907) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080961228892078224) (lf 12080701492) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 972888033719779464) (lf 14967054497)) (node (node (lf 14832607389) (lf 3260711) (lf 14832607389) (lf 14832607389)) (node (lf 3825655861) (lf 14227767320) (lf 3825655861) (lf 3825655861)) (lf 8781650092566125297862) (lf 6913040457))) (node (node (node (lf 1122437) (lf 9298240007367613317292) (lf 1122437) (lf 1122437)) (node (lf 30239724199971) (lf 3539291) (lf 30239724199971) (lf 30239724199971)) (node (lf 1135011022429913244) (lf 125358687682646) (lf 1135011022429913244) (lf 1135011022429913244)) (lf 48934106603593)) (node (node (lf 1204243) (lf 140754200232120) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 57349) (lf 7315234853) (lf 7315234853)) (lf 46734412161093) (lf 14832853197)) (node (node (lf 48932092846103) (lf 3178765) (lf 48932092846103) (lf 48932092846103)) (node (lf 12550856883) (lf 1106022) (lf 12550856883) (lf 12550856883)) (lf 129207314784459) (lf 1153043564894748832)) (node (node (lf 12819112095) (lf 3277107) (lf 12819112095) (lf 12819112095)) (node (lf 8120639513) (lf 119858042454056) (lf 8120639513) (lf 8120639513)) (lf 6107603027) (lf 7583899689))) (node (node (node (lf 756683911430455428) (lf 132507192090831) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663433) (lf 3408231) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216705583) (lf 131956697071716) (lf 69823216705583) (lf 69823216705583)) (lf 136903762043081)) (node (node (lf 12013756563) (lf 1153060608667254972) (lf 12013756563) (lf 12013756563)) (node (lf 4228259887) (lf 12482723845) (lf 4228259887) (lf 4228259887)) (lf 8412670170696942895236) (lf 1826911)) (node (node (lf 87421711769747) (lf 3227925) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973740197) (lf 12080783412) (lf 101716973740197) (lf 101716973740197)) (lf 7315628109) (lf 15772442819)) (node (node (lf 2617548835) (lf 3506491) (lf 2617548835) (lf 2617548835)) (node (lf 32439015923739) (lf 128654940913716) (lf 32439015923739) (lf 32439015923739)) (lf 14698569875) (lf 131407546245291))) (node (node (node (lf 1417349) (lf 62129722499121) (lf 1417349) (lf 1417349)) (node (lf 792726454291169416) (lf 3457393) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 4228358193) (lf 138555109113976) (lf 4228358193) (lf 4228358193)) (lf 50033349713947)) (node (node (lf 117110136348821) (lf 140203706269886) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 16107044869) (lf 12819226791) (lf 12819226791)) (lf 927851487757353094) (lf 14967038111)) (node (node (lf 2214830101) (lf 3490077) (lf 2214830101) (lf 2214830101)) (node (lf 11437260579666835947542) (lf 1187942) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6375989323) (lf 129757741858980)) (node (node (lf 12013887651) (lf 3342663) (lf 12013887651) (lf 12013887651)) (node (lf 855787295844221098) (lf 139650191573046) (lf 855787295844221098) (lf 855787295844221098)) (lf 119311307530437) (lf 59930565189709)))) (node (node (node (node (lf 1204359) (lf 139104396091621) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 3408215) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570810925) (lf 138551887888456) (lf 68723570810925) (lf 68723570810925)) (lf 12617996332616565440534)) (node (node (lf 1695903) (lf 1859795) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 3416479) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14161584323) (lf 999919527894007962)) (node (node (lf 118209782210711) (lf 3293443) (lf 118209782210711) (lf 118209782210711)) (node (lf 3557187619) (lf 12483354682) (lf 3557187619) (lf 3557187619)) (lf 58829979623499) (lf 17248788697)) (node (node (lf 2214846487) (lf 3457321) (lf 2214846487) (lf 2214846487)) (node (lf 3825655833) (lf 835608) (lf 3825655833) (lf 3825655833)) (lf 12396716465226405969936) (lf 7584145449))) (node (node (node (lf 1105927) (lf 69826572574823) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 3342685) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228341815) (lf 136353804124246) (lf 4228341815) (lf 4228341815)) (lf 48934106505241)) (node (node (lf 5570207763) (lf 208915598770268) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 139269) (lf 12684992683) (lf 12684992683)) (lf 97926681079912863791333380) (lf 139103053766869)) (node (node (lf 84628054252200188107210772) (lf 3293453) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12550824083) (lf 16107233392) (lf 12550824083) (lf 12550824083)) (lf 129207314768067) (lf 7181475939)) (node (node (lf 14966579355) (lf 3473717) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297257) (lf 131952670539816) (lf 136901614297257) (lf 136901614297257)) (lf 5839151171) (lf 61030211084363))) (node (node (node (lf 630801) (lf 140203773485263) (lf 630801) (lf 630801)) (node (lf 3288670217) (lf 3359083) (lf 3288670217) (lf 3288670217)) (node (lf 105015911309487) (lf 15704342630) (lf 105015911309487) (lf 105015911309487)) (lf 16711885001)) (node (node (lf 29138736029715) (lf 210015244632126) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468971) (lf 14227767301) (lf 7449468971) (lf 7449468971)) (lf 47833655337027) (lf 69825364451407)) (node (node (lf 120407060603027) (lf 3227927) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 12483436602) (lf 101716973625493) (lf 101716973625493)) (lf 14832738507) (lf 7315693667)) (node (node (lf 2886000675) (lf 3375425) (lf 2886000675) (lf 2886000675)) (node (lf 11584825526706189451290) (lf 139650057355316) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 48933972369429) (lf 129207851638955))) (node (node (node (lf 1679533) (lf 132507192107217) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 3424627) (lf 1400875) (lf 1400875)) (lf 11806195463340117327904) (lf 12765561280206010400794)) (node (node (lf 954862087519248516) (lf 141304358969585) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1450033) (lf 16912449541) (lf 1450033) (lf 1450033)) (lf 1646665) (lf 140202699612375)) (node (node (lf 6241361941) (lf 3178785) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091763) (lf 16107315312) (lf 105015777091763) (lf 105015777091763)) (lf 7449862223) (lf 7449927779)) (node (node (lf 29139809902627) (lf 3162443) (lf 29139809902627) (lf 29139809902627)) (node (lf 855786745484361882) (lf 119859250413626) (lf 855786745484361882) (lf 855786745484361882)) (lf 119311307415701) (lf 68727060930661)))) (node (node (node (node (lf 1597587) (lf 139104396091565) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 3539287) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103916399665309) (lf 125358553464916) (lf 103916399665309) (lf 103916399665309)) (lf 122609976631447)) (node (node (lf 139273) (lf 2039929) (lf 139273) (lf 139273)) (node (lf 3288703019) (lf 3539325) (lf 3288703019) (lf 3288703019)) (lf 15235342531) (lf 51133398294557)) (node (node (lf 963870386419851398) (lf 3416479) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3691405331) (lf 14228185172) (lf 3691405331) (lf 3691405331)) (lf 12175256455500821782594) (lf 17248755921)) (node (node (lf 4228112411) (lf 3260715) (lf 4228112411) (lf 4228112411)) (node (lf 3825639465) (lf 16912449560) (lf 3825639465) (lf 3825639465)) (lf 16174948559) (lf 8121098341))) (node (node (node (lf 581639) (lf 61030076833871) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 3318163) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309039) (lf 14630568026) (lf 4228309039) (lf 4228309039)) (lf 66526426865689)) (node (node (lf 5570256915) (lf 1711436585126035516) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 196613) (lf 15906250925) (lf 15906250925)) (lf 125907840311491) (lf 14832804045)) (node (node (lf 1269787) (lf 3244303) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 16912539772) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398212802) (lf 6913024067)) (node (node (lf 8191210140627843104918) (lf 3408183) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136351858475176) (lf 100067638165556) (lf 136351858475176) (lf 136351858475176)) (lf 14430150867) (lf 59930564976683))) (node (node (node (lf 368669) (lf 1080995317913600174) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 3506539) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866527) (lf 17046683750) (lf 140200551866527) (lf 140200551866527)) (lf 52233044189259)) (node (node (lf 46731190542357) (lf 1720444884026638398) (lf 46731190542357) (lf 46731190542357)) (node (lf 91277957943850287122169894) (lf 14630469637) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630687899719) (lf 12913148743045081579550)) (node (node (lf 120409073901723) (lf 3424537) (lf 120409073901723) (lf 120409073901723)) (node (lf 828761849185206420) (lf 14228267092) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906513101) (lf 7315693605)) (node (node (lf 6644129827) (lf 3547567) (lf 6644129827) (lf 6644129827)) (node (lf 105016045559963) (lf 117659958689846) (lf 105016045559963) (lf 105016045559963)) (lf 51133264076821) (lf 1062978719843958954))) (node (node (node (lf 647185) (lf 132507057660081) (lf 647185) (lf 647185)) (node (lf 10994520702001000833058) (lf 3252619) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1441185969377509408) (lf 122610379350171)) (node (node (lf 30238650343447) (lf 17249050873) (lf 30238650343447) (lf 30238650343447)) (node (lf 7583703085) (lf 1187847) (lf 7583703085) (lf 7583703085)) (lf 110514274869385) (lf 140202699579599)) (node (node (lf 10537361557) (lf 3293473) (lf 10537361557) (lf 10537361557)) (node (lf 105015642841239) (lf 16912621692) (lf 105015642841239) (lf 105015642841239)) (lf 14966989007) (lf 7449927719)) (node (node (lf 55528894341157) (lf 3457359) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094124061) (lf 131953878499386) (lf 4094124061) (lf 4094124061)) (lf 990910679573217428) (lf 68726792429613))))) (node (node (node (node (node (lf 286727) (lf 132507057873101) (lf 286727) (lf 286727)) (node (lf 95119098552483) (lf 3375445) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860077) (lf 117661166649416) (lf 68723570860077) (lf 68723570860077)) (lf 52232775720983)) (node (node (lf 1302673) (lf 9445818464107209818288) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 3473785) (lf 129204227498147) (lf 129204227498147)) (lf 6644342851) (lf 122610245066907)) (node (node (lf 47832447049751) (lf 3187075) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030833321) (lf 11274616839) (lf 132503030833321) (lf 132503030833321)) (lf 972891882211819716) (lf 17248805085)) (node (node (lf 14832378013) (lf 3162407) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552431766) (lf 12214255640) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966972615) (lf 13208364209366475784230))) (node (node (node (lf 172037) (lf 8855504637150434525356) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 3391835) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100905971869) (lf 138552693194836) (lf 139100905971869) (lf 139100905971869)) (lf 999917878962077846)) (node (node (lf 1319057) (lf 17181909176) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 3473791) (lf 4094042157) (lf 4094042157)) (lf 46734143692867) (lf 12839352759550854397980)) (node (node (lf 18143619768329) (lf 3383707) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550840499) (lf 15301640199) (lf 12550840499) (lf 12550840499)) (lf 129206509478091) (lf 999920078052524192)) (node (node (lf 86441664369572614550798358) (lf 3309873) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279119897) (lf 109962437656616) (lf 66524279119897) (lf 66524279119897)) (lf 8855378520966094717072) (lf 6778593321))) (node (node (node (lf 1122313) (lf 69826438291503) (lf 1122313) (lf 1122313)) (node (lf 819750800901554310) (lf 3391845) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 34638576148527) (lf 139652607492186) (lf 34638576148527) (lf 34638576148527)) (lf 136903762043093)) (node (node (lf 10403111059) (lf 140754468831420) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 12080685108) (lf 1433647) (lf 1433647)) (lf 125908377247941) (lf 139103053717709)) (node (node (lf 10404224882845128286226) (lf 3490067) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464594523139899412) (lf 11274616849) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241787981) (lf 15772459235)) (node (node (lf 10805829789) (lf 3359035) (lf 10805829789) (lf 10805829789)) (node (lf 33539064422427) (lf 119858847760436) (lf 33539064422427) (lf 33539064422427)) (lf 14430134467) (lf 13355938164155175485482))) (node (node (node (lf 1417361) (lf 7584210993) (lf 1417361) (lf 1417361)) (node (lf 101716705222793) (lf 3309935) (lf 101716705222793) (lf 101716705222793)) (node (lf 1144019321196298398) (lf 136355548954736) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 52232909905995)) (node (node (lf 99516339626131) (lf 140754603065534) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 1089638) (lf 11745452199) (lf 11745452199)) (lf 118210990497987) (lf 14967070879)) (node (node (lf 2214830107) (lf 3244315) (lf 2214830107) (lf 2214830107)) (node (lf 30239992635415) (lf 15301640209) (lf 30239992635415) (lf 30239992635415)) (lf 1695823) (lf 125909316706469)) (node (node (lf 11476983971) (lf 3195205) (lf 11476983971) (lf 11476983971)) (node (lf 105015911211163) (lf 131953610063926) (lf 105015911211163) (lf 105015911211163)) (lf 12544182333624451366932) (lf 62129722712141)))) (node (node (node (node (lf 1204357) (lf 130307900350637) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 3490133) (lf 125905692565667) (lf 125905692565667)) (node (lf 8389107765) (lf 128656283091016) (lf 8389107765) (lf 8389107765)) (lf 12617996333166656897046)) (node (node (lf 1433735) (lf 811059) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 3219847) (lf 129205167055019) (lf 129205167055019)) (lf 97322144410151951708749891) (lf 999920078253867162)) (node (node (lf 100615985488019) (lf 3252619) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466419) (lf 12214255623) (lf 1466419) (lf 1466419)) (lf 972891882211819656) (lf 17248805073)) (node (node (lf 8117414157133615939732) (lf 3309863) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339772813337) (lf 14362001432) (lf 31339772813337) (lf 31339772813337)) (lf 1712209) (lf 6913040425))) (node (node (node (lf 1220741) (lf 1957999) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 3178845) (lf 56628540137507) (lf 56628540137507)) (node (lf 1135011022429847708) (lf 14362132566) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 66526426882133)) (node (node (lf 1543675923) (lf 140754200232120) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 1105925) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 16980353243)) (node (node (lf 48930482233365) (lf 3195149) (lf 48930482233365) (lf 48930482233365)) (node (lf 12282388643) (lf 15704342535) (lf 12282388643) (lf 12282388643)) (lf 120410416439491) (lf 1153042465383121056)) (node (node (lf 14966595743) (lf 3375413) (lf 14966595743) (lf 14966595743)) (node (lf 66524279021593) (lf 125355600674856) (lf 66524279021593) (lf 66524279021593)) (lf 5704933443) (lf 8120770601))) (node (node (node (lf 900799099506311300) (lf 132507192090799) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288670247) (lf 3424615) (lf 3288670247) (lf 3288670247)) (node (lf 69823216705567) (lf 136354743648356) (lf 69823216705567) (lf 69823216705567)) (lf 14564368585)) (node (node (lf 14161240211) (lf 2089087) (lf 14161240211) (lf 14161240211)) (node (lf 7449485359) (lf 12483338298) (lf 7449485359) (lf 7449485359)) (lf 8412670172895966150788) (lf 52232909938767)) (node (node (lf 102815008792731) (lf 3277077) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996995733) (lf 12214255633) (lf 103915996995733) (lf 103915996995733)) (lf 100344827939109294114947140) (lf 15772442787)) (node (node (lf 2885984291) (lf 3522875) (lf 2885984291) (lf 2885984291)) (node (lf 11584834534455804051498) (lf 131953475846196) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 8043744303020015894674) (lf 130307900137643))) (node (node (node (lf 1679493) (lf 7583965233) (lf 1679493) (lf 1679493)) (node (lf 828755251310133384) (lf 3482023) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4228358177) (lf 139654620758136) (lf 4228358177) (lf 4228358177)) (lf 12765570287955625001034)) (node (node (lf 810733704834072708) (lf 141304359002361) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16040452263) (lf 16107217008) (lf 16040452263) (lf 16040452263)) (lf 963880284776317062) (lf 17114587343)) (node (node (lf 4093911069) (lf 3522845) (lf 4093911069) (lf 4093911069)) (node (lf 11437233557518980268054) (lf 15704342545) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7449731147) (lf 125909249589412)) (node (node (lf 15235113123) (lf 3424585) (lf 15235113123) (lf 15235113123)) (node (lf 855787295844221082) (lf 109963645616186) (lf 855787295844221082) (lf 855787295844221082)) (lf 121510330785989) (lf 59930565189677)))) (node (node (node (node (lf 1335431) (lf 132507057823949) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 3424599) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810909) (lf 139651399532616) (lf 68723570810909) (lf 68723570810909)) (lf 119311441748119)) (node (node (lf 1695919) (lf 1859763) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 3441021) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15235326147) (lf 1810525)) (node (node (lf 819742003734659206) (lf 3318163) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557187603) (lf 13422362631) (lf 3557187603) (lf 3557187603)) (lf 58829174300739) (lf 14832836769)) (node (node (lf 4228128799) (lf 3162411) (lf 4228128799) (lf 4228128799)) (node (lf 8120639543) (lf 15704342552) (lf 8120639543) (lf 8120639543)) (lf 14027448525) (lf 8121016393))) (node (node (node (lf 73735) (lf 69826572574799) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 3162463) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4228341807) (lf 138552827412566) (lf 4228341807) (lf 4228341807)) (lf 66526426882073)) (node (node (lf 1812127763) (lf 208915598770236) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 1187845) (lf 15906218155) (lf 15906218155)) (lf 117111478853827) (lf 121510733455517)) (node (node (lf 84628054252196339615170568) (lf 3326221) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 6863008549520194945170) (lf 16643981319) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 981897982156300482) (lf 6778806339)) (node (node (lf 12819095703) (lf 3506485) (lf 12819095703) (lf 12819095703)) (node (lf 136901614280873) (lf 136350717116456) (lf 136901614280873) (lf 136901614280873)) (lf 5839151123) (lf 61030211084331))) (node (node (node (lf 237573) (lf 140203773485231) (lf 237573) (lf 237573)) (node (lf 89462576903014139050622984) (lf 3391851) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 105015911309471) (lf 16107044966) (lf 105015911309471) (lf 105015911309471)) (lf 1117012018962530504)) (node (node (lf 46730922074131) (lf 210015244501054) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 14228168788) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 69825364451359)) (node (node (lf 120409073885339) (lf 3277079) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 13422362641) (lf 103915996881045) (lf 103915996881045)) (lf 15906480331) (lf 59930162520133)) (node (node (lf 3422871587) (lf 3408193) (lf 3422871587) (lf 3422871587)) (node (lf 11584834533905444192282) (lf 102266795671606) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 51132995625029) (lf 1071986469458690250))) (node (node (node (lf 918828892453732484) (lf 132507192107185) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831877675) (lf 3473779) (lf 58827831877675) (lf 58827831877675)) (lf 1441185969646010416) (lf 12765570287405265141786)) (node (node (lf 1237015) (lf 17249067257) (lf 1237015) (lf 1237015)) (node (lf 3288719401) (lf 16912523388) (lf 3288719401) (lf 3288719401)) (lf 4899528773) (lf 122610245099679)) (node (node (lf 6241624093) (lf 3211553) (lf 6241624093) (lf 6241624093)) (node (lf 101717107957911) (lf 16643981329) (lf 101717107957911) (lf 101717107957911)) (lf 100949364644900102929465414) (lf 6913024071)) (node (node (lf 55528894275619) (lf 3195211) (lf 55528894275619) (lf 55528894275619)) (node (lf 1548349) (lf 125356808634426) (lf 1548349) (lf 1548349)) (lf 121510330671253) (lf 68727060930637)))) (node (node (node (node (lf 1597603) (lf 139104127590605) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 3178841) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139100906021045) (lf 14227914836) (lf 139100906021045) (lf 139100906021045)) (lf 122609976533143)) (node (node (lf 270353) (lf 8120901689) (lf 270353) (lf 270353)) (node (lf 3020251173) (lf 3359103) (lf 3020251173) (lf 3020251173)) (lf 14161633475) (lf 68725718605901)) (node (node (lf 7896026205551422750854) (lf 3449251) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840803) (lf 14362001415) (lf 3959840803) (lf 3959840803)) (lf 12175328513094859710530) (lf 14564335777)) (node (node (lf 6375596059) (lf 3309867) (lf 6375596059) (lf 6375596059)) (node (lf 3825639449) (lf 17046683672) (lf 3825639449) (lf 3825639449)) (lf 14027432137) (lf 7584129097))) (node (node (node (lf 1122439) (lf 61030076833839) (lf 1122439) (lf 1122439)) (node (lf 100617059360931) (lf 3342687) (lf 100617059360931) (lf 100617059360931)) (node (lf 4228309023) (lf 128657491050586) (lf 4228309023) (lf 4228309023)) (lf 66526426767385)) (node (node (lf 82814444134824463330082835) (lf 141304224653533) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 1089560) (lf 12684992677) (lf 12684992677)) (lf 125908377182403) (lf 16980353237)) (node (node (lf 32437673631771) (lf 3260687) (lf 32437673631771) (lf 32437673631771)) (node (lf 93089501971846011145191444) (lf 17046683655) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1679437) (lf 6913024035)) (node (node (lf 1318945) (lf 3424567) (lf 1318945) (lf 1318945)) (node (lf 136351858458792) (lf 102266661453876) (lf 136351858458792) (lf 136351858458792)) (lf 14698586323) (lf 61030076801067))) (node (node (node (lf 630813) (lf 1144046262788145326) (lf 630813) (lf 630813)) (node (lf 101716705222823) (lf 3195245) (lf 101716705222823) (lf 101716705222823)) (node (lf 140200551833775) (lf 131957099724906) (lf 140200551833775) (lf 140200551833775)) (lf 52233044189211)) (node (node (lf 46732801155093) (lf 141304358887647) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 14630821978) (lf 11879702699) (lf 11879702699)) (lf 56630687883331) (lf 12913288357382577569822)) (node (node (lf 120409073868947) (lf 3490073) (lf 120409073868947) (lf 120409073868947)) (node (lf 846776247694688404) (lf 14362001425) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738501) (lf 6778560549)) (node (node (lf 11208532131) (lf 3391811) (lf 11208532131) (lf 11208532131)) (node (lf 103916399648923) (lf 119858981978166) (lf 103916399648923) (lf 103916399648923)) (lf 48933972254741) (lf 1071985919098699946))) (node (node (node (lf 385055) (lf 141303419117745) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 3375481) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1441184869865881632) (lf 121510733439179)) (node (node (lf 47830836387863) (lf 17249050865) (lf 47830836387863) (lf 47830836387863)) (node (lf 7583703081) (lf 1105937) (lf 7583703081) (lf 7583703081)) (lf 119310502125705) (lf 140202699579551)) (node (node (lf 12684861595) (lf 3178789) (lf 12684861595) (lf 12684861595)) (node (lf 105015642742935) (lf 17046683665) (lf 105015642742935) (lf 105015642742935)) (lf 16040730831) (lf 6912794663)) (node (node (lf 88253503491431971867082756) (lf 3490127) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8389107771) (lf 136351925076026) (lf 8389107771) (lf 8389107771)) (lf 972894631594852500) (lf 110016382146554406048989228))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c68a4d439202235441a8aec9917192c1da8aaf00460c946878383047a08ec2348c8b0dda188a698cd43158234c45724d7d8f2a1e6c5768ad111ea35ee32688a49af300a40138311068a0dac65289ae9aef192c6b0c8f71149344656c8237025604a40cd80f700022ab46b0810d12aa243c49e8d1115c935d62de88d70c8635ce36686229ae319242d2872c9adb16f432186eb0c4534466888ad89ad31e645604d11837e1e443cb8aed15a219242d289b915f223e468849b9956a2ab44508a7f124e2a7c46b88d50aea26e26b0cd61112222846a9c02b004e29fc5408927123a2a7c50485e715aa16f432186230d9a1bac6a94d6186d6244e6b689ba87931bf437f8098846f04ac094819b01ee08dc4898101079235826b2c5bf1ac90f265648ac10446015c0018001155a10cc16b82331312242c4b2814707920f0c1c383b515e200a46a88ac51abb35741a04d6181ee066c094812b046e244c0808ac91582088c6b08af1076a343c1c28ac5061e0cb456683f91ad22b926b0c0f7033604a40958237122604045648ac11ac20c3c1118057156a00045568d5107122b141898acd028e348c22c89650ace2be4485893b1142021453f82d91adf249c54f88d49ac304a40958237122604046b04d6d924e29fc4504d6195922b0411180f70052009c6a88d609ad714d434a4d6980ae2ad40148027000600045568349135e249c4e38a13079e0b4411989891316242c4878965127a052468c80849acf235c36686d115ba3596355868e9aab24ec4dcc8470109263649289b8922708dc56082230252066c07b8057000600045568d55159204344a989571aa2242c4898ac512ca26340a3823306260b5c1688d09135e249c4e38d329aab2b6411b8ac1025604a41b48d5515e2350e6a18ae49ac71e4c5684d5b9ab628226aacae50efa1e443cb8aed1aaa2b426b0cac51abf0d146aec9b11ab724746abca81114135560df86490b4a355c39686eb1aa9356669e88a09aaf23e46aac8a11a7e2be26a9c8d715f1354619283b10709353e2f38d4d9246283a6a5ca0f1a9329044db4d47952a28226a2c3b71155350e32588ab114a0edc47e890111ee2b1457a8aed15f2103c41a8cfd11a9350655b8aaf0dd633741fa81bd11da0bac04c4d3f91aa34f653f8d3995422a7a695caaf0046085c1ac889706560ca43b784b900410cfe37a8628846f088c0958129033603dc19f824f046e04045648d2b15e234f42b382231a1e2b1409e8ab700ae2ad40148027004600045568d39159a051c19689650712242c219845912762be404282d911aa2a7c49389af06920fdc2078af511fa339646483f3118e1b142b18ce49a73343c5628d29062626bc4db89271246271c50783f91a720f3a69ecd0f158a348c56683f91a5226c44db891d1246275c5078d3908ed34ee32888a49a7300ac013843308762be447b88e9114a1b943288add15aa16cc2f34d3786620cbc0104d3594fa262a11bc33f044604a40cd80f700ae2ad40008aad15b234ac5788d0b15920434687895312aa255c562890b121e244c4b2893d131a051c1898d09135e249c4e38237010a0b5c699c3f9079d08de6958af100062ab404182371a631e543cd8aed15a234be3268d0c9a5b0d145624d2b8f322b92694cd0f1a122b12693c3cf1a4b249c4e34d23865a0e24690cab7155e115c22a80989a130c4c1e6c029004e0d121e5c4c50a210f1e40588c6867f088c094819b01ee00a401382d11a120f2c1e683c7049e2b941158ac90f322bc46878ac5067e26c448e89d708ed347e32988a49a3b285c5428aa49a371cec4494d198b661b3c270860c9a2f16a42f34d158b5a179a689c5bd0c8a1892688c6eb0e59335666a89b09a1f0c941d983849a1b24044524d0b84562b92684c05900ae000c000814704fa341e4b4899d94ca2672682c313080a0d02681c55f00ed34062d6889299c715546714cff8b7a191c3114cfd86222a7c5528927123e26bc4ea89bf068611e4090836c99f70b2413e4cf9890a150428e84b513ea2a344f24cf78ede1db42b0881900ed33d63b7876d0ac21322674c58919d133ce14887de99e31cd43f587c099df1cd43f58c9b0f8233b65488ceb95422952674c2f10131339e47a88e499cb0adc03b4ce38aae2312670c89907be1a3a66fc28107e1337622e845b0131336e3a5889a99b3214466bc8f111c9335654a8a8099a7041c0828c9694a329bc5284cd181a61792667c5e3199b12943b54ccb87de06ec3474cc982be1a3a663c92114953316080836c998708ac1b54cc19976284a65fc5630fad32f648e89b1068532ee4938a06995300340fe8ca899731ae403b4cb78846328a65ac7d90fbe0b0c2ab80769967215c42a8098996324ec497c063121624ba657c905001932b63a685350fb932ae0068ca980c62414546892c994f29fc652caa11375328e409881100ed328629986f90d19327e22588d4993b1fd464dc40f116d3266272852f0945325e1178231192b00340428909151e24ea649c90b192324ec0424c8f923e2a5a646c49709261f5a645c5c70b920082644c3971141321e1cb8c858f222f8a641c4c51903085c3b74c7f97961e445e74c7d983e1e446114c7b81da01dc5a2839516a131e61cb83a1177931de6398c75989e31643c48c6698e731cc6248791189931ce3c5879d18ad) (ReplayFast.packedGroup 6 0x247c5414db58c562b6401580271b6a2bd46598af91b6e2bc46dc8ad91b6e2bc46da8af50c562b241ca847908fa103c562890115da372e17f8d2c9b6f32cc57c8db515ea2b241ca889d1b6d37263be88d49b8f268c6e2ca8d12c532ce66e8cb29b6b36d447e8af09b6b18ac31e863f15aa2b442de8db49a172b943be88d5153e249c4ea87911a15370e5418a8513b137064528af09b7f18ac55b80230c7a18fc56a8ad10b7a1afc2fc85fd098223244628189058601da6deccdd15e236ee31588a49b7327544eb8927123a2a7c50488d70d9a33fc3118ad50b5217142f4869b15b936de48188631a1627544938a9f11aa1df45724d0b80b2015c55a800108f211f41ff82cb028e258c48389a31a160c026dac8ff0d7e2bb42fc84c50f3a2b82696cd451581337631e8d6d15a90f265648395025203dc0158027004a04ec4ac895b12be249c48e892313762a7c5048a89079210cc69688a115e2337457c88d706d61b344488db699bb10cc1b58ab7155e00ac0138891063233726c8c1bb08d533762f38acd15aa337437e8cfe9a5b10cc4ae891f13b225644938a9f03360d9c6968af508662adc5578057156a0004556847908fa0ffc1658acd028e2594485893b010a159c66e8af910cf235c2ba88d48793257c4918a8912ba247c4ec895b123a28244ac8927153e26ec09e80f70056009c6da886715ea36446dc895d123e27644ad891d13622adc5578029004e36cc1a48ac508f210d4566832711ce23a41fa82eb0791364607b802b004e36446dccaf90882235c1b588a10d9a22445788db78bce33fc56a4d91914232ce47b8af090cf04f44338dad15f211041b5830f06220c646598ac490cf364457c844110ce11f26dac36706d234b457a895d123e276409e84791b670fdc20783ff158a2b346d5c32707dd34b64af89231512257448f89d912b2249c54f8dab11422bc43258d2c9b6302140a4893b1b5f2a3c4b24d2d92b624744d88029004e22a46858ac1076e34b26d6c6eb11d136ae23e88671b222be2433c8d511fe219c5764d9191de22845784d678ca622aa6b1c2171b222b926a0c83515c934a669e88d6992718342b988d2932b20dc46942dd94fe1b4411bc927153e235a094cc9302022b2411b812b025203dc16e847108de2652690c257158132ce56689a1883e0fba4cac4330052009c012899511422bc46cc8ac5069226c44d0891d11ee264c57c825708762b0456683b5065a0e0a4cac4330052009c0128a81150e247449089b1132a0d2412b8d4115890b766598c9302022b2411b812b0252066c09e8029004e359c5788d6315ea0b746d08ac51342103c1a449a1936e248c5078da71a510b7648088f715da2be443282dd158921960148027081e0d244d789b110ca26ca16ec8f715f22404576813d00ae2ad40008aad064a0ecc6cd83f707fe11cc56681471a420fcc4b2856704ea242c49d80851072235416e8aa714de26826cdc8f715f224045768d9b1b4e2b546d4c6511155369e01580271b39366e5038a0914162196493891d123e2a7c4eb8a9711aa11dc43288b69ac706fc014802711fa358c57c8d9b1b4a2b141a28349061e0c4c1fb8acd19cb2adc0118ce49b4b23f46d0c3b3114d358e47e8ab7155e117c23080990dde33644728aed0afe2b9439686551ac5359e6598c9302022b240958129156e2abc6b38af908b2117c2308acd0132368457a83ff11422a04541891d123e2a4c4ec88b708ee1f8417a886b15da23e4428859d110d368e10b876c9b431bbc66c8d8a9b3f131c03b4cb3992603dc09e8129025604045648cb315f2066c02d8057156a00ac0148027155a359c5788d99158a367c57a840f069226bc4d889b3136e249c48e891f12462a7c4eb8a97141e235446b84771172182436c86d1059e179c04286a712722a345174d9f81ee36645628cb315f200a40138d9b06920d141fb83f9061e0fbc5664d9d8b56179a6cdc9b71246283c4d78927153e23f4015802711ae229430486510bce2b526ccc32507660e0a6b3cc93025604a409e802b004e228453f8a81124e247454f8a0911ae182436885e715ba2b542df8d669b2b0ffc45c4cb39b2a32cc5784d299a762b52659c8f7156e2abc47488e70dca1bbc3788add013232cc2d982ef15d22b941c48d230e760c3c5668d291b2f224c4d78aa114e136566ca8ab7155e23a447386ef0de202644298d8b9b162b926cac029004e23e447988a115da2bd45408a83123a247c4d889d91b2a2b34196838307de0fdc1a48477158a0bfc1d88ac09b2b00a41ff8d0508ee2b1417f8d41864a35045604d938de614cc34a4d8f897617e2688c82100ed324e6888d8f192536463c48ae09b1f2b646c68d7715f136360cd805700022ab421d8441028e04344b28a8f12a5324e6888ad915e208dc0958129033603dc6494d8b8f222bb26c4ca811b0f2a545494d83923a2a4c45c4c93886606fc0148027004a11c423788a115022a1c48e8921136226541a48257158a2b046498ac9064a35061d88382992704f402b8ab500022ab42208435087a2be45668147064e35044b28567192534c669c89ae9a232b646888af10252066c02b8001155a34c4564810d12a6242c4b28d83028d361632388aa9b072b946bb8af90052009c3258d81158a0c4c1a289af124e2a7c6a188a49b030ecc4554d7f8056)) (q (ReplayFast.packedGroup 6 0x2b344c9832d07060e241da82231a41247e47e8af5004e009409d895b123a28246598ac5123e3602659c40f1bbd320e2e28db882532b64094864b148b0e2c455412995b2192c09449179122179a094c8a515b2192c6f18917034210cc56c80f7156a0004556843b0882110c5668ac9021a0cb46cc838312aa0e2456283b5121e088c560893d0251245e56c864b1bc62b6402c80f7122e2b545018a07124e2a7c6e84a038056009c6de491795b203dc55785bd19fe18942c389170e0e374a4b2c49109d9245e36685bd005600a457288d7153e249c52288fd12021c1c57a8aed0bf2131457087330fea1d8a02cc12b12ca01622cac41f119511b60af83f4825b205c03b405b91a620bc444405988da2bc407b8ad919ba2be431f8ad10c7a2b542de812d025618ac55b8aaf1a1632cc6df8af500b22b2468986230b0e1b343768ae511ae026454f8799124e2b044ea823d08f235442078ac480b303dc66e8af90c7e18f456a812d025618ac07e8ad10b7a2adc557805b156a2ab4689862300b2134c2c386cd0dc21bb44d189a715ca235c56e8099120e245c54f8aa7058e24e45018927124202144ea89fd108a11e43c8840f0f1616545628ae10aee320c28c874715d1342e56c85bd01ee2adc5578433088210ec5648acd065a344c31183890b0e1bb45728099047a35a2659caf10c7e2b4431e8ad50c56342a4c8c803110911b62368dba825304a40424963908a234a236cd7d15922b64096812b01ee00045568963034204344aa890f127a378c2198d99158a18ac55a8aad088610ec0428acd0ace0cb4691838304460ed4560812988da249c54f812911a6211457241298d9a1b54094862288db00a40138025132226bc12b846d0691258e4b18cb315f1258e6f58ac112c62b926f5c62b1bd30ed44554d7d9b762b64096812b1afa11046f14de7991622e26bec62b0052009c6f38af911e62b9457a8d7d15823514562840f08f237641a44de79bce2b1447e890115ea21945764de795ca0da456089639a86240454f8aed124e0bfc4ea847c86d318ac6a241298b8a2b7202bc12906d2259402b896315e1375e3f088b69af313143b54d2b902e222a1e1c81b1af1015e094836912ca040456480f700ae10cc6cc83c31589322e64789b2878710cc09e839f1bbe0fdc1e18acd065a0fba02bc36902022b240948965033603dc02b838b19162be44538057071623bc47a8aed073e0ea45628ac1064a366422c8ae51a5635126d9cc8f141534ae3c4879315c22b4410b8d2b06ba062421782bb058609cc28287729917066c094836902022b244b28057191636361c588a69917015c1cf83a915822b946a18ac5153e249c5038d45123f19446d38ad480af009c012813b12b22574493891f153e27646458da1158a377c02b8af9027a0fdc6968acd07f236845624d2d865a11641f74057804a009c09d8959124e2a7c4ae891f13b2015c23e4c8b827a11e423e805715f223bc57a8db307fe1164566405780ae2ad40008aad11ae235436c86d1059e36c24b2c101159203dc01480270c5618dc303812d15e2229447e890111ee259457a8aed15f210cc21d8d99159a2b14196840f07060d241da89b11582247417f89d708fd259647e890111ee2bd45768af911ae2a7c49389d508f211f420782ff1a5a2b121b4c12912ca0da44b1c3ad004e00944b1436992ca00040cd8aad06d20d8c0868951120e268c56c812901ee04b466e8af91b1a337457c863f15a218f456a862b00b1259602b819b00022ab41b48363021a254c4858965028e04a407b8af1191610cc1e18d99158a375c1cf8ddf8052009c012813b069237044ad4dd786d22bc46458ad90c56375c45483b51582363457c8d7d15c9375e6458af11b1a378a645caf100ae066c0008aad06d20d8c0868953121625940a38ad9025203dc6eb8ddf0716322c4534de585da0262645cddf07820e7c1d48ac51582322c6f1c8f715f1322e4678c8a9bc332ec54f4ddf804e009409d895b12ba247448f89b113b234245628ddf0c96376a6efc47907fe23f457a4dd780ae066c0008aad06d20d8c0868953121625940a4814712aa243c49e812901ee04b43158af115b2375c6ed8ac51a120fe44d8891d1bbb275c23c4ddb876622a26ebccb31bae2be26eccdc113ad375e6eb8ab5155a26bc4d88927123a2a7c4eb88d511ae11f436a82cf0109375e3158d091b022b126eac95f12462a24450456b8ad6234a6e0ca95136136f62f38d7f0b522b746dcc6e10c4535e640e807692c7228409d8a89079329044af436995b204a40cd80f707920da44b184331b1a2be46598dac92c72b2456c8d7912c636f457c49638c56258c56a863d1b81258e315839500ae00044528af10c7e36fc5688af51b72051c4b18907134601662de8ab7155e016455a8d130c46161c36686ed15ca235c04c8a9f058e249c4ea847d0f221e641804dd389da12442fc4d798c562b646bc863d0c7e2b546858ad099071e2c3cc8ae119062b026e5c4c50edd35e6564839515b232cc57c862b15e235e44808ac51ba22bb454f892713aa372c23e4dd19a862b926e7c83b0f0d373626085f89b730c641ff836b08f236d64dd8aa113a9342e2de86230e0e2b942fc84c50f162b821b4cad9079218ac5648129033603dc1b48db51b822b241ca8cdd1b7e2be46858af49b6f) (ReplayFast.packedGroup 6 0x394e2e681609ca338ec5ba4e4f876e229a726c5ab0bc9392e4188b6c9c931abc4644e478a721a52722c8f1118d390e47888c49c8323ec4454e3f9556276e23c8925924a276a71ec4cf09e6142a71dc78916d938e63298e309c6f36cc45d4d018caa2d6265dc5ad1a02179c65d8a709c6b0c641b64c8f991e2922719c3b3064a0d62718cb590f1a2db2717c5b5120d38b60808e2b886a0db2714c5af0b6232aa713c06515760d641b0832b01e126ee4dd8aa112b1389626e8b6c9c471fac45b4e2195fa2adc04d80d701ba32aa70fc319112513e630884f9026d24265478908996332c40424e1d85560a9423f4e1b86220db270cc83b1361385e06d83429b3b037c6ce4e1587f211e2709c3a106260fe41a0492d925a018a708c6cd0e55383e3af85e69c07380c5bc4e0d881e0e84705c8b91b122282704cdf116f1381e2d580df0bc938165b48e038f162db2700c3a7114137fe21983ec9bfb12942854caf9be22d62483c907195d37ee4938a131bf32db46fbc4dd0c1937d63f588b49be72a6c6a685e49be31e5c5b64def881e22e26f6c0df068537ae2858b589b2717146c94a67810a21244a08a3d14cd378e44d849f1b7619fc4624ddf84ee09ec338866f0282051428d8515195527d621d88d8885b2a344fa442b885a01c42154dd58b7e1a3a6e9c8c9118e1b241e14dd191722a444938a9f193d34ae2d18d2a9b7f032408b4dbd8b8a16f43654dbb99c614da6dcc79518b1366e2b180770d8a20aa6ccc55f0991362e3258c2c9afb19543258c069a47348c6be8ba70f42302a6bec7ad0f3e2eba6bac0a701562d84325872c9ad330b43c48c2e9ac7358c5da8ba70f262ec26b1cd630f5a1e6c62b4d6398221e546064d5f8f362db26a9c06700d202ac415888a9a47348c6264d4395a61e6c5734d418746012409d4d2398221e9c5da4d219a2630343d38bb09a271e343c78ba699731aec65c4a5591762a444938a5514e21f0433388929a1721442cd88889a1322542ff4ce58742228266ec62f1b4d32ce4458ab585ca2202556c23904dd292e3f0876a948f2ba43f58ae0942f351c54049c7857e01da4d8c44111a926ae0018abc92bf351c2f5493b924e284c3064923916a248669c8a90921720d46b748e19096339a12bc44111ad04a668e860c81fb2a1450b40599982183202bcaa11425000e0948af1075a03f40808ac902522bc402c805701ee000c12b8af890cb109c2128ab484af00a40138025114229fc5408a89124e247449189c7136228245238a9312be369c09d8ad5037e238412b8ac5068a0d24684830f111e0fdc2078acd15ea23cc43248e1956e2abc230845908be2b3404c86ef11c223942bf872b0d2e1afc6ca8af491c310cc47988f911c22bd457683ff116e1fd41e987e10fca2b8413a8ae90e8e1f62001c12915e201640148027004a228453f8a811512249c48e8923153e26c4523895f0276000c1a283491a120c3c44783f708de103c56688d515ea219447f8d4115d9000e0018ae484af0c9455b8aaf00460e0c1d88ac1009a1eac3d787a515da2b44570864f0b4a0f2a001c05901fa04a457888a1150224745048da715aa2b140808ac9064a29fc4938a9f14e203fc07b89211276242c4d5800304ae10cc46b86090da2224c56e87310b7e226a12bc32504ad000e5628ac9064a000c00083230f1610ec57088d711aa1b4441d8add15d2280e2df89f18e8e226a07ec0f700b204a45788ad901fa0e9c0148027004a22845408a89123a248c4d8895f06920d1409d846f1122354a4dcc029004e0c446af491f842e243e3a388030ed903f60948af1075a2b6402c80f7004e009448780fd15f2375409d81bf123d243e0948af101fa2be447c8d8a81fb04a457883ad158a03f4564805901ee009c0128001155a2284544892312be04ec0ca810d12aa243c49e892115c915ae2b4856a92430c944dc843304af0e0c1d88d6881fb03dc02c812915e203f412b8a02923f22846b68ad50dd600ac013802515022a1c48e8921141227c4525891e956b206c03b4a37951a28da501c39b15b200ac013802511422a045438a89123a24844918a0913e2257c09d81bf14062be43758d6d123e2b54525c6490bce17ac56885a90d2e18a439584d30b1e13ea501c39b11422a0448e8a0914fe249c54f89bb15b211046a98d7511222b546bf8a0284af04a407e805901ee2bc41cd8ad90056009c4508a7f1502249c48e89bb153e282412b86430c922b5456885e71afe22445018af911f21ea45764a03956a2ab422088d511ae0dac2ba86dd05b2250e51f891b810a246c4a1425795e20e6c4508a81123a282453f8927153e2b6448f8af90882095a48fcd6d14062b5212bca031aea2b52094c0f70252040456482570716016448f88a6932710141e8491f923e0e7c562491f948a36642198ae511ee194457c8ad51a8637846d342578252040456480f700b2095c4528029004e194456a8da1158a369c5068a0f1242248c52589b706920d141fb840f07f20c3c4478af5159a219655b802b0052008c67288c7119206043f0856300ee1d8c4108ae084af2b24014802511fa240447b8af515da2be448f8865158a366468783250766360421982230ca22b546cd8da707ee11cc5048359123a264c12b8d63158121960148027004a103c1a48865136210cc21d8471123a))) (q (q (ReplayFast.packedGroup 6 0x1b2c3968ec31a9222fc03280690d962d945be8de3123a1a5c49e8efd16f139963cb8e64927b16f405580a70e5a240431084d31279293e41788d4927b2dd477f8b55127a37bc76c8b4d16e2262e19389f0927b2dd47648a9115422a7c5ba8afd01362d441968b6d106a235446981a508861b54042893d14fa262c52789f116e1293e41a8a9914de296c54b8a85149e1f9439d8dcf0f8607543ca82329d932a445508a9f08823b2277fc43b1b2a2a445508a9f1d933a0446a4de3923a02ac6a480a700ca01a445f872d0d96378c761cb8111ee23e47614de396ca24740558d49014e019403488bf0e5a1b2c34b8ec91bc53bf61e58cae9ddb3bdc5b64ec987ee2d843688b7d11722a445508a9f11a60f2c5ac8df116f224047414ec396ea3b245bc4e6587962d626f1cb6116ca1b4446785b31a92019403488bf0d962df434b8de3154a2a8c5428a9515062a4c5138671027a3b0c6f78b4d1b022de473a88a1079618cc5ac4de38112021c033806511ae095c219843b16a22d5419683ed07de058c732801b13e20a5245fcde3117e3bb4755437d86fa226a77dc7a916f13b2676483cb815602941e54ef589a61832536ca6f14d93bb66a48ecd91fa229272fc79316b13906249876a9bc7352448e8089011639047768efb16f23bd4766885f00ce019404588ef118e23a472f842907b60f646f187dc9deb02240458ef49ddb02240458eec9df73bec5b64a17942e178a77dce411dd53be6195889a9c83352448e80ab014e382647f872c9bf7205405580a91c8135d62de86209a93247438a8dfb16c235d43248e08941f283c6a483429ddb1d1c42e4e318876235245fc8bf16e937ee7768b791bf638c45b44ef7906a1374779c12911a53bbe08083951cc2110473fce7b06d937ee7768b7900d2019432886cb0caa2d645a28b5d16ca16cc38a862b0112021c34b8eef17021b446fd8b4d1b422d442358101072a39842208a1514362a545208a27138619c41b6813d061e0c6473f4dfb81be39346fd8a069ddf1c5403480651dda2de432886cb123a23a421988e5168a2d74315808901161a5c7778b5508b22d441ca8ef3169a107c46388151deb202c42e45cf8036007c2e74ef38202037c1888e4d06da3bc66528a069ddf2474474862b0112021c34b83c108c63bbc7268a0f148226dc6d08b4d073e0fe418983429ddf037c6d08b4c9ddb1c5403280691dca1b2c739cb6d1ce63bae3c88b749dd30db4669836a9dcf24f40424ee58c9e32ba771c8151c893b864788e73815602a47394edf8f522dd2704ce0916b13b760438b0101d6045a76dc3f707e53b663f288b49daf00740af8e469dab07cc3b74ced99da1f0a769c4bf0ed53b4644c8535195a0fa434a4ecd8116022442e4ecb8fc22212509c273042e2da248ec707123a2de469d8a129d7b16cc7304eb78fc21db26afc6971171354e20288b8923b2474493cea116e924763838eb71d7a284c34b892716a224745bc88a5114e194c1da8b591abe2d2248ecb7d015602a4765884b16da222c6a987e1116a2a4c48e8a811d9a3b3e3cb8b589d9b02ac05284c50a2218ac73a88a09d8f116447349278d2e284c4938b611d7a3adc05580a91a762de4444884b16fa0e5c05580a9014a222c6a987e1116a2a4c48e8a81114218ac3198ec69b07360c5404ecb815602a44444ebd924e284c04580870d561c02493c7070dd63adc5be8b8114261b3434b8eb316f23af45ba89270c8a3b263d48b58924f3af45ba879d124e2da275ec0ab01523af2493c0ab01523b244938a9f11a620bc4448e829d9302ac05480a5152222d43f0888b16ea1ea4763c3cb16b13b1654e898d06813b0e5a88b810112021c2358257153e249c54888b907ee103c1ff8b4d1b562d52760c39b16893afe49088b89d7b222c44487e1105e3aee45a8eb99242234a75bc6bf14253ad618883409d67191c4524e7d9cf2226a509ca130dd639f23e8c7d107e93ac65a48b4d042e09ca45fc0ab0152222445f88849d5f2054756c86111093aae7508b789d531e745b44ea78f2a2d22752c85f0fad3a8e3c48b689d431e445b64e9f8c9a22aa74ec0df068939f638187071cfa22945bc4e9b8882095c74cc36b1d2f2a9474aca85137d3a4e5528e8d950a293a73ecb5d14261b845b285ad1cfa3a345a64e918f322d22746c6971d1a2d14747c63d01be356e6ad85e49d1b0e9c5a24e8396ea3a0641a8b6c9cfb284c3708b6516ba39f434b8b810d9a3a045a883970d9a3a0c4938a9f04ad3a0e53f8e829d17034c2f44e818b5a3a044938a7f1d132d14743c63d1d0b0eb44504e83914218f45a24e81944a2a7c33888d7027a10cc19288d7087639fe4d08b549cfb284c03480650dc21b2a73dca1b1482270a73cc01b003a1d4273bca15152a29ca71ec5ab09ba12bc660c60d1982178a712c0ab014a022c5808069157638f2509cb5d16c216ac3668697015602943818e6d16f218bc73a88a114fe2a04493891d1426282430685e309a612942848e2516b139d61d68b449ce7222c40a8e049ce31e2c5b44e6f87ee22e2736c7071149016602c8e4c9cd714445ac4e6980ae29fa733c76b16d1399604380651cc7033c0b14e618202183a72bce570685397e0448087083e376c2314e5d905e221272dc6e50e5539662d585e29caf015c4d74e318caa38c272ac83311a5) (ReplayFast.packedGroup 6 0x169e05585a681df00bc07740f3805e03ca078c02f01e10c260548308861b02a418641c9814e0722026c03f0099013e01f804e99f70a7467d4ce9808a33a208bc041022d04660208118823b010408e411b8082046a122c0430489047e020811e899300cc26440f5805e03d2185c0a90615088601882208487010c12142478086091a120c0430481133e01984ce899700cc26544d18066134210fc031043d0876018821c843700c410d4f298aa63ca27f1c20904260a52482c7330e7a1cfc0068201120a2a344bf4fe185620c2a7efc747101a1db268dc075086129ce54a8a731a353f7629987d69fb7162c2be88889fb3220c2bf888a9faf1e4c6024fd5871e331252dca6f14b53f1e7e388a09fa71db426188289fa30d044d9ca8513653f3e3688c1a94af2a5452b4fcd980a1e4c60f4fcb980a1e5c60f4fc989861dca7e3ca9315013f160da83ee9f8716cc60c4fc1900e202403b4fbf85120fb249cc93901093ef615b82949f77154c3b84fb9882e22e27dbc2db05b20daa7dac175068524d60318a3d12693ece3688fb18b6618327d7c89907dd3eb63f288b69f57220c2ae88889f53134c3104fa79caa248476c4909921200324f4ca7d13d13e9616682cb06d53e8e14783ec9f43034c1a149e7951e279a7cfc1e903ce0fb27cec8970e8e1d2c7cdc29507d93e660808b8c95272a5454988b69f2f1f843b94f958b3e1c9a456c64d11593e4e41d88d29f230a441f64f8f89ce18927c6c6cd11a53e2e25c876a9dfb0cd477e4f8989ce18827c3c6f511d93e162e2889a9f071a5c76c4f818f12308a7bfcc230f1230727becc190c6e2e327bdc79718093de62d98c1a9eef16944444f7589861daa7b9c3f507da05fc65a482590161f62096c8190259208e4118075104939f60678e7c9ee320d460f4f6f8632112c1e84f6d80e601c44134f6b8b7e1ad44648dd51ed31a34161817f19c601da233c1b7037633fa232c467012611927b3c4531ecb1b6c46b4f63820218d43084e63865a226c1f683f308ae398a7b0c2eb05293d7e36486c700ed3d7636186c500ed3d6e039807508513d660dd84689eaf0d741ac818901e13d561ff8bfa99eb33d47a9c0330edd3d461c98f4f86323d3621a836a9e9729cc4494f4984161db27a3c8a7076e3d166908c4918161e6c5d74de5808637927a1c85308b6239a7a0c30510a6222279fc02f006617fa79ec46111d13cee32588a49e730aec2144f378dd6239279ac31306222f5a799c5bd0c8e17f2787cf0f16d935f63c68d7c9e631e346034f2f8f1a301224fc68f0d22127c29c4f2d8e661cd462a4e7782fe1a4a70fce1f1cee398249cca8d12713cae3c68c3c9e53124c29c4f279886194c6044f25805e06241e14f23912639dc306486595c621945e44f21805e00cc3004f1f9ce22de278ec085021224fc53289569e370c4c1a04f1988b20e22784c8ef11c90a8678488bf0d560a82764c8f511493a8e34b8d9494132db43c98ec916b10d561aa876e85432df44df8b6d123a02ac053869716ba3a8c396862b0caa2d145ac8f0d16da16ac26e878d16d202ac054888b11121f84401882f16e21cec45382a1152a285430881010f362d441da8b48854328245498a5714e6178c2f288bb0f86224c25684a703b60a847104ea3937e2db430280ab014a2c04045871512022dd478b8b591d46144428784b909e53c5e7868b6c8797194c1e54f158fea12bc789c8b51b66178a505ca8514153c46196889a94932a145244f0f8f1a2da2786c79316e926fe45f86af137d2576542895c9a6f20d446a49bf9a6e26fc5bc864b16c13c1e2208dbe9d831f5434a4e6b85fe11f269bc91d16c226fc5bc88bf0b8a188c07b8d3716a22df405580a70d2e1cb448088f716ea2e042208dbf169a3a0c46a8aa3152a2a4c76c88b51b2a2dc43fa8b5513162da26dfc3111bde0e347854d3796c226fc5bc88bf0d2e1aac3258b5d168a2df469b8d81169934de05580a5081e037c1cf8def152e2a1450589b3068622442f285e90c76129473549ef950a27ba4dfcb611e1239d44df4a83917e2d1431e86ab16b926fe54189bf117e171448e87150c46188408985c516da1e5c3c58b5916d2139c69b4a8396fa3a845ba891d015602a434b8a8311422a7e5408a95152622d43f0888a950702ac0538dbe937f3c1c5c08b7d1d422dd448e80ab014e1a5c5a889bf153e2a0c4508dbf8c561cb2541c0ab01522a045418a95150a2a4c55288b50fc2221c41789b0953f3b045a849bf96a23c1c5c08441137e03dc54f499193222da254fc8bf0b8a247438a8622937f2db45a88f0717022df445f85c5123a0224043869708d60e5c38a8623137e2d441cb8f0d16aa22e41fb8dbe937f2a5c5488a85154226fc54f8dc906e13c366ca83191e172a5c74a836c9e131abc45f49c593ba2712783cea116ea247405580a711f21cb4782c649195d34de55d8b01004234dc66d4e47803a031c7234e6596da1e2c3cb8b6916b219147324f038faa0fd2780c08700ca03340b04d3795762c0469b4eff864a226a6dfc0871602045c6df8efd818e0fba764c0ab014a2c04045850f0a2212dc2794ec39a7a234a71dc337113535265b6883b16e124f671d8b68917f24740558d49014e1cb445f8ec3127a2de2761cb691bc72404728493d9c0a22fe6a4891d0156029c0328069117e)) (q (ReplayFast.packedGroup 6 0x1dc2498e76a13b12bc5e0509b9086235284cc9cf1555425e25285e69dab129476a44018626100284ac799183d424e41a8c9ea12330f4847c789188142362d785b1120d422e36680f719fd422683d89fb210f16ec486508596d62cac65850838f323122840c7af181541fe621907d8f3230f283dc74120f316e44fd507797761e6462e507583e6384a839cbb918da41c63cc8c5aa0df2f44836c799179541ae23b82531e3541a63cd8c12a0cf07cc3b650658ede1dac160821aa0c72054440506185fe11da200c40120bf07e41a0505d901641747af88c4a0bb20843a388c7057e0ad43b887d90fba12fc2c28dba927724ec53f4ddf939628a46ef83cea0b734744695059924a2aaa82bce1f173d415617f839d08ed414e225836ca0a30e341a1504f8e7620ec4fd904d9546234a825c5c1097e128a824cc4b0e763122823cc4b10763122822c44f089a32c2821c8970705410641d8c58a07f0394488894ea07b0c6480f503b97761e3c62e503990762f2a81bc145195540d64a9810896cb2d9400c8015002e28aa819c7a5176140c617f8a94a05f12d400689eaa05b1ccc5e5502b81be2e0a814c31313f5409e80c8146a04b25547735023865e0902810cfe1203f27ec551501d8626224c4c68af6a03712c42f150199b5e324280bc5b30c1d40561d583a117412bde1fc8af6a0270c641b550118afa161c287500f9fee1274312500d886a0ffc23b500b85223dca804cbe50fd62f82803c1b502c5401609680772007131c3b8500185d60bbc0f84fff85223f043ec4ffd9f821f5a7fdc7df155e0a4a7fcc5870b06128a7fbc045008218927fac79317153fce0dc811c9fe3161c2794fe79fce3fbe21d88d69fdb31943f58c529fd720c43e04fe9836a05827f3c25717ad2c965928c5f0fd631327a9c0311ea53f8622588d69e972fe45f1831908960f3a71ec09310bd36d6018802f06b92d063a78b3d8652226a59cc5c1166b1d3444d4b3183720462596c329113607941ac4b2996522e8c1ca8b8296530ea41c98b86964b1f943fa8c4a96432e440808bde963b17fc0c585f896330cac2e1889a962b044c1c14b11892612ec5824b0d9aa622d43fa8bc8961300c40178360960b1f5c557882c954307845504b0183f6341257fc35d06b60afc10e4af786260e740fd834095bf10d41c98476956714d42514aaf8fae0adc3ef4aa18566086a54ac319086a0e4c115836b151f36d423b4a8d8c5a38f2010caef004129f656d8a7c94f72b5c53d4a79959629e253bcaf714ed29d65798a7494e32bec5384a6f95d629ba532cad314c9297e5638a5e94a72afc5294a4395ce290a520cae3148128f65618a3c94632b3c5184a2b95be28aa04ccabb0131289e55d8a26944b2ae4512403f805a00fa01acab10069274e01189d2950b0b7c7f0404d805a0132027c02d009d012e04e80370095026655980988033006404c4017802e026200ac0150131008659a802094fb2c840104a7b963a008253ccb11004129de59e802094eb2ce40104a7196820082537cb310041299658c802094bf2c340104a53960a0082521cb2d004129065948020947b2c240104a31962a0082515cb250041289e5808020944b2bfc010408f811e0082046c08d0041011602280208087010c010403f807e008201ac0350041274e557802081230244010404180820082031c9d300c500364e9800c810b28f40424915947a24524beca3d12f925ae51e896a92672994499491994ca2462488ca651221243653e890c944329f45294a1b94fa28824c1ca7d1305255653e8954929b29f44a6492b94fa24aa4ffca8f14bd27f65478a3093ef2a3c4fb4999951e26624c0ca8f1301251e5468946932f2a344cb4987951a261a4a8ca8d12a126a654289a892932a144a449fb952a3d2a4b6ca9512d902fe54a80be93c72a5451349c9952a27224b9caa112e527765508a24834f27740d3417993ba05e249fc9dd127d273e4ee89ce92c327744b0496f948225ba4a2ca41128925065208940926f290449b49e1948228aa4efca41143515de5378576891f29bc247489394f6224a4d6ca79112526a653a889292e729c4449497194ee224a3a2ca430e8915de4fe857692df27fc2bb454f93f6153a247c9e3091d25b64ef848e929327842474323935a0c8a4a3c9a90645069e4b981a6928b25c40d3417992de05e24a0c96d02f102fe4a280be927f252405f4937928e02fa042c941010924ce49f808480c724dc03149319262018a48cc93300c5003648c800c922b2454006491192220032486c90d001939f63c88b7515de1e645da82170f2e3044262876f112a1d2459a874b004203ac300889706be06343b982c30ac601da679c74f19e533f61c78cfc99a700e46694c978076325a066c0cd1cf9391e2e68e469daf173476b4c7b805e31ea482c0291209219640a88649b9f1cec6e749a1864e26827f2c7ab1b7126e61c889b8821700e4085430181420c020e2c09f0389039601380e4840700a410141ff805207fa102c029040908060148200821b00e408641098072042211ac03b046908ce01d823289c700f427144b5805612d267cc02b19f112ce01584b28b27028c2c9404b804a012a071c02701c53f860548fe092cb01144b24d9980663662279c04509e513be02284ee89e3011427844ed808a13b2266c0330999) (ReplayFast.packedGroup 6 0x37b61cf8deca1470e2c454506ba24e0c4c83590a316762dec634843b07f20e748be50a38d9a0c4c1e088fd21aa428c328864b0caa476c8528c19171e47761fc839d236637648bb51db8d5e23144648f5b058610a40bf81850d221cac2bc85a6a147435447e86cd0782474c1ce90a323b337044eb91b3887646ca8eac8fd0d7e471467f87290182060c07750a3a14a475436b86d508020c4c8ec91db0b5a10ec1fc91b31e3627644eb89d503ea26a44e48d39079e472c46a87bf106a09fc5958b6b2145476e60f843b236620d46b789d4a3b3475c3ca8c2ea3af23f475951d5887646cc4ea890b1879429618986db0db21b445918b6308760fe41ce91b313b2275c4ea89b3139234e478d834308020f448e588d503ea05a46488833214943561898b3315da2dcc1fc8ecd0ca2192c5cc8c23186645dc36890d4a3a71abc39488c5119206141618428a3a3124426551cf8b7e1aac2fe494392861b728dbc39d236d41ae21d83f9073a235c5528aab1366249483551279fca2ed48938bb6a39b1bb437490a6a2fb45f48d951cb889a20e446a4d11903e34428e3c1830e5d47068e391c0a39300bc0198ad70d7e180a8e3c0a70156247439751c58d7e470e2de85fc926f16b418980d9028a24da8e0c0a701561cb28dfc03d007218428dec6af0dc21ca2502c59300c62812874c6770cde05140a086991955100e189840321d146ee4998c9114761b742d6892f095a46e634c85e2a36f10ec8d991b5a0b2235a8d8c7af18213f967f291b0a2fb27644eb89d51366272469c84011e360f448be83cea3670fe483051b1a282319a8d7c0df0bcd46b632786ab0b7e43da8d5c4091171450e1979142a353101c8d3c7f9116d469615688b6a34346845e751a386420f428d0cba10f2a2f2a8cfc22b2025467624985530995466e89f8600a333437c46951978f2631728cac74b041e1db28c9c27f079d46463d68c6a9a13194c2628d090edd24ae4958930a31f13143d68c16a31b16b42f1518b89aa45c28c4c4c5230f16f432285f8a30b02bc0855147a28e07128c1c969133e1d1c3b681f3068e03642ec8149135201fc87dc1dd21f5442618986970cbe3ccc1e880d3221146064d98342a2ff164c438517d90ce23540fa819f05aa3244419912aa243448446a517b9b0e26f28bccc8b1aa545de1d18deca2eb322c1a15173898a17fa8b8c5b50c1945be6e08d72a2db361c6b9516b81fa1852842cae5210945a65d88789175d459e2d5860ca2cb31443c48c5aa2c710ec82ac3f920a9458632990f6a2bf160429c5149a2921a328aec4c522b7200c3b551598ee2455e55087dca2ab038472651538b9a0cc444d5151932e09fa8a7cc610e6a313a6dccc671b722eda8a6c32f22971d3c44d5149836a1a4a8a3c93312f5451628987d6a28708fc1c051418f32315a89fc17d018603ba89ec17d0c0144ee4e489d6a2731eac6195071a0e22ee289bc77d06d544d61fc83d09f6b0c4c7da51338456315a6d8c31306860f441e780d9033e36c2898c80b11953ed62018fb4a25f1eac611512d8a9a24ba895c99904fd44a624c858109d9449e3c88bb0a24b202c3b851238f22307a70bc3130806385a890c8351761447e13a87d8a23b101c45b82a3079d446e227844d1921414e18c9052a23303a40c75117879e0f4c1908148a22b2f043cb8bcaa0db41b45d05113969a005400c801714bd444649088d6a21f066c05b8148a21b36bc0a4510b862610146a988b70a9a349c882816b02ea0f44884c343220f26cc4e551058d4e24645195103802e28f2880c01714e926e64dc8ac89a4f0c4c6934c8f991e22da820d04118c143fe0698f32a1fb191c5c750fb8f7609fa001c027004a000c09b50f9898a1dca87bc4c50bf143d678d840121e707d465550f18b6e02dc30750ef897e17e2876c3a3173d43ae6e2892ca1cf0c4c2028933127225a48738d53116e1a8c352892d1a4f10041518d27135d439e1898a97152226cc69290e707a143a60708346a1cf0c4c855834301b20522872c5b101b21792649c6d9192515ce2b9860c82531b640948962a0570c4c8158342a1b324e486c8c90a1c71cd45e650e181ba04ea86fcbcf106a2f2a86ec8c9118e208465c50db8f362f2a86cc92d0952242286bc7390e6e242286ac39d07f210ec18989af136e37046928d391a9a275c1e883cf11aa235c23c8477033e0b542ba816705f624e4648891b12ea24b46d78a3f038a052436e80df0c6216dc72685490bcd434e0f382929ae726f4551836d11ae03dc6b950d183e6433e40590cd8e8e1db2865c5ab1871432621a8beca18f0f44862c13d0d1d430e1fb813d07a143062d880d91ab512a62d784a90bc540961b68fb7204a042a85fd0b504fd42f626e8ae69a0f0524683827ea1771cd461850b9895e17aa85bc0df157d42d62d790b38e8226a2858c74f050e1f62857c5ab0c1d42b62d589a8a1570c4c20190a981c20d0a853c019002a010a852cdaf133209fc1ea80b10291428e4cc8c90a1431d1c4078770a13f20ec62d5095a12a2ea26d8c2d51b613da646488c51ed21a3a7b5cca3118d39de35a88c9118a0b0c2df8f211ed639dc405881f00ee05fc0c486930c023fa62c18f289cef1ad446488c5058616fc7908f6b1cee062403b8ce30d26030c7f44e77858616fc35a8f210bfa180432985610996)))) (q (q (q (ReplayFast.packedGroup 6 0xed4565833714a60f643188afb0da23bba1bac8fd00260044007837514ca230e32a88a486eb1afc56b8adb11fa003c00980110d5e28ac461925f15c60e2c2d58697061e18b425785e3140e329402b88a50e06294c93786d115f623a42198375198a2b2a461cadb0d7e2b5c2d5800f002600443578a2b0d2e23f41878897006222a431586550e06294c5698f0915c61db4461880b14862c245758a5f0e76428c7034f09861e004c008800f095e3c243688afb07b22b3c85e832514be0e7c1fc922ea4df18ac6fb8ae6a4db1e240104f09951a2b9a1ecc8ef11d23c24178889700da00cc037803108ba0f6404c88c710a221543b78826a4d70b6c65852698fea0082933c02124cb1e2457352639a96178a930c4b1095632aa92fc8971ea5497617f8a3ca4b7004c008800f1b2a28c41938def14bd49663f087f50ee22b8a92bc973152149562c18692a4a70cb421452518366118a927c8990c8e3cfa85ecacb072a2b3c21a88ef11520c3c32586510caa2b6c56b8ad30b5604041b689c313be42f47b1524d83921c340d688e8a387190c8e1524b901e203403b524987ee0d7a923c49b0af613ca922c4df09c23252921c425084e01da681c8c7118a10942138d02938f231c462876d031a271a920c79b182d48fe5038a11194a25841b6846f026948ee2108423247548f621a922506d948ee7af80770ac2231291cce770d6a232446284210846158403b52378c2248d64fd8a14a43f0afc90f51af8b5618c48d7523382ae1a4a918c9a9152e22da917c5ab0c62037c50785e6a45b1694287522b892213ca914c5a50e5d489e62385b3135148964fd89bca4471e3c5dd5221905e220a90fc17f086148763ca8c6aa4371e2463552198c62381a90bc2b707e532f665e89bca42b103c1a1521387de0ad41fa52118f123172907c3ff20613c2e0808f0aa41b0b440ea827ca41736ac1f982e91f79482622083111e16326a903c413038611fa502c36d23d610fc49c4547916e22d420984110a8e2812902c88f0681480e392872f035e0722900c45907d947fe10b880f101a0d641ae818900ed47f639c8315135132a60fb8ca8a3f710543fe88b6a3f31ce418a89faa3ef0ecc1c051f5807a24bc8f651f3880a1a6c8f8c3431a9617928f7c1b1022d47b62b881a5192147ae1b682d706dd13562da84d50c2147a606a83170685367e2fe85ff031a367a7fdc8971ff5479e2609186a3cb005c00c8040a3c71b544b151e1805e00cc30151df8c4a161c4b251db8c7e18d461a51d98daa234a8d9c6d11859460e47f917d902a2312895c5ad0ce140ae47f88c8891740ac2008bb50876122a890d06b079d122e245912115822d1c2028313154a2a8c4d98d871392354c45b91a9079e0f4434d86a30d4a1f843fa87e5123224d45d791831765442e31e80df1c0233541a151098c5e42ba245cb0715822d1c8858bb7091644245519120a0d7073c14f827e89172ea45838ac1168e101418988d7154a2a8c4d980fd1b0e27246a988b723520f3c1e8869702d61fdc3fa9105123224d44988663028a253c4c289a903ba08044868d05068e122c069906b1e66048c09886131755442e5608b47224210141898aa5154626cc6c389c91aa622dc8d483cf07a21fdc3fa816b123224d4882894f130a198c4d481dd04020d041a383a720d542fe41b8ef389b23bca844c1d304013f9631785ab0c1e39a44504401a0563f94844840108760e7485f5109880a0c4c6c389c91aa622dc8d4917d07a21fdc873c16b220942fe8859109217e44ac87389d52365439e6a986a523521a8c49a899f080a22dc3f2869b0626349469c90e7079e472c003827ea17f44ac88590bea2570c4c8ec83cca2171e545b550bfa17e442654e8925236542fe2028d5322161b448be8b1b22122c7a859c0df026d349e06080ee880342245998aed16e610ec69386511732308c1d184009a4f2dcc5768b3321660e74200c4050626349c54b8a911366349469c8d05068610041e783d111aa219c0fa80d9033e0b547738085121a267c85f4d27880a0c4c6a988b70d461a946938935125e298489587ff160226bc6928d39079e0f4446a8867033e0b54648512b862644ac4d990b50686036487a512b93962a9489550b3a1660e8c5cc50b398462dcc5768b33080a0c4c8ed8a97152226cc6928d391a0a0d0c20083cf07a2235443381f501a602c40cf82d51dce021448691cf133e310413f86692165476e6118b7315da10146a9910b0da2442461951d58272258450e51b78f5a3012844d1b72111474e39e89a8a11310141898b3315da2dcc21d88d7154a2a8c6c389c91aa622dc88e83cf07a20e740b5854d126a298449889b3080a0c4c5808d0506861ffc0fa80b10f76243484490b5220945f636b86d5080a0c4c6a991a90cbe1a7c35083d1125e273c6488aab2395439e20283131a4a34e41e891cb10ce067c873512b879e1edc46a51278d2e354a86ac69f0d424112852c9cf153941ae0a2814101c940ae1e0912720d62ee45da88fd214a1b34815864b0caa2eac36891db1759428e6a689aca0571b3447e8b07168e0c4c1e091d308760fe48518bad0daa1b5c3688bab23aa2ea42d6902b135e37046928d3912e6275c1e791cb11aa077423b8c9110660bf4895502b87f240aa852c31308760fe446b8aa513663b343288b831752) (ReplayFast.packedGroup 6 0x39fc2208afb2572401c366924ca5732b2c2208afb001e004c0088435146210cc1a5806d00d600bc315863714fa35b48e291ef08620fba803cacb1cfe110457d800f0026004421a8a31086648fc53a8339200e49369268a771bde362464450078cb2004c008800f15960c441a5806b0dde1bac378900701322b6c1fa85b3051e398457589df1486472639d89ac9cff2b2c0098011001e48fc53a8311071a4aec8e48afb25721bac56d8637020216cc73f51c98ba2004c008800f247e29d4565838d04ae2a9467e8db7081e228453b862b23914aee0098011001e1b3495c8afb0da229f43218f3ea5732b2c0098011001e0ce49268a771b7e03dc0808d6d14f949362e8806d00d61afc8e488f311922394214924d11d21cac22d845d0afe026295bc1170c514ad68038099253b0bac1fa523f95960c441c680130022003c95a8adb02024adc47e929d01be18c491f8e57141e0d0c27c86cd0d2e26dc53283c90caa04d4942c1bf0e5148fe95a8adb256e4a7431880df15960404188838d257248fc94244f98b5618c406f84f8a56f2b2c95a8adb02020c441c680130022003c53b840f256e18ac328865515ae2b4c06f85ab09f348bc1a189af136e015c1e484f8a56f003c008801314ee103c036806b067210c456592b515b60404188838d069600bc95b8697141e29ec8e78dbf086610d42208a3115f60fbc47b900711d1283e06f8631141e381a95bc40f15964ad456d810106220e34019802f0c062b5c06f86311cae0d0c36689af136e32941e4836d026a11040df8afb11ee1ca295ac64b1e7e2b5c95a869701be2b2c188838d256e4ae41a18dc1114a23dc57d84411ae54ae60098011001e0fdc2078a7711fa232295bc64b1e7e2b5c95a80130022003c2e28a2b0d363b3453b52b5801e004400992b114ee103c5658311071a037c959c34313662a5c6f750b98c7642e2958c64b1d994abe09b89bb06dd4ab68ba88b6a5571e9451e52a7a54e28f2954c84112714a9e3cc8ae69bff09d46ff445388a60db40d188d6a54b02c40a351a7882a469a951c791148539a64508e690c21350e2df860093a324644e84b09806600b45848d42a54318bc450529f902a1dca79fc5bd1e7d4a760098011001e29ec32891c8a5371a8c45a451d890a147273fce7f1cc149be93789c2a3e716b48f95299a4e6008294bc4dd1ec54a5637888e8a3e7037c8f952939cde0d7a948c79b15a54a3e3ca8a3ca51b00cc0188772a51725cc53f52898f2229d2943c3a722154a160098011001e1a5c3578a2b250716b42f2416f88fa05bc23b528191e6239293fd27d08f205c40b68e4ca4fb05dc0b98e4ca17f1b6485f527b8dca23a293ac4051f8d49ce3c88ae6a49f493c51e5259806600c492c445188a23edc46a5267851e1f62567c12b157d0d2e0098011001e0d2c53a8897159d3d4e220836a959f3d4c5678ae28eaf361c45a8d4713f61d5c2f14227844e3242927c22b15cd2c262d28510959f1e2c5734a958dde33621ecc85310a202621a5c3d9158e0c9c1a58b09152a493c036806b11f610ba54ac34b002600440078021152a496c5614a9587b22b1c1928acb06962c241938acf07ee2a521a5c3d9158e0d2c0098011001e0edc51e92670c9a350a54ac2ff152a2b9a933c3d9158e0c945658327159e10d41c5834b061e226444b80130022003c7a988a515c623dc47e890115f629dc01083ff0fea2a4c6b9525f8e6e1ce4483525b80da00b4018826f04e60b8418543d98026004400783d914ee23f4927cf3b069542de0098011001e24049334f0986ea00821ecc0130022003c1ec839f14a50f6644b8f5315c60d2c9278ad70026004400783d90c9a22ac52190b7002600440078f09242b1e3c51e4f098696493c56b830f1132004c008800f076a103c1a189b3152e496c34b869b14561b8434791ef19050f6644b8f5315c60d2c9278ad715a612bc1ec89b71a9a48547848ac324be499632588aaa4bf0d2c9278ad71132004c008800f076a294c31d85eb0d2e1a6c51586e10d1e192c8f786229e13225c7a98f0915c548561a5924f216e2b5a1ecc34b249e2b5c85b830f24290d2e18780130022003c56d834b14ee0f6493a8ad724e6297c529925f15c649945778901114a195456984af081e48ba939cabf15b60c945658327159e0f64007801100260d2c53b830f00da01ac080927311ee240457d842f0042112c1ff8b0906da0edc74a8a3d13b249e617f8adea4eb22643288f3ea4e749cc1db88a5002600440078a3d0caa350a939c00f0022004c1a58a77064a2b2c1ec8adb061e225c0188b0911520fdc31586510caa2b5c56985ab24ea2a449398ae31bae1db2939c5ab24e62b9a93bc6a3195549d61928acb02020c9c567830f194a015c1b68e610866112c36688e915f549ce39984dd24e326b4937c9df1ec50f661a5806d00d60e2c1ec8ac7064e10bc5845253948642f63c9802087b30e7c55f43758f12290a1a5c8fd114e23f41ba88c907ee22647908ad715b60c3c0098011001e0e2c1a58a5f217a2b2c1ec86cd157e395e2d5863101be395c7304eef8c623bba1ecc00f002223f41ba88c9069642f419b801307b2338451550bd869601b4035925287b30044007801311fa0dd4464834b11323c8456b8adb24be2b8c1ec8a3d1e131e3c57343d98b560c3c0098011001e)) (q (ReplayFast.packedGroup 6 0xd02165c2cb08ed00b6009800f002200b494c44d58e8e4492016c0130022003c9468815157d008e1a58abb005e004c008800f006213545638db5004618ac55c8a7515ae2bbc0168ae306be0fdc94687e110ca2afe7e38a76805b004c008800f157229d455f8acb004618ac6da88a114fe2a2c65289251e7e11dc17a8e7f14ca492456d9259005a088c9735259802600440078ab9255629d2924c6490045478618e85b113f500b6016803104d93cfe26a8ac7069600bc01892489cff003c008801315721e8c53a4e11815e32aa584c4a719552b5e0098011001e2ae49394abf89aa2b1c1a5802f0062492455f4acf8fc23f1a55fcabf15de2b2c22092b515f52afe0078013002213545638acb086a28c496e8a77157229d4011862b1b6a2afc7e34ac38e8e1dba55fc0130022003c92c4ab98026003c0088a4309aa2b1c1a5802f00620d741db8a3d004619549484ab1837e3842011c00f0022004c26a8ac715962afc18c8a3125ba29dc1a5802f00620d741af83f7004600845589259116d2ac65658acf15f611046da84d5158e2a5c54e8db7124a39fc23b8af305fe0edc561402389aa2b1c1a5802f00620d7c1fb8acb001e00440098abf063228c496e8a771b6a008c45c8a971b6e39fc6868af280471354563834b005e00c41af83f706ba003c008801300462bcc1db8b091479008e0078011002613545638acb157e0c6451892dd14ee1a5c8f08ad70d461a945678afb088236d455c8ab1004639fc5408a7f1516361c69c8925116e235443388d708f211dc1678199055232c2567c00f0022004c26a8ac715962afc18c8a3125ba29dc6da806b1e7e1a5c8f08ad70d362b3c51586e525d60fdc9768a751cfe2a2c49292e525d22bbc95ac8f925694ba655f800f0022004c26a8ac715960c6451892dd14ee3cfc34b91e115ae2b3c34d8a2b25d60fdc6da806b0dca4bb453a8e7f1516249497492e4a5db23dc474872908ba0722972c00f0022004c26a8ac715960c6451892dd14ee22dc3f086e51b6a00cc037803125ca11e457181bf0ee21c9c44a87470d1a15e429c52eb89aa2b1c1a5802f00620d7a972c00f0022004c26a8ac715960c6451892dd14ee36d445b84790fea06fc57788f90e514b761a5802f00624a4e20f835e9e7f36d426a8ac715960d2c01780130022003c018929314f63cfc1af8adb07ee22e454b8e951b6e39fc57992e525ba4b9e52992e182020dc2949c4d5158e0d2c017803125262b3e6da84d5158e2b2c1a5802f002600440078031152e2a745058e951b6e249473f8af325ca0d7c96e83f714a60dc423c80f702022b3c09092e0957f2b2c55f844115f6003c009801125ce23e49748020a4b31f943fa925914de1d1c57152e98026004400792e524e749cc53a52e7957e2b2c22092b515f54b96565844115f623dc95a4abf9b6a2afa927c6311cc136d626a8ac706960e2c6da4abf89aa2b1c1a5802f002600440078031157e3a544e289d9151639fc579835d06be0edc1fb8a3d08ee0bfc5848aee9cff004c008800f1142294c31b92e4957f2b2c0098011001e0db473f89d91b6e493c53a8abf1596004c008800f02024b9674392d1a5a229f2927cacb06d613549278ac6a5c71a6c45c4e7f95960dac26a8ac7069600bc018835f07ee39fa970c00f0026004453e92df190628aa96fc5ad0d36179296ec4d5158e2b2c927c34b005e004c008800f00620d741db924e89ab135455f505f8816417a96dc45b07d94b662058341054b0a9423b493f81b224fa73fce7f08ed4b5e0109289a512290a96ac28f07e94b4e4c18200a5a33cfc53d52cf93ae4b366c38deea59718e445052c985ce1f62963c2f108d54ad6565834b00d6004c008800f086610d447488e714621bbc37886e525694b16147845b07e94b0e34b8728a583103c2208311071a2a94555924d93663a54492834106d6092c8f6523f8d361b448888deea3db103c23b50f386220e3421f810706d942a60fc90f29e4310348544e7f85ea088c0168031049e09b45614dc39142370c23c4e158db213643064ad3871a10d470a45fb9066235226acacb06220e340098011001e48fc53a8e7f0d2e493453b900714f617ec56d8637159639fc34b800f002600441c68311247e29d49268a77200e29ec2fd8adb0202103c55c8ab1004638045408a7f1b82329402b91e906820db48f5836f039a3c842d491e10c22398432791ed15a613544844f218d2e3c822fdc033005e190c2de85faa57f12ac486524d801e004c0088acb071a48fc53a8e7f0d2e49341fb88c911fe4a6295ec8d710ce250a926c31115722ac401780130022008c007910b14f6478479091c30c56193c2d48adb1c022b4c0808a8114fe3704652805723d20d041b691eb06de184426a8e61039a24248f64e7f80260044007923f14ea2b2c1c68e7f15ae037c31e924d145616b46ad524d801e00440098acb071a0c4491f8a751cfe2b5c8038a770d5e18f406f806b1d0e442c8608d5b15020fdc205840d07f216a444685ab0b5e351c6e08a57146229f42f583450dc21a3c346815d0a2607249268a650c9246f447f92bb94864ae63c88020a49b2ae45588023217212b45718931226224344658aeb039e1f843e25007881e442a73fc0130022003c019802f1cfe28ac2df86ab0c0139fe0098011001e48fc53a83391596) (ReplayFast.packedGroup 6 0x16ac4308df71cb628545b28d87267f1a6c45a4e39815602a4044808b110a222c47a88609c4b394471c87531ca202ac052806926862db43c68b590c9a389424e850a9ca34cfc5b48d0d1ca14d1655d8478a687125c267533f914a4cfc4808b74a683057c349533f91562db43a580ab01520294044879316b214443b3879516920ed4123826c927b24f45ba533d892e132a99dc49725114ce632591c0a66f27ec4de8cc4a66b16cc80f8ad6a6672444191532fa65e2db2998c0ab014e1b34393532f8c0a02ac052808b0f2e2d64996c50f24561442995c80d097a1f5c2c484a2a6530c9c192932787fe2f5a992c3b5114d4c8e3f187c0a6432aac492847680d701ac1c2531f8316366498ec01d01e144ee21a831915be44ec1e7531b85221f72951c35d06b206249515319864e0d6498bc41b083a01da98ac3290e960d741ac876d0ede06242b092a3858601da8ffcb6d0e8e1db43b7880323fe315c194832b0f524a8c25c8c0ca6270ccc19a8a78881322d445c87f7081224b22f0c3b70099074625385e106920d0c15681d1062e32aa988c9e115514c362de930ca61f1d2c3b8530d8c8e17e2985c5cd0b9629e2984c563031a01da843c5b9210d435e4f1866f2256235c2b7819d016205a416d89331dce32444b4890d21ae051c983c31f13f54c1698086c51eba0f0c981c421118d409e33b866f033a05ac81353019192231421183c2a5ff328c21388c8a5fb16943278724a5f72d4400b8015003229e297cc8d510ce01b41678c90a5ef478418d890ca5eb018c53187fea5e71d6490252558b7e49546ea4b3181962cc2978cb45002e006400a8a52a5df0c441c6836aa5db22641c08385036e0462923c511248e1432975c18901dd4ba65e08793179d4b5e4188bcca4a7467c1b5836d045604045ca519f985e467c5f940c586ba03147ab517185fa32c2681c48322e1003e0078d02a473003c91c523b801e48ea921c00f2485473600791cca3cb003c8f24d11801e3442925c00f24953dae0078f6aa3ff003c8ff49c7801e271a6cfc00f1b3d3da60078f68a1bb003c86e50a7801e429a802c00f20094176007905c9fff003c7ff500b801e402a047c00f011d3ff60078ffc811b003c0464041801e0102048c00f0121010e00780429fef003c7fb4045801e0112807c00f201d3d7e0078f5e825b003c0964f5d801e3d727b9c00f1ee53f060078fc09eaf003c7ab4dd3801e374a6cdc00f1b350f0e00783c29973003c65c4cf7801e33da03bc00f00ed32d60078cb49947003c6514cb7801e32da72dc0ab014e396a6dac18d03020fc21a7d25314820d3c52192d70ca636d296bd25314864aee520878d14c94a262b084ca869f003c92986bf25ae2264022803f144e17e42b084cb25760f0c651834f25114aee00792d711321afc2fc856124a6132c2fe8045007e0624944c8c90a1e4b5c43c802111fa4a22929c6bf11324aec53a916114ca4b5c40a9252a5774b5c40a92ba9edb1b44469434f858622644138f6d09820d3c30052dd801e226496e52d78d7e231447e92d6869f0d3c07752d7a56a4b5a973c5530a6d4b9615d830aa5bb191c7fb52d182fe0582964c73b13514ad635f92ab91fe2312953c2b305254a7e40e88c6a53306040b14375900a0084405837514814a461ad835f076e0872947c79d14814a3636d844511b549ce47988c4917b103c45e4ca9896212ac654525b83921caa558c6110ae2183a09ac60f156204d292cc1bf0e554926007804300820c3c188831314f23c64518521583ee0c541a25179820204d2035c06b0705449608a838295cf45e4682400f801e2b9a571c8f111cd2b1e0d88118805b1b4472a402390ea1caa009c8fd1185004620581fd0691003e0168ae3002600440078023158e44941da8db4a24b00b457180130022003c90a4fdb81fe3f6a85bc1430872069a7edc6d3215d093609c824d08f905e60e180dd02f1258e36c89629f2f090417792c895f716cc57d4f3f9076235273fc2f5110937fe17a84769b6b1e2c53a4afb8da2183a579c82f0fb12bbe47e88a695d7037c2f38a111416263454b83490eba326a563cac7114e00b485b8ae295b711146584ad78da2235a563c013001e00445634acb91e223a2563ca75005a2b8c3c58a42957316ac30843d98e7a1cfc486434b8d1a162c3eb409990aa1be4476406f86920c54124820080db065c0cc88d6806720d4521403182320e22017c1c90e5900b60198031005e00b494f8aee805b004c00780111486218c016925b251d00b6009800f002200b45798a4300460ed4947406b85da0902017c06f01322bec0078011002629dc0168af3005e297c1a5806d00d600cc018877308621f84401876f19362bac3988a4315322a4441d8a5b1a7238c43e188d51bfe28c204cc023005a2bcc0368ac715de23d445383b51572117c230830901320f647ed8ce6958f218c037402f80460d2c017803107660d72037c06d006601bc01887730ede1d1c4144abf88ee22dc55dcd8713ad00b60098011001e00b49534ab980460d2c00888e711d20f6442981b904820e22016c011001e004c55c8a5f074200b43158a530c7a18dc9684ab980460d2c017803107620d72016c013001e00441a5802f006200b41fb835f14be103c53b9299102a4a32016c03300623e5c01642cb85ae0b2a432c1d7039a))) (q (q (ReplayFast.packedGroup 6 0x249e5a283ad124d093604d8afd156e24b4502831b126a263c49791f519220dc40e0824d0469249e49381d1168a18c44508a7f00ae34e42d58b811982378c0e88b450c6237ec5be88a1150237040a586a30d4a186404d8089010e2adc045892f08223f1c88587fd055a2da45b687991692368c8898e0381be0d22664c4b5121a02cc2f34cc181fe1b6c307492791f2249a2b9c5750ae5324e02b8d39192526fe2e68cc8834f08441af414b937e07442d58b450c6237ec5be809b156e33045ba890111f22de45c083ad1d0e356c5408a7f1516035c06e8d471b0e34e42f188b9116a36542a582af123224bc4b4814b034e378e5b68afd0136258c6488ccd8886211c46a41a781fe1b6c0368445034d33065a28ccd19822e0447b8ccf9d0e2de2660cccf16b207442d58b450c6202ac0528ea116f20a8432a93310a22143c25284d31981333e0438089011626fc5b281d10b562d143188dfb16fa174430c84f50f523c545bc8b6905423c1466788b5152e282c2f18e07094a2d343b782170f5a2d22667c61900d21f843f28b710ed613242e585350d1a3a047c64ccd83a216ac5a286311bf62df430c8a811a8e361c2f188b5094a1f843fa8e66937f2d146fd8b7d137e2e0447c88f716ea2de43ce8e87075a2da45408d87116a1f8466749bf814e196445f80ab03a218140458087119e1c0439386d11bf62df42d58b450c6226fc5b48ccd16f219544808b591e2a2dd2666cafd01362adc74383ad1c0526fe6fd8b7d168a074431880a70cb222fc05586050116021c46787010e4e1b442d58619137e2de44818e8715023c346a38b710bc6200c66649bf83a216ac5a286310caa24045ac8eed16e907465a28dfb16fa186405580a7014a0224043808b00d22d844df81d116f2192c99c872711ee240436686e117022dd45b2869b1bc62da4780863b16b22db442f8511106a12e446985371546361c76c88b516e21f843eb4f018b5a1a6c7808b4d0c3222ac1d98b5104ae3c165528aa31416361c2f188b5149712945254f018d36037c713cdef1c0b36cc96f4de39bc64ce20e8c1d11c09380e6ad8a8114fe351c69c85e311a612ac86b41d1968a17447828e270c7a26fc5b08dfb16fa2bf405580a7013602240438ab70116074432487270d9a1bac3708b8116ca1a6c2d688a11ab62a0453f80dd1a8e361c4f18d390bc64b8c45a912b0cde234c46b85411f0907465ac8b450ba23c1471380870112022c7018b6124d64cbc5b285c5137e37ec5be81d1169a1864347889b064e3c020e8c63d11422a046e08d871a8e2bf404d8ab7081e245c6f78c9b095a1a940e8532f9bf62df4667c5ad0d3618f430c88a11502351c667526b8c7a37ec5be8afd013602240438ab701161b3437586e117022d9434d85ad1142356c5408a7f01ba351c6c389e31a72178c97188b5225619bc46988d7095a3e16157819d0ade49aa782c3f7168a18f44df8b611bf62df405580a70112021c0458e7511422a046c392e316ca1b8478287269c072d143f08f8507ee380a885c7e11bf63f1c5be4e038c7a37ec5be80a9014a380c7e34f858ba2389c3f08b450c7a2d846fd8b7d0c320224043808b1f8e22841ff840f15022d545a68d87064e22d434d8f8516c93c7e1ff88b69e2f22642e48f1381e20d7a713cb4507160e9c1d78b4d1692085c7134f0f882211da757c8331c6137ee6fd88fd1d5e2de2770c44119893b3e29a868c9ce70bfc23f4dfb9bf639cc5bc4dfba38219545ac8f0f16b237ec78b4eb19bf22d62757c8ff124d3ab642f87d89ce302ac05387270dc24cbc5b0461996da18647384e9186ba03047ab4917874e442c06f89169c4b12742764deb893a13ca680c2a908ed2a0e47988c8923b070423c461996da1d1c30c8b7d1a022de405580a90112022c3c88b751dc23aba30ccd0116f202ac052808b0c321a5c4df860515062db47128b5d1e261d24279891d152e282c72c84a50f2e37aa48ecf130e961d245138619123a22fc034808b0e8e3b5c7518b549ce3340478f4e259a022de45b68ecf0c3226fc302808b16da38945b4874909e602ac05284c50a153896680878b16f132be0af83f28c33186405380ab0e4e2d147898d0116f202a40528e03010e022404588950c3201a478987470e9214e43468b651c4a2d842d98d0116f22db43a58a2700ce0a545b8862b1162225c03288a1195e2a045ae8a731ce2180406180eb22260c4c5aa843107e539c66808b7916da13147674e25810e022404588950c3201a478987470e9214e43468b650c562d147128caf0c862d72712cd0116f202a40528e0387160e9c1d78eb0995f16b434d8d0116f22db444b88a11ab62a0406980df1b0e2d3497183f706be085c74846199a022de46578d0116f2249c7388e25015602a4044808b1c062da430c8eac9e272da4701cd011c053c362d6869b150229fc6c389e31a7222d433787b511a539c66808b790e8e3812712cd0116f238945b68f0d16b239c430cc0ab014a1d243b2850b0a2218647f84f0d9a021e5c5bc4eeb9b2a2d5272dc089010e022c34d86e516c9394634d8ed89c4b34045bc8b6d1dd602ac054888511be222a680ce511c4a340271cc7e51e2538965b68f0d1c4a2da43a38b6d1ca218ac15080ab0152029c0448087011637ec5be8e390fc21944480864b0e562d744448b610d9a) (ReplayFast.packedGroup 6 0x1e845d8440184921002291c74d0a453b962de8f169dc30e547704e578622395a58ac3311629216e02d817d00ed216642c809710b53b7e2d690e89dbb223c97b49178c7a245a654c02919513ad601e924489170ce424545238a464caa758c31323e53aae1d690069d530e349044e57871e395a588c49716213a9e39a93229d4318c47ed4e89873a417a741c895201d3a063a7931a9ceb190c8e24e71865a4802733c2a321f539963a4904a9cbf0b9c8694e5b8eca4cea725c1e1254d38d606391ee9c43016c00b80150032290a703cf1517b12b1e0638ac69bcb016c6f24dfd802e429a6fdc21b0ee137c60f98d49894a1dca667c44b202531ee089806a9703006c1088f5696fb103c5bcc38d1d692dd624a85bd09912db6199889a96c316f444d4b5d81aa0d125acc32d08b20e025aac01b01dd2d461928f571d22006c0354b4d880a4ab25a4c0df071e0d0a5a2c3ff24f12ade6c38c9a9427101445b4a0988824bba4f7c32d13e1274624c8ffa83d307a4123493d83c2087220cc9d1083122fe14887d8867f171419f486f84760e0230cc4351c690b3623c847f059a0c021e5c01b03be3d5a153c31106dd049e1888fd48157007407740a99d7e2352053c2a9055e11fa052c2a70601026e19291f6811717147884087954a03f485740698b92226a033c8051189016e02d8b5d169a019c5ac806916f224041e5893c80d3016c5ae806716b2193c45f80a701561c9c034808b010e39c4732870080d302ac02d8b5d00ce2d6432780a50a222d3447c8b7500b62d740338b59098a3aa2033c06700d22e02033c06716f239d46fd8b7d01522d541ff805b01362adc21d812714122d82093c05b16ba02a45aa806716f239d445f80ab014e190c39386cd168a3fbc31f8d58811305c423c406980ce2de45a688f91dbd019e6fd8b7d01522d541ff8b4d117e016c5ae80ab014e194447b89010e4e2e045ba86cd087618645b0930d0b7a3ccc2528a1316a23f8418c8aa515563a544f7892500ce40345a2836d08f203dc09581270c4a134c43784fa80cf2d44044808700ce022c0348c7b071a444a509c0a916aa2d3447b8b810876029c45f80ab00b62d7432887270d9a24045ba8dfb16fa0ffc6678b451692284c17f91b508ed18660548b55169a23dc5c0843b014e22fc055805b16ba194439386cd12022dd46fd8b7d07fe235c555892516da333c5a482ff0c3211da667c05b16ba2dc63288de896db02a45aa8b4d11ee2e0421d80a7117e02ac02d8b5d0ca21c9c3668dfb16fa235c5528e951366022c04386050e02473c06983ff01122d4418c8b6d20a2444a5b6cb5100ce01a463d8ee1168928263198dc31f8e22845a281c3150229fc5458d871a7224946ca8ad708ee1534154910481532d340548b8111f223dc5b640a9969a37c45bc890116ea02a430cca13168902a602d8b5d1be22de43288b4d12022dd450480a7117e02ac02d8b5d1be22de432887270d9a37ec5be80a909ea0224043808b1e66034c4698aa5136618645a88b711322444a5b8c8bf00b62d7479985bd261a19440458edd12ca189230cc05b16ba16f430c8f109323103c1888342815302a45b88b4d13222e0447c8e4b16e926466a480a9905e333c5a6890116f202ac05487a3132137e62d986d11bed333e5a68b751d062e0447b8efa96db3b7c5bc4b698d421a7c4974b11897e2c425a6c05b16ba47043288ee516f122fe02d8b5d0d5622fa57ec8d7153f06843074a278826249e35288b885431a8c25685e2844f0e5c1b841d185f245c2032c38320460e1a02dcb45044e333c02d8b8100ca47040e885ab168a18c46fd8b7d0156029c15086550e562d643668e5b124e28546fc49278b5618c430c8d471b0e178c45a84a5095e1f84733422780ca02ac05382270d9a1cac1508dfb16fa019402d8b811502361c11386cd0156029c3958697124e2d440e885ab1a8e2d1431885e314fe015c51386110906179406e91c10c0a174404d8ab70cae13d445c88b50a960abc0318e2113d60c6c3abc7570969289e080892716a1089e53f80571502361c02d8b8100ca07442d58b450c6237ec5be80ab014e39845a882270e561a5c493c8e908b23baa113c9e31b0e016c5c08dfb16fa0224043808b0dca396c5b2912b25c604f41fb8d2d1dd5016e03280ab0152029c1138b75124e1cac366805b03a202ac0538065124e1cac36691c10b562d143188aa5141603f46db860f0c1a134c51386551d61289e2d58b450c6218142e880ab014a2de432b88a1024637f42f3492780ca0a841138b751bf62df44938e8916f1249e34b80ab01522a7a113ceab03a201948e085ab168a18c405580a7054219543958b590d9a3bb20a5c1e707e901960e885ab168a18c46fd8b7d0ba21864044808700ca022c0a586a50d361a8c5b2892716f223dc4808b8116ea2db45a8846b1bc62d3411383f707fe2d5419383ef07da057c078835f03c2289c126c5cb1135089e22083950202186457e809b156e09346c388b70fc21fd43fc8b69125e368c5a482ff08ee27644ea8e9501fa324c1b88cc1044d093622083950202256c4de89d7142a2a8c1b884771cc2184455888d505960bf441a824c9bc70e5406f840f062232f47704b6d96da249c5bc890116ea3a9c1da88ab0caa397a509c0a9014a0e2c1d4839f16922d345b687891425)) (q (ReplayFast.packedGroup 6 0x4fe621d85bd2822503ca0d93f91865506e2de93091a1a30d2a0cd11f079d503e2d485bf0b7a503c61b83ff28224c2461a85c30b8229f40e58aa31b0e22e4a0c831906262f746c08bc4a83330ac350869f154627246c38aa516be2c7c56c83d1135244740a28931121a1cf4617541784120d62a0ac8c9118a504e40d9242a82316f498486511869503e2de9309186a23f432885bd2612229461a519f97ba467c5d550d587fe10ec6ca8f1f08f211dc34f86a11a0224bc97c4b69950229fc6c38d3923962da486a883723b1435622791a921aa24e42044b6994fe34e48e58a811b0e46a446b88670dae24e46488b6908115036108876ca8171e44619428d851a005aa04c6bf24e5501e44c820d084a0d7aa02cc3320071e4461745f18be2109421390028be322641af94050be234444655405913203b41af540390ba23b22f7c8950ee2131c2f788cb2803108c2108076a7ff232446284231a21209644a8824a7fb14546585003912a01dc68890029c7b025471e53fb912a33cc3ec8cb70586155c41653f991aa20d461753f788423d7a9fac8f126014c1647f9304a7e71cd471187eb19d94c262de8c2f0b7a170c2e08a7d112a1e5c3cc878b180e2eac6168dcb8416372a533c8d510ce299a680c2af1a010a9615582a4a10734f47185033a066420c5d750338f1640ca02dc05b2611178602d85e0a547016c951531980b64c62982c05b26094c0602d9300a62b016c98a400f80b6003a91cc05b247148ee02d923aa487016c92151cd80b647328f2c05b23c9344602d8d10a497016c9254f6b80b63daa4e3c05b138d367e02d8d9e9ed3016c7b450dd80b6437273bc05b1ced401602d9004a0bb016c82e4fff80b63ffa805c05b20153ff602d8ffc802f016c00b401580b6005200cc05b00313d7e02d8f5e825b016c0964f5d80b63d727b9c05b1ee53f0602d8fc09e4b016c7924dd380b6374a6cdc05b1b350f0e02d83c29973016c65c4cf780b633da026c05b0099013e02d804e99d3016c674407780b601da65ac05b1969328e02d8ca2996f016c65b529987e60fb40d99298a51716ac94592a0a7e320143ed53ef80b61adc3598076827f24c409f8ee6a7db16f41968d6d0dd6190c089811511da18842c491f3277a0bac1fa817f02c54fae1cf91e8a7d323e46d653e78e921d2c53a53e580b6490c46393e385820d7a880c05b00324402744c909125e0c5474453e191ce3bec1c453df912a15842b18600a7bb016c10b8da30ede158495153db8f2231729ecc44118d54f5e220836ca7ab016c3758dad11ca117467486210c4e172408b53d395ae18dc6ac531780b64c5a9e8c2bf031a10ba9e7c2c305820d829e6cabb1e3d4546644843522a14f2e02d8ca30fb1008e4398022a207016c00c9102a79318ac3c888a1278f0eb45ca53c58b0a171434a833f0d1a4f0e0c0926aa7831e445f353bf8182045a9dec45b07da0bac4764fc583763f129ddc05b0d7a1b0403b53b98d661a4a9dbc44111b54ed63d08ba485271f743eb82eb05254ece3c48bf6a7631e645d253af80b6005c00a801914614eb63c88c3ca7570ba414952ff80b64bfc46253a980b620547ba89c6a74f016c26290f70ed61dbc58e8563058201da9d2c581093214da9d1c05b0a5a01dc35881510d1d4e860898388a73f082c800539d866a0ccc52f539b803a04629ccc7290e5619242d3526b836249aa43cc72910f21c9a9cbc18303914e563f28bcca727055c1f9539185121f629c7c78b17914e362748620a7171694393538987fe4b8a9bcd37917914e1e4c3897ea70b118422f9112a707041c734538188220bf423b51519516249453f8ca5150227246c383ff0632365478f91a920260f441e7854d02d61f9449682cb03aa4542952c6750cde067c952537f8dde4df642888e4a6f70c0c44353798f162f2a088c11101194dde0db80d0a6eb4cb49b9c05b04ce01329b8c9fb1ae54dbe5518c9e86e7112c18c8372a6db22d44908256a6d702ec0a353698f3e2f029a4d34917914d9e718936592423c7a9b1c64b0c414d864fd8aa311b94d7e75c8df4a6bb02b44835355a6aa2f2a9adc2bf07d94d660ed827ea6af40e45ea534b8bc64d2c2f45039a0722f329aac78f17414d4e5df93519e3e4d3e4908feea69b34e44ee88d711a619bc16d856f14cd4d2e31880e2a6932f043c68bcaa68f48045e45343977e0c645de533b8aaa14e299cc7a117414cc61c68e2aa65f495c45a532b97fa2fdc3c48bf8a6470e341ce8ba2a63706dc23152f78d2a1a340c08160a5af2ff43fa8bf6a54f037c5a6526b818e0582780c05b11d23c0447252458f1a1e246085209979e2f2c3c98bc0a4032f3c3c48bcaa3e7016c00a91e4a3df3e0460f51c5979e4b5c5e551c1a3823bac62b51c18f1e1e245da51b5a1a645c66248c4d22171e4c60550d3a1a643ee62b90e98f1a3042869c789214f1e7c606505f847a0e02828c1890861412e1da83f503ce0902807c45f201d408e42a88e4a01f215c473500798a23e3462d4ffb85e221727edc6550a0d04d618885ab0202037c318838f198a26f44e18d470792277c2f28697026932f665e8cc49fab1e3460a4f8d8f1231a27c2c05b002e006400a8a769e2f1e3c5dc44cf8a1a143c2ac84ce9e1b30343cf8c569e0306dc6744efb85de37f2776c1150c4537f602d8dfc9dd7) (q (ReplayFast.packedGroup 6 0x53b611e94ed0711569e3708d74ab4b2f843c48be6ab4711045eb55a1880a0f52acfc62501823fdaacec74f051a1f62858c15102b642c403b559b8d1a564c34950b1a1620232accd4b506bd565e21a8beaa6873cd49a1559588962f6aac9c1b5296956465c786331715479600a91e51bfa0e22ac7c43b17ed563621d8c00ab1720ec718558988762feaac3d54d117237d47aa5585ab0a20d44198c54ab0b315c41d8c5eab071b8c2c6558185d20b8c162557f85121f72abec46b2a9306ecaa450bba17630b2abdce350c4d55e661b8bd317d6049c5ce54af8dea52baaa1c3272a8555dea5e82892aeb1f643ee95738a66217aab8c1b723e555be5f287e517cd55b633d87d70b16217a852c3ff214a354aaa2c5cb003a14d4aa2556b8d6201daab4c7931865559e61385ab186d5596194832b1fed557e610955f1851558e5e78ed9179955861899286aabf3cfc60f555d831606341af555b876253e2aaccbf302022e22aabc2f111c955560f8808eaaa72fc4614848b1785554631e862f171d553e6138c3717d62f4c09a8b9ca14b42941e7554d9b2a2fdaa2fc2f128bd552e197833101215516aa28694aa9302540d98f290d29551e18c928aaa8b06040d98160aa874c5c1af554197ce2ed49608bceaa7f4844635553d836602342e6868eaa773cfc71054fb937e53ec3465539802a160c9a0c5cd268138464328e10a9972ffc6308c6d18ce532c5e85537982e1e5c62e5517a96616aca8b553598d654ce5dd879518b954c65fc8ba52a5f1e545fe5471862651c2a96ce350c5152ee5ff8c6f29762edaa95c6330c5e3012a94d5191851549e2a984930991549662d952398da54863c88c68aa3f2fe441a8bfcaa3b2ffc5e8831307a1546e3168ef6aa33305c3168c38aa2f1f946185515864a3a441c2551380062af2a88cc650fca31aaa87cbef2a1b2fe4a85c79b174954266028c1f0f26308a89ac3132269541e5f7950597f2540e3c98bfcaa0330a46018bd5173e31bc1898eaaa9ff025c23154fd90762372a7dcf2909260242a7cc32506b953de32194f2a9eb318c5f58bd3186e316c5ce883b024e3a5c46e54f38c4635d48f9811309d60112a78c3b5115153be5fe8b4d179d53b60638118a13f427c63154eb802a0082784cf09148153a61d0838d17d1539e37c868d29cb172c2e68090a9c7314c60b879f18d553860bf926aa96b030ca5a54df8b96173404754dd964a22daa6dcc53182e1e3462e54d9981e18e461054d780e601d421754d5881e2f2281dd03b18a5534e3c98c68a9a3319ca67cc59299b1e4c60954cb8fca284aa61cb2529863142a64c33305da531e14581f0a98b116c22e8016a987318c3f18c68a983314c3ce8c6aa97f1e3c5d454bd85e20ba43ec54bb88022f42a5cc1bb03661a42a5bc46108be005aa5ac17d02c10a5e038829693270c4c4c954b3984616ac61954b198421cec60f54af8b8a1882a56cbf30b562fc2a55c6f90d21505e1db9416a9533054a548c689e2f314478b8c5aa423484462954a98f26316aa53cc5709ba3042a52cc172947465c63554a1848a07c2824cf2d2091527e42c858c8a0314042ac84c8a93b4c2487b549b82ae06241f95499992e0daaa4bca7b292b4a1c978526da4da2902a49c0770a5a3ff29c9d317272552460db81b107e9523e176846a823f06c4063811e9d9f316c34d8c3c8893172c7674447888e1124648548d912a189431185871c49517600b945ca53f109494f5293864e4a4aa45c5bf24aa3ca434954898d6a16fc86e88c5101634440bf818924aa1a4c7948600a90f39642f185ad18555216049809510b9520e1908972a903226c194832b008951fe3f287c0a8fb225c1ae547b841633d281bc141206d504e4789412a8f3037c5c3547788c21bc44765475836a0cb41fa8fc5056a0a52a39c043071151c62028a1328df42941e84ae390a62b8a9c6c645271951b611e8388a8d7117c230801881df17fc58e80eea8d31c2c38385f8a8cf1bbc940546581be4ab2a31c63d0c722e2a76fc4a71dbd51862078478a8bf0b8c443545d802a0064538545b8b1606ec1788016a1c3070c87054598226172431454579112220415e8308a8ab260c49854539b124b8aa28c5350525513e0c281c894fb006400a801714f951363d58bb0a18b36541e886972189512e026850e861709c413782b90615512619283b120bd511e03b84c70bf108767ab80f100e20872a22cd891b29510e2748626a883116447653a38dce4e8aa1fc84f060a2212a1ec2d503aa1df411a543b86560ca453854398b563c8a954c843255150de7a188e710a247caa1ac63d1c0150ce34d8674a8633ccc98681890ac201da9c3d3870d1d50be2df8dd5270f1a340ab852d00ed384620782cb08ee0d0496c824b046a4e1c100478388821e0c39e8e10a25b103c4ec8a97154a47b423c8c9b1bde0aa497c817122594b0e20789d9152e11e46f781bf258550b62e585cd1485376623b8dd9068150ae1da804ca853191c6ba4fbf88423efa541c6bf1505509e4798daca84b194c6f4542387620c949515421875a0e5c5c3541f875a2e5aa0ed2ed0476010aa09cdd32826506e46388c50d8e490a708c40f071a0c4446a8aa515462aac4d98e951b0e24941b5836d1bde326c96c834310ca05d42a68e10a82322542e085c3098a29f4a07c20b0edd) (ReplayFast.packedGroup 6 0x4c5cb81570d86423ad2b85c09f014211f2881c01522055c2692188caae070fbc1f681572e055c1e3fe9705882222da559c74d15655c0e14480769e1f201c29686ad0ac9022654589251502361c209808911710bee17d8f0e924f105c493493d856624f256dca2715b549f6352927d11715c062b6851cadff23fc46656fd83525bee0bd81c8adf316943248724adef0c444fd56f5a41a1f1ab4fc6ab25f937d652b8d871bea5a7c67856f38226139c0225463a8c62e3431f8c04ade32fbc31c8bf0addf508ca6b95daaddb0eac1d68b82add72fe441d8bfa99ab335470956e9add2086465c9130add30afc40587470422490c2968292adcf35443a495b8adcb38c45f856e39c622efab70c0950dce127ab6fca5b154d5b7640a86af25555b6e35286a312595b6634a8181249555ceab987d8adaf2d7c58f8942ad9f20d45f155758ba629ca9d8d3b117f13e5e7cb96cf047e55d2b6ac7e12da15b4ea168ef914855b464e58aa515e70f3c46a827515e55b2e0d196caad9f079c7cb56cd880a0c4c1e756cb833204e2b64c1c319615b1e2e2968f1dfd5b169c3869111321f3c1f956c391ae234cb1788352c595b0669e96bfab0a2352b5ecaa31b0e52a4b5dcc9b24115926b248c6ead734fbc6ea56b782ae10c2b49cbc10f362e82a73d69329cd1be637c937cad6b214447556b3884232e2b58c5130f8d5abe22b8455002d5ab619983f505e6057400b4caf866a32bab55c595043232e2b54c5cb2d4d29d62e68a74ad4f14d425187d70b125862b52ce81052207c429987d905de217a491c92311a95a36193815f2d1a26fab51d69f0f815a862e5868f0d1a055c2948076ad3f1a5c289868cad3b057c4df92132ad5326664c8090ad37361c7d65101802a4402b4cc89907e94c4e1969312a4cf213c9334fa3a97a3e8aab5c6ad2ad54d6e9ad821aad2f14cc42687d6ad2b0864aa1568fa8b25a3ab49c52f01215a462978018ad1f5a0c314568d8d2a155498b968b9b560fcc1748294ad132dbc5978ae9225a318ab43c2bf08615a162e2869502be0a14140804509d65a02b41c7490e960102b40c5cb0032057434a567f90a623aab3ec40f17a159ee21d90c8acf331bcb048bfeacef22643409212aceb36b438a94aeace74c5c1938f12ace322e42079562acdf2ea41158bdaacdb37bc5e6564daa860c9c159964cacd72ec462e962d24a5565eacb8c00acd301140208626accf2a8cb1a566597de2e9c6068f5117b14dee429937aacc7303431c8c1eacc32404aee565bacb631a2b2fc6e30dce0062b2ec3271135596e60a879f18a159666118c3317ce395c5cc5657acaa301c31d8b8eacab18b43188b8aaca7302c60e863b172558fe469883b2c7d56669689598aca310d45fb55f1abe2234ab27cbc303f62ea2b26d31707d9592e46b963f1caa58bab24c44117d1591e12b8be0ac8b08f417956438b5637dab20c57d0b16221ab1fc25717c90d2e2e59149069656dc00c563d91ea3d0ab1dcbe51862395c5cb54a19e225282b1cc3e90fb93c0e9a08f088d13225c3448f029f230ccc7c84ead811e3ab2b13c3332c4d58de5d8883b176558d6ac288d2ac6711045f25631850a07c2911d22318a5490662e9241177533b63f28ced1f5958be9ec8be6ac5b11045f1562b98ae58a62078facac47226444a9622ac4f0a441fa5625898e550ab11c0170472531ab10c017047e531ab0fc15d0dce1a42a63d4c7002d58766068633185d586e74080912c331f5cadb885eac2f2fdc5d2878f17f14ed69da8bf6abbf577c08c520fa41e31c2b0ac48b1791584e2df959b29163ca4b08c09529693a96adb834b1d49483e6018c5d18d62eec9078becac1f31245d88af7179558365d7920f17c153e619283b329f2226c0f28afeac1710d45f1527b91ee49ea9a7d34f1b2958266ca89211c61581e2768626ac0b20d47184f5184563d42b01c8b907fe37bc5df560187fe103c5df55ff865629d2afec8b9116a3d543f28d9517f957ee82c8e30abf31714370868cabef04048295591812e09028edd59123b618dc60355f588762fbaaf8c8d72be25622af9cdfd23e60e1aaf8c83b2bcd57be2c384ecabdb1734ae255eb97fa122c5e755e9818e01029cad395179d43268648c02abcf10ec5fc55df8372577aaf2cc0318e2544478f55e38fca3c7aaf0d53718dd577e0d88690a197432c61455dd8dce57743484fe19fc2234aaeec1a90e550d2e299834aaaab0a34aaa55db864a0ec41ac55d9948620d401055d79f6a4412858c5c5012a42c437b868eabab14cc371868caaab1f6477d955510bd574e1e7819d029157466178e611729571644c83891bfa571402155cf98222e645f394a71ec555467be8c35184a18c45cd4f7daaa23df2739ce73176157361ea83d105a609fa143c7d3050e1a440a88076ab972f643cb8be2ab930f34562519f97e62f7421a919eab8f2f646fb8be2ab8b226411f8388ab87226480094deab832ffc5db8c5918ce483c5f455bf886a2f9aadec43517b556ee18c8be8ab73030402051efa3de3072adbc7d705d61f72adac391074e2e1a7f0d5b3106a2f9c7f08bfcab672fe47f08be2a4db0054710801724d956c611c81f0ab5f2f845e48391068556b600a8e21002e1e2c52055ab986e309c5e98d9d173942c6049885f2161056e0ad808cab531e2c62d51e5a3ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x612e061817d01e161265dd905317453346187889119a20d6a797cf2f1839611e3c68b8ab08b58545fb50e9a1d2315ac21c0cd2fe54ce699c8bc8afe700742e697f30d2915e60bf8185093e1a442bc872ab083437435c9242b07f0fe467e57b5a146178aaeec8fd0d5e392446292430aae1574aee97b4b07b2fdcc1dc78f174960e647d929f19725052c1bc2ff1bb12a3e54792eea03b1ccc5fe94b3176a40745e756158f1a2fbaa2cc62928b20102911d835276658549115835abd631aa874d0e9189958563c49614b06731a441a8c70b063313441a8c52af635ec45ce547d985230e45078b9e967b1d2c59e53cf843251f49e78770b05f23a447294ff1ff55836b068bf6b05b56144188c64b05716fc35586510bf15e8e00b94ea97030ca45c056a9823a034277cc7470ee25aa410c8211052614ccbd194df1df2023abd1c85f2f4560a6adc8afeb04f1e4c60b4e5380e601d429686ad2f86394ac12c789304547de1928f971a1e47dc0db94bd08d15e4e00a9792a437486c6295823976a2f9cbdb89bd1ea14ece9d98bfcb0433a549295271863249c2c0fc3b33037605c2e685cb30362d42c0ec62d0c6a2e32c0dd2ed3033077c021581787662d0419294f9113601ac3a695b8b02b309c5f88c21183a30a4c0287eb26cd604e3cd8bb2a97f52fc60e5811803a045aacad59517e1603e325980d8b8a320c31091292785602e61c883b18616026607883b182d601e8238c52b00b308441d8c28b0073054c00c79b17715ffe602879b17514aee7108017002a006495d4f698b7e1ad47b457fd91ca5ff447446b9903e1ae446257fda78a3feabe2d5f92f8a4f0e34693c30d295c3618f970caeef0384bbb579993960f4265fd4772b7626a233fc8950cfe32fc582546f86320ffc78f843528dd51dea3b979911d942b68568c34aff720841078770aff3315ca598c5f2db22f3abfbd4b50d295fd67098bccafe7161429c57f198ae5fbe5f38f5117695fb662a8be51ea22ecabf5cc31198a2e5abf4c2172ab538ee00f87491c755f9e47986af25025214bf485cd1c9223a496897e71ff55fa635788f31ed15f9e2c28690afcb0e5c5f254ff812a53fabf1c3ad17095f86898868f2fbf0afcbeec17f00ed5f6e8898e13275d5f663e59272a1d743ac88757d781a6356a683c47708f20b240c98d06a05b40b45e457d5886a4beabe9c5890b0a128c04857d197f22ff45fd97cf8fca3faabe6ce250c515f2e10581f0af932fe4be3c79717dd054692587cb0d620542be2c71519053f7642a8fdcaf8755ac9d1868c82a3054434856d98e765d0a9e2c5892789391e0638e470d2a155434754518a6a1124b6c9450a143085485057c18a263faabdfc4e9295d5e8e3a397a2af7b08440464feb8e763faa557c533155d5a8eb5188b4af7705ec729578991d20bc4bc457b99c6a1a3a96bc8b511720ffc96b5269802a005c9348a40af6f52ccbcb8be6997f14b465f57b580e6158c72957b387160e12bd8cc27186e48645e9579faf3e3162bd7c45d2e320232bc6cbf917c60ffcbc657ad8a4a01dabd5c5550d295ea65f8966f20262f6abd3d113080a4eba6a1cdd51a8606cca5a57a58e8e52f4bd1c7d91c961dc2bd0c8f12f015e7e7a88be8af3b118422f86f922015e6e1ff8d8713923c7c1e787e1223d5e6622f9100af2f0c644fd5437865a50da580c3a516015e56613862f186d50de22c943727c15e4e00b801914815e4617a9736af1f025404b885108c623aabc6c31907a15e2e22f88e6af1311847c257879e3e2fdabc2c45b2016023a6e3c1491b8e0c02bbec01500325df2bc1c2892efd5e0642588e486971d3429a834a9d8322540af8ec1195d5dfe3ec889707e95df6bbd8a768deb1bd44724ab38b962acabbdcd9514615de622e94c50032005453d577781b232a2bbac19503895dce35a85bf1192231420f92430ac2155cbb8d59b1a855dbe552976d9d2a3b8271fce3f1e7d1aee65186bb2ed732dc4644ee9872e10fc7745769a27e522abb3cbbf074e2e22bb2c289195d5d8e17381e7048d4136814904caec3057c048575f8a5a5002baec3a117955b4621d83f906265b42badc5250a5213cabaccc1d2eaf18f45c9575580c628d4354541d8b961734a0e57538722386aba8c29103e158163a781f0aacb31a4b028c009f133e24ab2574f9e26526c1af574d8f1230caba5cf251189520e8469483120d58c61999630ae93137c4b6574786660fcaba2c2e907dd5d0e18989729ca71a347298690ae830a041f6573f8d6a374c03388c507863c940bf948b1a855cf600d80f092bf257c540573b9cf20cd444d5739932e4832b9bc3f9074211dab9acbf306262f12437c32f10dd5cce7f78bbe9c5317ac2f180e11c515c6e404971aae63106c109832706b15cbe4328232ae5b47ec49656978e9e5a5cb95d72b002d514600f874d28a15cae427959cae531d3429a8aaeae4f067c4a157259b2a2fe2b91c1572ad65b140c2872aad3b14b47405377866a5a749bb8014ae434e4c29687dcae3f1d3429a969724ce5a029c9c327272601dab8ec8950cfe55fa787c5a31e1d5c6e20d83070512084c1624d9382be0cd4b4e8d9307ea1bdc1478014a0171d3c199900aae330cd4b4e5717952e44b4b8ac44315b55c4e22b845522014d661e9935907a150be9f7942eae231e945d2570f864e) (ReplayFast.packedGroup 6 0x5fcab6cd5e518ca5b645485865983e30a46118c21300a5fce3f29366af4f5fccbd38ae516562dacc36582fa70a348447b88a7114a19547ea981b876a358ab7dc72b2df61a427eac8f7114a195493d88e505e260bc231874702a21dac3b695271fa94e166908901270a394cc0d9325114e0e2c8ab986b30ca2fe4c37cae516562dac60f986d979631749388b94b0d730645f98ad916be2c7c5e28c3924e22e3ac32d8652a162fbac32d8652ffd455e3a388030ed61db4a939156b0cb16ac1ff98652d265a261898ded135e26cc4b9873b18ca5624b445865970a2e7c189843b2fd9606e9c28e532686618cc0d8bf915ca2cac5b58c1f179631745f183ff086a61545ca5863a68630645f98ad916be2c7c5ee8bc518720ffc21a9855171d5fcebf9982517b62b245a78b0f17ae2fb45de9859970e49c621d9270b04b0e341ca8b84b0372404453838b07724dd4bf9d3432fe62fc46018bbf17ae378c5c457f387fe5e9cbf98ac9169e2c3c5f68bbd30ca2e1abf9c4350b565fb471689bd1b8229cc6f68bccafdb2e145cf8abd16062d0c5cb92c9a59244b2bd3cad516b62c6c6148bc317b656f45c6810124454e16480927b11c2339c76488a70df2214c32a8d7d08c252dc9c2946b2f4e4bc49d78a7d002a29ec9248a6f1bda16ac4d796d91c4135f623183b9036635f444a85cd0b9651ec046578dae4e316a934c74724d15c9e3c98c14adab2f8c7168b94ac1b1d1c401876b0eda549c10c8211052551465398aa2a6eb1d1c401876b0eda549c10a820b0525292e06f839f245e292c5a653598e76495a961ce9513521cecbf6526f842233d2934c21727ba368c67a8899101e5142885d527216356dc7eace4b0fb93e363ca8ba49e5b1d1c77f4e3bae862a421a6cded172d0a5e47a88e9114e339c428885311c2393c122834d112a22642e685cb011a084467b829703e10d360d995490d1e1a542aa85390e92226c1a6876e9afb1a3c34a85550a725fcc71d4d219a4235f43258c5118b634347c64d7d9a42316c6288d7d1f1a314462d8fd51ca7240432a9375115d35f66908c5b18a223dc45286551fa934866be90d31a4217149958f2d15c231246268b67183a0ffc62998312b1e58249b38e310d2e1a9435187e1164a1f943fc8aa3089257547298935139242c4934868f133e0b1c09e9358a1a71714325862326c623dc7804f2d9a42434c6be85c50c96188c9b186051a4219642738f2d18ae307c3fa8f1f152234e46928f3b11ee3174af3910b02262e545218b6b16562b949b392712b0a2d045e5510b98ba579c62b8b6b16565b0cbc691cb10ce5c9a796cd7d0c96348479688f71f0249bc3c48c6b2b7e442c5cc522386320e34c2c510b96e62ccc5769271179e351480ec78f17693cb679d8d7c9e1b19549224d7d9a4235f47868c49189a30b4796865522153cb62d58c4917ee0ffc6908c4d16ce2b8432c8f2d11ee314cc18958f11aa4d9cb048aa515461fdc3fc86a51392246449a8969133e3dbc9378be09edf3a5418c8f6f13520f3c8878e6704620dca796cbf707fe34846268c49115e0e2c7968da1076a488c5c98bc9175e49ec1899177086626cc9614f2d87162fdc5f0960d063259441db8b931792331474a92c29e1b34849958d211e5a3c347968d2124893cb632a8d7d1a423cb45728b2b16d6315c6178b950fea0ffc45b8a97152226cc74a8d391c5a2f8c80e88f718ba579c718958524e22f2c1d98d45303549c61ff831330a940764578ddb076a583a716c319072a38b2796c6551a423cb480e88f724df22ac911c3b50766488a80ecd21115e376c1da878920393cb66908f2d1ad335a46194f2d8e6619546be8d21114a23dc7968d4530493cbe32a88aa9e5b16ac9a189a9152e3c7c3fa8c6b17322f9c6f18bce9afb47bc690c9011e76618c4808d7d076a34845fb8ba50f4e230c5f74d21b0c635f41d983ff076a3cbc6908ae1164e2d9c5c98c2d17922ebc2d5831322ee26bc4b9904911c2314cac798549a43240445298631afa0ed432a8d209afb618c7978d7d17ee52b45eb8bf317f224045c48f2d17de19542d293750e5a49ec67386f9035a214c9d74f2d8c6212bc26e879b1ec62e9450a83b71a8e36745df4d7db0c63cbc1c58d7d18922f8c6178435063216ac7968cc517293cb61ff89bd1d2a361c4fd87311e5a238462e96d5116d35f6c318f2f1afa2f8421a8319071630b42d58f31172618c40808cc5137a270c4fd89df2092184447084dd26ea302a798c65518162e4c26e926f198935f6c318d7d24e23cc448085a526ea1cb493d8ce70df206b44298a7ca4e33cbc399838b1d924dd49389846a6eb24042d2872d0e4a061cab581c9012a024c9ba888b111220244304d7db0c63cbc6be8655308e1ccc1c5986d24e349c421d986ab0db0e2c93d843330d761a49a183b71a2561a62d5873313f626f4662878d17b13cbe68686551e5d49c68658c1718722e7c5f684dd24e1619e2d59852b0cb10ecc2a58639202229a797cf2f183d439e88e90e707a16116c228bf8b0c33f5c611585f863248947a8585d9f1a3142c2dc9a92259616689698579d2a4cc2c2ac39f01be46068c0912cb0a70c644fd89bd1dc161461c68d72b09f16acc0ccfef20522a8abefcfd518a14bb6c25835b06ba535cbef4f57864a17342e592ed30323d5ac26c2e510c1)) (q (ReplayFast.packedGroup 6 0x59ea869c6e121a55fee3a597faae031b9494055c38a825c029cec8952b85476e44e91da8a3b150428e531f8bee4c7a598c3272739187630e8b30a5cf124c973405b8586016ac07c09f014211fac01c795176d5fce5ff97ef8f222ff2a90d52118b5577662e8cb98f16314a2bcc0b12b9903260648cb90af223f435795dd1c9223147ad8ca302fe061445286910e56195429985a6a48b4914605510b8e8e202c3b5910b0ed95f463c48be0af730fe45bc5099887638c484c9134ade741244fd5689912a172c67a566baf6e2a8ab32c8c11f92490aaf2c4a10ea15746ae88be2aa6330645c68e2d17b551f661c8c03173e432c5f68319254f489471651c58c9a188cb7986208af3032447e80c90d5e577472488c505863d6c2bc8428a1bb51f45ea4f99985e49146164cb9819223ec65c86af00cd32e6064983911f61abc72488c51eb60f0c0c2817f0e56167424f437791f6437440a8377118a1d2465c82bf05761dcc280888a9f131e245c94d2186865d0c4d743778d7220544e342979f323062064cd21052e171432590d3114a22ac3118901071603dc06483b3076e0ddc3a3980f1f12226a1bbd20f2b0a54c47188aa51d2a414cc248be70f2a2f8a064c2971a42192c45585c50c4603241bb833782265a0c44d40c9852e1714325862301ee348445289011156434c8e287471136032419b81e30eda203cab597b8a38b0e2c8e28c0118b62f4c638958d173a2facc1f9564a38b4d0c95391c5177e2ff45eb8bfb0fca3aa28e2d5851c6247149b38aa530ae55ba953cc2917aa300c5cf9511254d543ec018c5aaa172fac7a88bb8a8772fe456d950aa83b5c9c63453858aae1daa9bac2172bb538be2db8e2ea62b084498a535d8f2a2ea29acd82718b94bb610b93dd0ede12e4a1d52c9ab561524baa52c38f262f62934c1271d2e23528cfc6551ac532f606f838f1979394e41d8a7315462352529c7951771293e90c8b9e869b30bc619879517550a5e690834d1802316c61b8a4f052e31c472998331c622a9474a917717d60ecc52988aaa2ef38b45ce4e5398b624047298da1218f30540278adb3001293e1a68c5b184e30045e9831307f2293c5ce8ded135e34e4863956518e1431e47b88a514a71954a544a4f869a30045e983f90626309c61b85ab18b634844808a4f264a22945dc8b9d0caa45dc8ab89af18c61cec4b94a4f869a2f4c61b8c2718b634845278e5314a635f69ba915694a72fac1c68c0107f216acb448b9c949f240493d88e511c23b24bc788a705e219546be434d869a293c1d983251b423d5c45592ed0e2a1a3a527cd21069a0a5c5298a4f17f22fc45f994ad18062ff45eb90c724d23e32863c44117fa20d446a8aa31b0e289c52b8aa51d1a2c4c5a98acd2bfa2fec35187e51f5a29cc39d87c308220c7418d8935125a267c483920d09be373a527cd21069a0a5c529919f0e8e49a4907843b218e2f8c62b8bb106322d144eb89d52f3634e452750c79652431a92ec7951745431e21d874707fe4b2486385cd0b964b0c21d83ff1c624d9c5528aab0fc23a54492876d2fde11dc108925ca59310ec447831930462e8c41a82ff264238c2863c43b218e4b0e41788352f3626f4bf750c787fe431a934c3b724d2488632a8d44a33f6194c36935d1fab61b46ce95851c624d9c55287e12ade0c644d492c30e62368a6cecbed18ca579418c935894a70a5c4808e531b42013c56d950f129336840278adb24822ca45298e95233e25245f183192cd52b6e10b83b7262a09cc1378305048d2526594894914a63a54716966514bf1e6c5d14a5388760ffc4ec8a97154a11dc78f88d505ea1f84910494997161e6c5c14297a4f623dc4728da105e23f5414b8462869b34843a98659270a60bcc35834d17122b345a98bf917e22c4ca568c03177e2ff41cf840f12921d1c5258a97154a44b46f791a712c6110c3518ada9497037c3188a0b1366367476a8348929318c45fe8bf917f63eb454b8a991522282c52d8c931b3a1e4c67c97d0869b0ffcc178d21259261ac9c2834d0e8e454c5258bcb179e2f0c5628b0b16962f545c288350b5618c471893672c122a943f087f70ff21a5c3528a0b0ed61db44968449094a297c2f381cb03c2035c48387dd09be1cf4289894894971d1c8a983132db2122c1da941d1156229c44d8715065e112453d8a4b14a55b661898c2914962e7a1a6c3ff30ca61b48e2834d26bb52cc8659517305a4d9a1a6c31330da5b64ac28e31154a2a8c4d98a7306994b269c2982f1a424d0c964935d159a2d4c5fc8b13295a300c5df8bd708825fca9aec3ff0e8e61bc9ae8ad918662d7c58f8bdd178a30e441a8435071a4d9c89687e113661db4bd3c1f316f14d761ff874726861964bd385ab30e62f3c5628b0b16962f545de8835206238c49b3960917422a943f087f70ff21a5c35289a90eda1124496873d0e7e082c9ae8a5ea18f38c4b048aa30d2e27248635873a6861964bd385ab0e8e0ffc5258b9f087661c65c38abd16062d0cbf9c38d225a3a544d4878325dd5e9e1ff8ad516b62c6c6148bc317b656f461188351ba20e3489693670a9a26cc3fc95d6a5934d0cc1797a7159a2d4c5fc8b13295a300c5df8bd717f611041c692c8af4f4e14c17986d2f4e30cc61c980b2fe630c28e2cbcf17aa4714bf98bccb0db317462a8c572b0a) (ReplayFast.packedGroup 6 0x196436686e521ce223c44687310dc60ce4399873b0e222c342b48fef24562a9407e8d7d186e590c60a4d7d9fde2a8c6c38aa5136610146a98f1f0fc21dac3b6952703e658641a38c5f1862303c2ee8ef68ad3439c61c8b3f18d62be45bf8c71182e54a4b218569142a361c5134b0d961a48ac6be958918624134607522bab1e30b4605904d91ae40fe68e9642961b314c6be8c648e231ccc32c86cd0dca439c19c842b111e223439886e30dce195481f904d1fde122c5528aa31366361c4e492d10e221c1c3878b0d24560fe46f68b9ca457101478f87e10ed61db4261922b097207cc10a820b0a1e0d1c03b803f01a605540c74b0d8e7e1cf4399888f06723144ac78b67164e2b846268b0d080a249c88e86a330d54b464d98655067222bc1c583b52cf650e49689863186d4b469688405149661c2a1ccc51080a61f2826cc3918e2314c1fc96d8a07f1cec3998731067227e481f904d0fc2200c9a88c62a09b195448088af0b4a6204445876d002e0ae4131821aa07f1ccc6288b67164e2b849388b929e471e0c7a949f9a8ba314c63285b790066202290c7770dca1b342908c1f185e2fe4c278c5c8a431ddc37286e30dce1b342db8bf3295a4ebc6018bf10cb214840098bef2a060ddc3c68bf68a430b1c5a98acd162630047918bef09ba18b4b2194390252285407e8315062e351c55282a111ae3e4c222891b192227e44848521094e25b2791cc01081e19547918bfd276620d44698aa51546361cb148bfb11562e243a3838b14953c8e32a8c0106722404c4087e1115e326c54b8a91135234e49a195f1076a200cc1e45b78eee1b94366904d11fa1abc46483f70b6e40fc0098f232fc30c4c61c8c33106a27d455289b31bda2e3a81fcc29184610ec41a88dd154a2aac74a892522c62ea499295308b6f23f435788c9067223141618429030a05941fb831306ee20142db903f2fc2301c3c68c2cafc316ac4d689fb13be2a8cb218c17301227d2a53c5ab135a27ec4ef8aa32c8661fa81fc655245116de1898c1915aa2c6c6148c1d300a1e3c21d8ba911ba4c945528bdb13663a544d4838d198a16d42db903ea09b1ddc37286cd2fc13c8e2d58f230c5a54a48268c109e470c4c2d58f2309ba529c8268c16afc30c4c32c90e72fc22d7c61c8ad9163e30dc9a7843b07f21a8c3528fef154a2a8c4d989a91b0e27242d885af0bb244741e783471262073c48657e18b560c4cbf0840512e626bcc0c98839bda2e7ac40c90119671694659587f9fde305ac3ecded172561ee1828882a1cf0c4c5ad8ad51852309c1fc934f08764d447f7854d1546361c4e490e6a5a32e745f583f91cad033634980cd25a1615600a801930a961e647a885311cd61de00a8019002e2992c3ac80b0e8e271ac39c38d30df0e7c5c35855802e29ea81fc38d16f20d0c0fb903eb0932f643c68be0afc330dcc278c7095ef0fe41898ded15ee2e0a1bbc8fb06ee2292bd2c2a70f0a1842887cb9b1be3037c8d78df1068d37ce15f877294eb296c4b847778192316419c87770d5e6154399873b189e3184b6e880b219e44c422492731eb652ecbf0820b14e928e65518e308eef0324c2a8c6d2aa21dda485c6b124951dde0648c590e763184399873117fe30d461285ab166e2ddc57886592f4a319c2b480e10d4a37cc51345698e7e1cf439d87330b56242c3fc82fd23522a5c54c8a9101fa29b469287770c2218342b48a3921e320d49b345698aea15a44384a3983461b7c51c8a3f1b5e246c88784372269242e1fc831330921a8cc3590f1135e10ec485584987f20c4c2d58def152e2a4450580fd1a4a43944868967133657348878149033e183a878c3f9062616acc358919125a26bc4d98969132e241c6928057152e573488790f115626122bd2c0c9189e03245ff97a518de30945bb8af1166e49c45cd586b925a24c4483898301b20d0c1a39865873a0802bd2c80311f2212c47588810fae5e942d29526af3b5e74474584987f222dc6ca854d062661240cf9857887244d2c2ac0c917fe309461a83f90b560c4c4b989af1bda2e6ac24c6df147228fc497891b086e4472826c835209960be07085e49edf112c7b750d78b5a435ac16c40f30a9528619994a0881346a42044cbd862232f27abc5c51ead31ee00d8c7aa8eb06eca3a54338b5a50ca49fc317127d5226431982ca863016ca1853a186624e8282ed48920b94a7e47f929f1eba5052a4cc36d020e0414a4c50d7804e435a6d8c5751b61151e0518546a447110491155ad803256b2b25c8cf2c954dde0af93768f0700ec3c152f981424be2547c38d151d5c8e0389722a14b0c4c8525151872e45428ffc21723fd608e3288ecc825313840944c7b866231eab45c3272d1553b604994eca9e716f4a7954f78b7a53da936c01924d93bbe2d58eeea7f70a449fd5475812651d29f2c07527c9482e193920a88030ce420041518dce054264cd4e51931593603a964cac2717dcb0955178ba2545aa9ec1bb2a7957b62e595ecac430cbcb1054c78666531aa08c5bd28214fb622c93ec969b0c4c5a6533186224cc249fc5b1127d590e3169642af0b215cbc2568f912a5a3aad0c3132b41569e32195a6aa7354e44df5545aa8a1122a0bc329282d50c61619430a71b16f49c6539f8e964e7a9dcc5bf27713f6e2d28fda9fff1d3c7ff567b8782))) (q (q (ReplayFast.packedGroup 6 0x32437286cd019a2fcc5fc8bbf295a2fc4601836917fa20d44698aa501fa590c5f783730b6f0ecc79743738d9a2fcc5fe883511a62a9407e8bd7249e2e221b4c0c906d21b8c48089f91b422fbc027943a86d303243718bf917ee4ecc4fc9614819b032437286cd0b6e03341b9836918ba316c21d935111ae1f8455589250e22315cc3687470eda085c5d891f7168a2f8a388c37306d203243728c5d0d9a316c9a887e10dce1b8c7108901310225221b9c8fd30810da606486e50dc61b341b48b0d0e762cd47f78aa5154603f46c3837307663cbc3888ef92c861ddc618471187663cbc4468c1918463014c0e8ef686e72c3439d8b3501921b341b486e51fde2a8c4e48d87154a3a5444786e30dce59eca98837316be2b6461b8a7d1b2a3c7c1ff8a27223a0b1c3518711079d0dce36686e51fde2a9474a873b111a1b8c6ce837322ee2faa1b9d67b0d9a3fbc5518aa501fa3a544e48d87111e447444687310d9a19646ca8f1f07fe289cbcd86970d461f841e783d110be0d2cb0c876d027a0b1c342852d043208447338077011e267c4cb80e7015a0cac068896b01ee052430a80790f0a24b41b98ac89b3b3f546314b3581921b94371890113f258344a48c62961b0da406486e50dc61b345868fef154a2a8c07e8d87166a0ecc79798611df2590c61b8c3307fe3c7c7d687e11b3a30c277ccc11182a0ffc78f8fad0fc2303c6cecef90e8e549cb0c4b35961a032436683690dca3fbc5518d87154a3a543719531166a30dc6198bdd07fe4d447d68f510fc230c45d58d7d8e8e368a59acb350e8e16ac7f78aa31b0e4084bdb89fb15922d3c5878beb06420c7c6ca8f1f144e46a435187e112621dacb0c890d094a144cba44b358b563fbc5518d8720422facab78f1e961b032437286e3120236844fc8949218d27e648086550b4a22bc2f0932c86d3032437286e30dce0da4398873b18ca27e4586920f076e59ac976804e93f331943a989f92c190da606486e51852432c61c86cd06d231ac59a83b31e5e609a59acd9d17da483c3a38319076e4bb4a534369920236845cf863120ad03362db80c90dca1b341b48c1f185e31742d58b3518b61abc47e80cd25fe2f8c8249020966b307c62480c90dca317461785ab0dce1b8c7108b6b15ca2cac366934f26a21a5c35186a50fc21fd43f587fd125a315c62a8901109e5a5c1a5987b011e607c056925f20790da62db80c90dca1b346be836930721abc47e92ff2092486cac280cd166a5d3461640cd91fa1abc464924319c64bfc06486e707663d5c0664b358b5659ec46e8aa32f6e59ec46e8aa513520c64be8436981921b9437186e70d9a0da461c8c37185a29f49a88fef2e9a1f843f58aa5120230c474a884f30f6607c5d58f5117b90da606486e51afa1b8c37386cd0cb216ac1b48731111e1ccc39d873d0e7e41246288c5316ce2b8459383ff269e4d4421d8fef0d2e1a8c35287e1154a2a8c1a58d87139244741e78931125a018c13a890d1b8a265c53187dd015a3dbc3ff868514822f84431981706520824aaa43699afa16ac06486e50dc61b9c3668f7f1f0240b4c2e8fef1546361c55280fd064a0ecc93683ff269e4d44a6e86970fc22cd41a582ed05e2343cace80f730520da4857502d81921b9490d4f81a8723e0481097d09f0331c46298bed07fe1fd418c92309eff35f406486e50dc61b9c36689011b4259eca3e85ab11ae408455292fb17d603f49a896430fc262045ec4d7d983a35f4c1c8f809afb032437386e330aa1b9461486cd184e60547bf93511202213c3f0987b31025ffa2dbc0c90dca1b8c37386cd158a2d2c5e58bc322262f54163843b2da2223c399873b0e7e40b45e68d7d0b6e2f4c5e790df07fe4d3c9a889f50ff21a8c3528aa3125a27244cb9192ada303243728bd50dce1b8c88982c7178a2f2c3668bc30b562d2c5629733154a2e1431880fd13521834660970ca0430c6481055ff842e1dbc98a93dd097257fab35c217262a54a2953d2a7173554a6139826f05c2091a59ad449064a0e0c8a1982929be2cd2834d069176d456e3a3915aa07b2fe45f1903d2b65415e82b8becaa371e6c602543998d659acb6152d197262f84915ce61221f39ec7164cd19a8e361c4fd8e6f19a1439e22f9878961b0ecc3bbcf571e5914861bb87770dca31bc5ff8313184a30d42d58c590d9a0fe429087310e661cec39e873f189e3184586880b2da2282c4d9910e961b31bc21d83f906262cdc5bb8af118da4d449a78fef0a9a1a945528aa31366361c4e4911d30d51486c0c8c6e86ef1ddc36686e70dc61b94290888f06ee2fe49d787330e761cf439f8bf717f635f46008c0317e22d4c5668b13067216dc5fe883511a62a9455189b31b0e2c326bec6af11fa202c4624b0d881e326c5138def234e1534c3545b78b6e2c322b4c733111a30b4626951b18150dde44786e50dc61b3419c85690d5e23f472488c507ee0b0c7ad8429030a0ddc6be8c1f18ba3fbc826caa5136637b45ca4d7d91fa2234399873b1afa413400985a70e5e18acbf090e71016317c77b8c0ea1cf1ccc4468c4d1dee302a1bbc37700ce4122826d4b1101630726becc53101631922b4c88f0dca1b8c37386cd0cb2439c2b48ae516d6388462e8c5b058e579c9a7935111ae1a8c3528aa31b0e272488e96cd0e2324d44cf8e668ad3) (ReplayFast.packedGroup 6 0x14ccc5998b70866523c963846b051e52f4a6f96d303e21f841fb820b2482543c96288b716522a4454e8d39124a62e60368478b16f1d1c1fa87cf0ed562cec5998b5ad5e6252c59d62731630104ae24ead889226fc3a395d50d1e4e1c5b689f107d2203c756467f8ede0b043b540f19ede577c0ae80f12142596c33f8b252092538cac298a929ba22d41fb8697137e587c34796e10a5216a444c8073011a0fbc1f981e108663c4c46a8aa513520c4490458a9952234e4b44d585136156960ae98a92c3d19fe07880950126217c7b78df52f06569433f86ad0d6255ac8a582891e1232bc9bb931701e956966fa815d137e52e4347953d06d222649fd83f2aa933eec90450a1ab4a2f8a7ddc311071a4aca078cf6f2bbe02547dd90a1316210ccaa492412b0a23545518d87295203c4c53554982ba0254c5386ad2ad60854b449548b1630574b8c811b037a1c5cb0f868f2dc2549c29488990aae02341fa98af83c24c3a850cf6f2bbe0254049885f02ba0644a1c8df509924284122978308664b1404685cd2daf0cd44f852c5965249043a3865906660a4496287d907e607c43f083f703e6543c45b8a9715222a744d98d39124a5b0c46a886708ee437c1678b792dae62ae5ed8a4b170d5e0e6fa815d2e32589c04650a19bea1d1c67a90a1041655ac4df808c9beb024c04a8df49f773dbcaef815d012a5e0cc5592412b0a3eec21981ad11aa2a8c6c394a901e262a4a5c40f18d2e1ab4358956b1bde22e476b80f124120fdc19398ad84320d7a7ddcf6f2bbe0574b8c96ab023606f40e398ad1132172c1fa9213011a55ac03b81e12c3e155c7dd58ad8d1e1c6c45258ab82ba025445298a70e361ab4ab58ed7042a046cb4481bd2a931a54aa485390e921dbac53c15d2c3e1a3cb709527112a4e12bc1c0950126217c0ae9439314e071c0d6924b2f0601dac54c7270aa25b82c53c0950126217c0ae87472872169c39386b12ad6492c14495772efd577e0ae8093065a115c58683f524265c641f7956b2d42577c046836903ce5b8404d98a580e610c27b7c8fd0d5e39247b7842328021574671872b2c3e07226dfcc271b7e2f0a922d2451819628e039807110596286c028c1eb13f0cd40af8015313b0344c2796d299632ba45978b6f1961626e5708b2716ce32c2c4cc5631051625e02280410c51624e5e98beb0622624ac4aca4314cb00843c98a64b1272f4c5f58b9d071e3a7285ed0bd1c4157ce23495f2b1230c1411e8270aa17542c600574d864e3c4c0ab96d2ae8b0d4cb694b6d8e962db2b69d74507e554b6445888105ca0c22a7cc4a1093a54b263dd6d30fb52d462e2832711360ecc63d8b5103ca010c3a494f9127a612cba65693ad262f2ac47c79b1781344e5e58d13179162363f58bcc9f1f3fdc08b8f8eaa5b1714a968694a2970ccc8a5588b97161e345c9563fac7e58b446b5889971a309c5e19871881e33f2c20c5c50c42188cc2084e930e1621e188982cafe35fc45fe5885876e59aac3fce1b178561e66fe830ab0e338d499dc69526761a3a456c3b51159133e2868497099d417e196845520bd618e62a878f176561861c683931741617646585652801616e5f08be70f3e2f6270dc38d1c354abe06f92aeb09f062407a4d31977a2f945f18b871f2634c474e5697866a0cccb4b58418b8a18843118499307b38d434a504b88aa115c9364f9785223e5c74087d9209614cc178885e84430b0411058398b8a1884894868cb0533afcb615827858610c235dc6bb1edd010e02080430709607e207844111aa33f45c64ea58e8e3a94c0b86929d333a6446a4a5394a6316ac0cd25d17cd294e5298c68810f021c7c9581594164862a1cd8152871605e0ab924aa8731d1c406852d28725394b0c5815901a5a7295fca0b1352178c18e831b257d5ffe47a8e4eafc34074bd797d19dd63122bd7cf7f203b313480e8c569eff1e247bf8c48af0b11644375779863a2432bbbcac707e95d361ab83f2ae9331247bf8c4cae1b0c2444256d982be225476096d30d2901662d580589df3367400b94c51df15b4e2969316ada31f846a456b3902e3dd2a1dd43b183d5aae3a587492d2f008451e879514855a06b4082112d2d5a36039968cad2f1db43b785612ce65a360388828ad0317342e58021147a1e54b69560d8e8e0c9c10897509fe70c9cb46815f1fe65a2c1a980d0aafb01c410c8cf6aadb4c5c03b81572d155556193931726320d6c10c984b2d15529e3cd8bd8a8fb4c6440b8fc8a8774d7461154398e8e203429695b72c323a94ab685230d2a057cb0d52ed876e4f72962c747064e084414896a5101e486e4069392a3ef55f43b951938e8e202cb55876ca2ef1e4c60351118df23e1278ccdfd003247cc97d93131e31431e9098294a15f0ee44535057887a0be423e504b865a0e0281ec15707e93c8e188838d1e462522816c6fb08ba23a27eacba9073a2f6cb3783111ea53e066c388bc8d731ae4a004f7f8f2a2eba73cce7922a53dbe46296b3118d3d4622e8ef89b3b367419a815f25893be60ae962701261becbd78df58a6a5a026cec857051e5e143a685350fbd2cd622d9778961b0cb41c1904b071127e646b88d3086625ae417900a92930c44220838d30b509363a6824c8f0b5ddc1a04777a222326a388c311265d0dce6fa8aa286d314d4148808c819b)) (q (ReplayFast.packedGroup 6 0x3c0e38488a48cf7200c3a392668ad3125c07889010ad219ec04b859d08d65c647818a650d5a1ac4ab589b1215d3c0e2ce890114ca1ac4ab5812d1dfb0c1c7ec4a658e565bf40e4868f030a3eba33dc0f10ad219ec24b930514ca2d241bb8efd0d5a1ac4ab58ed713613bf648089bf1dfa5d3410882191e053e264df828b05023c0eb50808e9dfb4c5c20e85a324b52d2648090ae94cb19ec480804f310a19f41828d2b0d161ac40ab849e8d170c14096807730f6085477d826c8cfb3e1453e985528ba4bec9788de3222519ee480915b1006549cb8f8d990992168cb7d45699202025404988a50ad2629c43086b10e2604b44404569a2b637d4bc195271b3252e224bc0f1260a24049928da1114a455c24b86e30dce1c0c1bb84550cf23ab42b48efd313d19e630e95ec8ad30cb47888ead0e92057c7c49340892f03c44809325260a577c2b480970b3a515c2c296fb0d5a1ac4ab5812d11160ae43b98cf7092e13222b4c0f1260a577c48093250ad211541bb4569ae323ab408c95ec86ef61dc71080f58f36440a078c89d01e203361bb80cc81e303c437386e30d9a2d2434b867d0d5e55ac07a926d2cb6529433c98290ad20fdc19396d28cf30cb4825921281eb2d24357956b01e21c1c35886ad0cf619f433c87030dce1b8c366875301ea3b04a52868b14ca0c9c98b96d300293b063a3828924961f7207ac32d1bb622a490980f506f603449614b4996923b0407886cd23de4284a5296c31ad22a942d580fd249e2c122b4d0a123de5b0c6b48aa5154616ac6c39209062226a42b48c49193a315a5a4cec101e21b9c37186cd16925294781926d2096530cb2d94172892358a781c0f111fa232446294010aae0cb437386e327f61a4c1ee91e51ac52d261968ec101e21b8c126904b16921a243a78f02a85b23f435d468ba9525b0c3459417154a2aacab7854d272a22cc4d98e95124a0c4422092c125de0e345bc81cd08f25c2c1e68d01040205c4a2a4f57985230e45f68bd5197a2e7a760c6b901e21b9c366804f1eae3b04a1698851ac550b6a5296351546361ca5495090d16505c9ca88b32cb23eb4b1d5417aa3258d29fdc5cb0b9a1874c5a95eca5870cb444d874916da62527abc0f11eae358a7c4c539242662927abc3b5264a1c2c45546b991fa1ae44644ec19d8227c48a58ea5066a14d4c4a4ec18b9617343438685312a33cc9639626969303c437386e3065a3c448a9824d0d0e62ca596c31116912c165ca8f8917312ace22489bf0e8e586cc0b869094cb1a5c35686b12ad626c434594a493630864b39468ba9525554b5f962d2c5e58cc9618ed88d0755ac9c344ef8a6a1124ab5805b2afd03c60788f6f0d06596c27790a10d16530ca7198a929ba22d41fb8697137e1104b5e89b114ca505c6b149b1864e26fc347868d02ae3c4c44d81e52bc91a2e850965b1566225444c85cb0b9a3c2414889b1258e11ac3ef93fb0d165b4a4d8c5cd0b962254b13900b1f221a2c41783f72c361f84a6d88b7152234e44d84ab3acb6452c559833502be5c644df889b08661a5c76096d907ee552406980d101ee22e454b8e951c364822559cf090e9a14d422486ad09a22c1455997d309e113be7b7868301e250b442c94c329c62cb42e585cd1e1213bc2198f572d7913be2e6971d0d161a04277571d865a0fd41458119161913be2e584ef0b9a2254196869102ae53ecac1859700ee0a141f682bf2c6208ec6b14b2da85a3dbc34194e32b0a530cb2d80f11e225c7421984552d7a23541d98aa31b0e537445a83f70d2e2cb434696910ea15c76788942d0d065cec196971d1e1207bc0f583f5158e0e22b8ec4a10d2a358c1da8ac7070550b61968f6f0d06596c12692c5112a17347848291285a10cc82585332c361f7c3f0882f29b63d5cb5dc8d52a332a8c6c396baa85b173478488952c4e3e440ab868b2c36609c7abc3b31ead4b16196824d22963c240af97190d2a14cc825468381e24b14ab5942d2a3211ac341889529be083ca644683a58a1ab434180f1285a546423580971dae55ac5b698950e92226c1f286952a4e19faa8cd2c52ad60cb4a8c88950b9a1a045328285041e0fcc02d876caa3350b421992c50d5a1a5c7b7868316da5464aaa96bf294955565518d87295237bc904551987665552a16d2c52ad61a5c3418f6f2e3259dc5b68ead312a1d2444d83271ac6085433f876d094a1f84a168c29219654646358c651c7231c2a16d6bd2c5a58bcb9388b5258762a496152c58d0603c44df92c5112a5c74532942d08d653241058d62a85b26fc53285cb09de226444a88592d5e50b40ab868b2b06165c264867f00ed5af6ac296bd11a950b64df8f6f0d22549c292942d00e20a1410783f30eda59ccc13542d90521daa532c5cb14ca50b2b8ed2c50b9613bc44c89bf0d0621640788f6f312a5c740ab868b2efe0fb4142828b00ee005c2cb9582aeff2254bbf96873163609c3b6577f913222549768d62ae3b1a4490983f52a4e0a2c0f08017261e149441454fb958e5712a39c5cb29ca62c2962c68316da53ec4df98950e9219fcb504ead96da0cb478887492d0651ca341c7471d5a1ac4ab5924b2e3a55fc144957716da14cc34185352efe5c64047885e9d5b1d1c4df84491d5a4b140ab868b2496586a962cead113250e422484c9137e1d1c0788f6f0d22) (q (ReplayFast.packedGroup 6 0x24c04b86552bda3c446f584ce8cfb024c04b832d051e09341fa815f29f6452c04746798caa23f435788c9084650042cf920288db19546f4832d08da34ac93686e30b325c6408c8b0d0712055cb7e82411f3e077c0f384310e4e07acb3b94a088db23f47b786bb0dc61b9cb2f8679002e1d4478840f1810e195435c846d009a22940788097265a1c6438789bf1e0503c623686b9010e338434382451ea619f4371971901e11a1e35c8d2b0d0e5c6437180148d0f1ae469586551d5a046458695ed2dfa1a043438faf8b321c9a695c6e72bbd338623686b90e8e50e47878d2b1e220cb42e694732e065c74670815724965a92236c6b9010e19546f48faf01260474236904b0b9a0cd40af989ca097412c8abc7490e96023a825c093012e412c04782390416531a825c65909721dac33f87e12ad65a8441486cd0a7e412c6388bd5081e42ba825d6c320962a9455180fd1b0e22dc45a8177207a2b545ad8411220940f664d8bbd178a2e14752c5ab249d242e5e5962b18a911b6147903d29be242c236808e92171d1c29a84b92d4e242c752503d86664e7c8054faf810e19546f486b91a563d4c33e86e32e323f5464c8faf04165a347d5876f1f3e130cb1880769fab1d243a580909f5f3d2464c4fabad1a609a64ccc99097202427a9c6550dce0574b8c811b037a229438d87232dc2587c2618f31aeb6141a695cf0f0cfa1b8c6954f0f8dce5e0a781d6ab1a620ccc14583ed07ea33840ab98b088db0cd42364d31a0ca12e404746b98d5e1ae2695c53315661ac4760956a81e35aac6988f0301e212e426187691a560242078c76f20ca2a840784f038ed61db425c8aa12d2e0fb2698cd310ede1dacb4696869a6312e42619697012233843b68d2bac6220a2670caa1207a5a1a66fc8351d31021e44e808701992d2613a82f281e30ccc1f64087810e03c47a2493d864e36ac1f6815702be24f47894ab5983e3f545e14a6587ee20ae46b8921116d1c7e0ab98268e2f0b04b39456982ba26fcb0f96e10d1e0da444a87d8850f11048044271afbe316a12fc2bb111507a618482b105760fb2078c0f112024c9402781e90d9a1b8c3738287060a097c1db88af04e21c24177888884bf03c4480932503d21b3437186e7050e0c14027808704be4b1c7818888899b0a5c754425f860a1b9c371930512022294384888911163bec12f826d0666125e160821e850f29f4c3b98551c42517497d84412caa16ac6fb8d1d11ad07a60788901009e4c940f48093060a0a1c1db827104e6523c11c82132e32023c15ed56b2d410a1e07881e9060a024c480804f264a021c982828708664b1ca47987b1f5609b413882c1071655ac03b882b02ae4e1cb6285a907ee1c7c452428781e207a41828093012e24040279325010e4c1445288a707160a1c0ab96fd057a3f04c1384971df6008c13682c12ad5125e44487131f120fb41798899061e088c3468513092e307c61098050999125e2b494db20921c5c617980b092d1c5e2d589fb137a3d4a15ec3050126025c480804f30f6222c417884f1df6097c389826d11320c3c34681f30a26536c8248497057a3084266cc27183a33bc5e1449798622f146168cef186d0af62b485ab12e626bcc4984410e2d0a1e14382bd2ad6016c66f42bd9f125a643474287860a2404c3d888b05d6097c3898ce107e1097e049809705d63bec1fa83ed04da055cb4341e981e2240472780f11202013c992930504be11ac33e859d14ca1ac4ab583071fb20adc160982704da07a41f6425f81e2240404a815d092e06b412f88611a1a0a1c395888111120af4ab542878b461c4cb70425f81e2125c0d6843302ba24049928087260a097c404956b2f861ca4b6285a907ee229c1c5871e84bf03c424b8df501e224049928087260a2294453838b050e0c1c131825f2ad65f0c4df961f2a7a225444c836903e10a1e6fa84cd1e1e10cc0ae89011106222c389868f2a7a0a1c2d4889907e60fdc38fcf570ad21a2c38f8c1f15aa2d6c58d8c1d17861ccc4a4471f8e3e2b645af8b1f178a621c5c7471f8e2e0c449a447178e2e2b945958b6b179660b45ca47179e6261a4c23468b986e309c5e98cbd173915a6c248be2892f057404a8901264a5c64bc1811b10c206f445287170e3e5984b7085571101021e0788901092e15a437186e7010e0ddc5a4868b258e0b8c1748d2b110620649c9468b8d16055cc25812d2c9a01dc2d18ab51a551a2e1938dab07ea4c5c16f8d2a8cf70b8c44440878ad21b9c371849701e24c14480804f310a19f41828d2b0d161ac40ab808707ee5b4c19a88a501e61c340c7408781e24c1424b85690dce1b8c480804f310a19f433d83051a561a2c0ab86b10d9a42bc8258faf258e523cc3d827104da1f841c581f3041634c4a6f888f11221a4c28980869f5f03c498284970ad2240402798850dce1b8c33e867b060a34ac34581571f5e1f848ab4087810e2b545ad8b1b17b625245e14087911e47941888b8517962f145e681010c62021a8f2cbdd17c62f645f2964310761f0452b8a14a2af1b3448090af260a19f418288a5114e1c241c5888905d63bec1fa826d061e07cc69850af985230e45f68bd51cae2e7a698d04b1a622f6c220988904ad34c669890af178a51945c750af8b56110477797ed1729412e5f5844129e93ebe18289011116) (ReplayFast.packedGroup 6 0x17148a592c51e1256e48508d93066a057c9bb838d062210ccb69836d07ee26f46e08369965a2c12110c0870dc203247b780cd0c9660e434b822106d210cc138867d29c50da604386e101923dbc2e29363019a192cc1c869704420de4894869502be0da46b14379a14209c4a7184410cf90da6196808b076a21bc24e80428443021c37080c90b8a4d8c894869502be192cc1c956b2d0a3dbc066914b258a3c2485094f9195a1f7c3f0882f04e2536c22096ba819b171437093630c962db406684e7238a6104b6b8044819b17145b686e126c6192c3119839225255ac34a815f2cd25a0c248867e810f227404380cc81e31a2c7104087810e195468680f082374b1c33d846a81e30de4bf080f108da046c1108379010e1ae41b4968d099e4c5c41489b1056e32ba267c08701e20de4236811b04420da43568557268213ba1b4c3270e4622543a596ab1e5e057c7f9841b04325b4c8fb4221a85a0da411084cf262e20b403897650e2d133e356852d2c3e4d04963846b19e60ba4784874d0fbd08861b4832704421d3c3a68f0902be5b6437186e724da4b1c1748c7b2da50da63a394390442203cab59393051e1f3cb0f846a844352f4abb82212e4211acab585cd06d2587a08dc46d06f203c4267893d07ee107c98b841b21423c5c08d94dd152234e4b44953482371ab478b852d268213cc3f0953f2142110408d88b70d9a2a44b508d391e1225ac46a44f38a5a4d04b4e834b1e11133e236837901e2021c26784f28ea3013428847238eda1dac1088219098655b238fcc570e22317a38dc79517651c4639d87c28cf349745f144f3864e3cbc277801b0b9a057c9098ff289df1ae419396ab2d02226a267d4392e1d11b607885b7010d0de60789221010d0886a5e957708d655ac37393868237110441540f186f2046c0788433010e196433c82210e2213bca6a840f24010de608d80f10866021c32a86b908da294c26783790cfa5afc34b8aa51546550438d8e951b0e11ac55a890b012e0ba438f88b707ee32bcb558d31003e53242798569041e055c03b859f0986141a38fd56f272a1f94a8b8ae9165e2dbc79144cf98ba31ac5f68bd51776103c17f822b151d0de63a3843306f20bc417494bd0fbe1f84407924b0a6a55ac0ab856907ee20ac45b86cd152e2a4454e9387136634e449294df11aa3cbca6490df071607cc2674379a8721d1c219846b048a0254373815d1bea217c1bc87e1101e55acbe18ab32d8a54f444c87cf07ee3cbc0f888b7071607cc54b8a91153a26cc69c892511aa437c267cb7923da2f9c17f8ba288db1ae4043811b01e210cc32a8659044211b4388867d0d2e1c6c235811d05d2133c825833502be32bcc2780d08e371b9c0d695a48e2330a461c8bed17aa2e7c35dc40f197919f6b5f8aa31b0e59c2236c65901e210cc08d86b904421d1c23682f105d252f43ef87e1101e492c29a956b02ae133c34786cd0ad20fdc41590ae8ad35b4c6578333011d133e049809729be082cb11446da8721d1c32c80f10866046c35c8087044211ac04a86e702ba37d442f83790fc2203cab597c32c3e54f4b6288990f9e082c1fb8f2f03e20e2c1118f57116e2a5c5488e951a72235486f92ef31562f721bcc6e72aee55ac2b44221986e309c57a8c7116f62fac5e98b9d0cfa049c318840d081626f46a392c92f61046e0788433010e195422b84551bd219e4267926d0dc6088408d953e8443115c22a926d065a10cc12692c50a6611b444a85cd29ca0de4b0d8291044207c2267c0870cf219546f480f108aa115c21984cf14a654d402696bf1546361c38888b50d2e54e435d86e30b32143c39385812dfa1a4235dc0190d751c465518d87154a282c9ca87110b321444252871b0fca308c61991af17311c6e6108c31235e2e5a388c019002e0054010962914dd133e1968747049a454c267880f2ad61aec371853315651aee710801722061a2e3ca8020899f1d1c3b6961b154255ca08dd4c32b0a046c78b446da58a14cc44a94e519e63e5c41787e11e2e40ec08dc8d51546361c45b840f26722f3a078c46d01e2021c33c90a123de046c163953f1ad216ac26790490d162c1422081010c625afc5528aa314163a5407e89a91b0e47846d3812719822ac430891bf0636242c5a58c9109be2422345cbd32d121a1e188901e899f03c423680870cf247bc850953f09de0fdc6b485ab02360a3c26786cd1f2232bcb618f09154a2a8c65680fd1b0e1f84927903d1739133e04386792e32046c147846d01e2428432a8d6909de0fdc7c883ed1e120c3c2248ed111561a5c3f0838b099e2e74bd88ef11dc113be6b490a123de2c142208cbd268d139627985068237021c33c846d01e219542778859023649b437185992e32139478483330d0e0fbc1f696fd050a55ac3934687a986412485083f7289e1c9c34b8687219631c43888bd48d0f4284ac2867d088202a233ec4410d1513962cc84e52d22560a08dc655012a1b9c0ae9719023606f4452871b0e461a44b708f291e6113be043867901e23c3c93686e30a665c642778f091f22589c38f8e8089df14cc37180870cf211b407886550e9a112427786970d5a55acb81957f061e1f84455838b200e133c5ea840f21b9133e8508d69160a110478588b488db03c404386551bd211b4049804d0cfa133c73c8118899f))))) (q (q (q (ReplayFast.packedGroup 6 0x4312a7ac319218b0ffc86250eb95aa2d6c6138bf118422f6c1ff8c8906320e5c5408a7f01123f1c4e48ca50fe21fcc1e890eb06d93c3e04b8f0f29ea023ab2dd07517954ade27392b6acb351147cb5645a86a2e52b18ccf7042a01dab15ce871731391e62f8c570e76024c04b8d43150229fcbdb97f91e16117c1928efb1c8d588e3d58234ac3f0c94723c031071217347234031864a00c266bc85319ad0fee1fd892eac37172c24c92f6ac1f444c6a891029e3b00e478e55ed97fa57963c88bf8abbf5edc5fe55af9a8631f2ad3ce87172956963c58c2cab07307c3c58c1caaef1e5c603557385fe2ee25a4c2f516913ab61fb8b789a87350c75686e511f25a7aab6c2752149555614687de90f721ec16f87d8a233055488c50c7a18e4402aa4c23b07115506450975d2a324e3aa16d42d0d2954663c58e011725545e14a8e70a9f71174476527b97fe49ec61a4207860608e4103826aa9f308fc17954f588be08fc19783889e6313bc79854e3860a5912756cead1a8553765278bc8a7c7016c9f154a1877609aa93acc5b179649d45fc548f88be51b2a3cc015282d51ce3c88e209d5b3ab48d68c76a8cb0e845e75439842a09aaa16c58109324cea987d485036623b20b0c0730a5202340b052db84224c3a7c4cf8925b5505e95c8e20a7f71e64881503da07a2fe29c9cc630e6a3142527cbe12ca2293a285c04d0a15401e5e68bcf1f5a2f4a6a1cd43200e212c3729392a7873d44880539391f223929c3c79118b54dde71789faa097315c5fc904b17c54b2690087970f321d1c4018da3174d4b1662d8bf928de2f8a95dc2df1109401e75691f729a12aee8d48abb2701350e37285bf0d561a3489495a71a853da63c890069a871b946b2813d1ed23ab46a18c1318b231b461a879318ce23e4964979d17fe2fa41ff8319086a0f444e58e9524d9350e2df86e50d561a347b492bb26ee23e4962859d1e52350c4745377a58652a4be491db270e30449bb8b8aa70f476ca5497c90f2e4e1662b8b9526ef0ffc3f283ad1f8d4d0662a93398f22317a95dc6e525924ce495d8c0ca6731b9496492eb8f2e1ea462b52c99aca05742df86ab0d1a23e496285a30b3a14e4b48845b2cfd4b1647c8d650d565bf439552c398aa1e5c60752bb8f22304293dcbe924db38b45cd525b809e09b291cc797178148063c59152a3ef3fcc80f51e59a2201dc46582bf0ed9437686e91759892454e3cb8c0aa1bb1e2c3d18c0ca1a71e3462750c78f163882857c797182941863c58c50a0972b945b5915118b540f65e5840518b540ee3c88c54a03f315c803c79718213fce3c887a918193e5ea1088a09edf530c6c38a571ede53747aa8cf12f0d3dbe6348c631d4e31427b4c8f31ed13d5e199834e9ea7318462787eb18d93cc662894d52b5d3c5e3d187a5174d3c3e9e18539267601cc9354f0b88be23b2521c7310e76454c5214f03873a2e0a778d81b1155336e1978cda9daf103c7dd48bda2ea22f2768c747274d3afebea93ae9d5b23dc69d4a93952626f273cc6531a8939b637288e49cb746743ed919d1cb61f7a6fad60f17f136fe2df86b52ee6232491c92eb0c01087610e8afe9b4f1f843b594c29047208c5e44d939d2a386a698d6df0f8d34ae2358ab29a37338c9a04ce18126023419a8ab298f73afc4694b5188822faa59acc332966183255ac8b90fea5352559d0c707e91c26384870f11492a3e3818e6c949f30b45f08127172526c661c8bd517da049c5cf496bacaa396249ecc29149e30e2411cc1d09de61f2391c28910121f6235cc15f0d7226fa38bc0731a351aee14283f28d735eac76b468ba0c22eea33fd6d326ed19f63e096df11a919ee00c8017312d11b6c12846c89e7025c04a85cb2d221a32277cbc906222f82236c4411d310de6261940081931a4424f85532709021e04388f71186021c37280c911ee49ec22e845b08da0de437c92ba86f3021c37280c91ede11b447b88e524f61174869837909de21542c2857f2df61ab4358956b308659cc1098f4489df117422d92ba893b1e34710437988b21b94472845d08660de442a85850afe530c41196fb04e21a5c358956b26920724207872d117a18ac54b8a9d141626cc49284cf09de127434a85a90bca037cc458b94893b10cc1f383dd093913be5ed82971b7d133ec12986e893b11dc17a82c503e62de4a3c834888db021c37280c91ede49ec47b90d308da127437c837888db021c37280c924f6117422c845b11ee2394027988506ee16142bf96fb08da1ab4358956b0b9a26c224ec0870dca03247b7927b08ba23dc47290d306f221542c2857f2df655ac23688990b9653943408d99041e0a149878fab07e511b634a815f07ca3f5444d437988ba116c2199113166a3c647c28a7d0d764bc21b9cc150f1a316a066d8091819021e04386e101921714325862326c63dbc11080cd064e226c24e837909d235145a8846d21423c5c26795352e925614b44837330c5133e193889b16825b64784446d913627c472396aa86f31b8406483270b8a4d8c325983922521ab4358956b0d2a4c5c0af8f13041a0112110c64b1a1907ae7e087da819b021c37080c91ede1714325862326c603348f79347044213a4273837910b25cec0228333113607bc0f5949123e611b422a811688db0cccb5683ed07ea0aecb5b437981ee) (ReplayFast.packedGroup 6 0x5c042c294ab07ba3922567c6e511d21abc0d994b919c65b8224fc459288216142c496752bf10af61fc90ab30d501be372970105e223a2018c6e500622b3c37a8d43057a01bc24f8c2518c230d462c8be917fe16ac39d831912e62a44af18c6710a62392567c45f11d11bd6aab8dac893f0af403786e50062350c4588659093e335c5678c5f1862214c31788eb2fca3d5417186f4959f19646a186e500620af4458806f093e335c56788b122a2214c47582e3110622243f085a51e1e18e43178c069e1f3c3c5ee8bf3072e3cf61ff8fc69e1f3e5c5408f0f1b0e3c7c5eb4f0f8b562a0453983192f8d335e60c8c2310a623ac87582e30c6622242d28c04959f307c6178bf918ae2f8c317885311d60b8c1cb83ff0deb2b3c441449f857a22c46a1806f10c6454215ec6e50062350c03782bd18da316c24f952110a61bd4485d683186d127e04b97891e150af63728cd72fcd01be01886e508b623a2018c0930dca23e447980310b8a01bc6308c6d18ce1f9435c813d057a2ffc78f946f15322fa452d845f1e160bbc62c93a11fd6144c97b42bd80621ae4479806f18da23e46338c610fca350c61286e508b60af424f81571f0e316454b8a99065a20bc39d8a0b1366296c5cd93bd0f2a1f041fb8bb70a265124afc8fab2d0e2f4434b8ded01be22442f48d4918ed1ae62e286e50d1e50b438a8620893f01bc47c8c6700621b9422d8f8718b21e545db87930d72304a15ecf891f5a0c9cb3e406f806217146a188f311f2024c04b86e5057a117c785882f05de4e840378f0f25ee586c2898f290a5259d419f849f24d65a34a90890b18462ff45cc8c7707fe5b1cab08bce9217548437285c50c424f245408d871b82295c7b796c70ee6242c0f997cf2d8901be15e845f00621b9478582ef27420bac2e28d4311e623e41968e7116b20fdc1c595212076308c5b98c5f15da2e64743863d1e7a2a0463b87eb0fe21fcc6c38dc122ae289c77f8931179e0efc4c1806ea07723e44798031057a1b9422f8f0b05de2d641c5832d2a424e8493b903a80df4a1c06f806ea58b0c541008348a4ef350c3f28f3d0c56518ca5784e70f221eac0228c77273e2ec215ec03111e623e415e952124ea49dc81d52758b8a2ff45f38319072e49d44de8a811c56322407b862b190549d65fe95bf1b0e272493a52778fca1e442e286e520964b14315813d285a52ba93ac6e517fa53d45f342bd91f223cc372803108b65c64a9085c5057a2f9c63b91572cba350c6118bcf081e0c44774d28717310af63c888f911e6350c372803108b65c64a9085c5183e2f8c7748327277a106c15e808f167a31da774cbcb081e0c44723d287172924fe08b833e8063350c47988f91dd200c449f8e470a422f42723cd432a42391c93a903a9c8f1b946a18c2318662ff45e7862f1c8e339293ac7e50f22307c617862f24e924fe3728f0b05de117c04980972c3d00c63728ee91e160bbc175845f11e623e4049832d2e3239c45ac838907ea00c41fb838b01ee04f40ab94ed08620a6c6dc9521280a350c63e862f0b564a847348a81151600f46a38d8719ba401c485893f09be4ce46c38f8914e622e44938b73062a49da774cd4311e623e4b818c2518c230d45f48c5918da319c2d5873b0fca3ba45ff831924ae3c7a774d70318b2318447c8c67106223cc63687e50e762fa46a18c250dca116cb8c8ee92e3e3e249de8a97153242b452d879506221f045db8bd10a264c5c20d86ad057a1a34047820927395c7e62c873b061e0c9c8568bd12e3b2a5cb1457039a8623cc47c970322a3501463e862f2a42412c9e0862f19122a046a38cdd2e3a2dbc62f915117f55c766448a810e761e44aef570391f2501477488f30dca116cb8c8d4311f231f43178c7722ae5c7463c88a11502361cb818bbd17d62f94b148be6ae07350c47c8c7d0c5e3ba43728c7708b65c648ab971d18f222845408d872dbe242c99c862f18f222845408d87121616acb818a731e7a0c449ca571dacba537c108939cae0718bc187832718f222849458a810e76361c48556df91e623e4a904ee988b61b9447640818b5618bc945873d0e7e59dc0408ee89e7b22845408d870dca3f1c79e88b49f131b9476c8fad1e7b1a5c1fb8f888df71bec79e56db90a65e2ab6cd55d1e25058600a933b25ee00540b08538a99b316427494ccadaf206444256c5afea2feab5ed3c529fe3e1ab5dd87f17b5389671289650ed55ade2e281b7036650b419f467b802a19ea3c2cd471b821e142f15275aeba49d2204d1a92db61022accd59929555ab60f997b899ab2fe4bae8bcb19aa2282a0bc017282d5aae1b1845901325e0c78c56a78f322eaab52c73113f556be1c895aeacef24c4496890d2cee04148f556a182920f52b4cc76f2d325972b4fce87171d5a7677f876f2d330844a7255bd842e1dca875cbf12b7a43aab41cc271802318cb418beaad2f055cbd6546ba8d6500ab48c2b305295a261ca8b9aad0b31e49a1928aad071cec18c839725155a063c3836b09be3b72ad7c311251553ae43195aea8d71184a5b946b29d52ae601e803915722c7ab3fc31f290559de49c8907020a2ac2b39cbfb086a2f92b28d65117c159863d487ab174d4ade60984af189d1ae604985c5256e025c35c808f06664e7c63b565f8ee6085cc0152b7803a4ada862cd871392)) (q (ReplayFast.packedGroup 6 0x31b461a8c5912160c445e8831917fe0c3c41887e514862a6452d87930e22304c13a8789189e085c537841b262e0dfc26188952d3129be6a18caf2e9d290e0648af116ee350c6128c61061623e463388f318da30d462c890b06222f4418c8bff061e28fe04a80311db23eb434b83f72a72539c1048c7727ce3c4a485c8310e7616ac3f2856714e626a49978a6b14b22a5c35286a30f261c447d68f1f14de151c20894e510e224b40e5899719f51dfe0c98167228d0c2e06480310dca4404185877f2d6e36b23bfc0c900624404185902d17fe1bec5f483191a86309461a85ab18c231645398365937a49b2185c0310192440437288f906164c3c35c430b819231844798c6d11f2319c3f28d43184a00c43728c350b560c2c5ff8f1f152e316442e873b197d0cee1898dec861700c4064910108ba23e4372940281931b94185836501920cec9e288e486770cec1858a3f01910cee18580c9067630bc37c940a86df04041b7877f0c210cee1b286e5061603244858d4311ca1be4521873b15d21a5cab595fd152e282c6db8e49071631f42d5862f0bc617944d48c770f221294069833b279e2f3a724d2a118f92ba62bf8585012a1b94a5597bb0e55290e60f8bf90c5e4e12064c30b00621b9406485c51b5a5adc33d40c992160d941858031019230c43fb8bfb0df62f9418c8d43184218bc5b78b2f15d25f9421a8c8901122a0453f8d871392329402b8d95223a1a8c0408c5482c32e245968bbe8193242c1b2830b1a8600c437280c90df64ebcc2a80191bfa47cc00b8a7d1c4205845218899070a0e2c945831322260ec49fd40c99a86032460c8bf3185e2f7418c84351c9229cc2d48ce89c932a04b4f4ce98dca4312064c6e511d2350c458865919d218bc736882f086649440648bd717c60ffc39d96851c9222549858f7d28423f1a7bec7e1281a4022724c62f0dca1a3c34b9658819318bc2d5839719122a045438a7f1516351c6c38a51194a015c4928cdd237e5c2c81d8e49112a032439d8f8714e503266c386e517f25c9418c869701925bca724cd870dca4cec34784810d2e3b74539972499d33df48754365861600c4372902d190e0d942e28dad11ca19ec6748585166b60f419f436586ca0c2c018902d0fee28fe37c934086ff1b9472443658062242c6a1830b06fe1b94643902d119e196488885670df2308c6198be70c5e32245408a8714fe294465280571b0e2dcc5998aed186652cc62b8be70c5e29cc39d839720763b7426f8b351cd228fc0838365123620fc7c351119a86388453e98551e32006400a80170e7616ac3178397144a274c01a8c8925162a046c3903b1dba137c734810125e140ee5138fd51f8e22d420886a312613f563f887f312613e1e31785ab1dba5a0426f83671cd129be37296a286ff350c372902d28e6321c1bf8a6e990f11644744a6f90c631f464384f3a542400a1bfd02d0dca2a046c38ed90d2e239437285850afe5bea185c4f3006229bc35c85c511f21b94987867b278a5af47c38f0f0c921c5402795f90b020cfc1bd837f0616358a787c6e52f7e6032537c4f30dca00c42e286b902ba19ec0af849f127e1604afc869709d60114274890b11f2350c5378c23182218e463b8e0d167a2f3a24fc6e5093d29be49f84e91fe513ce47c84f326811fde00c8015002e29ba279c8f9280a242c27988f900621fdc7878f89875a2e62787c8f91a86308c3178bfd07fe52cc5768b3316e6233c32c92a11f8e2a0453f87f10fe6361c02b8a27125a28dc7878f890ace2cd462b873b14e6137cb3f4f898dca51aa787c9c917fa2f9caef95bf06323ade3dd83ce8fef1fdc1d68cc98f222e523fbc90b09e61f94a75862f1f8e0ffcaf244f391f213cc9a0471f8fee4a6a279c8f909e6501447c8d430c5e31f2279c8f9280a3c3c47c86e509e61c7c1c583a1072e0eac5e78be7176a1164bc2971929ca024463b87492cb91c7e47c84f318ae1cec5768b3316e6350c4858f0f0ace31f42d5809500621b94467865911424a2c5408a7f061e351c6c38a5700ae289c7ea953929ce3adc0e58f8917ce1a8ca20878b105e1c7c3f98931125a27a451b8b3509ba137c6644b35966a39a40d186de8e3f3f1c38f83f704ea39c27eac6970d5a40ecab54eb791f2315c39d8d431216159c63e928b06222f3c4508a811b0e289c1878aed16662dcc2d580950062233c32c953929ce3e243518c771faa08448888eb71f8d44464508a7f00ae2a046a3830f0b560fdc208835f126224b40698edd146e179c26f8d0327061b7a7c4cf8918ed13ce78780950dca13cc1c58397190a116419683832e320462279c0311e1e02544858d4311422a046c38ed90d2e54e4a7387e51f8e103c37284f3166223e41fb88b118ee3f543c887ab18fe2ec41088f139e265a346d1503b916222846ad8a8101a6361c76c88b51172530c2079695179d3e264508a811b0e38346ad88b9179e034c1fb81a69edf071423e4f0f91f200c4372885d29f6005400c9416959f30843178c30921700c437296df121617146d688e52d6e19ec6748585278a0cfc34a84591c69242e01896df159e350c787890b0df64444a90490b9216316a787c0312dbe2b3ca90902d22213926ab5868d2d2e1a3a567cacf00621b9472497e7152a5b74ad64e498d5e5c0466b93f510b9335e37288e90d5e) (ReplayFast.packedGroup 6 0x11dc23c82f72d91335e03b8d111ee9128e44b889909453356ad28c2e997f16b42d58c2a995f1e2c6364b5d874e0c5c5ae4cab9262421c8824ca1918a15743974c85816605cc6554a718b82170c5384c8386120b7c17183ec955f23f446388c50d86490a537c087188e35141da8bed071622945ea831118522e7c06f88fd18e2103c34d92b2947f5044768490b8f2231ba37dc5d1010d1be620782ff259e11da372c40f088237bc896924d15391ae61cf840f0d36283a24fc39f08823b841cdce9522590d965ff8b4d17a10cfe3a3924b0ee2086410882930aaa01da15eca8324e60624688419591fe4bf20a8c39b17310326a448c5c8133065c0ca836c81032a946db92a080df4adc61240319a86021c3728d43006201bc0408095012e215429986f911da239447c8a6f08c614845578bd0810301bc04086e500620cfc6a188e511d2215c425910108ba118415e852118da2f4424f95c0810301bc0408d4311f200c4372809928ee24fc64291010a422f4463b8151147d026603788f318da02045ff803117d210d418c80c90b8a1ae467480f7137a0262064c8f900de23cc0408c6d2b8203248808bff17d20c6421a8d43006230d42908bd1093e242c1b2449f98ee05446be40c980de23cc0408bff17d20c6421a8c6d0062215c48589bd24f61ae407b8099ad1238aa040c06f006236749e1406f80621b9404c90230062026424f80c9010201ba064c6e5201e1bec472884b1931020637280c9067e350cbc08c2316e62ccc5768c3318ae2ff45f395bf0c5e0c641cb8081191101be3728031013201bc24f978118d1032637297810191127e0188099067e127a521c2190ed90cfe37285c51b5a1bd433d81b703660cfa24fc06f1486218c6a18659093e403c37d9472867f320c19f86950c9244a2521c863019101be37297a100de23a415e8c990dca01bc4749473057b1abcb8097d9297102660188d4311f223cc15e86f901322ff46348c2314862a5c6db962a813300c415e85330df20264537c6e50b8a5f12521cf1f1b2a1f8434b8fdd112a3282485cce9112a5e6a04cc79100620af437c8a43012e025404c846317f230bc53783131796242c3ce8c4894df350c60f8031057a1be45fc8097012a215404c8463086623e4537975d155f242c63b4a6fa5424a2c54087312f35242e37c86e510aa0264aa2954b0a6602543a38f2d1fba2abcb4e85cd0ed255acacc46f98a6621543728cf329ca1a0c34a97292ec10af66a188f311f200c437286f9121624fc6428a6f18662ff46348c2318ae18bc1ff8c991f123f1c15e87e106262f3c51f8c76857b0ffc3178aed16662dcc9508fc725162a043f087330e7a1cfc6c38dc1189a365451f86a3179e0d0415682bc99330064bd14a6f80621be45378c858dca24fc2e286b9022a19ea537c0310df2242caf28a430f2229ba59ad1f31bfa583a574cda3169529be372893f1a86307c7108c2f0b5618bcad38a8114de361c1898f1f17961f843fa8c49147f1d1c51f4a6f83222dac57283ff15022a2c6c389fb124a3c7c8d4871f144e1cc43f087f5125e24c46248977130628fc5e58cd52eba3aac0e98201038a09247394a4391e64e1a51fcf2d0b961734bde876c927f215c785490b8dca3674b5546f99a8623cc47c803101921be45fe8c6918462dcc5998aed18ae2f9cadf8319072e49d461992a101032a0453f80891b0e272465280571b2a447435180808df3321432c8d4311f223cc064849f0d7203dc2e28397270e1be418c84351c5633a44de46f991f20324af246b98dca320c19f86490e2a1124276449f8f664e1c642849f0632579224fcc7d072e13cc545892514fe329454089c92bca0ffc21a8abb1e9a38ac04483cf07a2075405b8d0686172a0495040c99b3a3be47a8801928f100c60648031093e319c37c830a893f0c2c01886e510c6127c2e288e52ffa16142c48c871669127e0648c61061600c4431849f18da1f946a18c590ace30945bb8af10dca196461a85ab0d72321c4728bff0a42242c78f8ae917a20c3c54b8a990d2e55ac5058a5b0f261e547f58bb70f120ec41098cf91d160d7235cc0c917d2350c0648c25186a16ac185803118c2218c24f8c6d0fca316439d86e50d722ffc18c932f0d2e2ba447246b981923164c0180c915e22ddc6a18c2518c20c2c0188863093e31b461a8c5912160c445e8971f0fca20c404a86e50d722a6452d8c770f263fac38882171826144c13a859914de4c5c35696fa8d73350c185803110c6127c0648c61184a31b4b8f8a3e893f1b9466b97e680630c2c0648c6111f223cc6338c6d0fca00c435c849f17fe3c7c62c8f0f15321c5452d97c12bf11ae601886b9019223e4633830b012a1b94b5e815f299a24fa018c0c911f2319c62c803130050dfe13a8710806303241bf8be91a86318418588f918ce23cc6368c590fca025437280311532296c3c98feb1826144c521852117a21e241d88c4f2bfe5fa444a97f6948703245788b771a863094630830b11f2319c4798c6d186a316448587e510620dfc5f480311532296c38882750f26304c18786e508b25c643c48c4f27ce326411d97ca806303244798c6d18c223e463387e50616025401896291db23c7c5e8869717fe0ec4a9c978529cd0dfe06488f918ce3164c0180c915e22ddc6a18c2518c20c2c47c8c6711e6))) (q (q (ReplayFast.packedGroup 6 0x3fdc6db8019002e005451289d3006a47cc6fe838707160ec489691129a6f3fdc53f8d392a76006400b801523e637f433dc433087611045188d3714f112768f98019002e37f400a849d14f219ec219843b146234de98983888cf7005c00a80190cf600847fb8a7f1a7234dc710467b9fee29fc69c8019002e00546ff867b105e41626ffc43b1d5919ee47f80191fee2a2c4928a7f1a7200cc8808e211e7e1fdc402929f22260e846ff8b6515ae235c53e86cd0cf622549e1449d9fee29fc6528d390882388424e8c99253e444c977877d20b137fe47f86af119a220c1fb8dfea0b3006400b80151c623ab27fbc03322024f2451e4f09883e4dd277bc03322024f2469f8a3c9d0700cc8634d0f9946232a56dc0332202005c00c8015008a00fc3248e21245a4ae2409c033275d127601993a081eb32dc40940f193be183a019c017002a006407a802100662b6c88140338066444c07a8019002e005401f83b730f1010e46a905923d900ce01980f1220500ce24e945d002e005400c80f50042010c97d8e21106a4bc424e945d088200cc9348a7c808712741da8042893b358432a849c99eb202c736910a81e3005c00a801901ea03c256dc7951c41283e57d86d120b523662d986d11ded00ce019864d093b61dc00b8019002a03d485e4033802e006400a804523e6189c3758019002a005c7fb945d01ea0084019804523e6189c3668a0f14f25714219849d11b1283e00b8015003203d4010945d006601148f986270d9a4edc24ec019002a005c7fb85c516ca47cc2d48e83141e29ec07a93c91d9a3e14784869b1e090dde9eb88a481eb005c00c8015008a00fc68792f1002e006400a8e21093a283c53e80f515b6517424e837725f64f2400c8017002a33d453b88fb2e7e2d942d986d124563ab69828a3099eb2b6ca2e849d06ee4bec00c8017002a28944e980351202194445783b72226127e188849e95b712743288ec8893b006400b801515b612745204adb802e006400a84f506ee00fc7108cf522262b6c07a4cf5802e006400a808716ca29ec67a86970d3629dc47d917c99eb005c00c801514f6021c5b285ad06ee4bec71093c919ea29dc47d881524c60c4444997b5131a12943b981f31d5a231a931c81500321cc439d876b0fee36640334cf5802e006400a8a7b010e2d942d6837725f638849e4840f282e1cc439d8cf50fee07cc8ad8b79094a498aa0bc37725f60c44a08c973152237baa01c5ad12e50dde1bb93e7920234ea507c64727cd0dde00b8019002a29ec5078043076a0dda687cd0f30ed0dde00b8019002a011401f83771a1f19549164a0fa3e637f4687911325e20e7c9e48019002e005401888f5286e49245b28e21146216b475883f914ee37b46bb89af14fa283c4b986970e76019c3fb53fb8d7e019a021c019002e0054021832d2be54fd6220838d0622341a9f3c5bd1fed4f5e387850ea79f2a0c35f82c324e54f3635f85fca79318ac00b8019002a011401f8e21279a44043cb879127914f36710862b002e006400a8045007e4f3401087890f265e4cc3b850d0a1e131453d92f10c6229f43849668a79b18ac68653c9993248b4c3b4a3d8032005c00a803f1bfa22841c583ab0742388451e91130f1609bc10b97929c87205472153c58c9e1afc87b53c39b761f5a9dec07105124f2a9c8c80f272116d62da874113f54ebe71093a18f2244029cec5ff0abe3cca7cac6bd1f294e161e180ed1ce94e0e19293dca68336cc6f750d7a1ae234a99dc3f725c54c9e9938c40a65b2eb4993c79518794c2e9e6900ca5ef22441d38342a59f18c49155011a65a025480881878e4a1cb40c381c8a56f1624287529ba61217f241ec519107a1f026cec05b0e9a1db23abc5c1097e180402d8770867b361c6a385ad25c622d42f182af02e6152c496891900c6253c4f58a6325361d5c071833d1b3a36b44fd4757801602cc3ab529b9a8e16b42f1854b13c612bc25387ff1b3a038c05980b113f61ee4a194d9d9a8e178c2a590e51b3a241a93dc651239d2bfe5c38bbd17b618c406f92df010e2f7a1fdc279079d08761fe83fa81832bfc060821ca197432c0188f78a4ef1cd45f25275a64e2faa936c3f307da06cc963525188660fb48644f799ef232fc60c50c9a19259ecad15009a0122faa7f6cfed18e1493661d8c450fd630fa8efcb21185546a696f85e7182a12bc628518197b60a5c1b851578d36248a8a8c5a32a59451e2208bde9ef332fc7bc43eb883a0faa888c6eb0e4943ae20792aca0a3484c82883eea18b095c2208d939b262a92845cbd517da2644638503b93aa34e44ec8e951fce422c9eb4f879f0e4efa796d4011e5a0fba816ce312b4623527eed62f179e386c5f346bb86661aea7c4c6470b7a477c67f4f87812a06e44b294289efb16f42ff80ef0182007467f95ef0c493d5e0438c46902723244098f5c9ea3037c31d85e69e9b086403b4f2d866a3d5a789c4c50ca64584301889501a61dbc787c1f306913c2e4d98a0b073e30a45968ded01be2fb4448834903e6021c62386551df22eec02681fb18a63b34638869b127a17a425285110ede1c2444a874b23893be632a8de89d17135c26d8c949ce71ba4a214e6d91fa392646388c508423d72715c907081a24b26d6d25f0e821ffa6ced1f9062a1ffc6a1c74313f5341e207918099d3) (ReplayFast.packedGroup 6 0x4f2400c8017002a00d48f98dfd14f23c645188b351aa20e8492483f911422a045458dc113f62494bed834325b203646be40af808a51740188b650b5a00cc880834f04924f2400c8017002a28944e9803523e637f4057817314f23c645188b351aa20e8492483f91ab622840708a811516351c6e089e313f61e1449285e32fb64b64337848703a61504c3541738032005400b817314620c64022945d00622d940199101072e02bc2d6834f279228944e9803511422a0453f8d471b0e278c4fd8ca50bc65df4338866f0e62121c80985130a8238840ec87330e7640dcbc987f70536202c1494173806644041cb80af008a51740188b650b5a09249e48019002e00544e98035078205cc924831d0636356c45080d315022a246a38d8713c60f242f181990ce219bc5208169090a12bc76e8911120e259c4a78929028e038c02581c1033604e20b9c01902e600cc8808397015e0114a2e803116ca16b49e48017002a356c45080d3150229fc6a38d8700ae178c0cc8a41095e61dc978924f0a3d066600c8b312226085c949835f1cde3e120b9c03322024f240b98e0d1f0905ce710804528ba00cc88080af00622d941a793c90032005c00a89d3006a05cc3fb92b911e2212c018880511ce36ec72283db27e105ce2d6873b1352224c4d697b5145227146a6866f25de43943c58515090a08bc3cb902e815f0114a2e80332202092400c8017002a02bc53c8f1914622cd492483f9292902be00b8019002a0dd453b804528ba00c45b285ad006644041a793c9144a274c1b183971ab622845408a7f1a8e32942f181731462118c30c83192026068c05789fb090e388464b86cf284e29f20b9c03322024f241cb88a11516249453f8ca515023704022945d00622d942d68d5b002e006400a837514ee0d3c1e0817308f211dc0b68199045a0a9417e8b7919324a7c889422d808a51740188b650b5a00cc88093c91a8e178c4f18397069e006400b8015144a274c01a8419045a24b44988dc512724a947d284851db91066022945d00622d942d68019002e005451289d30d9e15b453e92a512d22b6c48c84ad30ed05ce1e08017003200541ba8a7709524f24022945d00622d942d6803322020e5c6ad817311422a046a385e314fe32941ba834f0032005c00a8a2513a600d420c84ad045a61dc367851f95b629f2254c3f7008a517414d88f31eba2322116c5ad1a8e178c4f184a90a8219d495280b1033e259c6d7890d19223b74116836a88330e5c6ad817311422a046a385e314fe329451289d3006a1064496924925de43044fd81d9090e241a1bac04528ba00c45b285ad006644049e48019002e005451289d3006a28f45408d471b0e278c96f85e3144e5dec6ca88b511723c64157854b125a24c46e2842d254a12142b68edd0a3e1ee44fd434f808a51740188b65006644049e48019002e005451289d3006a10cc1ba8f85147a2a046a38d8713c60d3c53d85ad0d364b8c5138e0d2ef622d42f183f70822444c78c854b1b5624b421e843f027a24e4895856d28650d3e022945d069e28ae53e91f31ad90dd6022945d069e29f42199426869f10cc022945d0062092400c8017002a28ac53b834f06ea2cd475f4375a226006400b80151a6e26841ba8163030216521a7c04528ba005c00c8015069e28c478c843d087e37fa07ac0f51c9137fe710804528ba3c6400c8017002a49240199101074200c45b285b3279228944e9803511422a0453f89fb194a015c39e873f1a32324448481052f490d3e022945d0032005c00a9249006644045158a77086647cc6fe97d507f20e241a7949694570114a2e803116ca16cc2198249006644049e48019002e005401a91f31bfa28f45408d871b8228ac5188ebf07fe3c7c1c38d51166a0e2cbed924925e20ab44fd91e91afb24147104a2b806644049e48a3d15020114a2e803116ca16cc2198019002e005478c843d087e28ac3fb8d37249229cc7104d378032005c00a911316622acc0b18071083a3e6a515c03322020114a2e8f19072e4f2451e8a7f00ae2a044f18dc11b0e00c45b285b3002e006400a8a2513a600d47108d19127219ec8898a2b07ee10442098dab125a04f434f86750a8a22d2515c015002e00640199101008a51740188b65279228f45408d871b8219ec8898a2513a622e47e386a10d3e1f8449687fd1afa5e4a33dca2513a637bc924840f19361a8434f8341055a24b2022c019002e00548f98dfd0cf60112306ca2f0a9a24b435382ad1c0512762d986d1204e1834244851e808b005c00c80151dee576400c8017002a00d44e98a25006644047fb8db7093a3e1434188cf0492011459a846a8d070e8489640458066440424e8f851dee38844238ff714fe34e443388d7151624946528a811392361c9e48019002e005451289d3006a37fc97d8397008a28c418c83ff21aa114c23c83d112863ab43bf4045806644047fb8db70032005c00a8a2513a600d424e8f851bfe4bec1cb912d2226022477b8e21108e29fc69c88d70d9a20bc69b87f72e36011456b8a2b0d065c3c44a807329253ab602b8ca5198a0404448831d06363ad43084045893a3e147fb8a7f1a72235c36688671502361c6a393c9002e006400a8045144a274c01a91f314fa2b6c313989730ee190c2e28a7b16ca4cfc97186d7055e46ea6ffc49d1f0a)) (q (ReplayFast.packedGroup 6 0xce41c58c53076a2e7c549914b13e20cd4046865101dd2a4e5f68747113216f45388c390522082c08090cf0eda07c463887e10446103c54982a6a6cb1d1c8a589f120ca0cd425f808ca5f721344278018a2934e8c8a452f18c9e192486552d5835a06ac1c44caf97322f9c61981010c622cc2254c09509512c865e38bd5177a2f145e186d10d364db227fcb211d522f7a24bc803100a213c3e6884d10e621dc3e5884b003206cc96a92f125f6314462d936508ca43541f98247092e0cd43c7808d177213fc657536588ca4c8619383f2a5f7212c4028803109e213400c92f125f611944028803109e1f3443988771096213400c81b30f964b549788c5d18a643541f98247064e0cd424b808d0f1e2eeca5084ff89fe229297dc84f109a4bec00c5313877213fe136804f09fe14142515225863248948094d6f9ade2a42978c87325e24d949898c5d2642314a9b2c45725f6300a55bcab715454c8643992f126261e3c5dd93250f1631ba989c82f0fc210cc9b288d4a5f706b40dd882f0fc210cc491869700454bc66288c5b195e1e3c9928bb8a5ab06b40dd805b00454b46637878b18b94b3e44a92b98fb216143ee5299912a171c2e292938fb21f7c2ab85368d0f1a1c12b45c98b92171c046528f83760062701c40f1c0549d689f83eea4d3115496a5263812a025c23448a3914629ba034c33500d1493e74f804ea4930fcc1f681b308d548b641a8f6ca3e730f43c98c40a393117422d80188dff1bfc00c5159970e2e548ac8b96a3772f9c62b8c5f22b30c448e451138ca23e6c2fe90ef137f03a40464449889226fc046511187664c5410b9101064a01ac6c081190c2e3bfa881ce05267d440619283b300d6024c0db824101352c262d6863b25be178c15080dd01ae2c226b5c5cb1ad543561489746a18f211c22688d4a0f31cf483c50c191f24dfa85ed7c917fd416e2e185c1011a22546e55059896e141a811d67918d93fde5cc863718653e968ed8c35173618d46094f9ba776511a7c2c1ab0e4d3c663b6876b0432131c03b4ef781da3b7636085fc9d7f2e6431e8c22818b22640624ebda8c62e6c612863b182538de96f869b1c6d3ab634d8c2a82a317342e5808c812305445f3408f9066319a046c08d0122023c00c4e838d36521a737cc250d36310a722c72b0e52169432b4e218da231126ffc6430c4137f67db88411dcd36eeb6a8bf89afb31b463d8c6e9a6f16947a04cd38c6e3af2654cbf306322f72017d1111ada1bac3608115005d326632790f696cb23e437588ea966b16b49974b3195ae347457d4af793ba2a4256dd3ef2ee103be44c84bf01dd29f601c803b054e2c3a53dc8d305b6235a53cc0190dde408a08bc6ed022d29de7248d110d8a108c46445e197da49d4864932120590d566b384c51a3e1784288871922c2180c44a8354948318dc4504a3d881e0ce4325865117ba2f6c0438aff17be282c54b92e2938f1d1c40588c50ed6157c4e34a3197660ed45f24a25802623f43c283f701ea3cd46f689b71a9a26bc2e88f35010e289431d84af01be42e434b85e700ce16b48484a2b8f1230f2512cc09102630324e9c3071115204e39994028fef118400c478591921b147b546f586720fe41a086f515ee593a37ad87d183912863ed8cb5110e12842ce85368cf730b49688bf68a8353fc473858b11d1147e2b085f88953025c235419991fa0662243c4af171510661d9835a86eb306c6118bdb052e20d4507434f8ed2180a116c5f90bfa158442d4199883e2324116819905271ad4043422d883e231c464856302e60c9c00d822d1ed601dc90580c327c908b6038818b2521066620f88c71192158c0b9832725320adc7af80772db2062c0f0929082e70c9c20f88c711920f1c688882103025574108968a808b2fbc6038b8b180a4b3c5ec403f8dd61bd201ac7f3082a22da010c6a30fe222d200cce21002b005488180330f32440200bc80b0e8e456200ace21007e0d3c0b9804528ba006400b8015249200cc88093c911422a2c4928a811b824b644e4833900622d941248035004216cc0cc8f1914625f6c1fc913513f60d0c05889048043005c00c8015004229ec0228a2b28b9066653f8ca5007e00cc880834f25de08c4ba98057150237046c3804528ba006400b8015249205cc7419793004229ec0188b65279228944e9803521e6346449c8cd30cf641ec53b87f711e6417201fce21006644049e48a3d1516249453f8ca503324bec74197932226085c0b98017003200540108a7b069e0114a2e93c9144a00fc4e991f31bfa09b417a92f108fa07046b68a7d02023ab411883708333092459a4173849200cc8808019002e00541cb83a1166a29e2057c1f7210e27ea010c04528ba005c00c801500622d94057869b14ee23cc34b8033220205cc889929f24e623240109243103e4a3a0b9c03322024f240b9839711422a2c4928a7f194a2a046e08d47008a51740188b65015e1a7434c85ad069e092400c8017002a28944e9803524924bbcba992d91262260c0cc83450bce07341008ca9095e041428f987683330114a2e803116ca02bc34e8019002e00544e98a250d320d3c019910102e60e5c9e488a115023704545892524924b6449789a512ee29fc65297530492037cbba847d1f4a204c1804173808a51740188b650b5a00cc880834f0492) (q (ReplayFast.packedGroup 6 0xc442674523a496055c6b58335101e1124291808d00b6062c2e6867e9f8b492c0ab880f101a4c5c90d90d50f9e3f1434a8d6b0b9a02327e2d24b02ae203498b90d5064e5b4c7e294e50031486e3a3921b2e41539619394e513e1148e22494e50a661a540c0815f00ee148c04655658b5618bc64955618d46103c5458925150237046db97171272029c4ba860d0389285e31785ab142e4a8219ac33306693c3e1fb8f0e9ce71924739555d8d9a58d2aabd1411769552e3c68c4ca07f1b4481f8ad6aa8b1ca439786ef0b4d45ae8b58aa4a513467458892890fad54eea218aa287370e6c9774237886608da7b5c8c90d923daa6f3cde7068154e6896840f1fa143fe6f793f50d2e43fa6d4c0871b520edca9c4da99b52021a3bbc4410eed54e6c15927b0d565da2a7ed825170e0e7c5de4ec588822f5273bcd392059133e64d840f099e3b126dfc0871b7e23f473b54fb83120afc1ab84289b7f23f41494d1b8d9a4312149c293010e2324a008d1b1b7d53d622e8018a9db1e2461d530387e65b4c14a4821a7fe3d7c4109302818f0cb422c8c8711ce162ca42885d27c20bac73883f50846031c0b154eb8f2a2eb2a66c8fd14ed0bb61768244a53312a493692988dcb0c441ce86e49bb30c442208dd89f771eb45c14f3b94164b7a57bcaf70ce1228e6208c1117322f3c5fe863b1d610dee1bd8f3b0c9616f42e285c70b9216a411092b1114a22ac1dc947b114647bc9a38b0521423eec22094cd2637172444c88952d7e2354148882f253212a47b94fbba3de2c149a380df21424324a6694e7081e4c6c7dd54e7aaca316aa66d2450c76037c5528cfd1416103c8d48c44a96f275c8b14f3b8c963cec4808ef0a7ab437c7184f03a7aa3c0c5c253d5873e0ea45d0531b8d362b745918b63178e311c9388bf486f7171c2e494cd11ee192c375803f11ca4c6ca5b858906f54c6e37593d5263653fcb03437b8c4e0dec454537d8dfa4df2a66c6eb11ee23a2a61c793173152e642a8857003152be0a783f4a6d32f3c9b48bc8a9571e5460f4f8f8b8e007c00e8e9f0c9a139c1da86210c4a06e47c7547b8e9651eaa50c0d32fd1524e3c98c08a49f62141db924ea8f3307c3888c20a8bb2e1c5c297b917114ff628c93fca87b0c4c4d64f51970612bc7a85415886a4892980cc3d0b5a307a93bcc090b5a301292dcbad0b5a2ea2871cb8d0b5a2e4284ed5951851128615a82bb0941374e6e986bf2e964f3247dcc2d0cf616cc61d426391f6230c1314dfd812a024c430426384c6524a6cdca9515c65b6c3fb4ce7974a0c4c5d0482388762fd2384cad7178911d6068808c84c7098c47d88a50c9619440438f7884c751741e188fb1b36232498093250e12432440288a50c56229c1c59415268606141fb82630c96230c3288475135e32944b990e324ee537223ad0c926861f844119497213a224c4d68971138a277c66389b12a622ae467381f308ea2ef46f68b8688eb26a44e583cf07a2224c4e289d9049248941b697eb0446066c92d82f510fa11d4395809f0d9a4d846fe8d352879438e9a18ca512e651e4a6e509da1c6208c39a8b971bda3082673c7631e364272384c8fb1b3651741e188c9030a1c240118ce68e1327343848f4095c72b8c4e68acaa92f2f5c0b08bf0a1c7438c5e44d9ba8ba207413188051b35525647381bb11c9524e1318f44a91330f43c68c08821f300c1898bd48083043c02054798e6a5faa022c78d008951de22594fca8e730bc3688c3ca36746cc61d545d91f62314463818d114a1b0c03b82bb0ab71c4c445426391f62054a2e88a7118a231c0c682bb00ee157c2ad877304c654b2a37cbd5170a2f1c5df8bc5177a51ae368922aa8bb205447d888b114a1c4c462544785de0b8444154439b0e278c45c867107ee04f41f854338e961daaa16cbb30fd62eba715d215002238ac1a44487890e2e32a0bc6d11fdd500e5da8ba51d5e2eca73dc6bf2dfd15a61eb85690ce92abe97f878500b62aba730c1010732398473d9052802f005cc3a53f18202283a988d00b0b9149be00f874b24dd4446988866e81cf039c88853e591fa2abc9e184271a210cae194832b01194f5e9eb8425084e344419f53d791e64f0a19fcf5d24e505ce0b9880b25fe0f1c007818d067d4f0e46388c910423d729dbc0e701194ebe4108a42939b1bbc4e653658b9e2db28c8c62b0caa23dc3258c051852236460c518faede2352876c5c92cb93b46b3588ab0ede1414027401790222314671855f002d273637880188ad327844e641ed8ad25b4c0f68335866a0232412ced1177622944128a71182e24048c84ed1904a300c3a38de917da43b43b5876d098e12fc0f98215041601dc04680e90bfa1a5c3648c711da22b9a876c82514e2305c40194a29da30e3c5cf4a718ca63b42412cc030e8e16f45388c39104a082c5cf90cf0eda1dbc63887e10bda10149d78de9152e2fb474a8e2c904b300c2df83130e8e0ce45dd882518e210149b287e1231e1dbc0f993af152e26cc8768340a75f22dc638518f900631ac8c78bbaa6cb1d1c3b5876d21622a8497385850fb120963a3880b219e1dac8588aa125ce161441240ef98a603bc19c93650b7e29c49d093a3900654d29d0c2910e8e1dac96792e71d014dfe20787e11006492c6358c9b153a249434584331f222a4e0bf962681df) (ReplayFast.packedGroup 6 0x310476780df07461a6c768933e9dab4c0461e8bb1104a2e5499f80df07463b4654b8a0b136617a4252876f03e6380a657c0911016200c3f0874709163b3c797838b0f2a2eb46578b830d362a5c06f840f141626cc1a48ed50bd13b3e2d485ad1e222fd274bc8032875242e48593a296a32e7c6388c290d3622d42078f0b152d03c67bc8c4517d6309cabc8b9d186e270c08086310da203c249dc0df0c764b7a290cbc721be455c5e14069900601a46b141e399363aa42078a9101ee20ac69c86cd11aa33fc29040699006242c40580e71da239dc0f180688d172d4463841e3aa66078cb1645cb9d8a2ef20f1c44124b901a6401880b01ce242c7688e7701221f8452980691d2e2c846238bbb17da30a434d98610df101a6401880b01ce242c5298ed11cee1f8404885cb03c612e419a87690e8e4994034889b07160234345829107ee24ea73bcaed16662dcc6348c6b179e2e645f393d91d9d078e3f0880310160244073890b24963b442e5874720ca1dbc0f181e11526294c73b8aed16662dcc6358bcf17322f9c767d887184539de401880b01ce242c92587e101223b442e5874720ca1dbc0f181e11526294c73b926511360e2c34583f725323e42345c8b715222a7469c892526361a2a549c4331526494273bc7e11006202c04885cb14a63a5c5908bed30c24dfa2e5d835241e0ebcb0090c92aa622dc2e58ecf152220d473b4b618e8e3f8480f8b610b7a191c1978331163a12fc96e501fa03e2b6a0a7c14f2c4d41b65e38b4d17e9407e32984c5009a491c5384fe181ce2b6c768c3b91acd29e6ae895c70c1e37dc0808b8a9407403c2308a78921723dc401919f1149039e401874701ce242c1928a031da13cd636091129da3467c6b04dd991ee215c22e845b14f12c6610881f09217242c3a392ed15b7200c6b1485791ee23a447388571399242e073885b8caa35821a7cb1916720232073d24b101a1d1c4858327262e0d3c1d98e3301ce0d6a1a7c74712160c9c976880d009a4c5c048880f2496202c40187e115b643b41a78ed1086649446d5828f10b6053c00c95430ed23cd492091471bb23f16368844117b93766768962f162a3764b614f358caa16642884ed182aa3a5c6388c5d17da30a46238bbb173e30e4080822b16521a6c1b8917b11693a5e58a883511aa37665518d870f2a32be5dc8ba9267e2eb258acc5b17c6307c767947326d905560aa8c6a869f03b43608651069e550a56dc3270e8e0a44108893b9f225324924490b9216200c3a3893b155b19446c0493b8ca20d545018d629217202c04888030fc21d1c49d83251216280e1db82171da124ee405809110061f843a392ed1217242c7978d6292170e2c1d990c9241e0ebc2e5882512161a6ca758c40921759bc49d48259d9e307a2e5c8b512462a5c54e8e95124a5fc441a8bf917c62d145d84521906a51ca1d7cc5b2a163a5ca734155984632bc62040f390065492074d83318b5034658a886f0119024640180f3012246b429094cf101e55ac048880b075e492c06885cb104a02340aa80e91aca473c386842b22312096407956b012216fcaea882500320ebc40180f3235a148450181e31215280e50180909217013c197966107762ab2412d56b22910ebe40780d10122172c2df874716320eba290d1ad203e319a1d7cb3d0119024607988030e8e242c2908c6728ca0e2c1d78bb5270602421d7c3af17311486485838b104a03cc068874715b631642908bd10f2a1e4c5db95ff18252b6e485838b10061e443d58bb123fe31fc1d38b949217209407980311016200c068924b02ca1f844858aed16662dcc6348c6b1846319c62b8bfd15b622dc45a84070d4624b45328a7f1a72431c6199565208a3d9449c4d6b82aa023256dca971b6e299675f88a0921703cc4858c59183e299454b8db7254220946174a659016316c0688bf90fc23c7a485c0f301a2299401880f312161f8440580f321e22b6a66fd315276e0d6a56dc79118d929963c88bfe92772fc46118c29213a2f6c60f831919bd2096079880f2ad600c4925880d1016200c2e286e12baa1a3c0bd890327311a1610595b08b9b60d49ed85cd0f562e922e6c48b20d9172e2df8535097e2b6a291c5ab0c5e24ec95040f3901e55ac079801b0b9a148a079c80f2ad603cc04685cb0a47444c04340f3a496148c079808701da49ea291c80f101a216c93d808681e703cc2df808681e7203cab5868f0d9a1b8466d808724f6034c06880311016200c3f080f30ca207b4291935317a5148e7f08f35219253f455290eb1d2a55e20f6c82517a903460688d6b010d0346291924b02ae00c440788030e8e1b84ab586e70dc60064147921b0d0a14d43e583351ee649a4a4d8de501a231ac63781ed2d5202320f6d4c704161eac5dd40d18a461b9c371924b02ae203cab58019243614d419a828f0e8e1f2c7b98de503da0fdca4d92690d0a1b847e2880b10061b345328c6917a62faca74811d01a20234a6381f3041655cc6ec521ba436537c34954e5a7b631aa90dd62728b633ca532c7e10a6a1f3c19a83f507e610cc5324d6ba496055c40785bf27de1a4c29a867f866a27c2291d24b02ae148cb1390d5031a1a4429996af0062202c401880f2d72021c481818507ee35ac7e287e10e8e5c8c394862b0a02503c3b78b2920e607cc7e38bd117d2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x884995485b9d92216c5eb808717f22fd45f88bf72c2a2e2432a916f04c624046008ddb0d36580c5df8a971e77037c79d516f8caa2ff46f493b49d9318ac42d8bd71aab2fe45fb8de93075216e0438bf917e22fd42d68bf70e660d8c42d862b1aaa4d0c4b989af292e58047668c009aab3514c1d485b97f2021c5fa885b18062fdc5f883630b5a1ccc5668b5316264ecc1318c010d363b2445a8a272e0e1fec498892f257e2a948f18fe7205a1b5c6aa485b90b6611285ec2170fc243327edc8f7114d06567ed8bff17f642f48b78bf32bda2ffc47985a5032a2734429906317ee3d04b884195a53e2efc4798d9b17ae06545f88bf90e7656ba8b7d0bd11e61baca13803f0c9245bc6cd85a508c606b4704516f97fa3f6caf28bfea17b42f47edc8f311862fbc1319504894300c4402884b00ce1b147ae86c309421e122bac575059e24e277ac32b06bd3b265f8869b0b5a2a5c50580fd0bc612942578bef1d9234bc7ed8ef517e53b26697865517e63b243688c02a2af08547ae51498f2e2fe22f8c5f10422058a88cc6a5222703746ad5103a5422a046c386a3142e152c45a50f1944e00844969715255223527b2c4451ec943be41c90eb8886235219ecd47067a4b7a836cbf70f162fe2832c8f31406403c81dc9cd11d1407e6bb8bf304c630041b1803117ea3b24461865117de2fc45c4901f2ffe543280fcbbf26861ae27f0d24b1e313e1e32293a687f70c6448689091dce111c1fd4f69936637b20a6c041029a11d279ac5a70af61ba46ba4ed582c6226a674c3a919d136c68558db09da30d8c81d439b871a0e6a6d6c8cf3051031e01880c6800b00146d64a798c0a29e2642c02719093b3e3c8965e9d2f058c88946f9873a1be2702c1b5261d380e0b18f3499c3007ca3d4caf873e380a41ec73b107921ee172887a96c305646704b21a5923da258cc5c92b3d2c561948b18832b1afc0ca43eb864e0faa15ec6bf05792bfe2e491c48b8700c49f645c1865a49a2198c5c121dd058e2e0833081d70cbc0b1408d81d602320a9c153011905360a6808c82b305640464113822602320afc15f0119033e067808c8663170c04640c3818602320b1c3310119032e065808c815b02b4046401d803a058a00dc01b02c5046600d811895272ec43d78c0c94972e345c892e3173925f65d6869b1751228e70292e28a43555c267c791289913363c88b9888db082c135427f837e1c9a0f6cc7130661a2c46a41178b3213a428340f3901603cc078c0911016200c3f0874701ce01a4077811703e207b462d8c45184e30dc63898330da23db455280fd2c86305432a8de90d1603c20f6c1ed0caa37a473b8b2104fe11b46238bed18722e7c18886b888db2c5441a8c9b152e2a445058d3911aa110457f8bdc84ff30a42668bda83db07b49928de90c5609fc6118c1f2322306a13fc46d04fe2e645cf8b8b172a23645c8427f88da3de4267869b04fe22d45ea8a97141624f2267cbc7081e326c1cf8a4b152d09fe34d86d122063c1406f919883db07b413f437599fa235213fcc29183e30645c68c050c6a0dd20f6d65703da09fc236cc2b171e440c06f8bc484ff3de465741ed9ef231746238c390d3607b20f8c7e11006202c92581650122039c03480ef0f66045c7bc880d1ac223dc42b8dd90c56195499294fd086653fc9a185a72a9e580445b8a9715222a74505895d13663a544d48d25124a544ca4b953107a20f3cb85847908ee228c0ee819305f20bf413f899f12fa24d40e282a11bda2f020f6cbd517da305c5cf893d09ba281c02b8f6283c745dc617411780d203bc12480e70122492c40588030fc21d1c3a98d770c9649946f4838b14de045c44c85c90396082c0f681e303e20a445498ab7263507c60f193432192580445b84cf152e2a4454e89b31d2a34e449292d914fa11e423b820113024be20f6cbd318b62facc198b9d0d160c4423688d5044633f40f883f90522300208bc0691aee192c6f480ef1016200c9328a6f01ce045c7c7867f219207b460094e717a62facc1f8b9c83db039c034864b1bd2045c7c7867f268603bc6bb880324ca29bc1c580910fc207b401481e32192580441588b70d9a2a5c54e8d870c4626cc74a89251ae603dca4b96bb14fa5c2cc2c41ed8fc2200c04880e701de01a46bb864b1bd249940f68a6e822f01a432580ef1aee202c401926514de0e2c6f4809101ce20343f08747022e1dbc0f9852103db078c0f689f08a432f4c5f58c270d16624c188916e83db37a418784ce83c7172c29041178c96132400e849126c6045c31240ef80d2039c9258a7101de191c7be8de91f121b047c391c281df03bc0348a7101ce0244407924b1016200c3f086c10ca23cd42fe822d1bd23584069818921aa53f45b0934303da43ac83681e30b662f12077c0690e8e170c2e0808d04161dbc2f68d6100d21d1c2e185c1011a082c3b785ed115637a42de85a914e2039c048880b10061f843a98b6103c62f5407781ec83c732bc5e28bdd186611040f14caf995e1b4427f8bc6995f5b0c5528aa301fa361c53c8caf0c6a326c5e04caf99362e125b0cc6918e2316c6228c15173a30dc56dc63511b129c682d8a7080d3492c5b080689217234c7f7951e80d3202c4018a5301ce200c8d0890b00d2024440588030fc21d1c56d8e971daa32bc2458bb51732) (ReplayFast.packedGroup 6 0x1b34475885310a200640c88fed20122e0c94b8ba6a01346fc13181611c9e54c4a0a84351c5a1864118822f2af22e145a18b9128ba0414b6690ab0d36346414f90d89fdb2fac5c38bdf17b62e8c7588e4f17793f8e0b0934306325ffc5d14cab914e058446790cb07161cec59294a689a3215c467864b0ca2432c31588f7006230ac60c8b8f186230bc39d84d1113e30cc453838b148e05847588bc51c9e36845d58bdd164b08aca0a4a4791ee58f481d489f8c9619540f144d18c9630bc32a8c07186e098cab44367a9ea23a2130d13f0bfd04e62689301164a22c409c8f530fc209841b3864d12021694c4088af111622049b992b710c10d9e45881391ea62c9448088b102723d4c2689301164a1f84143c5a50caa222c4578267a6e64042130c8b102723d4c59288f509a2230c9804139a0662c94268930111620a1c7f68031249a41243f085a511f23d044e98881139a214497e8019261e1a6c2d6889f1c1a4bb409c864926364b741d68e871ab64a2c54080d3061e361c45c958707ee11741f68fe306bd04e645882871fda2c94268930111f216947a089cd0fc22204428801913a64bf4987889f006249342d6882f292e4ecc824872d037e071c0d681ab00ee4b74a1683ad1d0e14442838a81150e2a24023826104ce134c4fd8a51079204e41c3878706ce402244fc63d25b90a1e9d9828714fe34e46668a8714a22a0452b9049148e4fec3c58c4b16ce411c3f98f3f1f2638c4222889f125a4d4c8fa89970ada5bd46e7489f89a24c0459293b30f16312c1438a7f1a722a046c38f930b4a1b344588413144e22e498786970d42193c393924d2dfa35923f5c06d28990a1e143930f1d0e4b72143c28711420eb496e4287913e0a1c9848a4125b90a1e44f862b27661e2c62587992066233c2689301164a1f8445885a525ba18dc98d8cab268a40241438e19155624943f58dfd0dda221417a830708fa4eec13f47eb89a24c043158b250b4a4b7431b931b20b20cac3f5916f00311fae52393b30f162d9c9fd8c4b0fe6411c44f828713b624bc4d288b12012386455589250f3240cc4678b2510c61f8416383050602221423b900d05d60fdc93687eaa68b16943158eed22de4f24182944905e22212655c4d1260218ac59285a525ba18dc98d905918961fcc8238b67164e17449d98a4727f61f8497694d519563bb48b793c9060a08f444282f105d64d14ac7832d0712044c1f683f5227e05fc8e7801aa0b3139c82c53458d0638fc4ed89b3025e24c41a18349130645d618a8200a2df1ba49c64eed8dda3bb2655d4d525da312c3f9904716ce2c9c9d99049148e4fec4589009050e4e8c4a480a913b608bc65544d1916213d426891751ea53df622298b89c4f4d1445c44d19efa45bc98d84f51c4e2c94480942d1d661342a16c0730b46157c9014f7da2de192c98d4e27a9364bb4458942d249a45bc98d84f525ba3df498780df0d3618ec713549b89ea35147a2542d9b52526c9d9516fa76622c48b7924d0f3636a4a16516fa766526c2d988b122de40249d984dd20922c9496e8f63142a03f455294df1fda5ffcb7b92eca9bf0a1c56b516f89ea2c94480916ea99f2404992549b8f3650b237fc6fd0dfd4bf69dd92fca92f16944454fb98d423ee2a3dc3111b2e2cb2a32c8f91e86273447249db882623540548aab02e2276aa26c30108f91fae5fd87eb17ed35060b88d40a7f71fec3f88c4aa7db0b8c00c53d9948234f669e8f6ca76b220c7ec8860a76731243f58c54a74722c48048b6715c22c9c143839a867b1a6c19e53998f6a19ba6a1c31b1a854dfe27a91758f4645d29a9d35318961ff465853538fe61facc4d4afd8db62bf298dcc310fd630b2987cc210fd63072980cc0f0fd6302a976d88d17914b765cb87eb17254b264e688eaa5334a640d8801aa53357a40d8801ca4d318bc644525d91fe4fea8a4cbef02c245245ff521b87220c44229520f88821a0a8ffc6d7088a235a8e2c1612fe5467e20792e2a333416c9d34f8d83e6342279ac1b7023137865a0808c96e319442de930d1dee480c4cac5591e69184636c899482c32dc45f8808717ea0584308869b00263002308d19902c22fe432a86110f2a35145d2461182c219546b08c0317f246645c48b71010e2fd45f88bbf1bc22fcc74f8611076a3e326f0d2191bc248b28cccbfd02c2463e48088c282c3541c0b08b71010e2fd45f8826318021a6c48082211b422fcc5c48bbf10b74d0490c416197f22fbc0b0864b1a1a540a308cd0d17fa2e245fc8bbf114a23f447b91992c0230020b0cbd717120e545f78b7117e218ec0278bf9010e2fd42d6885b17e6556426e879b0c222e9450a8a1d310a37044b089c5177e058409380df08de45e28bbca0310ad2dc65fc8b71174a4f9ca974b71a31e2fcc5b8822117f92dc68bb83b7177e463c5f991d7180258047598b7117122fe447b919997ae300c864883506e9463e5b89177076e4d0c5c48bf917ae4f9c5fe86511ac2300c8648835231d45de8bb89011ace541a8bbc651115d407e9c197e9262a35563a4808c90b72fe45fb885b2c2e3554a1296149aab35545eb932b11ea407a764cf890bfd35566aa8bd71d922fcc99582631802300c42d8acd16a62c4c32889012c2e22bc5c483b7093e2efa6aacbf910b62fdc6aa86532c2945be9928f449d93)) (q (ReplayFast.packedGroup 6 0x179c32f866504ee09ec76f4017808a005c22f8461003223dc32a93251ac61674428945683c7316c35c8c56802f04d40b080450866233c32586512196195431588f70062078c00b895b137a285453c86cd06e60e5418c83991c9e6094abc8dbb2a6238b4a898fdb16862e44367869b29321cf425397b48733233c8658399174e2e0c94b8bb08733058418c8d8d24a50e560188bd917c6297c1248e4f29fa3fb21b9c135008a195432888f704c623942a08cf51ff5005e0f1864b026a05844678651219619540188d87002e2f6c5ec8bdf170e2f8c1b98be5271233d45f5437380622f7c5878ac9169e29cc655934327ae2faa00bc9c903c6192c09a8161008a10cc46786512196195431588f706320dcc6068c1f172a27ec00b8c550b6a1d0c1ca8bb11c9e2f2c1fc8cbc872b04040188c3d16d62b94595831900920e6466289c30792277c09b8ea11562037c06b83fb17964f5c1ff8c5a802f1944325813502c20c6446790cb06e627ec39881e3008a195447b81f1297a36ec4e68e9511c2276462b83951762005c5a2950e872b07c45ca8651183e37046a381350caa23dc7278cf5207a37c45e5437383c604d40b08045119e192c32890cb0caa18ac47b803109a207c43a38373297a2e2c71689cd072a3a5447089d91822227c7278cf51fb6305244fcba7168a305400bc173002d134618c89fb0e762c248878b9686e7078c3258045119e1944865865503e21d1ca5e89cd11c20dcc3c984d086e701140f1874703e252f44e688e1026a058450e89c51c5a530a0f1c64b026a05844678651219619540f18c0b18922f845c984dd221e3d8a0f1c64b026a058446786512196195431588f70062078c131889f0e66339c6a38dd906e62f6c5ef8beb095e3a0a1b9c62b0c96194432a813502c2078c47b889f19ce1ccc46790cb06320dcc52396f29bb35e5c5ec4ce7937a1e345c58e2d17b1227e1318161119e432c0188c0d183e2e545f18825095e0c64bda889f20922854523c8e10d9a29e20f1c64b026a05844678651219619540f18f0d214d227e60f8d472de6521c8d78697104a4bfc5e54373942a04d40b088cf0c961944865979683c7315c5f384d10e660c6491a4135808a195447b845b08ba273400c88e510a2291c8748a4703c6011422e845b003223dc4e688e510a215fc22c84330ca2195444f917106e606649a48fcd0f3e2e2c09a8bd8948f078c47b804508b62734472845d003215fc22c84330c96194432a94cd2a9e393ca8748579ca230c235cc8b118aa209476c44d1ab9e30ca0f1c04508ba116c00c88f7139a2394428857f08b210cc32a86510c96078c6198c5718462e646088be70f3604d45da8e4f2411078e32a864b0ca23f340f1864b008a37640188651119e432c22c862b0d72134442b879318a9215e3c98ed91c722e545f18a9701fa13dc7b146b98caa011422e845b003223dc4e688e50afe11642198c0d17162f6409a879519ce2f02268c8b10f262092022c64b0ca2195431588f710ae134402288e7148e23a4a4289cd0dde1c0c1758eb70d72393c6b14e57981e3eb460846b9919e432c47486cd14f228546a389df2a121ae490494a922b24ffc46491af22e20fdc2578e5717b11ae646790cb14f228546a389df2a1200c435c92e92376456490c869b29253ade196977727c11ae6458803118ae2f2c62a8c1f172a209490c8a0b2e39011632886550c5623dc35c80451d6e05840188d8d1fb61e4c5e58c3d183e3ac45ca4fdb98122f046028eb117153ade75b80450d72058442b88cf0c961944865865500623f6c50a8d471b0e31543f28c0d16563f8c3a193069fb73adc42b8c5511ee368475b8be30d7201143f28fdb1b0e351c26888cf0c961944865862b237e3adc0b0865500620c644fd8743181a3f8e4588ae516d630f460f8b95104a23ec20388ba9fb726f447b84d11b4236ec75bc6b90caa23dc3c9879519cf393c5d34b09981e2e5c94b8be491f71a6c58440458d72218c32a94a909a23adc35c886310ae233c32586512196195431588f7006223a4366870311920fdc6738a792a1228547ed93e5008a23ea7edd34325d227ec39d963a99cf218c6734eb78d72218c0b084d110ae233c3258651219618ac47b8c5b183e2e5447486cd0e0623241fb8eb717c619546734eb79c3e395c82493e517951ae60b086b918ae1954608954b10ae317c268865518222dcc5768b33173200c462086511846233c32590cb11ee3adc5398cab062631a49f28bce9d6f304426e8a151ec62f9c673d3251ac532ae34d8d471b0e29cc18f8b09080e1fcc45d46b982c2215c32a86510c5623dc01882630d72318c62a8c3f181e30845cb88a707163ac45e697ff30251ae60b084d10ca223dc0188cab187a1ae45e58ce7063236845f14ce791ee192c32884d102c200c461e86b91796098c4128c5b119e432c1ff8da11b76582c4de8d87139227ec75b88ba8d73098c1898c5b183e1ae45ca4cab84c6058426888cf0c961944865865511ee00c439d8cab19ce3f6c1c583b3311e0c4cba183f9135e0d0c804879b1fc63052804cb9101be306a7f1cc050d722e2a673c26309a2194447b8031114e0ecc1da8ba11772339c5d68ba90d722e0a655c73b04c6058446790cb0c5600c46558fe312e626b444988a7140e26bc4ac89df138a273c1c58a792a26) (ReplayFast.packedGroup 6 0x1e24a3941e398463e9c610409b8136078c043854683c7004c04d8fdb2b0a021c8d08a531e0607e45da8b992bd6308c6208c5f18ae010c06f85ad0d36103c0f1873b25662a5c18b89b3123a32ba0fcc56b124207e45238c1e9243291c61e456b948e31520fcc69b1db22a744928a9113ba34e454c8a6d152e26cc3f285ad081e291cc078bb1172a2b9459582ff0df2458c65793eb1be2481c438844303f215ac75845b792424cfa2a3c0f10e8e1db4845876a8137021c04d437797322f9c7168c3281373f6c04d9585002616dc026854714a650ec7288da70d36225433c8377176a58bc62f8be718ae134c46a822b1d26373a728ceeb1881369e5298b290b5a1a6c33c8bb5173258bc5f38c5711aa248c1158aa51e0a369c5058e95094a215e1b881250bd1151e7ed809b2b0a004c2db8547188a2fac6138c37173a18c49f845478b6e05547ed809b2b0a13d472883af1f8a23545518aa71b0e29b442b8bad18562b7461f86d90fca0bfc2a3887090af1b4442b4fc59f8a451a0aad62f02a9394604d8fdb002616dcb258aa501fa2a8c6c38e5112fa1e544124e5f987e1a6c6104e51916a55bc22081551db230845cb8ea51861026e2db809a8bc3167c2618510875f3f3c60c409b8e8e01a43b6876b043208441d784c300ee12e4254809b262e054c6d5409b80261d1c034876d0ed6086410883af009a026c3ec85890afe195428743af810e4b9cb0c409b82c2021c7ed82751cbe4eac04d8b29075e0ffc2f097f11846310472889bc8bc30ffc2f08bb112fa20d4b0445e185fe44ecb6785e086ef19341bb86209c97392c04b92e6a1172a8426184b91f1141be3a390cf101642c43b592e7098612e404b8e4b1f11411e19a889aa07b12fc33f4419a5c6106496f48f78b7a191ca148625037223da7f6c5a31fd93f6e7ed9240a0331f8445d48a39852021c06f863b1146311a7b1cf11065a2ce40b182911f124b3c7b1501192f207127f6c6bd24053f8e0d9801a869f0c9c1a78291196a43527edc8c318ba2eec480921c9f131f643ee85850a6d3d8e38b8f0a9eaf1a6c78ac6d118f53c2e1f684571de3115400c4eeb810e4cb26b7c087188934262208d6f2c512d46188897292773bc46359197182e24ec78a8bd518e23bac54b840f1e162e7a49dc93b18723c545ea8c7118ca31ac3f28eeb152e26cc32894a3182e103ca9a8de917da0c445bc838d255a07cc069927b1a12489c39a8c5292773c5449d8eeb152e26cca528c6b17aa31c45cf864b081e0e7ca9a8de917da422c5bc80d303e63424908493b98ca31c478a8eeb152e021c623893b182e31ac63887e516a22f5249dc087188e30a45ea8a0b12762e7a78ad5351a8a31ac32a93589dd754fc7758c29304631946358c711e2a58a45ea4f159dd630a4328835529493c3607f80fb19293bae7758c711de331ac00993589dd7319463587e50ba222d434d8f5693cf279c25a4edf980e30dc60c8f1518593ade046835a81933adcac2801701913adeac2801718d53ac649993fd12d2051c33a4ea78b5a29ca741c13d08e92c9662b873b164939466c392e29bf73d9468e8cc09be311140e094609b1b475457d468981fe42da224c32d049a16fc788914d0892057c2e0869324aa0064a9e868881eb23f407a45c78c96171c9b186250dda604220cc0d3083135863d68c0888330fdc20c4d55a76e11d2665cccb2da61a3c34985830031332e0ae8cca9a9f025c11c94c6906720cc7534ce7882a469490242f7913217e2021c39d05ee110c4218042923b07d40fc839d07822dcc5768b3319ce1a7c35090a9125a146c4cb827d19ea2a8c5558a57124a1f1c9548445123933d68ff893925524762673cb7315da2ccc0fc839d078237bc5488a9d1a72277449291ff19ce094c9034ce7a7fa19d433781470daa4062655c6351bf11d5e89f905086c30d743ab83608af3039400485788d9f1b3c3698ee688330c9420c4757912e1d5c19545f79ebe10942fb46c98e9635522fbc6c91ebe344410c85f706be225c1958b09897e1dc22fbcf5f04321b2468885f70ee25fec6aa4ab180ea207c6fd4a5f9742297c8374a79939a0d9a52fc3b914be3cbc5e04a5fa1b62e82523c40f0e363eb43c88a9914b62a443f2873b0f2a3fac5608b47160e2eb492d8bb70a32146c52380171775291e69c90ef12e647fc18b83151929078e45881e31bde25f4523869b0f2a3102523c795184507b60f68c5a913f16f4325889f1d66291c38386bd0d8233fca148d2723a217fa523c89f261a470c5238491099601cc5aa95b91f11291e8e185bd0c964d8c31286ed1de24efa50ec7891dd5270e0558b55163123de9df9811099617fa44fc64b0e07351469146798cf21104ac289230fca1c6c62a466583120fc21ccc6a112610e56178957086e716cc99b41358fea3c7a079c8e52f162732022d467292a5e2c00c40179ac204d40b080450866233c32586512196195431588f70062005c6038c2b18322e3c617839917ba19945e2838f1d62037c61b86b91b160dcc38188c5072a03cc61846b98e6612bc6a7943c8ccb192c00b8655180e23dc6178e4f09a31e6c5d543998c96005c5c78651183200c46158655180e04d40b080450866233c865862b11ee45dc6188da1072b2c7c56c8b5f178a5cd406f83f91bda26bc4db8d2513ba353489a83cf0bca))) (q (q (ReplayFast.packedGroup 6 0x3704189865925c61a847378c2915aa2c6c48c89351262253c4cf84011a0a3c6c1a383a70af134166c3840511721a84509854d08f6272418991d924b502be23d89c91b82361c20283130062447c50988b90a9a419c1d083cd1a0a0d0c7da82ad123224d44b48985133e02bc8ac8fad252e02c495281490cc64932952c07f087249b683596cca2b331049718c22815f37041898d87223e419c1d083cd080a22e47da847b1426153468282ad00c6298c49885d1220a49b45999159015e1ffa936cd87080a22e46e0906707423ed423d8313079a284c2a68d05055a24d44cf89c91f5a49b494b524da49a27ea94bc40506260f44ad082d320d549b66c38a131b82419c1d08d05055a101445c8fb506260f342a6847b0ba2441433189fb080a37046c390670742284c68282ad11723ed418983cd0a9a11ec49a8985249b1eac8445067a49a361c88f88b11ca2284c63387f5189e0ce41e094cb0e8e1f84833524d9ca2493292dd12713f5494e34b91c31cdd456623d8d87080a284c45c86a122b23f528ddd2e31635385e6c38a130ba21fcc2028e231172153423d8dc106260f346828fb5220a3f5483d898322b2001c5818e17040145662a6847b1392101418991bb23b227ea88fce5124a649346c38405117200c472892531cde447c63086971b820c4c1a180d323864562926c39f1735447e929924d1b0e284c3f088f91096447a929d24d1b0e101445c8a130a9a218c23d89c91b820c4c1d08e1313f60f341a18fb519ce4bcc0e9893125ea29cc3a087bb07aa02c4595890ca3771d0c3f991baa49b361c20288b9142615340188e5108f627246e08313249a39bc1d08e13079a0d0c7da82ad0bb244144988b1b23b149366c3840511721a5c47c85d1249a1bac3218d6d0e5206ac9cb91c2a49b00c4728924d1b0e101445c8a130a9a11ec4e48dc106260e8470983cd1f6a0ab488289310b662c7c8ec524d988616cc61a5241983a1a6c61d52358e6630b264acb3715e232528acd1591885447e0798e5113920c4c5f489fb086a1cc488f96cca44f1d1c42587d8a43b21444405159986a456462c520794e631628ddc9c920f61eec8dd51d98cc6421c0e795a0a3ab30f48e8c791188146ee81b83d4815f370420283130742384c97980aea2b316cc5394e51802e3942893c2ad28aa4222728ce51127a20946c38c5314261fd49f38c6a9ca339444128d87080a005c62392e31851415653788ae9f43160c3ed4e51a2b237042028313010e16fc728493d9f4224f43288086927b20947d080171a8e311c328864b18521a6c49e4fa1904a37046c3840506262294455838b142622e468283430fc21a5c0f980d30eda22543a385fd010e397c3f28017120231aa51ac1f316f920e603f8148904b27246c38313087637bc4c98825146a20e460f80870e6646cc60d4e518ca2292e45585fd07163e8241cd3e7107128d66e08405062617446f680871b0e10144588a4a904b20e44318d871bde272421d899302d6326c2a68313223a11ec6e08405116239441e68343126a29843ff8a350ba217640438e53104928d66c38c9b1072218c18989c9087644746f7854d08f6264c0b58dc11ca20f3449a8a610ffe5b343dd8063146a3c0e6c38def139210ec4c9816b1936153418989fb0cc61a9a728c839073e0e3472894cf170d394619c8f029073361c6f789c90876264c0b58c9b0a9a5b34189911d08f637042028e51004e02c449a8931125a26144cf894d1b8a449c4fa8c9d10723c6c1cf80e5271217640a4807f1cce27ea41cc1cf107208024facc231bda2e6241ccdef02d610ec19c83c1049257acb14905520d6275403f88391a72052432f89f4a24f361c64d8def0a9a272421d899302d60c4c88e847b080a3704b668e51004e24c44a68935130a24b405880d30d2e174479980e5073e34140e78401040242243fa8b3326ee30ca728c343068e0e741cf8029039e2e6449a8c9d1ca111ee8938b7708f643d600b8b7e88f743d45ad912716ee028404f8dc11b0e1014189843b1bde11ec34b89d51a7246ec0698343073e2d0a8ddcf3316be2b5c93d8b62a367198c4fd512780aa014403d807d00a601e489391a5b136465e03e807b00f20154028805322e31e2c8425127a1ea2d6c03e807b00f2015402880531b82361c20283130782449c5b185bf142622e43f08697232e1804262917116ad465e069834703e61db43b987472c2545de5ab807d00f601e402a805100a645c63cb9084a24f45c42d98b5f21ea2d6c6e08d87080a45dc0699127238545de97b8b42a2e3361c509831313f61cc43f09067074e2d0a833cdc120ce341287acd871aa6174434d8b6321ea021c5bb50f5880a0c4c9438b42a1131d648445019898a193c2ff8603112a1a5c80c87709c2f0e8c20291e91c2e43d43cc8b2aa2b31aac043513b896e443e05585fea1d31e5c60b50b7a16e30a286dc799040942de31e8b9ea1171e645dd4fcf875a2e7a7bfc74b28193dae1d38b9e9dd71ea46354eb181da3442749c31f12e539464c282009b4f369c9fb8f6a9bab53946374da7aed623126b7c919126225a448684852549294e355815d0dce3752523c01f0e9e3e22507c0eb113524860a8815f0d265d7c665491d91a63f1446a456b984e2e745f58c37020218c45078d6e8a8f026c80e809b2fa2026c7bf41f9a366) (ReplayFast.packedGroup 6 0x1e5c5ab435d96022d6c5a1835d12962d1c530809d013e2d7c8cb8b672fd2034c09d83c915124a82580c94b168e01f403d807900aa01440298a6f14e345c4c4d4a6f8762407a1aec32512962d1c1d88a61013a027c3158b430c7a18fc31b8b5b16ae2d7c9848eed22de006482f9449047a10cc6a880f72e1627644ae813301a64a6c9e6835d27a20d6a530c3ad1685290e3c5989a93a32744075494b80f201ec029807d00a20154842894b0f322dda4a5c07900f6014c03e805100aa42144a5879516e528be207980e929701e403d805300fa014402a90850f36463c5ab493b896e17e2451d0cf11464ebc405876b216241bc2a995271ebe5c22451d1932dd120e615a8f5c8eb32c8c7b68b1e8d731b6436a8c2a8af31d1c52144f981ce37521d2c3a518a50f6614483f2874b039c968439987321a8434f8934873322e445a84130ff624d2151c07727763732073c0e71fb60a8c32a8a6f1e5d0a8e7ed80e727ce31ac49d8a712421039e7ed94db0732240449d874705462f540738da285472e7ca6d83a518e2103c15188a3182d0e6645394db1fb64c945f68b9f05460e643258c3902020e946388c29182e0e2c1db8bd50622103c27c43a591fa098c4e3893a873341547ed434781be1ae2151cc1727ce528a091c76b0eda131c10582151c0601da05ac20b042a3a5a057c53506690016014893514c224b40fa908d01b227ec00290a8800f02bc0038e5118de3dac05780071b8210141898343016a07cc6c38e5118de048ca9b416b8f46305a091c0d3173e037c61490192bb902f62528602800f02f40918d87080a22e46e08339202a0a8c00340bd8246361c20288b91b82092405e83a11f6902f66c38a13080a22e42a680b5005211ec189912713f610ec6c38405117202d44e496cd1326073c33180bc8247361c7288a13080a22e42a680b5055a00a4091847b13920c4c59b843b2d9a264c0e7816b126a24644968a6114660d1c4fd908d1e050d1e15687590f761ffa0cec6ed003102f605a8d8714260ab420288b90a9a11ec0148935133e24c44c1891912d2272418982011c46573405e814900fe067493640079f6a0c4c23d80b50052361c20288b91426153489389fb055a24d44cf89c91b820d0c2ec9105068e198c0038b1b1c2e5732151c0b51b0e284c156840511721534014812308f627246e08313160210ec1d2899306863ed497a88390bb20a8a1a3c0b51b0e284c156840511721534014847b1a0a0e62151c663220902d66e08313080a0d1c0138f1b024611ec4e48d87142622e42a6817507b21d4c05a82a312324bd44b4894f12960e9c4fd87bb079e0f540ce80b10af205224a5c3131ca202d423d81231b0e101445c8a130a9a37041a3802707b21d4c0ba82a3240e4bd241ccd871426272418989fb08761eecb6642a39b82384c18989c91b0e44740578e51087631ba05acdc1062610141a38d87117205d4509854d1e3611ec4e485d9016a20e4151911d07aa067433181491b8a28bc3534839816a17640ba854d004e24644a7894a87b337041898405068e361c45c8175004e3c6c1ec85d9016a20e44a5c39f01c920e66c384051172284c2a680af08f62724189894b129e371448c91fb0546447462983d5089e198c0a443d99b820c4c20283471b0e22e40ba8a130a9a009c78d8e5108f627ec1ec83a701aa2cdc627925f2e590f6618989fb1b0e284c09c87b31b8210141a388b902ea15340138123015e11ec4e483d9164e314c97a82a3223a0f5462480b10e7e1cf4488891512d2253c4cf8e670af34b8c07243d99b0e101445c817514261534013847b13920c4c8fd91f9123224d44b4894f133e15e4ae6869b1071048e0578e5108f627246e08d87080a22c418983390782218c50988b91f5a469c3f0854d0fea419c2e883d90cb21a848448f1b068e009c069892f123224d44a7899f0af20e9c0988123166e31bca658c4f0e8e35e49298c13186a16cc85f911b166142261ec89c91b0e101472880af10c63eb48d388b91426153423d86a1005224d44cf92970cc626141898339078227ec84482490f5652ea1ecd0670ba2361c20288b9142615348d3847b1b82447c1ec802923b20e94aeb51d9a23e0f646c38a130fea101445c91a71f5a2724926511f87820ce44588d871ca2218c50987e10fea101445c90670ba215348d3847b1b820c4c57894cb189e1d1c3b681f3068e05d488250679b0e11ec72891d915e202bc4318c250812265c6e2892718de419c20288b9142627246e083130802447c1a385d901b220e44fd8e6707a147668338d87015e218c50987f5234e10147d688b913920f648ec8c290802493688f816b2b424a5c0e792d31335447e0148d8714261fd420288b90a9a469c7d6847b13920c4c48c8935224e25a44c2899f13f6080494b80bd223d47661ec80291b0e284c3fa8405117215348d38fad08f627246e08313124e102449a8dc5132e261494b883906860e941008009223f073cae948399b0e249c20288b91426272418985d901b227ec0a4819d10710f666c38405015e22e4509854d234e3eb423d89c91b820c4c78d8347074e009c0ba8919126a24c44b4894f133e15e42ec80d913f620e47338b3f07b23172733c44d089e399cb504839ad9a264c41c8e66a0cf361c2028e51015e218c45c8a130a9a469c7d6847b1392)) (q (ReplayFast.packedGroup 6 0x99c58f92b1167613ec59f89591636021c591869b25622cec01c8f07161e192c6f44959a5622cec01c86471b0a16f46f4838b161e29f41888f07137a103c34b8dc1149513ee1338d77163d099e1338b3f002e099c59f84fb164616cc01c803d166e1e443cb878b16662c5c59388f912b220644f991bf0c2a18bc36692fd163527ce59b878b164e1e4459984fb1646099c59f8799160e23e44ac8803165e1cec40b85b3142a277c5398a89061e27cc50c8b0a93e72cdc10b92a307162904581495992b22cec3c58b270f322c1c3cb8b1709f62c8c4f98b1b1af243e4262905b0e62085c10a8b0b143216cc8df862b163a3e6a50cc4fb1646256459d8267167e16cc01d803d142a28644fd800714a20c445898787161e20bc76349f38c0a18bc55c869b142a351c72c84a50ee6085c5859219160525663c58b270f322c1c3cb8b170f222ccc1338b3f0c0a00ec01e88f1102a23149d487310eb22c6c3178ab9143229443c3882f11ca418c4738883292a15f49f6400f842e003c3b94759a1f208547af426789f62c8c2d9803b007200f436886151432277c5288a891b9e2cbc1338b370f221e5c3cc878b16662c5c5838b270e8e200c6d18d7916162c6c1d092a084cf00f427d8b230b6600e4368861501fa2a943028759007a00ec27d8b230b6600e43688615143229446e78b2f0c0a20bc41a8b331202252c593878d162e19542d288af04ce22224a5c9010e8e03c48ad88810b3a4b9c3eb491d8f2e2c5a27dc4fb166e00c459f8605007600e401e894b163618bc2d58ab91cd21e643c58a19160e2c9c5288dcf165e02443a38da31239252e27d8b370f2e2c5c8d6892b8f162c9a48ec3a1161521d63c88b3689f7021c2df86510d5613ec59987890f262c9c87b8b1689f74f9c043413b86365de2051d52b180e18e460c40a18ed631da04fc093012a3c2c924409d9882098c621407d9c4230da02cc05917d501ee55a88b480f3021c48e40599c0e2f8202ac6a32035014e9a38e792489009602880251256012a028c05300a2015403c807b00fa02845bb908500b22d8c0438651013a2d5c8d68ae310e9027602c8b6301422ddc043982b094a49ec0698651168628bc5af807900f6014c03e805100aa421404e809f0146137431a84fb13e62584522813a80b32d0c4ac8b7b00f201ec029807d00a201548428a2f16be02845bb894b168e005c5bf86d114c218ac328865516b62d5c027869b09ba2b6c546805916e62d9c06f8901264a62145a54a6181422ddc00b8b7f168625645bd8a2f16be01e403d805300fa014402a908512962d1c53086970d362d6c5718b730f122b6c5b38d0516ad2b8e0508d0d16ed29860508b7714c22d6c5718d0d16e52b8e0508b77002e2dfc4ac8b7b145e2d7c03c807b00a601f40288055210a252c5a3922d15c62a8c1db8d871bde2d2a530c0a116ee252c5a38a61168628bc5af863101422ddc00b8b7f020211045984ae380f201ec029807d00a2015484280a116ee1e4c6b38b5694c337a45a7495981422ddc4ac8dbf16c525660508b7721ea2d0c4ac80a116ee098c5b98a2f16be01e403d805300fa014402a908512962d1c56d86d116ae194ca128b4f1a8a04048628b4a92b302845bb808716c628bc7bc8b5b16be01e403d805300fa014402a908512962d1c4ac8b4b03322d4c5a18631002e23f45578b7f19621b4439d8e1f264a2d3a4accb5b14c202845bb826316e62d0c0508b77010e2d8c5ad8a2f16be01e403d805300fa014402a9085013a027c318839f0276256400b8d39245a2dfa517c0a116ee28bc9588b7a945f252c5a380a116ee2b8c1db8b4b076a2d3c1888b430716103c51789d913ae26cc6c383431bda034c5ad8d5f1e652b8e050926516ed21d6c4d878916e5008e417887500461cbc366862b1ab2234a530c0df1685271e32284c520b62c7223dc8950b92077c3b640a1814245da1aec5f70c02131c25f92431de902865b5847b06ba2d3c53085a501422dec47f8ae316fe1104b8589d50f1634e45b38e19138e2dba571c47b12962d1c2d280a116f623fc1ae8a6100fa01ec03c805500a2014c4678ae3253e3d0453c843308c62d2c4e68b5309425c2c0d68cb113aa382439d92f12e850286530894b168e02844ec89d713aa3a546db8d871a7222843158ae916fe23e47a08a79139a2d4c751872495d31e2c5b3835d169e252c5a384411c3223545b7877d10061d1c9778ae894f323e4a328f4310a229e2050c35d169e2984050809f08fa4034219844116a62dfc47c8f432075341682d90f694e31b243004a4391e639221aec07d00f601e402a805100a642141ae847b8f222dca1aec07900f6014c03e805100aa42141ae8b4b14c211ec4508a8b124a603c5178b7b07ee23fc9e18a4288f73414315835d169629844a58b47013a01f403d807900aa027c0288053168618f431f8b5b16ae16f48b78eed003208f423d8b53065a11541c480f71aa227644eb895d1b0e04cc0698e7516f637bc34b8c9914e135465a5980f145e0fdc5bd9275279911ee1ae8b4b14c20fe4c07831313b2275c4d9847b06862dec06993cc9a0b2d7c31b8b4286bb01f403d807900aa0144029835d23492c067488621041217221aec35d16020c944a58b47076201f403d807900aa01440298217170203147489515210a08f48e686230c92) (q (ReplayFast.packedGroup 6 0x378c5988bc69e1b2b545c6849f17853c1e07384412caa51bc65e8b91207e2e2a781ca4d14a2361c5538a2723fe3bd649c892c9dcf06fc23e4eb598b630dc3458c45182a40fc6134ea395b230dc6ea8bc4873358b45d88c3d25822b5a09dcd690da207e46204037806e04ea028c0510731001601b8051000932560288c949d2f01448934e8b80a24bd26b7c03700a235ba744c03700a2483a367c03700a21b3a19ec03700a20cf2742c03700a23c32733c03700a24af267ac03700a233d2730c051006e55821fdc03700a20fea717c051006e4ff22bac051006e15d21cdc03700a20e6a715c051006e54e2714c03700a243c2710c03700a243fa10ec0510439387e02880371c55385e02880372151381e01b80511d1523ee01b805111f5321601b80511909380e01b805121ad1a0e02880370d05127602880370939377e01b805124c1375601b805127e9341e01b80511a0d1836028860c99d300dc0288ce8893f014401b849e8eff00dc028877e9b9b00dc0289676881301442044db180a23f526c2c051293135de0288f1c9abf00dc7174d51806e0144c354cdf806e40ba64bc03700a2488a648c037257d2526028803712912dfe01b80511e45074601b805103a12dee01b805124e12dde01b948296e70144baa4b6f806e0144b8b494380a200dc4a14b6b806e0144b8a4b6980a200dc714478380a21e0a533c051006e299a223c051006e111a5b3c03700a240da5b1c051006e44b25afc03700a24aa25adc051006e2da209fc051006e04fa5abc03700a24d325a9c051006e3a225a7c03700a2409a5a5c037210d2d1e01b92f8940b014401b8a049687014475a4b3f80a247d259dc03721192cde02880371b612cce028803720892cbe0289104965700dc02890d8964f00dc0289024922b00dc48a400d806e0032488c0371221242601b89089647014401b8dde921b00dc4864907806e241a58fc03700a2324258dc03700a23b9a49cc051006e24e248dc03700a2246a499c03700a224ca042c03700a2021248cc051123124d6028893480c70144031493180a224c2497c051125d24b6028892c920b00dc4824b1780a2325a589d18f1e892c3e3bb9346961704b478c4b078b161c02372c051006e2b645e28bab186e1b945ee4b03806e4cca574cf1721022eba571ce810aaa291a55cc85316c928d651a8c58956b0e1479a838094fb16cca3544cb899617e2501c84b201e280c9644a4ba776470a265d42d099528fe5cc8bb5188218d42d986d11cc128d65ff8bb730be2fa2517d5bb17fd27cead98c5c93db31bc5ff8c59189e2fa43999020938b1f7c2c1929292b34c44b2e491da5321892271c9ed09c521d6620869b1845099e2c58880833b067489c8baa833b4a848978ba881172f843c58be2807b1f8428987da80771ba40ce40398656337a01bcb2b04ce2c7c01e808b1d662c6c01d8037007235ec45388a5162e0e2c315879b16062c1c9928e4f161e2c2c18892ae807b2c0c1338b1f166e247459f887527d22cdc045891d167e21d41d680311646099c58f8433007a2c3c230845908be2c4c37f801919b22cec1ff859d030e18ac32188a128a62c6a01ec039166e022c48e8b3f10ea0eb401d8371138229441338b1f007a1bac53c8b1312b22cec94084a1105e2cbc39d878692b300e459b803b06e227145458e9513b226f46c38d9519120ffc34b862b250a11e2495c6fd2d69247643a892b161e2c0c4ac878b164e00ec01e8797162e24745978dcf14a22a9c70c491d84ce2c7c32488030e8e28fc6d18b1b161618f448e492b92b22c0c1338b1f007600f44958b0b0f162474593862b0c7e18f458b8b1b2612271c8b793c5147e4e9c26290f71dda3e6c89d8b3b165e225c3a58697003208546e781130ee62934a3688191b0e1154afe491d874e00ec01b8039007a1e2c7008b27150e2a2452883c90f22373c09b8b33165e037c3a38803163635e448e492b92563a1454483c9075a00dc01c878b026e5284593492b8c7a2c6c537892a89f71dbc3b988970e961d2409693b706bd089e3a48efe811713ec59b878b164e089c5878a2f01162c2c1928267163e13ec59b87970f322c5c5838649042e0ec498a9515018a3a4411e91cd0c45089e5178b1b09f62cdc01d803913e62cfc2208227138a2a2c7438b0293e713ec4f98b36945f13ec59b808b1616099c58f8039261228d43c58b27145e29fc6528a4b161e1864589965d0f2e1b2458b8a618c8a45ca525c4fb166e1e2c593808b161629bc4ac4a35966e0eb45814a2f81162c2c27d8b3704ce4c2445087970c562c5c9d38a19898a1b242ff408b89f62cdc0458b3f13e71e4447c8b3290eb1e44599408b919e13ec59b8267007600f41d0878b164e27cc43a8b3311fe2cec0458b2f1b9e29345288d87150e37bc45086970c561e5c58b8b03286a527458d487589f621d2045c4fb166e0e843c58b270e8e099c58f8b3b1206103c50c8a811b0e001c589808b1e222c8c2de91ba943313ec59b878b164e200c3a38267163e228431587970f32456c3b68b17160e082c2d284b90b9250fc0898eed1ce600624f9c03d007613ec59b83a10f162c9c5878a7d137a27046e08a511b9e1e445978b330e8e200c47f876d146a2cea4acc799160d13ee27d8b070f2a2ccc1338221163d13ee1338b1f09f62c2c3258d4489f7) (ReplayFast.packedGroup 6 0x26bc2f49893094a07cc3b78731112a4dc20f6cd3903d903a6110807d80fa005c7978655076a50ac71088a480fb2fac61b8b9d0202005c63886551a1a03a42b58355235a2f4c03e90c4938f194c4e34d85809a37aa69dc5370fb533b60ef8240999731b46308c6718b21cec4188cec86531d2472041a78652069a650c999163d31ce0bf9298957f03640708f1692c32a0453f9079194a36124acc78b181502be2df86b51a1e055c91980af19950af60fb8340835f230435f8189058601dc650855d0e4a06bca27417d82fa22744ac82bd1f49256673d85f2857b0af447f817d18e50af60be86bf0c56227415e8c768be740dc3ce8ff6857b16948e383c282fb22740be818912b2344444a85f30ed505f635f862b02fa0af4984863723b634145c142bd913a25620bec89d02fa256444a85f30edd05f615e86bf113a256444c930902c617c4465902b0c6e0784688817d170a2e7c1f98401171125669e28fa4915f22542fe47a588764cd21d5c7a504ab0a1c62183ab11422a2c4928c47088a29fc69c806d08fa235c54483c917220954b6547a5850e310c1d588a1188e29fc69c8c2b0f4a250c6668c3c8f4b0a1c62183ab11422a046c38c4714fe34e456e8fef11ae234c53d8bf5086620bc49c88af178e256429f8021262e30fc3d28f91187617244c549598866311c1438c4311422a046c38add16d63ed42088c3b1f8e1fcc61f874712b122be4508a811b0e289c7068e61193522b620880a71f8d13fe9508a7f1a723d945408d87144e16ac3178c931b6e38343418c9b08863982237c7f505fe2afa143c09d175a358461d878f1879027644e809d187a11bc00b80e7188a306c6b08c3b15ba1e2462089011c9e2e445e380df050e30ac32588af076a3aca143c01701ce31146b08c3b0f1231044808e4f178e18144568c090caa0a1c45787e1076a13fa456cd610f1a30ea237cb911ac230ec69d8d61187611bc5e383b71e562582237cc3d1ac230ec847846f1856358461d8add04c623d462280e7093e2f7c1da878d12c111be237869715ba475c3238f33188a034c61e88ad188223d40738de91d6737545ef4d3b9a3e5222237c46f183628ae69d89011455258644e8f27115511be2378b90813b258404e4a2b988225866b08a2a915b3584a76446f88de2f1c4569221181122b66b08f2b187511be6b08c3b15ba037c237863b0c62302461580172562039c6228dd517be22b4480909088df037c6b08c3b113a11bc60490b9268231143cf809c88df3acc6228ef3140e28446528961131a4ac4615846f17be3be647e932488df0e7c06f9179024e11bc5964ef39d66311490c92b118553ace06f93412432179461588911d3e0e2c20792b29c6712648d24b81970243b270bcce1009e385a6b0c21b002e039a10dcd61175a086c48093269c43240404d8653098a37ac288871926192a86550935a80d31d1c0348f629c2f085c1db826f04e60b849728e332a5135866b08c09043624048f94d93a2da38826b0c6b9188a2b745c89221178e0e7c77c8bdf228e0c446ea8e2b01a63e3480446b991fa086e44e801701ce086c1b18441187a358404e86b9106a4ac472788d523be364c5e34d61987a086c00b80e7188a358462088a71c2e2f1c1db8bad0f36463c6044e1797222b7424f8dd518563acc8044d61802e039c6228c3d04362e44220883511aa1e545d68e4f30e22f1a35ccbad113a1e5404e421b987a2f7c99280170436311413191bb181222743c9809c84372f7c9928bad0436310400b91bb1ac10a86065867e8437005c0739325175a2b7445388a51b420e2c3158b91178e103c8c793e70442302460d8f79185601246fd8b7b02c2086c54b8a0b12ba26cc8d782a121c247a465784a71c2d086e00b80e718563de460d8bc7114a18ac5d68add193637bc513854d0436010c7ed8b0d0d7224e210dc8630ea62b7461f8e8b121e0a6c9b2821a961b010c7ed8b5f1de624e2473c45911ce162c8739437037206d458651bb9a3e026a8d2c4eb2c3128ae5158c3aa32f4eb4621519389460cd28bbcb1b22e334d41195161a70a39ea40dc81b119944ee40e8e7aa27309e413b8e2ea25f60844ec512d9d2a57da893c06313d52ad632889011bb50cbe1978ab4a23f03ac089806aa23711548a14deb898a1434288857b1bd6491c9d341cf839e080a882d80b185d433619382911da9271e2629161248e416c0264759a312271c6888758a0b3191482c46fd8dfa4e32048c091219943fe3a38fe0a1eb02342fe50f1ab025d0286cc6030bfe3d7cbfd8162a08b131c82250d797422f043d68bcea15301c4b6b82b919ed1fde22f87f6805f190c017508d828238ba844c21721f1421e46c8bcaa10353ec3b8506f8f322e9a833d73317a9418e1d88240811f03240475025865a409400c5055842e0ec4a3e5045902e1dca81fcb950c6e30ba81bcb930c6e30b2817d3172da5409e0bb8b2e86ff248cb16963306fe4942812c4571565408609c88b4811f023c630501f96da19fc5b0501b8b7e12fc33f948aa0330a44b024d5dab6a357280ac15102be1a4a807ca2f12e53f6e3f987f112593f5600c8de505d22c52665c5bf19953ed6b838a2712593dae4868b1a9b7736ec6174f35978a16cc5e34f23a46a30ba268cc2f09a2301a78ec38d16c63a545bf4f17920e24b26f1c4410202))))) (q (q (q (ReplayFast.packedGroup 6 0xc5422184450daa282c52d8b1f0f3e4b7c2f489090c761214608947f181d0da61b186fb050e091400b80e706fe0da434d93251202216c122801701ce2f045e28b8515b62f2a1bfc6fb048a5a4c1438245002e039c1b4c69b0b5a467c54b8a91141603f469c91ff06d2037c90c85e50c76301a1b4c69b0b5a17445c78b8b303a48fc70a8afb21ca110c6bb42458ba202744588655002e091468685d106d2026c6f48e7701ce196434d88e71f1e0dfcb0188b51db21f84b3687450cfd0dfe00b80e71162174412286551a1a026c6f483690cb21a6c4738f8f11ea39dc47e8441002e19541228d0d0ba2026c07388b11bd20da44738f8f1cee196434d88f5152e26cc47e90c9066a2a6452d8a0b0b5a2e1c06f8caf0bd207cc252876f0ee61d1c3f080c91f560dfa47eca911a722a5c4d988d5106a2f8c5ca840f165923d62e588f5152234e486f88d491eb580c45a95630cfe1f843a248e78cb2239c5e28b85177a18c46f148e791ce2e3c5c38441247d239e34d80df233e3b5c54b981517b909162e880170caa09148c78369010e0a1c34d885b00f62a5c5059347050e35a434d92191609216e6198bcf10b62e621b4cd450a8d091669785d111b2021c143869b0caa5f849a38def081e2a5c4d9824485db0c442209850848b37a41b490a08487090c12282ed05de402a46cc655002e3514697854690671d1c87682912c1a1f6417782448f3f00ac01385e88e8b4e842e443679e864df437f83668deb449c25a46b98f1e2f82256cb671605004e47a8012868f18ac7824293816205a40a341dd81923ae48104149829236bc58f40f581be0cf204ec087050d004e4738c86801b01f400980f5001a0274c11801701ce058421d88fd03ba2f045578dbf181e49dc606873b1e7e2a8c6d08dd883bb005c07381dd170a2f0c31d92b1178a36fc843828683bb369447e88a7076e07743d68ba283bb0edc7dd801701ce058413188fd155e032464f8aa506320edcbb6826325620d3204ec00d002e03d40b0801300fa23f41318bcf18222abc6df8c5f050e027461185ad03ba192c4548ddb07160edc5f38b25176907761318b990c7636fc14385ad01ce30cc368922b1b422f9a04ec8fd1b7e098c608801701ce1afc3288b711152376c61983b7147e2f9a006c0f502c201f4009801701ce098c04e87531b7e1ae41a38c1130462e641cf8aed07f20c4c21d8c2313ea0a4c2d680df0c7626bc4db91f11a7234946a69135079e179c0a181450cbe077425388dd1212003416a87bf163e21143a24347802e039c6df816107f20c4c21d88fd04c6608c9588f7922163b3457780c90c560e2c718909909162a945518aab264a26cc74a89c9124a54c46f683cf08f22e2c5cb8b8f04f242fc3bf409d81ea01f400984ad3046005c073816107f20c4c21d88fd068e2e4c6058c1d2ca661f41cf80df135e370469c8d2513ae44d48b18baf0dea36fc04e46f58b5a26ec8f8865f2c8d0d1e0b0801701ce098c1a380c91b7e0a1c82483131c6242645528aa31352295c2d6866d106630821a3c1610dea1e7c46c83f90626005c073843b11fa098c6df8287197e122c1da88a90c5628946038b8f068e30ba512d33515ae1ccc82648d982c20fe419c8017144a2e1c5c785ab1b7e3c1c5ca479f8dea301460c981d002e039c6df8c1f11b20a1a37ac01701ce0fe41898339087623f432588a907161bd43cf83b52c9e60dc5d4479f971a0fe421d8bdb19fa3dc471846f591fa192c454838b06720dec00b80e707f20c4c21d879f0dea37b41da8b871b7e2e546b990e30e6640a23cfc8fd0c9622a41c5833906f6005c07383f9062610ec4db8dc11a9a275c6b9916308f206fc8de82870b5a153c1da8a25170d153e7a88ba6895b03d40b083f90626005c073843b00fa004c47e8263189a2e64608839f095a608c61184af144a48bc61987a70c9653c45da44ad802e098c62680e7019236fc62f82870e6a0a4c44f8c330b661b449b04293984627d42d68d9681eb01f4009801701ce23f4131819901ea39b414994cd304603243f082870f3e616ca7e9369062212b46268c5f1732304461184af0e6a037c31d8cba895b0c4422088d5154a282c4d995c9095a312c6078b97184212bc06f863b1a2912b62208aa51d2a386c1888aab124a26cc96c8d39154612b42a78c1c895b0c4483d85ad1e4227ec39a87431726302c07c84ad1e2d1e7e03e94cd00261e7a4ddc3b51152312446c8d8a8f3f098c77c8d228b230db44dd81368a9f1e7c60244ad8d3212b42c885150a9d33ae67589730f821f0c18f864d8a36145413b8f168027004c03e40e9921a266a03ec0e9231e01f22b5ca1501fa351c5528e590bca12ac7014271a3fe29ec58f421b847640620f6c1ed038901f603e827083db24cc4bd40e998d2459403ec01703da31c4074807d0436021c75a421b80fa305462d93e729a507b662d807d182a07b44809325300107b603e941c81d30884634978d00fb01f46bd864d01d216f426293a70bfe51a43a4874b2b7233fa074c01700fa19340748e9f07161d4c6388af5184e026c12483b5076e2fac3458bd30622021c10d856b0b5a1a7434c81ed13aa26bc96c98931262260c10081cb03a617249b8456b80fa3a7c074801701360ed45f583b717a60c446388c27173a037c326868b0716086c2d681ed140e) (ReplayFast.packedGroup 6 0xdee1bd80691e8a463cbd7437b80d231241bd8a1d1626315a1bdc06900f219446868da9050e315400b80e70272326c5488d392b0a315c7b68d091ad2048e8509425113d01a6207801701ce01e432893e700d209246f488ab01de56141cc837b18ae34245f140ef81de1d1c091437b802e01e432880691bd24f9c20780e706f62e645f3962f05d90dee00b80e7081e01e49f38069049219446f488ab07321cecac2833929fa1f94b148d0926ce2a5c54c8a91153a2b245c381611366296c69c892527d637c41bd8feb2c9643bc515851b0a32199c32e8b1f265e0c544844399946258cc5cb82ed99fa5afa034c07927ce005c0738651067222c41768399091605841bd8d6100d2561420c84af0e3658a43ca8a911a723db42438baa895f01e41768399002e039c9f3848b02c222c419c837b00d210646b0865115da2ed462f8043095e14022a7c1c1088a38fa280c40f152e2a946f788b700f61a847ed44af973203f424389c7186632ac60844878b7a43dc6b14419802e039c9f39585091605841bd8d61081e194419c86970d824eec6f780a918f60a6c54b8a99088a110c36686d10daa3a3452d8b1f1332106461985bd19fe349c8b98d6288331e545d58bb31aea1f9439d871109a648343c3439985da01e49f3801701ce194419c88b118ae2ec417f839d02c20e641bd869700d237bcac28c5515321f9453688711ac622ac2c784c5285614421ccc01701ce01e49f38c5717620e740b082ed067222c41cc844900d10e7649e94b687332ec41ce8c57081e3154b148a971ac626cc78942ed80f24f9c00b80e7091605841bd82ed18ae2b945d8962d17c6375437c839901a61a5c8e18c2e86f71944355982b0b7e406c1988b6d02bd0bb600b80e700f24f9c2458161081e194419c88b11ac20dec34b86bd0d824eec6f78dad1b0e1b3436886e50b7a35d417693a517ce3b0433c437b81ce4c8cc0c8369881e0c4422081dd00522bb4c1b8ac083bb11046ea8f1d01a616a42fe407980b2021c60f81dd00f10ace5ed966f048b11041cd41dd83ba01645d482451846463ca8d424580b24d720eec0591836005c07381dd10ea20d41228bdb264a46446f4424580b2607a0eec01701ce0ce402c89011a1a4c941108a3d1e1a306203dd1ff23c624e203cc059183e01e400b80e71bde2a4469c8059183e307403d8c050caa3434611809b106a37a404e88d480f7016460e807b002e039c6f78a911a722a5c07e8c1f010e306c19c84f5023e34346118835245a1f94b048c19184205841bd89ef0e89047e00b824501cd01ee00b80e71bde2a5c07e8059010e306c60f807b183a047c60281dd18463434122c62b0c9637e460c41dd80b23f5c08fc01701ce016432a8d0d1846026c41a89231bd202762208bda80f7016460f80798ea647bc480878d1186301202cc07b048a01e402c864b05661c0a02cc2b300f209147cc82b300f209142e8801701ce16ac02c8c4d17323044b2b8dfb095e1bec1438875290e1b4450381dd151a1ecc5ab405980f601641d98325056617441b48433070603dc04e8079048a047c3169244823f005c0738afb023e28521b4c0590566091400b80e706d2302c31686fb050e2b5c08f8aa286d3005c07387f506d21bec14343698b6e2b5a0aacc2d17ba2eac1ff839308dd01660aa80170566091445885d101ce595c37d82871ef21a6c76f80590da2110446b8b31154a04045058b93090e521a0aac01700f217440438154856701ec2e8824500f2385c6b1411f80f6351c6c38418823b03c4419407980f6174400b80e71202021c14385ad0d360da4686862b0c96368408e8f0500f220bc4a5963f0da2602ca39411d80f624041b48da1114e1744122926f1a1a393c00b8731112a225c3a38749023a047c15985010a9e5d1423a454fb096054c09684851e9a550a280c01908d634ac0f48153025a3f62159c0931bfa515c2d18501262e49240ac84fb05665a2a08fc01700f6343432589011b42174404382870d3616b407381611b2a4d3c54b86d1195226a208ec3690e8e225c00b807b1a1a192c4808da10ba20914937862b010e0a1c34d80e701ee047c08e8093036e2acc0b090c916624414b04448580ea45421bfc0190dd2061a1b4c24500f624047a3407b848a174445883690df60a1c2d6869b10b601ec5c9965301be0dfa03dc85b0df60a1c2d6848500f624049928245111e2a5c50589b30a9e07ec3d38caf1715223e8cf828690b7121403d8901264a0da41228d12890b09141b485d11162021c1438b05248a4d1c2d6869b01be18ec1bfd341235101ee2e8801701ce01ec473809c80f70da42e8864b1a1a01ec34d809c80f709149b488b1002e174473b80e700f6361c122837b0c960bb4c2d4369848a22c42e8801701ce1bec143869b06d212143258d0d1cee53f4447958510b62a4469c96bf2c5a172c1bf8ff4911f0da412284850c9653f41bd86fb050e1a6c00b80e70e8e03c43a2876d02c2580c9a190c903e62b9c6c38d731779216e76c966c8f3f192c6868d628e8b192c68680170e8e03c48238e330b8d12161b486fb050e005c47380e686d31bec143824506d2192c1bd82211bd2435c110801724ca0e2c3258de9048a039c2458161065a27c4ac2837f17062e2c3d68b9886ff1a6c2d680df081e467c95980a918f62a5c54c888f062e)) (q (ReplayFast.packedGroup 6 0x5a61438c43147a311c1e08823032638c41fc83a11fde219c0a48479114241f4129414987f20c4c4ec89d7136627241a183cf226a0b540cf80b102d20522129c287188628f462383c11046064c4338fef1c620fe41d0806d04a6275c23b8575059e25d44d18e67060218dc02e81c484a70fe41898dc113920d0c1e79135025e0b543bf419387f20c4c1d08aa515462aac4d989c9124a384c1a183cf226a11e496c847704a605b416481930162371a51eca3d18812b066048aaf8f2e30f251ec3f906260f041438c43147a2abc60d928717212abe615828718864c2447c8a8f8c861bac6b68a8d9e02188251ec28718860e8410189119142182631b8b9085570a1c8cb42038556080c30448f593460c02304c28718860e845fa831307f22a046e083431516249453f8d391392311c41186db08ee11e489a816d168e02c4886420397ea2a040038c4511fe1b3453f8ca5050e310c1d0820309422f7c61e8c3f0c321cec304974285572fd45408007188a0a1c62183a106260fe46e083431c262a2c4928a7f194a34e456e8fef188e23fc2508205187e2f7c2da8f4f0c322b4c71681cd020a05b4bba891112f5095647a8c3a840b23c46cd4203959633643fb41cf850e310c5c88e871502361c6a381f3039e103c64d96d1122d073e3a980210c0a0a1c6218b911d0e2a046c38a2714fe34e452b83ad0ba207cc56e8bc7147a0fdc15583ff125a24d45fa8985064e081410181cf06b20d7c12481cb03a60ef4c2585c91a5a27c462383ab04aa30fc5af88d30ada1f1a51ec753050e310c56e8fc7055a24d461e898521b528c61438c43145718f45c84a259d1226cc74a89910baa2dfa50cc78b187527d6143907e80430a1c621802113df2a5c6db89bb9d0e2e424dbc797181100861438c430d4600847068bc692970eb45c8494991fa30ea010c28718861a8c47e88b5004230ec3f08c3f0e8e368c49ed07d1759248631786a30742285c450854b1f022a0247ec287188623d63c58c3c91cf041c1b681a51fc922a64508a7f1926440c77a488f86665d4242dc7dd0fb238f42c28efa906f1d2c6e54833acfa332a3fac1b91f091e9e0b185f90bfa13044df80768d6b058c87a40af9b4e1ad4057833512411ae62868be90c9e572a286c7f517462f8c35c87a717c61fd45d194a7069701346b38653098a37ac28683b90b7a139c50c9480815f1ad405788c106951fd63d3800d0ca235140918bbc8f4f2f6c2b7c05900190dee6f78c8b081e379c573834911220c54338866f18f605a42b7837a87f72bc45e8840511762a5c54889a91a4a16e42dd83d12d9a050c13d83fa807b224c4d689a9139e278454b83cf0cde22ec13a803c8eef26a459147519d4e309237ac38b28424e0cb7640018016000437a4745846210f41b5471b8e361a7c34d8ad5125d1c6e56e8c1b0d4624ba04cca8b124a29fc652843f013211e223fc477032e11fa381c931039a4b4a37dcc1b0d4a1a8c6c38add13f63a5c45b46f9a5a624c2372c7a3187519e6545892514fe34e45408d8716d624b449788d50aea25dc7b745119d5a3062257c1230019127e47c921c890f131432785a50892144410a804c8893131432785a5277634143a84419a80244c48ab90ce876b145434c866e87331914a4e437b9bde2a444ee88d7088a29ec2078271163636bc5a5867105264acc18b814686d3085487c42378ca237a400b8d671a3e50ac71041f985223e4438b8a46824701e4328801701ce01a411b8c4915ca048c5f18d0d1baa315c06987f5239e3aa43bb80f70d9a33fca39412380d208dc62480790ca2048c6f48a1d231e315a091c23715ca01a4091801701ce01e4328833907320a1c0fc81612bce39445518ad7185e227c4809325115237d41c589b316c507e603c806902460e64143823715ca3124207801701ce19441e0832d16720da468683b518ae227c3fa8c9d03f235a454b8a91105616cc07e91fd1a722774219844313f2234c1c180ad106e03dc5a782710c2a1224484436980d23d1211bc0790ca2343420c801701ce048c03480790ca2121c11b90a126460da4355837a846f048c00b80e70832122c0b0806900f20ce44588237112a16fc0b18f630522628cc138e62846f01e4091801701ce10642458161065a2ce44588069090e35a4328833922963c4424f84af0d9a112411b9245073217f426e828720a22c14219863511ae163e68e8fb2895f005c03c865100d2039c20c848b02c2048c243832d1672452c788849f095e3d1224fc0e71ad2057c09d849e895f0cb419c88b11aca170409d82370bfa26fc8288457003207247d744499e22452c1968b39002e039c2078651067222c4366849f0b8208dc2fe85f9089226fc82884c10866115c03b882b00322c1c14487e11f4108de34b93bb1bde484c11b8a90893f04f40af80c3050e22bc2d9869715ee37ba243c01701ce122c0b086510672227c2de916f2296121c7768aff0032170489f8a8f2385121e2de90a126460c4422083691ae61a5c9664419802e039c034840f00f2194419c8d0d1bd2428458294fd0622110467e88d5306220d43998aed1292127c2d48d931ad10e66355982b24f616fc224919d2b350dee07384411ad20a1c09d85b3218a26ac78e412380d201e4328813919362a4469c837b1a1a36a400b80e72d7e58d422081230275) (ReplayFast.packedGroup 6 0x24040348e1717851c6e189814313525e62387c02700520d2237dc16117fd1b96364835c8dbb039c63746798a36145478b45d99ebe182227fcfa30fba1f6492485851e1511ce18382c4879710341a1406b864a0e141e5806a86bb18041ae84c70ed25c22232c74f117d0a7621d8b4708e636bc497829d222d10fe2d4889a880f1b243b3962487d722542fb84c714e10eae4f38b1e85b31d2458442d5862e2432155cd5f12fd0a1e3f984071f8d094e2e48291259d073e7c89627036a06860bf801a82e70a247ae4023947a5dd2002c28718864eb40024021834206948844005804231040028bdf02e6311c53c8bf507fe23e416a828718860fac0118b911d0e2a045458d87124a365434b81cf08661fdc23c859d24b1073e6208173188e23e401188e882e730f447e8c3b1882008416a8287000a2f7c1f58c4315ba1e5c3cc8c09175a094c0e78c2b087e13fc0b99055178d073e47e8c3b00420a1c620800517be0fac6218b911d0e18f45408173039e370482a8caf178d094e14383eb13de310a0b9ca8b124a29fc69c802107d6289c16a85d117ea208c1ff846480430084622406d8b4a19240c3402182e63102002cc41000a2f1c010929f188900866208005178e094c220828718860e5c1f5806d11422a2c4928a7f194a34e45408d870ba22b7451388d504ae219c2328411004218147b39103055619e416c92e080430a1c62183eb0ba20e5c6208005178e01b44508a811b0e29fc69c8a8b124a094c2208a2708ca10444338257119e2b741d58021125a24bc51b89a50dba01fc3f5446588f222dc23b88b91a021c6c5a34253936e311c94f8c4511f20a1c621839700da228454589251502361c01185a504a629e45fa425387fe365421a84790d2e4962036ca3107d50016620800508ca3112002c06d17ea0a1c621839718820fac56e80050c5e30ac1298a25187900162078311050e310c1cb83eb0ba222847068fc715021a943518dc113222de42ec82ad000a1bea30fc98104010fae1438c43158230f41438c4307d64742304c16312761e9a1f5cc1b0c9e23f461d89f5175a34149dd84870737206487c4023804630f2155c2d5050e310c6158add197e18bc51388a880470a1c62186cd07d6311c011839b0f320aaa283c16312761ad21cdcbdf04ae2a946db843e85570e6c5e389b705562eb416a828718860fac623802318561b345c88a4114fe34e47f78bf520aa28621cdcbad136e0e6c16a828718860fac623802318561b3456e84ff1836193c3c58c3b087e05a453f8c3f1a723e4a1cdc2871886252c3048c450a0e29fc69c82ab07d6311c3668fef073518261438c43004618246154507850e228462143eb850e310c560828718860aac47c83eb13990956545892514fe329454089c9086a141a08dc28f0e8e3dca011c2ab0dca31141438c430dd6311c01d80230d9a046c5ef8257154a2a8c6db8d87155e30245c88e8713ea2eb412a83050fc2186a12acc1b050e310c30288b50d2e0e6412a461b91061c3c442450786320ffc7a7900d079e088c5a4411b8dca311416a828718861bac62386cd15ba046c5fa88231fde0ffc9a79351154a2aac2a68db7124a228423c8d01172218f40e18b2e823700ec08d832d0a0e0a1c621946d1279141e374803b02360a1c621861f0c36237c47e828b187630f408987971812169428348df865a3c2c46dcc7307e91b96155817382e62f1c232c06d07374c145fa4173a53e0aaa08dc2ab02e60a1c621811b11c60e6c60483eb8b4a3d0449e439b850e310c01181730236238c3758c2b0dca0a1c621845f17be0e5c22d8bf505c63ddc604863311061f8440a8f3d1889046e36682871886311c47e8c3b02362fd4232806d1fde2f1c5528db7187a2e443cc8e87175a29bc60d411b850e310c5608287188610cc62386cd02e606ec04b870111ae2a946db84550c0a169408d8707073226ec60d417388661b344e6803b188e34a421f40238b162b6c1438c430046311c4e6885323a9008e48882871886237c41786cd15ba008c5fa88d310462a945518aab1b6e361c4928173188a0b544ed83ff1b2a4d9c23b87e11a02153417a886b165e31049659497181105ce0118bf500da2f1c46788df129205cc515402395ee451c01186cd105e236c5528db715dd008e46f8af717be1b34417914711b62a8c6c3858b004505ee207839b06223842011c28718860e5c4678c3d10b2218417282eb050e310c417878b0f2e30ec6049305292e31143f0812d1246326c34b8bc7004605ec1f54af7850e310c467858b105e1b3419682d511a62a946db88a10c562bbc42c8c3d1bfa21843c58797160e30ec604946d273e169430f81130a0f12e42834aef987a0a1c62187911882213c01d843e94574a7c42c48df91be311c41786cd050e310c4698aa51b6e09541438c4305aa2284383843f0c0a30f43cb8c09073228ac60d4adb85e24a3a569c31108a12b2e2d28880955f0a1c5578c4285570aac6204ac98ff624ba51ec91912f528ee0b18d8f0d6910268e58939081126de61e8287136e310a488c9f5175910fe1438c431856244416ac2871296310a129cc4711f20d9a101c43f163d05a63a39198818f23cc83280c680db0aac1fc83c1050e310c1d08c41147a311c41181931c623fbc433814908f211dc03682cf126628ec0b482030db9))) (q (q (ReplayFast.packedGroup 6 0x666019818b16720fa409d8db507b504ee59c83270276194405585fc8277062c1f480330ca204ea0c5d14b015e00cc00983e316720c9c0c587cd0f960fc4161805b196e066425d84bf00ee20b410f8189109e21cc43b85fd048e4c4c45341998c020624055418b806602bc1f18b39031609840cc84bb04c601da130c033015e0f8c1ee818b806602bc1f1874d04c206240c5818307e21f4c16085f5002e0bdc686961885ef162c2bf8726858300cc05783e3167207c48c98b1d0b120bda130c6511db907c60578033002616f48a581f104c2054c1f142618b7a191c58e807306f507c60f885bd229602bc019826100ee0ba416083df07c70cd43e8904687bf16f4130807705d20f7659c83db864e02aa160c0c316721d34295963884c7225c19a84932afd098601981f1002609849098897066a55fc24c85c684c300cc2de864703e208b4210841b07be27c41a7422d85120fb41f88897066a55fc6568499123907c62de8647015e00cc3e487cd2862597482383f102763f049258261096e227a09dc0711b6a08b2057c0330026402c0b180af0512098c44b83350276191c0f882c100ee2c741bdc4b7097e124447b42c18ac6147a0f8c7d7191a14ac58e8076827702bc1318335112e00cc805828902c604ec3eb8c8d0a5601dc3288b1c8277098c19a81f1092204ec019900b02c60b042fc82f78ca613c209dc13b04c60cd405782890066402c0b181f109224eec30041f1815e1f3c1318335112e399425184b7001a22c49f392888277608c05787cf0fc2098c19a8327112e00cc80581f102c6004c286807d05ee2c447fc88ed01ce03c409d8b0e85ef225c7fe818b03060bdc25185f51a190bde2c3857b0a8d098e019900b015e0a240b18b391daa27c413183ef0582194435a85f90c124cf4c118716858302bc14493ba84c702bc14493bb0066402c76a8b39049b030c32888ae83e30a3c1448a53285e4fbc00c858324aa40541f4824c815f00cc80580af03e22ce406183f483e302bc0198327066a02ac89f8664815f07c405785630aaa1f6a057c03303e236d405741f18066402c0b185fd0c02194c81e8e5a815f00cc805816300ee02bc82393cb0e462c440ccc6510bfd02be01980772c9a225c3a38fbf069d00ce009803307ca0f9c0d98b39015e058c0af80c31daa054c4f883a303e206641ed8ca30d8e12a469d41998026066400b84a883e322bc30086531cb50666009803307ce0f9459c80af02c6057c061815303660e8c76a89f107ba06643ed93df00ee0b041af834e833314dc97385550c0102be01983e7229616fc1f28b390e9e3f8c0398f890366004c1d19293138a12a447083db03e100ce05781990066452c3a7829121aa0bdc5238465297a4b3ca62871704c6217a0f8c1f131450bde01980af05221d3c00f8013002e12a494983a3092e38f20ddc29100b62b8a019c1990026058c1bd8b390e9a0f8c019864708ce0e8c3ef849309322c744e185fe8067608c1bd8b3907c61d340b18433002601f401987df0fba20bc1d187e1092e02540d681bb08ba039c32889230d2e17e425b84bb0b4e151a019c07d06f62ce40cc80af0866124c298803301ce194417b86970a2600140918bc51e6a1b448888ad68067117422d803286f7608c1bd43db91de369a1bdc1630cfe06641a7c37b00f90ba6323939c833302bc0cc843300260ba444a8163219a43541fb9317083a0d3c417945b074606b422e80e711aa2a8c6c383db15c63a042a885478ca21c9a1edcdd700f90ba61938b390026452cb2e898b1bc211d40db82e90746151c14483db2521151e99087db27be4c5a1d1d4b9258d0ba63ea9321262e15542a98600815f004c0188a5308d602bc1749321262e14b49dc40af8b7e452c057807d0d561a4c29a867f06f719440918d0d268d0a86559929900e205fca8b41f9b04e07e211bd4850372510207dc1e711b63e7a060c74f111d004e009800c80d316f41968b392296044a021c3dd08e9004e0098651008637a468682371ac5010e0098123008619446c08bc88087010c03484af26aa010c0348013156a4702034c0130ca2509468690fa8087004c3c48a1d284a429a009c76900fa016400980fb1785004e04380130086173c034832d07664404035939b0542030207dc12300f9026e03e80592875010e009876900fa016432581f50ece0ecc8f787471701004e034876900fa01645d480430136004c611409b80b252aa021c0690ed201f402c8ba90086192c0fa80fb013647ba0fac0591202376c0f1c123178503ee02c80fa832f1eb4611404380d21da403e80591752010c5e187eb0a8e03ee8db8c228087021c00280690ed201f47bc80e700b20ebc0218c1918422ea407d8c230f42490404d8fcc81f7021c002876900fa1a84034805917522b5448088c3180a2e34c0e8049074603ec6c68b3115f6065c50a8d87161a326a07dc087000a01f4350869f00d201645d48ad501f603fc5868c9b152e2a444d980fd1a72324c8c58b5304e1010e02c8c1901ce30845d48ad503c624044618c05171a60741d487eb1786010c6f78a97152203f469c89dd1926462c307837b03ea3a123f5c9011b41173e2e7914c8b1f163c56b47a781960e22034c0690ed322c4006406980fa016403489011c9e1d9e2578bc280d301f402c91ef1bd24c9403e80590caa) (ReplayFast.packedGroup 6 0x1ac2578bc3001a016400b80e7010e307c0028d450c56192c32a8c19180a13742c7406b801a016402487670092003402c8ba900d623646028197044201ae024800d00b22ea403c850d0766306400b801302c2039c21d88b1010e01ac00280f71662026c31581f480f301240068059002e004c0b080e706320d8c60c83ff08762b54a988b8d137a3a546c389c913b22a9478f8d95223a219c7b2817680931944686804900f20244006801302c2005c0738651016e37a49a190c90a1a4fe4a7e80b51ae62094b008d87116203bc80340b78092024409140b5801a004cb0088b1002e039c0b08ad9178a2e3c7518825192e04846ee40918ca2351203cc6510092351409180490ca2005c073800d002605846f4850d21924d0ca7e8079000a2b5c5528aa31d2a20946628b8480f3194400991cf0d5660ac05a80912c25012600b80e70026058409a848b21ae01e40098161002e039c21d813b026a194405b80c9173230440cc804902aa36042864155973218d400b80e70ca2004c0b08319147e04048e780d30b2102de00b80e70026058421d8651174e2e0c31a88ab1b020e2c28695f702023a545988aa5000a500c2df8747016d03263288d810c0a004c0b0800d07fe005c073843b0a1a2ca418c912f24f101e603c8013002e039caf580c9095e2e82064c01302c2003400b80e7027604d41ce90d680f32ab40098161002e039c21d81350a1a2ca418c8155176a30cc03c80c922663a620aac6510026058400b80e70a1a4fe418c8b29001a0ffc21d813502aa2eac03c8d732d362eca0aac01302c2005c073850d06322ca400683ff24f240c47688c2e8277055409d801302c2003400b818b01cd055609d8135113e194400b80e700262ed40aa8d812bd504ee3288a44826b04ec09a819922d20ea4582419997320ea45da41358ca204d4455418b87fe10ec8b4846f05fe312423b98312bf504d60098161001a062c1ff8134831704ec80e41778a9a33a20aac01302c200341ff8aed002e039c28690c918660ddc4de8e951b0e27244ec8aa51e3e4b5c56f84791eca2b5c2a68171053904d600b801302ee0ecc864850d0276058400680e7031604d40aa418b802605840bb83b30a1a0c6409d800d002e039c7688b4522d104d60c58b83175e57dc8bd8134831711bc5a28b93225a27620bbc13b0247003409193468277194400683550246468203cc2210b7a192c44f874700f202de77b8fe080fb08fc01d40798026058400b80e7001a122cb008ba1179e0bfc21d847713aa34e49ea4053800e26f2019c1e12d21004e2b7805300661d4c8f78053010e0014009850d016e3432029d3e700f200cc3a9807d001a048c3c68052823f328413e407da38200ca03cc03327ce315c3a98651001a048c9a387a11a8a2ec2019c89d0066005c36e4033801a004c286844100fa2a945518aab13663a5407e8d87124a01e408f813b00660c446f7838d081e4b0497783cd16fa4b640bd869719fa08bc5bf820103ba0aac87e403380664f9c9ca413b80261434220807d154a03f403c811f006604e409d8e79069504ee0098079006604e402798851ac6004c03c850d088201f455280fd27ce047e0198059010e306c6108c1f0fca308c8c78c05023e343203cc0130a1a110403c807d80b2233c01996bf27ce557a03ccaa31b0e0164009850d0882233c03c8033116a22dc0bb841100fa021cc508c1b15aa308460c94b10cfa1a7c28d9335006e24c203ecaa31b0e22dc20888b502ee0fdc34b8c9b14ae2a9474680130a1a110409d8651114a01f4455413b8d2e233c03c803307824d5c5e58bcd17922f14562873b0e22271c33e8bc10a861374496811dae72373a03ec079076e01f44e383311ac61ad43a581a701da2c2a03ec9012e9101e61108079023a5f8203cc11d00f2475c03e86471a1a227c27a812300a501e62b7800d0c9601e46a28bc2823b04ec3cf811d0026062a09dc11d002604ec0c5d2b1249e062c03e413b9d3e047400988d90771047608e84bf0e9216f43238b1d0bfe5974055411d8b7a2db408e83350c8e16f4019813b2b7217f40cc8071031a4c0a0ccc5bd027656e417480772d2a04ecadc85bd0c8e17f434b8033002614348eb807d0246005c11093571d8a039c9ca89228277191c2de8cff0c4a161c2768d1f098a51a208ec6470b7a047406195e914c23b2208ec5bd16d903c60fb8678816f005c0738441001a0164315864b027500ce05b80130a1a005c073800d00b200cc0438c1f01e22ea4b378199023a0ebc220839304ae2a9474a9180833300cc006818b80b2078a078c0b701e21d1c00680590066368c0f140b7801a016401980b723de01e44808e4f178504ee60c8297166102de00680590066307c0068059006652fa057c311071a095c86286871d362a9455189ab03b226cc4f186710cde02dc0cd848d121a259c14983cb028d00ce01980af02c6589c2df8f9102fe006c0d481bb039e1944c11872702764c5c2ae85511d0104eeb138f9102fe07e2057c0332296062c057867f018604ecc1193bb2c9a0d3a09dd14b031602bc1269046815f062c0198b390e9a0fa405787dd092604ec6da913c8277062c59c83e90e9a02bc3ee8493064e194488740af83162ce41f481f1015e20bc01980130fc204ec6da8ca3033201f434b801724f6039c75d8fc51245)) (q (ReplayFast.packedGroup 6 0x93600694d0848f0034aa84241801a540211bc00d2975088600695e083f300341de41f7801a0efa0fac00d120507c60068bb683df003457841e3801a31820ecc00d0775073e0068be88377003463341b9801a31b20dac00d182506c60068c348353003432b41a1801a30920cfc00d17a106760068b9a8333003462c4197801a313a0c5c00d18ed052e10495b0824319bc33a819f26d5046658b843d06e100c65ca878b1725008e0cb800d1096048408c88f91e6e052c0118a7903164b240188005186a313c2d98733027634dc51a41979096048408c88f91e6e052c0118a79031623e49649033060a3ddc900418b801a23e49648c5918b62f8c5fc839704aa40cc6448d372c39052e47c84a0804729e40068031000a052c42588f91e6e0464a7f8c2f0b662fe45f1831918b204846248c5b15ca10cc1ff8397004600640c8803d19123f1c5408a7f01121ff43fd8ca500ae27ec39b87391b9900f6006903f18b1008e42588f900461b344724023801a052c42588f9023231645f1839717f2316c1ff8031000a3cdc61785b306322b94219818b0e625a944498973007a016499b89d7139e2a44350869f0045062e006814b109623e479b8c5918b652f43f0903f1f8d052e006884b11f23cdc08c8121006200140a591c903162fa45178c3517fe313c2d98733254d062e4258121023223e40a591c9094204ec2d2878b110222246288bf717c21f8417a8397261505de0a0892c80470ffc23c911d0045058600694212d122fa20aac00d02aa454c6274155801a1ccc3c58a2f186a4cdc5cd414b909623e437788e482774804091413595020c444b08f2313f5048e00690d318250486425880302421d1c3eb803114f2200c3a3876d1c96456a090c803244d046647c8a0281f7003400a8a7918ed00760068c6d18c24fcc627401588b20cb407d8389003a3e7c73882e70482003407d832d08b20e2400e8f9f1ce20b9c7de829500ea01c41588119006609d46968383071600541d88e050ee61db4090883300322254417858b0b1218a409184c51f4a0584207920882470034aa8812282330cb422c8389048258c444a8749203e006442894410afa221200ec32d08b203ec1c4801d03ce0b9c1f08ab2803b0034018832d08b229e41fa8e05026a05fc00e80c3019e046416188290ac262641fb80fb07060e2c00a8601304e0ec40a5813a8233003453c832d08b20fd40bf83f701f60e0c1c58389002a00c408c948f076208ec12d8e05086204843b9801d0032162c2c484a5019e18a40aa83691f4a058600694d111422a046c392eb1cad05560068031119e432caa8815511422a046c388b922b23eb472f4155801a31846338e6f1c72309208cc00d14f20cb422c83f502fe0fdc07d838307160e2400a8031029605547028135003a3bec9f0811901865104383870b0eda22bc09dc13b1b71055622c832d0062025404b81350481052e196845907ea0e240188e05026a5644196845907123bec375944082330d4455040fb88b20cb401880fb11b60fb207dc0fb08b20cb4018811905d65194006832d0062116407d811905d63b1c173814b07de0fdc5ac838b28821b34140827501ee005446787070e161bac0aa944920a2332c30e8d9f219655444508a8114fe361c02b88b90c1e144209dc19d1502361c45c813b22b10556006838b012603dc018800527360efc35a8ccb2aa206745408a7f1b0e015c45c90170a21052e07d8031065a116408c82eb28821bac563413b8f5625f208ccab3052a01c494c40fb88b20cb40188119051603ea08cd491026903ee53c823701f62cf44e6944114f20784142874b003204642e186170276513c98b82f70abe62643b8413b9a5a612c0d340fb801a09d453c89cd28820784142832d0062116407d8b59071600541df94850276170c08c413b801a20bc3a588330246518c7e9940e824700c44508a810246397c7068bcc8247295c6c38031000a59c434d88750fca51e200ac459065a00c400a8123288204ec09a828b03ce1bfc08c838882770034196813b18da052ca4790708297048c4e694408277116419680310542048ca20801508b20cb4018809711be0a0409d93032bd21bac9cd413b8062116404b88df05ce2d641c5828101ee048c7639441029610c41a9813a8297048c763803108b2025c46f82e716b20e2c1409441031203dc09dc61d001a1b34636870b0dd6367c61b8fe5184d048e00a8459065a048c09d814b253a2aca0a5c031253201c40bf8f611ce104ee0068c6d08b20cb41c48efb10a25482091c01508b20cb40188123026b0fb40d083f48247005462d82eb003221440069522802b11640188095012600540dc81b111be5104bc49025006607bca4288730ed9005622c832d07120054a209475036a052a00ac00d065a11641c48c6d002a2d8411d9070802b0254196801f08b20e24049885d002a0902090c9cd11d903be48d8a6881cf23e439540b7851e1154a714015801a31b41b188f918b642bc2d280e7016e3d04428801481cf23e4230929481932d944958853003102de0798bea816b02ec28d85150959026e0068af117fe31840a281410cf10246450808787425f8a03ccbbf1802383437d406b912a0e54be64059863248f2024c0310009005e3e191390f81004e0a183d2801b003402c801701ce004c0b080490876) (q (ReplayFast.packedGroup 6 0x4fc111826d060e01dc525816503623f6c6af9336827f10d439d8f4f137a27044e48a5107a20f3c3db82790f0e136c26b813e8e0706640da8577880e22921b0c435039608bc13d808d079e0d844e5838b1d2a3d3a0e6c1e30fc2073c47082ff256a06e43f887f30ea607bc0cf829529fa0c440e686dd009223e453c86fb085610d400389bd0aee2df40f9819905563d3c0f8822f053208048228077130a059449a45778df607bc4d78d2507a20f3c0a087bb04f636c45a583b8839b073c18887f30ea607bc22082451baa38ac5b181cd1d2a066471f8cc302da136610089831b610bfe47081cf03c61f8424381bb0372502435f86dd052e17ec55289b31d2a23bc47b84c72e1223843f0848703721afc0f194090dba06ec14b85fb154a26cc0e78e9511de23dc2638aab124a2a8c4e48aa7011e1f9c3f4875311be06d40cf94fd1412386c26c93cd01a6232c0cf81ef07ee500423c847704c60d2417f81670e0513660f187e128121b7435f87e90b7e058c2de88cb039606c41fb940102021b4423c84770596098c436877f013613642bb48f78c0617e406988950be21dc4465819f29fa3c3a477c6bf0c8606c40ce8e2d024e1bec2ca819e91db1cec26e923691c73ca41fd48e18fc22382325c64b2485237e3f088df11c30bdc95a870091bf1f841cd848703724f1444a84c50141236e1fc86fa91b3130c92148c386b60d7c10b81f8808301041c448bf8cf61a3a455c3072dad229e1fb83f926ea067a340c5c5065a3c445b686812da6409433d968f07e213a4894433784460cdc1c448a58f3607c2451c74b1e91047e169811e913f1d24769489d9272208a447c1f10f36066243bc3f7081e232c0dc48758d2e178a427cb6b1e7d101e10b8da3080e1dca2f7c1630bde007c425c1df041607dc37b48338e923e2a416c00d06f520a63cd81b4904b0c4437d80fb039d208e3f487e71259203e0318a6310011fae00683648fc70b6404647dfae7a069a113c227223d1f563e387d38a261a323e8c9dd27311a060af86810e92226a3e7c35906b6612c3e6d3212da600ca3e5c0930066027a3e4c1f10f1e0662357c0d31d0519ee357867b003104fe486813e8f5b1e340da47ab8d1a564c00247a19fd23ca4b08868e8f3f06d43c1c78d033119ce42088430f6a19cc0a181411de9004e3db801316bd1da63c781f08ecf278c3b3851b0cdd1d9e4f189fb22560c7c5b34751acc246c45da470183c606ec3f181968def0cbc0658384890f078c3f281ba88e730dc0dc8523184d11260cf8bcb271e2f2c0cf84670dee1c043a88bc3073648e214cc307232a220c14c821508e50a6617582988737121c1cd84488ea32f4cb00819f00924b8c39cca971b6e1cde7438b848e0323e45df8023179a1cec0248205102a3b8c721833f177a4ad47ad86c505760afc5e185ad30be2e84a4b96310ee61d2426446ff93c6350c539831d0cf2048237bca7908cd02c63a187411a8e278c7268e59076a44ac05885c689d71bfc08a81130c4213ac00c46f386720e9c256800717391b9e2d6925725c51b8e1898d208dc3192401d801909d22c022b5c6d10ad504864488120835f06bca0446d39e62065a328c1c10ca10d762f8835c8d9701c476046598cb21c02349c6590d95006e32c801a8a77196429d45378cb214da29ec6590a79001634980048d1b1a34002468f8d1e00120adc15b0009057e0af80048d6f35ac002452f8a5e0012359c6b300091ac635b800482af055c002415d82ba0012340c681000914a629480048d5f1bdc00246ad8dce0012355c6e300091a5637080048d231ac400246898d5e0012342c6ad000919fe35580048a6714cc002467b8de60012292c525000914d629a80048a5b14b4002415182a200122e2c5c5000916fe2df80048ccb218c0c54657804e35ba2b5c5b30ad51836387860c8cab110478e439187222b4a0d7c1af1505194e295867a8ca31b4c344464b80e63fb2323c63d223118d647f8dd28c3b560c0d04617a0960662307c78304890a8e32782a286bb17dc1ae43b58b5a0ed22e7c027157d0536075814c805700ac6ef45c78056337a1ccc03b29ed0cce302839884370ccc10d40c7a60a031a2c8c74b1fa9161e3a388a28afb00a474b457b8b7a3e1a2bcc32d1e1515be0498d4e8ac71d2c34241178c92045a2aec3b1270515563278f948aa31d2ca0745478b7a2982295d037032d147e4dc81ee8a231b1c8f3450d901e15e2022c8f3008913c63a58b1489773afc0dd44afaeba0662256d7670df5128ebca81b889435bc437d4497a9b2078a246d61d0331122ea0f81e288df31f40d0446798fe067a22dc1ad289d116666e81ee87f71a4400243f18d2a00121c3c23b070d0fa65408d8727110f9e0cc83e58f2606d21f1c7490e96044a1efc1bb07bb06641edc79503e10f36634938703710f2e1718388877f08bc59d400d801a41021dec00d07f50eee00687508773003480743b7801a332a1d9c00d20d10ebe0068a2e8743003464a439d801a27b2050c00d01410e4e006914e871b0034767437b801a408a1b8c00d1c890d960068d7c86ab00347d2434f801a3af21a5c00d06c901be006806e85ef00347a942e9801a57fa160c00d2e250aae006979e854300348564297801a592214ac00d2cf90a4e0068c7484c70034a8e4261801a532a12ac00d20e5) (ReplayFast.packedGroup 6 0x5940e381811fb606f416084610df61b745af96088b631a5c03a80711b7a1a4c0ce85b11dda1c5438980490d5f37f444045b180921b7403a81b903420064006837b065a0b0414083ed07ee0afc98b88b9033e2a5c06f839f141626cc1a18891085b35242f443bf827e1f8433f86bf0d821af49dd82f707360efc6de8643085a0b66276896505b217fc10c80aa897b1fdc55c43bf873612f40d881b506aa164436e86d111a62a9407e83be8b2323e42bec7f711d112f6417800d0dba1fdc47c88ea885b1af436086bf1b7a37fa1f0c6850d2201da133c59d04cd0efe6fc819884971674355872a839b0fbc44c868e81d316a444685b10b5e1a3428987c7241a0754074413f839a04fc17b93050e0104fe0e783bf033e0c44a7e824b00920a5c0f186dd039a04fc0d081ef0fc21d4c1f081b90d124c1443b81bb011e17ec3f487e71d322a944d990b51e421aba1f0c19f062207bc3f987f1052a2d8c1228dd5136642d443280e11aa10efe1258049052e078c36e81cd027e06840e781ef0fc20c9c1a282f703720f8434b86850d224c5c03b821906be0d640cc800d01a60e2c054857d082622447ed83bf1d310f863f081cd04960d1417b804903720a5c0f186dd027e06840f783e10b5216ac0d886950d1e1a340cc8f3f1546361c5138fdb1676072c194815e87c31f840e6824b068a06e424382f7064e0f8421680d306be069c10c86ff0f990f860f187e1039a092c1a281b90fe6121c17b8049064e0a5c36e83c1027e06840e781ef07ee4c5c2d183e1097a4b6c2b28591033200340a885291ca602a40af831b0d4a0fd43478fdb1b2219d64cb82c704f912f62618553097a19d4937815e8ceb0c9c02483f5000a0fec44a81511b220844a6443e1a62e168c02486dd04ea0f842c88553000a0fec44a81510d5a1aac10881e7298d16460f1856503320034289873b1a623cfa216c7e1039a092c1a281b905ee012414b81e30dba04fc0d081cf03de10b43528db10b2209d433a92db033200340a8873b1ca63cfc01b8aa30902295c3a187c70a26001233ac1e300920c9c14b86750e865b4c6d584a91b22238a3a1c1570fbe057a33ac0490dba073c0f786748b230c9c02482970dba073c0f783ed013e0fcc254859102be19d624080370ce910b63f081cd04960d140dc848705ee0c9c024857d085a0fb404f83f30952164437fc15702be01dc29485a3097a1592216c7e1039a092c1a28275049601240dc829703c61b7409f81a1039e07bc216457d8fc2073412583450372121c02482f7064e0a5c0f186dd027e06840e781ef0e8608641628275085b0664006873b1ca63cfc054831b063a2a9455184131416295c7ed85e90f8e10b448385170a390d1634485948497073409f81a1039e078c0f787e10b5a1bfc0dc87bd0e0206ec53b8a430dba0a5c2fd8aa51416092c0cf8595064e107c34b87151eba1b0c38382192a8643c406992490bca17a414284a50ee222543a495b90c46091a125c5fb155624942d68aa31a862a9474a89b30fce1fa418898731412386c4fd907b1e42173c411892f068a241c4bb857d0496040c07c8f6e8f7b073437f930503711d0e158830324911c0e47d81b48dff1c0c36e800d0e0604fc0d0869b0b5a07341e081e303321b743f981cf03de0a5c05488d508262a8c7ed8dc50dfd1c0e2438a7903991be6abe85a52a5919d67298198893312648af45698d9a1a3a26cc5ad101e1a740a08395139628a41eb87bd0ce90e562d690b513521d0c3dd87b916ce15a217fc9cb154a0bfa0e6c3af0df604fc0d081cf03c607bc21a81cd033e53f41fc83950e0206ec3a987e90fce136436e808f0bf63a6455289b3216a42ac357c8651aa113663a986fb033e0fe40e78435034207bc02485ad03321cecc2f97430dc648944d780e1045e1be45bc4395839a53f40cf81cf0df610d409f81a103c60e5417b81b90ea6001c4eb8aa30d5e01242d68007137a1fcc3a983f9039e10d40f792ef03320aac39d822f2e861b8c4d780e109b22df2357c1b9039e07bc36e8b631e7e26cc0bd43958fc223fc1ca85778d12231226bc19f0df606841a186e3135e16ac69281b104c61a5426b43958df607340cf83f929fa073c21a83af027e06840f187e10b5a0e540cc873b07721b8c4d48059135e034c4e580f716f2098c0f9813d0eba065c451876d112a225c3a48474872b04fc0d085ad0df6073c0f181f103320d8639d985e839b073417b929f0e010bfe1e883cf028605043db8279125a237436a8938839b073c37d8435075e04fc0d081e303de1f8417f83610332073439d81f11b464a7c4518773112a225c3a481b9094a0ffc2bb804911f2150434d85ad0eee0ee44d486cd140e272c47488e50bd20f441ca86ae8aef06e41ff81e303321cec21a86dd001a3cfc6e886e7154a2a8c34b82a113921a541e884d7827a1a3a1b0c1cf0df610d41d7813f0342078c3f08487037606e49eb86dd0bf62a9455189c903321cec1dd89fb05421a242d486951196430c34742ff842e07c437d813f0342078c0e6c1cf086a0664155873b30be3a542d68aa500923cfc36e413f839a238446f81b50fc2066409f8577075d04fe0f181990e7607343f081cf11c20bfc95a81b90fe21fcc46f81b503de1c0c37d83ff086a223c6d18217113e411445186c9033a013c0b08361015a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x964105804084bf23e486096db0fee40ea0bbc095085610c419682c1295d038e1a88382802705dc7ae88ff002616743f0825f0fc2004c0bb819903c6038c18186dd0d121a5c7ae86bf0342003415886d1036223fc27b9305036a1eb40cb829911490ac639d829b03de07a498286fa83d316b421d88dd1546278c1da876681c7078c0cc873b06061b7400681770d121afc0d085ad1eba0a6c47f80130d2e04fc3f086cd2c821ba424782b10576038c18781970fda07a455188dd086610ec1f686fa83d316b40f789e30ece44ac37d813d07e505de00987e102ee1c1c133417786060bdc36e8013012e025409f81e30fc2066400681e90e2a05dc216867f27760f4c8ca8398885b078c09f801306060bdc0cc86dd001a07a438a8177036a1cec0dc87f10fe6159c0f781a1097a282c07e8e8d085a16b44d4857d0362162447d819c8b13072c0eb85c91f52373a2bec6d12c8510b60f781e30026159c18186dd03721fcc3f88199034212f45058697001a0dec17b813f0d0a0f8421681b90dba07bc0cf829506ca02a42218445128624e431691551fb505de0f181990e760c0c36e800d03721fc43f982f7002616742b38697027e07bc3f0839b03420dec25e8a0b02ee1a141f0842d033e0a541b280a9088a110c4a184d9a4320672216c6970432106c34084fb2a8606c425280d30b5617a20bbc69706f606842b3809702ee16b44d4842d20aa0c244428589289510b60dc86dd2c12067c14a8def062e0c541b280a915321b5c2218a5b023e0e8428d87c683d306e43f887f30dba16742b38097012a1a5c0f787e1085a06841bd832d097a03f426c81b10afa06d45658fd90b1207a40bb8f152a5a415414a41e98d2e0f844e982b1057607a428583f3086612e40af80a90e9655f414a457d8c5a1e6c6fc81f11dfa0f8226cc697012a167436e842d06f613dc0da84d90b8a157c3a4874b2d1e057c2c083f08abf0dec2adc5c51e2113de04a806c89b3159c27a81ef03721fcc3f881a1097a1a5c1a781ef093e067225eca97154a213a24fc5ad0e76282c74689a911f6178c0eb84f71b9d10b633f839b07a6190c0c343d3836a06c41dfc5b31eda1b4455280fd06aa37da181c0130b3a1f8424f40138fc2004c383870507a619fc9dd8303077e4dec4e64303860600ea1e9c0130e0a1c1c36686970fc206841e986950dd600ec2d6842d1eba0c0e181888a885b1f84a2f86dd03c606e40cc800d1f260dec551944305d622021e9c0130e0a1c1c3668697027e10b4024868907c20f4c36e442d833206c43f08281077f1abc32c428183c61cec0d085ab0d9a04fc0f787e1040a03ec4e681b90df6214c3f987f115961d9c0da8a150c5a37da009c0130dba23e42be813e838f3a4c5bb417780ea01c43494013877e071c00980e3037206c40d08697027e0d8c0f181770d0a0f841408def117236540cf93290df6086416095433096484a140c13f03c606e40bb83d30db21b6c4678a97141620b42d581ef0fc20cb4160921302ba00641638281127215e47ed82bf262e067c070842c87a706e4467934f0df60cb4160921302ba0064140857907ee1faa0bbc5ab03de1b449a7817708263f6c6e2821d154a2a8c07e89e30ce219bc3dc89fb0176051c750819c843b29ec67a41778da23c5445c87d11521038e3a981a1036216ac34b8863027e078c0f788b1040a23fc3448f5d14ee1b7414d86fb0da210ec94f819f07f20c4c26c848f076a1eec51689cf079d004e1df81a1038e06c42d58697027e078c0f782f7032e0e4c10286891eba1fb43f786dd0da2123c98286fb08761d9c1898321063e2a8c46e87b7108621043398a29145a282c4e780e307a6004c0bb40e38b560ff410e893100562c7c4a685e90ca2038a247c9a9145219c4337813d0f6a4d84219843b0df60cb490941c7877e068434b813f03c607bc3f081c705ee065c10288ff0d121fb43f786dd260a4a7c46386fb033e0fdc21d8313072a0bfa0e3c3bf027e1f840e3848f003204547ae88ff040a218456584bd110e1c4c776849b8c4e126c27644bd85764f0a247c13f040a1b7447f8f5d03c61f841818199001a1cec2ad82050126066416386dd0d863d74344869711fe29dc37d843b053606842d688b10ea6218c0f781870b4a06d41a784bd11ba1b5436b891b14c620042a2854b2f6a178c190831f141a381c24783a0897b06845528aa3141626a481485e5061e067c06992433159071e09f83bf03421a5c0f187e1037216c41f081c700320b1c25e81990dba00341bd832d0582157c1f1819d0b220e043de86ff05d60b7c3ef862109a61d0c38c88828fbf1c5438988808dff07bc37f84d30c4218ac32481b50fbe067c1d888a48fbf3cec28044f189e2158c0fb47bd8032172414596211b6a15e427896868e870b1c0d081ef0fc21bfc17592ba8dff582439d85ad0fe21fcc37f8dcf0cd654ec469466b8fe61b5436b80851272267c7ed920d0826289c06e81c315322a6c4a08a5b0cd61f1a37fc5ad149a3c0c36a94428b230bbc17094470e3222122afc389047e0bbc17085c90c461c543898886838f1f8409f83bf0b620f840dc869703c6024c08a81c70d26157c2c881990372078c36e800d06f60cb416083890706088c37f88b9152e3a346e784d308f618a237fc3f7052a3e741d88ced0ee1071e0c8869703de) (ReplayFast.packedGroup 6 0x336c58c40098fc204fc00980330196066400480b303420e6c0da80b90dba23e44e6885330f6229205cc1b103320e6c0da84dd0d9a4aac0dc81e3001a3e4c55280fd0f3607c453788a304b2227c1aa86fb01d637e430986ab02be03dc160905108e902ce05c80b30db902e62e8800903621f8400992ab0372066402488f90d360a02059c1b10fc204fc00980cb255606e400486cd03c61d4c0cc81ef119e00347c98aa5154603f46c39643144e06d46d885a5017202cc3858acb1116099cc2640b99442218c3d840b3836206647c98aa501fa590c0da85a50ea60d8c0f782b90172134c8b38631016502e61248f93154a03f4b21944b036902ce7c98aa31b0e289c7ed8951154a03f4b2185ab209e185412880b9088a0422004c1e30fc204fc009803301964aac0cc8363035223e436e800d051607c40568009034102b61cd8828801307c40cc882903721b740f882b90df606c43f887f30ea6066439d81ef0fc213d42d280b309a6137c270850b097a129425c8a0b0542089479f8aa31b0e289c6d8894d0012243418b80ad1efe067a004c5ab0396002418a825b0d364d2a112c6fb0dba06e43f887f303de110c2228b6b12722a447ed8d3905e23db40e5825a816707bc0cc81b90fe61fc40d886dd06a216ac39d8dcf0452089417784bd0542094422280b306050bbe36e81ef03721fcc3f883511b9e08942d586d905de413c05c830304a10d465288e8d154e258c25e43038dba111422185ab03721fcc39d81ef05e23f6c4a38939120e103c4b186d90252145c5518c7b0bb625b2178c6dd088a06e43528413144e3c541b28a990db2296c346811f2d6102ce2d587f10fe6002c05c80b305de12f449c8a0b13ca3f6c25a86a50bd10bbe4b186d922d509463f887f31e7e2a945518aab14163a346c389251b9e289c1278251044a3f6c8f68477128e22cc05980010bd10ae60d881990e7607bc1ff843b1c622a945518aab1d1a361c492879b036a0e6c0d082a1144e0c8418f8fdb120e137c6e7824f04a211da145c6dd036206e40f787e105160e6c0d085ab05721bec1bd843b04b21a9472984df1fb60c8418f8906857306c482a82951eae1a34451832904b50a2e0d881b9036a137412c86fb036206e4451828b052a0ae444f832903423d5c34642b9836a06c41df825a8517228c6d18a6f26ea1d240d083f71eae096a12cce31154a2a8c74680071b9e067c1118da32fd2228cb7341a98fc204fc009803301964aac0dc825903521bec14580f30db90a661cf819c85170664467800d1c622a8c003819f26ea07c43cd81b50b4a2b2c395952d1bfa01c40e441a984b206c495581b9033203ec36e800d053206c40da84dd065a0a2c1b881a92dfa1c942ce82c107dd0a6636e800d0736169456581a10e56222c6fe82e52dfa072400c80710b0a54b41fd9055052a3d5a12cc1b12556066412c86fb01f61b74006829909ba06d42d28acb0e5637f4a2742998df60fdc0d881b9051606847ab868d0d1e05fc14c825b0e960ae403b84311b46121215cc07505763f6429c42998a52124c6f98076851706c41cd889f036a1e6c0f888a304b61b447b68aa906aa277c7d8425b82be1a3a12cd2ab03320f04215825903420e6c53783b281e723a407988510fed096695583c1085606642e88259064a1d2c1b8944f08b6024c0d592d520c6410a12ccda303e220a40efcda30df105de776944f0e51038e1aa8df88197004c3f082f711fe233406582670b3a025447f944f0e55032e0cb81990fc20bdc47f80cb027e08144308acb0f59032e17b819703321f8447f80ca819f067c37d8313087606840f78ded01be0e7c4d982ff09ad032e3c7878d03e206d41829496808339d40c4864311fe18943258d268067004c3f092ab05ee01043f08013027e078c95581b90fe21fcc2b3809704be4aac0dc86dd001a078c44a819903de1db43b581f30066125406780cb114608440f8819f0f3606d41cd81a1097a26cc657819c819f22543b6809704be1b7444c8199019e11ec67681df0362096c6d1816302a20e0c0cf81a1086648fa067c8950ed612543b6825f0dba22641c483850866498c46a8aa31b0e038c0f8879b036a0e6c0d080cf042207da067c89902a2033c76d92e281c722546d1820b033e058c0a8919f0341010609f825f0dba00340cc87e1008223fc0dc828b0032218414c81b904be1b7444c88950eda00cc12c86fb0f96524415f80e302ed096644a82591c610a6612f86dd112a10cc16088d50df609665518259000e06d40cf85a51b4655f4b86428b91fe06e412f86dd03320a2c22a82e305e21bec12c81b50b4a2212145c8ff0372097c36e8199053206d412c86fb11fe226444a876d05160bac17782b90af10a2e44a876b092a23fc18185a310fe13240b1828b29f10c0e44a876d11322214854830505be0b8464182b987ea0e041a8921e8533226444a85a50ed6125415c888505be0b8414c42b991320bac177829987120e0427880ca808304fc0cc80130fc2010414c82b9196606d215cc899112a1e6c0f8876d0ed6511c10584950f4d0ac644c85c9051608fc278914284b3225412c8e3085330b8c17888828083097c46281b90dba003444a81990032218456581b5008210cc16088d50df609665518007033e368c452404184be226444a93b50eda1dac15c8309092a)) (q (ReplayFast.packedGroup 6 0x284a133c1b1074e2e3a09fc3a70999033e18991c4816b2fac07d8c00812f416c32288370a8e15ec3a495b90c461b343ac86c9098a461c34b80972b0a234c5518d872ce20f3204bc8370a8e15ec3a495b91ada13e2019c03b09da169c00c8f850c4d00260048701090e06e401981a1012e06640dd80b5278a0f9205ad05b07c9025e00483de80fb137c48340338fc204fc0048701090e06e40f181bb0fd200cc0d885ab00fa025c36e819910621cec0f780cf05821bec05a86970d121b440f440b5816a232a067c7e1027e002438084870372078c0dd87e9006606c42d5807d012e1b7442c819910621cec0678689119602d437d940108420f9411fc4c30b3e15942898529041609d43b587c7112a1d2c52d825b154e5572105c32d07ea05740af80190aa208fc18682f2816b0664418873b036216ac7188aa320521e4c0cf80b50369033e3f0813f00121c0424381b903c606ec3f48033036216ac03e80970dba0664418873b0da23db48278aa515460c3c07e89e32c8606d406788cb04161bec814819f016b02d4921420ba802130c2cf8565065214f2067c1ef0d2e1b0c0f4912b0df604f4a0083ee812f078c0cc873b03de01245219273008a06549eb88f30fee1a5c42e819f11d20b1c1fc83130d9a26a43bb8a29087244ac846866e80fb002403e86dd011e078c019826703761c0424381b90332216404b8599036216ac2e887e10df6392406786970d121c1c3688f6d154a2a8c07e89e30cde144c2c684d3048e3eca067c6fb0e7616ac3f481ef0fc2232c2ca9401033e130cc2e85130a4a1b447b6904f15460c5418b89e314ae19bc33b87c70d3a208c6e28997028e01fc13e409783c6066439d800900fa1b74047803304ce06c42d581bb090e06e438087e1012e38c45519029033e5c2405ac4c30719025e0f181990e76002403e86dd006606c42d581bb0fce1fa424381b903de1a5c34486d10ece599a03ec567006606c42d581e3001206ec3f387e90e02121c0dc81ef0fc2012452192730dde06549eb88f311d21a5c0cf843303320c4c1fc83950e76272c38d9135079e050413c889c806717440048701090e06e40dd813f03c61f8401986e900fa5a3c04b8199033a20c412c80b51e22188431486fb05021b7406795270ee2085c105819f02260c4c29783bb14710a061be9426819f078c0cc873b001206ec3f387e9090e06e43f086dd10b2163438e85970e2623341fb9243019d02d637485c9003e082c3b895271b3202d45ba42598c92032a04bc0090e02121c0dc803300fa1ba404b809504ce166432486210b921714026801f0a120dfc26188f30a76527a127c69725061a2205ac55924e6527a03ec1bb09d20f9a019c0090e0204fc3f0803300fa389432484e7033203ac05a889507c63bb41c48019047a0f7a05ac0eb03761e540f8889b1146172203ec7e1027e0024380848704ce192406581f1006606e400986dd0376096403e811507c6006412786dd0df610ec05a407d8c4a0e24313807d0b91099e004824c84b30c3c192832d033e1bec8ee819c849f0ac47884229914e0cea019c009027e121c0dc801303c61c0421982c1006602d412641a9842e0ec4a8a40b58df6002436e81e303761c0409f81991e7e2aac49280b48197228c2e4862507c63e2c08940b58c921f843ca886b03e2228c453819d0b9211dc1cf86250716067c1f182e88067004c16086fb08661b740dd87e109a60934273819901d63cfc3ca886b154a2aac0f88e8d124a228c4538dcf022611dc11197b280271fdca134009827e1f840098033019600240d48225034202d447c80f2844b0e6c32191c31dda0cc4310939709da167439340b58dba00343f0813f002600cc06592ab0012078c0dc87f3035206743f88753033207bc05a822513663a34114824f1b9e134cb4786210abe192445986a5036a36c43cd898303e2368c0cf8caf22ea37b2127c1ef04ce296c1b1825907fe10ec7188b7b1556067c492824f09a65a3c6d181f10752153c674426795322a9c5b588d484b31a34289873b03de09643e3899f13360b440ea89351a6a021411984130752153a114c1e3027e004c0cc803301961f8495581b900121fcc0d4819d0dba003405a82251d1a1cec0f7822915462aac6c38a57124a289c7ed899704ce373c127825884cf134c26d86210c9206d212cd20d0fa9093e1ff843b04b2093c0f8425181061cec2b8856d1b9e1f1c90681d507fe10ec119824f8752093c23b422983c638c446a88d30df610cc2b8832d066e373a112c7f10fe61cec0f78a59152e2a9425e8a271c6223544698567010615b47ed86fb167e1f1c4cb8275241a09f434785791b9e072c0ed83f7149a057c6e087491bda59740cf40b58dba06740dc87f10fe607bc05a8225154a478c25e42258b5a067439d81ef14163a344d482251dda18842c4801909d21c0a112c69b03de18ac324849f036902d60dc86dd0d3658243f887f30e7607bc16380b50dae1b5433584bd1e0624e46e78a0b1fb6134c06e86210c564b7a05ac1b90d360dec22a832d0b5a1b741b181ef1f26413c1b28aa51546103c74689e3288619bc89582e7016a0e242c483e3068d06a695581b90332078c36686eb00761a5436e800d1f262a8c05c81a10b5a1a6c1bd845528860b7c175861a81731ba41cd8643238617e419889650167) (ReplayFast.packedGroup 6 0x16fc2fc93cd096e44fc002868f0a661b34356801905da3f9c24a42ed87a60cd4b69417d8066193c016817d05da016c6c242ed83ce29fc69c835d2981079e2f98f9682fb1afc2df85f9279a44fc24740338d7e00b4019925d11fe4c141ca835505da073c36e819d033e06c40be81011a36079a1cac5bd0c8618d2176c355219200b49a194fd11422a0453f8dc11a723294ae489b111ae219c36681e715ae0fcc36b8bc517ba30c45f983912ea6282483d83f9163603e4432890c83cf16fc16140338d7e00b48fb82970dba14242de8e750c86079c89f85f9236a0cc4263803305da44c43a3880b09260e52176c19f033a0bb40e74033805a067c1fb83f900661bea284c02d033e073c18881bb033a1afc1aa81b1024e04044de8e951662272455285fb03c646d4898874710160fdc1e98af30df5124e15a87dd257214da213ceeb182d00ce35f85bd0c8617e426383311e5a0cd425496d3006510962df818902fe123c30043eb8b7e1a3c247946887a716fc35f940107ae338c91d919b0009079e2df86bf1cea1a5489f868e82fb073c36e819d0df629f40d8402d805a05f4a0992430d8e0fac0c5417d82fa0c9401692430d8e109c21283d30a22130432782a3092628ec301889516724a7c40883530dee079c42d44f198d610ec5fe44db844210ec8a4449f88ee074423c43f3971e2b5c5cf41d1838207421f3cc6b15ae30ca0bec3f3093e00b420f90c924861b1c1f58427084a0f9c92e817d07a6144415185a926120e9456b86d1154a194c74a879d06ed12565cf849517d905f692186c7083e16fc29687ab02f9127e016849307a74a7c1e94495980638b461c4493a4861b1c21384250982193c151859f147616fc901801f1182159429e8583012a07242aa43d3805a490c36383eb236905f62df86c70c020f4c2b0941a805b1afc01688cb100a44c40c5402d87e6127c016817c891f00147f4868e82fb1afc327817d0a0e17f4301940709824a7c41388ca805b00b48b0849f02fa062a1aec495092500b624f86bf0c9e141c0be802d253e123cbf0417d8be24f12016c35d0d7e127c32784f101da0f9c0be802d05464a7c26d402da276127c35f864f07ce0d7427894c1005a2a9474a8d6906ee16cc368879d0ca513c62df87ab0f4217e21aec6bf0b2a0d74982818a89b74c247cb8a7f1a721254a9f449f8d7e127a26bd58f0f4657d2266d1b514de1d42016c02d186230cc7578bf2805b1b4456b8fef2b1200b45fe44ad8aae14ea24fc8cb253e0d748da437786ee2ff224ac6d12c95124e6188bdd186611042fd435d9d620d720b5c16b18a50fae921841f0be2207c26383eb21021802247c2092bb5121651d807687e74f5c1f9447b951a188a1f3c3e7253e0a4a1f3c47b037617c49e283e688f720542fb85f12e120d7437288cb00e601d41ab900485c70c9410482e2887b0eb45c5443994de10b61d68030875307c41d4819c87e7504c0c5432f8b7a058c11d832e85c708ec437838504d206dc171846887bf1e7c0cb41a5834a2a7a0e8c1c303a10f5e2df83d3227e0014347855328d10f4e2df85fd0c021c2c2a9868c840710f410143cd92b230321dfc827072b01dc7af85fd0312232a1c7c7b3001207bc3e0864d0f850e3604d88ff024651dc36696f883d310ec46e81e9154609dc52b87108137066441d873b0d121afc0d085ad1eba0a6c34b87b3001207bc1c689a9139629643e087110a364c1437d843b03d209ec36b809a871b3d7440e88ff260a3d7437d8313033e1094463437d98661ea46034371ae6a0f445f943338666062a161c8c511920b0c346868f19c65f721b4c5330d19026e37d81e300121f0c13c87c103de005c28c809b07fa468c1d04351912e1d3c3a68eb6868f14b43ee433b939241ec34f85bb0cc624c4486827b07ad0cde34d8b348653055c1878fff02bd0c3e29a874d0fad0c36003936e860705a402d42f39696474c48642f1ab6e3a0400c81510d5a1a32177c5330d963a0413342e78d9a1a32168c2d10fad0b7e3eb872305a314b403b42b98b7e227c451825a856f23b40cc428ba1260662140cce102a109f603b81570d1d099e1f0815104bb14cc355868c827f14b434640cf8f2a1e440f840c38cfe16fc64c405ba0b64f1482d805b1931025e14c819e80b7416c32793a7012e09f4133813f20b6193c8b980d3106e225c3a480c300b64eec1b482b705861f841f9825d04fa31a462b8bcf019e53ba12ec09704fa099c09f9387012e09f4133813f0f220a2a09fc69703c606ec0dc86dd03623e9c368867e80b70e2c41b874920b6193c8b995b90186225c04b8deb0d2e09f463c8385047a097487c87e100b63ef41f98281150204fc7fb879100790a066c386f3116a2f4a09fc4671c0204fc5ca427da0b613148448c81112e1b2430093e33131099e0248097079a099c13e828b050216cca05428b812e416c62a803d18ae22845408d871f063262140c27d04ce025c224828b278203ec99c80cf05010a2e1889339050329cc3c88a811fee228213ec09708920f34024905b03c600240cc81b10e7616cc13e80fb039e0c449978697193109f604b81b10b6606640f1873b019e495c1304267812e11241e6804904ce16cc13e81e30332067439d838f30de03ec2568e3b04c109f622483a72b6a2e545cb8b9901f61cec3f284ad1c76))) (q (q (ReplayFast.packedGroup 6 0x7860c5802d068a0f9c0f08c2918722fb49508a811b82300c2c390cf2d5a2f520f0c02d07de0f9c864818b068a40b47f3882f0d9a09bc3a3880b0fb21a241ef82b505a2078486743e787ce53921bcc74710164ef47ae876b06f244c21f3c3450316109c1e0824d09ea00b463e83e70017400c2d692a10da21e445408a7f0a46278c69c95651eca235c877800a87cf30ccb17808181020f9a1a2c02d068a43242658af918ca30a463590cb18722fb460192a106322a0453f8a8b0f2216d46a18ca5124a18647a78e2d020a24344848979131205bcb1144cb805a0fbcac2902c87df2a946db835d848e22821a2d4e5031600b4ac2846f06fa0d14176835d154a36dc450879109750d16ac2846f06fa1e441a2437d985e58b404088d4868b317c6118c332966315c31792a102520df2176c689064e107c176834507de5b4c905881f1b2212a400f853907f511f62e286950c410be60e280a6814b11f4052847882df0be482b816f2ee90dde0d081b10b56091c1bb44bf8a5a15920ebc1d70465002e48d800b09c50b7616e92a0894f0204718421d925a2dcc368821c804312ac3178317043e00ac58d802124fd05ce193841f0b2a05cc27f420d8b92232c7ae86c5041a3b9224ac3971e9d03ae2e283bf0a6a03aa249c5c100311246356801885a31d1c405830f05a20544244c6b70d1d10a62d684b12371041e36d81071fc90b4665182d0884f1d1c40582ef0d120f7c178852d28010fce4738fb701df03bc42443df8d12232a1ebca5707763fac28983be87a71a7488943bf8d2a1a241cac5c50d190e46253821e849b47dc12641cd9a2223040ab81cc86fb29fc69c8f6515da2f3c6528a8117ce3f7418883911a8604142da8f6a86ef33040ce42ed85da0d121b8d73d3096482a12dc15104b507664de81d9149d0ca64de882f1392506216ac2d500b6133a16ac05b2aad03ae07589f0843f0c5416a41bd83de00240f18831002d05f60a198568167008c0c5400b801612245a740aba29a274444d40418a5a0014019c32902ba4bea016c02d0d7e00cc02082051506031c9e7927311e641940d78f5b00ee209c0c48185015602cc32784c521b102ce0b1801f113222547ad95450bda212c3b740ab8c0212fc3b28a0e80831afc059817d23060f7c01686bf037a190c2de85f9016600cc7768e7511fe132c9cb804f003e1244055872f073201040388e7b043e21f457482b7847a09b20dec0b302fa06f440a92b48443228453f8d392be21b445f98c2f301638c20bec8ff0d7e193c0be41bd805a02cc982925d037a16fc11086dd033e06c437d839306261e92110c1bd0b7e0d54016808706e106f601680b3260a497435f81bd0dba067c0d886fb07260c4c1fc843b04424cd4300919d056d06f61aa802d0166021c0de919d056e0dc60b5802d114229fc69c8a81139202cc982925d06660dc426b88d686e31b445f990bb07f210ecba1866906e10cce5e286d120cd0ade98286bf005a001481592b502fe207421441bd81661afc30086bf20563c9495a40b3837a39d435f86430b7a17e40198eed272e062c9e28331132a1c9c37484ed016506f60de864f03160c0c6c24221833e034c0ce913f073e0d0c4d78d3915ae15a446b41bd849a06f42df91b500660adc2df8899005a17bc4058376837b06f411082b7884e00b41aa809114fe34e415b890b11a209ba110c02d06aa024453f8d3929ca46d411087470d7e06f482e802d07ae44c448586cd0d1e05fc8f2422186aa06f4016822106fa136cb5f41bd806646d435f802d06660ddc40591310842500421184c71f3606f4300437786aa0ddc1becaa51b6e33949044377844256147b6837c8667208435f83d32262232c1f582ed82ae344215bcf6d11aa0a2e21d8bf2837b369c35f87210e3a1c2c4658423280244fc2fa8d270b826174293801908ae06f2137c3e702ab2b5c80140338d7e00cc541927311e606bc0aa83c3030a09bc327922884df00cc47981af02aa4974016828b04de073a145c03311e606bc0aa9305005a1afc72194fd06aa228453f8ca529ba07663c58dba835f16f45474155806623cc35f9273279e2a0c02481550c9e17640d78603115e007c26284c12476150403b88270a6e061439486f1297255520aac0330d7e49cc5418049005a53f40ec81cf036216cc145880b196e066437d843502a90a2e016826f836206d41aa819d020201240f185b308920c4415b41d98d7e00cc93981d91016062a0ecc02d0066112435f927315060fdc47994fd03b20d544508a7f194a46d4688881f27fe06149a181952a8a1ae421a836b04460d546ae81f3009e09bc3a841e7a33a4cf43ee40a18b961c22019c6bf0066193c05088ff02fb1694901872f030a40aa050c0330c9e00b4a7e86bf0142073c14b86dd033a06ec0cf81e7036239d489f817d072a1bec1fc8cfd051505f68c49187096e14442de817d2d7e60fc99541e7833e0c440ce864f0d7e3b844de8e951b822a942fd8ad703c616fc9e680d3072a236c1a140a180661afc19980a082fb500419a83bf242e232a050c03302fa079c2628747101602820f3c3a5005a079c53f82ed194a34e40be80330c9e1afc1f983770f3a53721f9c3950bfa4a6c0b186d113f10e5689f8395031210845aa85d8872b343c86a80710bb10bb66528d3902fa00cc32786bf005a) (ReplayFast.packedGroup 6 0x3a612481e3001220d41b181a103de18141e080af033a03a4222844302420c5418b810d1546295c7f5883d0a360e82086c443088a20d48f1807b12662c6c4948a0112d2255c025810c82430e7c2d6873b1352224c52c898d0e223fac7908e9d053e38ba086c0df073e0c5c10f810d0a363fac52c8a5d14ae25744f08a6b026611c40e1887102421a642c940e9873e078c39d8009106a07bc0b985fb0cfa0c5418b8aab0a321454492849f081a102c33c400f801e033a040c08f03761b74005818b005a0a5c0e78199106a02040cf94fd06221e540f8817310161d1c46a90cf01d22a940f983f71fa105ce00481e30bf60f5c551408183160204405874702e6161a040c08f03320a5c0dd86dd049a002c324818b005a00240f185fb15460f5c3ca83af010207c20f0ceff0b92083446c92da811f14840f0808f0016062c126802d001e082c405874701d608a6867825901d242c427384e91eb614da105c20b27b608a43c8820a8453579c25781cc841731ac61184f104162f3a0f0c08f04521734114808f2686062c0f08747101600b407483f7045a1e4411acc1f1c8e2f2a116cc231dd22f3a114c18b011e161c0f0420bab0a23545518c5f17fa315c39d81930b5a40a20f0c08f219200b40b094e5039b561446a8aa51b6e22840aac46f0c7a332425d408f8016062c126808f10161d1c0b983791c7a04dc1d194bd1e22094c42f413780e6109c4058649026e44c47c88f5d0d8a172411641378e8e500421184c31562006cb13408f8a42062c005824d0c92023c05784f5005a3c2404394e52b0a04dc3c88c1f18aa2b945e58b950b5a18f4a1a80df150e29fc6ad8a6d1a721a7434c8e5521de33d4411892d0daa280417e917e826f317c62b8bcf0976356461185ad04920d8c3028ccd19ea47fc8f189331252255c02584bb1732228406f8a81151229cc1e48317021a04da057c5c50d2a3c441f18622811f093400586490316023ca7e80811651023ea7280af2b0a023c016846f0f222f2cb1688d5154a36dcb2240e99196455c3b640afab0a023c1e0800b005a2bb462f8c232c5e2f9c62b8bcf0e7623541888aa515462aac74c89b31352295c49292d90b5a1a2434a80e8811f0934005864903161484040c327083e00b410b88c33096268499096d3095236445429763003209b40db862709fa154490587728017062c126802d015e002c040808f02aa1b740dd81a10df6066421d883511aa2a944d98587046e067c114819c82ab09340c580af02aa002a047c02d02aa1b740d081b103c6023c37d85ab1c622a8c0e6819f0332074639d9028839b003c1d44155810e5bb4007d7e9042e4dd40c496651a22003a040c00b015e062c04081bb0332025c78483da8103002c057818b010e3c24b76400b815e062c126802d00161b740dd81a1036216ac04086fb087605540cc88351c622a945518aab136624940e68587033e0fe418984011e3640a484c92d9028a24120e6c80b0df61a241ef812707ee490c137819e82ab1b7437d843b005a06840d885ab037607bc00481e3011e17ec5528aa31556295c49281990e761c443ca9029054207c40cf83c526ea11dc23c8247033a490c094853f03a1020600581bb03160934040807307b902061e0802d001606840d885ab03761b740f780af0316093427a800903c6023c42c819901021b447b68795209e2a8c55381f113c6295c5368f09076a3fac388883d033e146c0ed8317120e2454500899f0b2633ec438408183c600b40dd8199001206c40d08753039a2a945518a0b14ae3fac3ca81f11e12067c12385ab09ea04a467c91af0339002e00594e480e71d1c4058f750831002e01680730016020489184f314fe34e40aa890b0da20a2a040cc23186613c4040400b80e6062c005880b049a00b434483df024e0fdc92181e1041613cc5408a7f1b82272469c890b046a08fa137d0d11e3508fe2798a7f1a7238c4af24235906a234486f8b3717f1082e016912283c3308c6198bfd09e22f3c950816f83262a0446b8e311b82272459b40738316002c3a380af049a00b4196842706f220bc0b7846f09e629fc69c8f6d11aa10cc1a68fbf19ae01cc20c416f984630cc69e92a08017002c0168c7d02de400c005802d18fa05bc9508a7f1a725afc3c895e682df30cc27896c12541002e126810502de078427a83c100150786126818b015e04140b7885909e629fc69c81cd8d1229dcb1a96bf0d9a10cc0e683df084250042cf84c30aca14a4292825b315e082a0b7cc33254229fc69c816f0da258d20b7cc5f031629dc057824d0d122164ac28c572c6a5afc39d86cd086607341ef84212802167c261823f0a4a1592082c02d08dd02be0b0802d03c21b740dd81a103620a5c0e780af0df60ebc08281e302de1b44777819c82df062c405802d0342093434483df07ee049c921819f197a0672093c59f098612fa082c5fb154a3a54716819c815f00b40d085ab039e0a5c36e81ef03160f04093880b0e8e109c0b98ad70da206640cf8aa51556431405786870e7e1cf418889b3124a041434e869925b23c5a093c1cf052e00b40d081bb0dba07bc0c581e30bf62a9407e8127033e0bb43688ea50339049e2fd8aab124a16ac5518d43154a3a544d9831121e6386c50481270b6a26a47908105120e245439d8975131e05bc0e28e6b0469)) (q (ReplayFast.packedGroup 6 0x2e016800b11fe020400786dd034200c4402808b253e065c0cf81990e6601cc37d831307f2024403385ad112626346f6819c80cf1a2403383bf0d2a1714466864922521a3ca70862881234a7c0cf86fb062610ec0cc8733100a23fc0d882a10b562a948148a1502d60282018c00f0dba078c005809b005a068447f80730df60664006803101221b3436881b12df206d43c69183032d02462d681e30e7610ec00481ef03d24d8446e869d063e0c845518a57071d00c60f181990e76003404d8009253e067c18983f900620efc28987c1033a3da452c40318626066439d843b03620a842d589cb14b24d8489a87c10d9a04f428983fa801f003c018800b01160e92033c6890b8a1a540bb88cc8063002c007809100ce18f4045803080cf002c00793050122022c94f87b310c655045408a7f151637044e48d39124a02848ff8121199a478c58f899900ce10ec9bc810b86260fe48908e1280cf16b46a3929f11fe2fdc5df806723f210a40854121abce2fe45e58a6711aa0b3cb9b4091811600b4ac1408b900a23fc090400f805a022c614800b11fe024440a85770b5a4c146018c65001e043c5ea83f918ba1cec4b989af31050246aee808b801623fc04588150aee4c14016820d001e16b4048862f0c7218f40f08173171210ec7188aa31556249411481d10b4a2b2c4458dfd05ca006401d84f683a32f040e8849684532f2c60697370b4a0bd4445417382e65cd4617945118610246114809114fe2a2c69c89252be21b34116843b1c6220bc9ab9791110508b65fc879717de169456586491bfa061a114c173154a36dc048420d8016022c982881511fe00b45f88c1f314210ecb728aab124a4a7c5e1973705ea1e5ca4b8c04811701cc045802d001e560c9bc820d0c7a00c2106c5ad20925504540902920d905ceaf886d118622fccac58c2e826f30b4c038f6c826716b434e982e82171a5c7ae824f0bc60a6c25585ce8117002c47f8689026e01cc005929f10c600b4045810b2a8218bc66a410b801623fc344929f026629fc69c95f10d9a0b0c0a892ab2056007c1e1817f030a0fec125853881172fc45e198a10876064cb724081801623fc04086dd052e022c402810b0243231409086888217073c94f819f062253f440287b3005a068447f819703321ccc98286fb07f202842d6943d1352224ca0a805928f61c6c4ef89cb154a26341188263079e05ac78d8145021641ac4ce895682d71b442be88dd036a20bc565408b81021b7400588ff03c6026c8be808103c6073c01681a10dba002c1c9819900e61bec1d7808b036205ac1dd8aa30719022e37d81cf0b56614c0ce408180160204045816b02420834aee4121a53e201447f93050e8e0f1c46281731eb604847ae42218fba14dc15f8d9c841b002c040816b01164a7ca7e88050f6623fc431802d260a43249a1820d04162f845ed881317c50836a7e89d514fe1874965937920da5cdc17a94970799082e69c8ca501d244dc816417391fe019c41c878481d334e465291ff011f1144533408b81021814005802d00e643240b5808b18522fb46328c0318ba0e5c2d6831906c21cec4b98893244a01644d789cf045e32e43a9929f17aa0fe4709817d1bda1b8c1e7918504ee187c4a9408b801602040b58073219200b40458bdb17ca2f8c2d6873b1e7e2a944d4929f2685022e005808b011e2054040816b00e6432447f802d001e4d0c07481730b5a4b2c0f08e99205a2a944d989a90e621de43b6965b17f107864178acb019905ce56a8c2117e2307c5e198a12abe0fe484c8cfd1d322a9471f81410286051411782f3202103a68648a8114fe03a46e08d390e6240b43b696eb20ea4d5a045c08b001602040b58073005a003c9a194fd2092432430281350c3a3a1c2d6937920da27ec4b9868707f226f455189af0daa1b5c1a1902d01b22c9a0b5c8ff0d1204de2e28695058504d68648a8114fe34e4aaf902d0b5a5e5cb7541339eb6206a074ca8114fe34e4aaf88d50b5a5bdc9ab4081801623fc0408805253e03a49828747078e23147ad8f5d0d120ad4090c2bf25721f746ce853681d3002c040929f29fa00b41ae8073074a002c94f8a811b8200b4a7e93432b92432453f8d3910ce02841998ad718322f7461785ad0269028647f868900cd0206005808f260a00b40408c2918722fb46328c5d0e760282047d29f29f902060058081260a432440a88ff011e1694565888b105e37f417a82e5205a00645528aab0b1636dc49288a10c563b9c704408f80164c14864802d014622845408a7f1b82272469c955f11ae40b4b75929f0442023c9ab408181025772050d5471805020600580810b4a23fc016800f29fa41240748a8114fe028469c868900e657c49a186cd13f616a409040e98c3a03a49509104814353f453f8d392c7e028436886d515b230645ee8c2f0b5a110409a40e981d21872090c72b021b5bf434740eb82ba1ab434740e9a54256941be408182d600b400794fd0146228453f8d39150227246e0963f0102557c46a807326ae5bac110808f87f22cda040d2012c5901ce982800a801f4a7c005c02d049a062c005808f0dba06ec040800f10161d1c0f08073046e0de47888e3d0b92094cb57813680e7202c3a381e101d601cc114400f8332192427a800f033e043437d80e9019d043621d831302e5) (q (ReplayFast.packedGroup 6 0x40cf8317062a22440cb81a1037207bc023802b052a2bac0ce4047862a224402f89270d4a0384023810c8287105c35280e12565011e20b86a5008e1792086cdb316d1031e34b869b0115011e5088a0b131a2a5c1a4876111750006ac1800b000201240119049008e314409c8337017f002c22484ef062603ec5fb40478002012422481330d361e2c70680338c7a2e52000c00121b900860ab8fc100650006023975700024de40238c49001631445c9951901be2a046a392df01161a5c7064001a6f2011c629903309ea31240058c2d0c5e16ac6288b932a320e9c3238a8114fe440c6a38d871b82015c8d780210e7a1cfc0004021801631440038bf7172630b46a391af0c5e0e9c2d580df1ab61a6c34b8dc1220656bc4fd8be1062a0c5c2e384811a061b3412d8021043607cc657408b8b8a1a5432485a5021a1c9a000cce70001011e86e93790116011c099878b172a31745728be301be3752023c649026640cc3c58b950c7a037ca1a8a811512351c00383c925be2fe42e2847d01f23bb478884e709d203dc0898019017e07941828047056d022e12381330f162e5461783a7148216ac5408d471b0e022c8d791fb018d04ce00595a8820b228453f80571a722bf445440679142019c19e8a8081f31a542e286228043091c04388a11502361c07c800b048e021c4508a811b0e040c54483c92a262a2c4928a7f00ae34e46e08d47186e318c9c98b9d2ace5ec4ad5956513f6037c8fc80110962008410e844324fd040e0058c5101f304e464d40c78c8e0c5418b802a800300042e340bf874e42ca059c5c50cf602861b4868f02ba0062039c5c50d1a1a3c894957a80d70c642d6814501f2035c05f404596362c7c486892f0d324392016cbc30b562f1200bc5ad1f85004e3688c06801700b400580490142112405980130c56005c47880231dc6390c40a8133031a4c140ca86c3008a3ce40d081cf03c6525c2d68103036a06644de862d06c24cc40d881f101ee5234b1840458166002c00b8ee31c86063440a88f10026028401693051eba07a479c82bf292e028c37594271e6e01ac67b4017801601240168105034216b40dd8073002602cc3a980a10892031c022906502ee06540cc882f0012078c189873b002e5d0c150827704f609e44d789cb14b205f441e81bd163e3c84201898130c9042e2a98536820b01cc009802d02ee05ca039c0b30142002c02488f3278604147ad80730286041405980a10016012447993c31eb601cc082800b11e6004c0168173284e05ac79b41058166002c4798a768027002c0508449020a004c09981cf0622012401181e30166390c34b8ee307ee205401681a102160662009c0130335005e53a87c28027002c024802d020a06842d680b3014211244798a772786011483286fb07ee0664417800903c60c4c39d80170dd6509c009819d08b615fc1cf80df0e561a5c8f841cb81be06720cdc0b30142002c02488f314ee4f0c7ad8073020a050e0e7800b11e602cc53b86fb086a4f0c1fb80490142112418894fd037600b40d085ad03c6066439d89710dc61c6c52d80e1037904ce102800a821716b439d97b5112612944c697a70ee5041600580b3020a3b8c721818d102a23c4050802d14ee3d7479c82bf19ee222c3b987490b4a3662082c00b02860d8c8328105001601242d680a1089223cc0598a77032a0c4c9e183f7010e22849438a8114fe351c6e089c913f6015c0998d7f06820d0c0be81d301b2042c2198437284e23a4366819b18aa30c45a1916683371cec3a08c2f121240d4884414382860412039c80b0e8e01cc939833f10aa0ad41104143801601242d680b311e64f0c1fb8a7701424d0c224808711424a1c5408d471b8227ec09983410686074c0f980d90286066c40584d524e6129443a419b8142002c224808711422a0403380b311e64f0c1fb804914ee4d0c0ca96730215050e059800b11e64f0c1fb80a114ee4d0c224808711422a046e0834103a6019c02487b30e7606545f18435021727241e88143079e37044508a8b124a11e423b81c5059225d44cb890720f6042a081c199039e0c441dd40b3801608340594017862616b40f782a112e6272c52c8a0702fa04cc00b40b3801602cc00580a1089207640e7831129fa012401681a10b5a065c0f788f30012078c1c9819b0c5606641dd897312e226f44d78a5b0e8a3c84114822d0dd6509c79b847b086620bc2e48e1b0f82072c71781030cf108b601682468337002c02481d903c60e4c00480a10892073c18894fd005a06842d6819703de06641dd8973135a25c44de8a07135e278452d8745026610a441e8229125a24bc50289390406066c08181a306d619dc1178678845307f42058b7883b3002c0ec820d840a062a0f4ca95001505ce0b98c7c83b3002c059800b11e6076437594271e6e00fc0f4854108c63fec0d68d7121b907a600581d903d2062a0ecd0490142002c22488cf005a432c0c59305268627ec0ec41e991e20d9a0f0c32703f21f3a0e8c6ef139a1fdca2441778c56002c01688f3284e004c01f8461069e16641bf41738c5e50120b5c5411ff5028600593d7253e062a04dce87173d024611e8384811737046a38e9d01be383a040ce1917c101ce40588c5078e06343a387d90fae0ad4671807680cf147c562403188b22b62007c29711a9) (ReplayFast.packedGroup 6 0x26cc07e91fd1a72249403d801127d6268c5a182cd0c2a04ac7d941fb90c6064c0f7840503f508a637d86dd03261a5c9dd88b9045220241448a97152220bc42288470fb626a469c89dd0a260c5c5a788d682b31694136832d0fc209bc04a84570fea093430184b7098214dc740816302b211d2137c5a50fc24bec2328885060e1822136c5bf0cfe098e075802104ba124a02fc6430b7a3bb497d805f007653cc00c8d750b0233ca0fec6430b7a19fc34a847d0d1a022c89441fb8626001c21d89d71546235c8f688d51c563df42ba82cf03f607f447a42618dae235a12cc007137a0c343be8cce8017002c239425580164182127c00b2b2d03ee00580fa803b002c00e40158016005203cc00b00f1093600587568497002c1db423f80164f4211bc00b0d1508b6005837a8453002c1b242218016559a10ec00b0c2d083600582f6840b002cbd841f58016128a0f5c00b2ddd07a6005909e83cb002c13041d9801609520e9c00b2b5506f6005958c8373002ca6b41ab80162bd20d2c00b03e9066e0058c62832b002c5f54193801606e20c7c00b17a506360058b9c82ff002c613417d801631a20bdc00b18b505de0058c7082e7002c60a416b801630da0b3c00b085504de00584308207002c21740bf80162ee2047c00b180101063fe8ac8805f062c005804118922f246288001011e012401180bf209204e464d8a971d2a26a42d99201185a23e46b685a514f200bc07b8bf70c322f82047c00b008231245e48c510002314c0478167300e4124625813902062a645488a5b1a721f0409b8f930a2616fc33f82e682cf01040478167150203920b3c00b0f6601040478c2d18a2314c4318c4917922b8400085d100ba039629588a080bb361c6f78c9b0a9a001c4f18dc114fe2a2c6db8d3900ae249434189631eca333458f893913ee27f44ff89750ffe017405382ad0d4e07145ae86370939023e005804118a253546298c4917922b84302808f300e4124625813902062a645488a9d14b634e449287c1199a3e4c7be856d1636250c28d8667043e25ca047c00b000216f4302804118a253546298c4917922b842e8808f13ae2a0455188a1199a3df4900937f01ca01ec50f864102d6059c5f084411b9209120b5c00b18a22b845fb958f062604ce683812f28c103962de86050cfe1a54733868f0042563a047c00b0f6600042de804110c631245e48c5115c2361c6e080071bde326c5fb854d2402059c5f086d316fa05d41568e8a8083000402084490f16023a05bc7f70b3a00ba047c18b0016316c01188f90272103c8198fc70c5643742d28f41139a4bf439683071a1600640d58d6d007901060c5878b0081017e97d80b6808304cc0008c5d00822a0445090dd00be19fc045803c80bf04cc62e8041150243743d189d71796103c5518f7d114226f443190330492000401e85bd00be1ecc090816717c658b4188808e80bf18ac20785d10272315402f8c9a80832f2c2078ae5000217446c380071c4647ec64d8def17f231543f087fb0d2e03942df8b2f01d60084020816502ea4bec34782df00ee3754355889724263bc45f140e59796103c6c38e2318aa001c5fc8c9b1b822b9443180010ba20394617930921ba1d740b38b7d17c503966c391fb19361fec7dc8919129e370420792f31c4616cc4fd83170eba0d240728637148202f453f41678016190c1968eed22de4bec00c85c108aa0a3c1f6806916721c5c0bf80f90a6e07aa0aec3131a6502d60058a8114fe27ecba18311016905263688cd2828b34e4220825711aa219c0d18607164d01860058af51802563418983f9032638c47f7886702925cdc7be8479059e15d44d1830100ba018496c910705390436220817a81df063c386868e80bf017c54b8a491366004202fcc9b152234e48ff840f152e26cc3878a9d124a277454c8a5b0e6a025c4ba89a3021a0b3402f8515038a33c43e2812f108621045a692150602047c8f640bd80ae34e42d986d11eda324c57e8a7b01dd009602b8d390c6616cc01281a515ad004614d81fd00224eec90280d3017a1d8a086c9a3143e24b416686a10386059c32085b30da219c204bd1ff19ea2d7c87540259a7200945af8f6c804b015c69c86330b662b5c7b68afd1c2a0b6c077400183160094000809680ab002c0dc8c8f0ec50096000819703321eb40128001032e066439981a100aa002c0cf81b9052a04341a192b3135e174c4b9410d8bba1754a0840558016009400081a1033e065c0dc81ef062e015425584b10bbe1d6c3af8295116e322c70f40558002065c012819f1122015400581a1033e06e4123819d01be0a5445b8a971416031c2f440558eba002c44881a10372091c0ce80c701be32bc6a585e8804b00040cb81990f5a00040cb81a1033e00940cc87330396002c0118047009216b40dc90a325bd011e005831310490096000819f0532002c000819703321ccc0d0819f0372011c01287fd082a07f41a089b5135e26cc6638973152e1d8c2eb88ba804b011c0008197001606643c781a1033e06e401282950396031c9594025801606e40a186dd09ea066439981ef03620a842d58129154a27ec4b9895b142a29345038afd00aa24bc0128b1f108e29ec46a82d70f0e067430590b2808f002c00081970342067c0dc8047082a07f48fd8a971366072c1a440478016))))) (q (q (q (ReplayFast.packedGroup 6 0x37ba057c04b00c203bc08e817f0336058c00880af286a0632057c64914fe34e470c80af032904760258061078203bc008875310c6081410a81fd0b8a1a545408a8714fe2a246db8d871b82295c5288d390792249c1a795131c1a326c66686830d2e1a8c3468513049a1cec41d80351f263f6c3e38b3f023909365cb8e8b055a32ba10ac01101de018402582050d2a18142d28649049a50d43cc840f01162e5c5c186970d220f8441d81d318f604b41838215086611042218445128622143b98b870ace37f477d886105d612e419683890ac6044a126c649002203bc030804b040a18141e080af1502361c4938a8b124a29fc69c8a8714a2295c6e08db72c7e103c64d8ccd1efa1c3c7338943049a23442b685710e7600d47ed811d0f8d0816c508c21081e3dec34a85a50c92074c22080af17b5074e15f80a88097018407780110e8e200c01082ef059e499c00c804b185e2b940bd8c1f0c5e4a847068db70d2e1a0c07584330143589c0a8404b8022200c03082ef0e8e499c00c8191059e03bc050817f02d608840fa92a102522a0453f8a891a8e34e41e48ccd126624e4519892902c6076427a81f502fe0924025818d040a074c87085490d510286401874724ce1ecc3a982db05a2028c05088a085a31d4c3d9880305b61d1c93382d101420b5a16dc86315aa306402e835c8143200c17780190d5a028216bd2a12d4d0b462d2880305de50fc00c86ad048e2284050c021150236dc6a38d8700621a0c6f784330d2e589c0a880a080bb017454042cf900600843a386950b8a1a3c1f886970d0a1a441f0853505be0a2419a882f09fe0fd41fb8433015258c40ec406181de0184165c24102ed01860778061033e06640d081ed0df50b262b6894285871a5c0ba41ed8326001c55189d7080a0c4c0f7814316f610ec7188f7d08f2219c42381ec82df2284545892514fe34e45408d871a8e58047e380ab158a2f0c5e58bbf178a00b493e8ccd08760b0a055c0070551018603080ef10c602ac0c7817f02d6023c0de92a107f205ba055d60101562b145e18bcb177e2f14016843b0c5e4a840448fc714fe2a2c69c8925218e0b0e680810481570aa400380aa85535804a568bf9159a2fcc5f891030c5e4a8403c81291f8e2a0453f8a8b1b6e1a945b782ad0552370469c8925115a32bc23f8ccd03d902ae540835c80c3218c03080ab222a218c0778061015609bebe48007150207f2030c18f00c209240ec40ab8c92169434a80ef2c0209bc5e18bcb177e10ec0559039179a582415fce3f051f1a5c13f40ab841a00445df85c50c0a02ac9a18bbd0e6e026621d8a7f013234e48638e6684df09bc14742bdadfa1c9a147c6490b8a1a54045847d0c461a14348849924d60fc2137d60101de218c3d9826f051e4ec400389d715460af47be8120857b1e645d4943517050a3e077826f00221eccb0085c50c0a218c1478007137a275c55180ab21920af45f1921b02410af60038aa313ae431c15bcf7d1ccd02ae2d28803287e1d1c32480cb1dda4bec055428f97e250d45c4426f9502361c13780c72c0507f61a788a082eb171434a825d0d1a44a429a8629022a5cac0894159800e355a077c011073603bc0c9819f0dba06640da829502b207f414781b103c6002400684dd116e2a5c5488a9d13663a3469c89251b9e1e6c7be88d512c60b2c432844122ed05660c98011033e07bc37d83130876001c7158aa303e638c4487800c81df00441cd953700220e6c07781af222a0a3c1cd815903fa0adc54483c91502361c2e883552a2605d415cc7990f2e2e9a0bacc0d18aa2e545d880351bde326c2a68b2f02ea3502147c67f0b7e03ac3a3880325f60c3c82341598cfe16fc075839b03fa0d544508a7f1a720564147812d02ae109434786cd0d5658fc00c832d2da50a3e33f85bf01d60ae4451889f0d9a1aac0af88d300320fac417987a81df00441cd82bd01de0adc5408a7f1516361c4e48d39124a0a3c562818f177e2f145e096012c0622dc7b2843b0c66370c2a68089053b0a7423b428f851e06ba077c16700220e6c431824901de0d544508a7f1a720afc81c96e2857f0a3c03040ef8cfe16fc3a3880322b6228c44f84c72c6226fc35b80ef0bf90af633f8011073616fc34a82250579060e096818310f10af633f86430d2a01ca15bc8a109a21234319906e856b0d54450828f9502001cbe4428b9fb624b434f88b484f31e645c1426f82fe001c5f8426d9a8e1a6c90c833c84b308ac122424d979a58cc34142298f5e2ec2106c799174107ee3cc80be82b3200c0ac889f066906be0bd81638f2e05ca0acc80313e2228c0b1405f84b22f62008c02f03260a540088023041a078c0cf804711f201240cb81ef000206643c781f10f1a06d42d2864f1e82273439292fd0d2e0a6c1838889105e017c0ce40f191f206ba02fc8bb117a2a5c54c80d501b626cc52d834101e233c2008c02f03321b740cf8197032607bc00881cf06220a5c1228e2b0efa1d7455b88d480230004017819703321e340da864f0f1e1b740cf819303f60a5402f800903c6003400e8c9b19de2a5c5488a9d149226cc69c892500223df44698f3f0ada047c18a82bc80bf064c14a819f0dba07c432781fb0df60664399886303de017c13681b10b661b44114819d02b2326c4158a9715222a7422184451492) (ReplayFast.packedGroup 6 0xc0408e82aa802700440098c5d02ee1e5c60b839b0481004e009817b02c6004c0c780b907f200441cd806102fd004e05c80312c02004c5e59239087600442d2839b17861a6c9719609153a20bc81c8925100639fc23b4013817200a40c8803100221d4c0ac80070c562a8c084805f023a004c246411d812a1bb477681150935017e00389d72192017c5728be316c626cc0864109800e2a8c0ac96010022218c27a839b0212047ca0b811c823f001c55189d70626580460f95e702421a6c3738e310f7e429208ec0071546056418990c723c624cc51186410d364b8c9598a971536009c08f40b9806202e4be44061862604ca016c6ed0c921cb2014c031002200a40c981ef033e1b740cc86fb0626001c20289d71546059c0f6843b1fde47fc71881a115ae341c715946108ee0a9400681b101a607cc0b682f50aea24b44018a4b058a1a7cab64029805206bc0149115005254dc014802d0d2e00c400880612f920c4c0ac8d5315ce12340518a9103e61e5c3608c0719ee16cc398897280c300a4016869700620044b018a97152236dc450862b2f922b9c0f98061069e043e3608cf680c30c4c6928d390e621d1ca4689732be20f8c33490c91325017e3cb805e805300c4008839b0052018408e817680c300c4008839b0052005c27a802d0d2e1d4c0308bd517962efc5e28bc30da2440c16e862f142e148c226844f015704a426f83aa80c300a4008839b015600a4008839b0b4a05bc154810900c100a6008839b005a1a5c018802918ba05dc5ea8c03021e30a42028ae70dce07cc39d890f18c900a6008839b0052063c047817f06260fe4099d287031900a6008839b005a1a5c018802917861ce4b0140298c0a00441cd84f501720c4c0ac8007080a354c57392b315462a5c5488a9b03e600a4692890f2be21b5c08486d5023e307c62a95e70dce58243df815c823f001c55190c7023e2c6a084c63d0211047e50d8955080a0c4c8c28641126e1b9c39f82f2817300441cd8078805b00b405c9115056a06ba009cfef0f2e004a05cc02d222a00b4a9b802d035e00b41379601006200448e180d3015e4d0c8648343256626bc4c68d391a4a3f9c32f865b1326224c5fc8acd0c1e2f5a057c5bd01720892016c0110ea6218c1cd80af023e2f540c78bbf2c0200b208fc0af00220e6c01880ab048e05bc08ec16b037a0b740bf40ab82ee300c6148c39000e0c2a030c01101560aa4b0089d700c210ec8f6880325f639fa077cb8917e65bac9ec40af80220e6c2d280310c9203bc5ea818f177e2f0cb00869b08764d3c0578e2681df0044324839b00620b2c008839b00f20c4c0779601000e08d454088a102121a6c37387752c11042600389d706262b545c6843b026501e60478bf117121a6c31e807881df0c4c1cd85a502f606f40bf83f90b5a03bcb9b847905ea06fc39386cd209e066c40192fb0c3503be4ec89d5135234e43ba8e30815f1b3413f402d88762f140c78ac51786440c31792a11f8e2a0453f8a8b0112351c6c38925005a3404745402d80ae34e40c78287178a2b145e1802d2206559493e8afd11522ccc84d406180c2001c4eb8a8115462284567843b2e6e11e4718884310ce0bd43bf882f1d9651c2030cacd17e22fcc08e8bfa806300440778061078200c40c981ef033e1b740cc81a1015e06c42d58655039e0cb408481e30012003439d8c9b152e2a6454882a114b634e418a87111eca258c46a811f04ea10cc14d83ed07ea055c09b4109865a1d1c401802105de499c16080192426589c1f0815101d502be0188193052a066436e819f00c2004430286950b8a0b3c0f18009001a1cec64d80a11532275c5518a5b1efa235446987c108860b22050cd8714ae22d43e086970fa500c603080ef00221d4c0188c5d185205dc57c8bd5081e028461c90cb124218bc9508e0d1f8e2a0454586970d4a370449280af18ca1cec3f98db114e656bc4aa8983062a0c5c10f84df0a4639a40d18109195e1e6410040af8fc21d4c43187b30e8e0bbc17892671d1614b429a80190536340435680770866053c12d40a197aa02845409435173d02860bb8bd51b0e37bc025c0c721d100c603080ef00622b145e1818f1796012c5e2802d0c5e4a845408a7f1516351c6c38d3900ae249493e8afd199a22a414d841107c23f1c3f98d01179a10cc2e580210142098a025c031179603bc5e1806100220b3c81c8bcd0e6e1cec302818f158a2a045438a7f1b0e295c5288d39144e333446a88d31c3211144a187990ada15c43e087c71b9e36c40ea9170806303bc008804b015e00c4572817b18aa307c617840f023b440c31792a11f8e2a0453f8db70fe6361cab28b6b0d0500c601881ab02fe05ac11081f503364a84094873b150e29fcad7928b14a234e418a8317199a3d945a180850f32373c4c781d680631d4c431811d06ba103c5408a8714fe2a2c6db8d471b0e370452b8a511a7224940188927193637bc7be8e890a9a093441d80351f2636c47ed84bd126a24643cc8d35132e269c4bd8251038a0b3208ec86315aa3064610835d081e2a0453f8a8b1b0e34e44928c9b1bde00d44b18ccd1eca15340428b2f134e05c43cc82cc815f012c07780af15ca05ec62a8c1f081e047460692cb0c722a047068fc71a8e1a946d88b95046a0e4448b411dac8a05ec5408d87018e)) (q (ReplayFast.packedGroup 6 0x5cc1cd81f51141005603680030892008c024801110c6014c00b824700f2005402e88a117b652c45a88a7e80a7000c024844900da00441cd802300f64b0c53c805f17f2014c6dd407b81f60ad2036c003089201b447c8367011e0fe4011819b009205ec39d807b02fe16b437180df031901ee036817b00220e6c0b1406d800623e41b386eb089201240338079069e00b62d2806d005a06b49f4407982b201e2033c0f100050196024816b033605ec2d9873b016901860968fc900ed017e9a1805f0b6655da02fc35514e626f450a8797180e2f641b78b8a80bb1a6c7478066808b064c45d8a911a4a2a6452d86fb039e07bc0cc873b107a0ee41de85bb0b72111c484827b07aa19b43e24035873600c615c8a9280530324321811c804b1ecc74540138d363a3a001c0310022004c0018193033e1b740cc8295004a1d1c401802903621b442d9803503421a6c7ab919f105e2a443eb89dd0a2619ba01ac193033e1b740d885b30da2200c3a3829507820e6c0da84dd033a0d546fc81290b1e285407e84431b82278c55293eb1eda2d3c417914480531d1c4019267033207bc0c9803b005206842d6919f0caa2a5c0e78a0b006a011408e862b03964b7a022d26725f6006423287d704a644a42989458806b1d1c401915b2d663c4425c85c904a614dc740402983de064c2de86431e22073c12c81dd03e21af43609630804b06640f7819303c60024006873b19362a645488a5b1a721c4441e87c123fe3e4c79f82d30a36197458d821f14a9002e2db88d2800700c4008875310c600d400581af222a009405188a11c1a2a0434d8061000630a2012d53710c6103c0148ae5185e303424688a11c1a3f1c53f86a1017a00947ed40298ba21d4c43183550007228453f8a891b6e00a469c83c900063334280805d2aed00a62078a8114fe2a2c6c38dc11a7224947dc8def19361c3c8ff8ccd00f61a7c4ba82f91259002e01a803100221d4c27a839b002e002c5ea818f17962f0c5e2869b0da2440c16e862f142e148c22184450155002e1cd800b02ee30e402f8c2880170e6c00b8045035605ec0b581f502fe1b4416e8129001600a4221844509be1e0458d821f251501161cd8045185e307c02fc62f00c901161cd80450d36091c706404587361d4c4318c1915aa091c5c688a127b220ec02e40358062004401a8c5d17aa43a40578176806b011488a8035008a00c402f817b183e598c032c69b1c19017e01a80450062058c431805e806b011488a80350c8616f47768011008a18140328ae502f658b45f18b630622375474a8e2b06da034c0f980f7253652340874065808a0ae401a86430b7a3bb402286ed012a058c0088605081e02e4054863f1c1a3f1c34b87e106624a6c4518e252b72189a022c03100220e6c02280a717950116008839b006a004c0188065031e07640bf85ad035619240c880cb031a0654a1a863d1d1e0c445408a7f0d3a4a1c4fd90791a8e34e4205873f23c63334022406580220e6c01a8093002600c443180f5022e297c0fb8064822f2f0c2d6869b158a19243a980cb170a2ef4743863d0c8e2a0453f8d471b0e34e42f188b9116a3864084c54b08223a2a07ac011073600d40098031021207dc07a809300cb045422b8064821319241cd80cb02121a6c2d68e8f157a19545c34109881e2e3456a8bdb048a11043be837481970cb4776811508ae55242e44035806a3174874817717aa00c400880af873630a434d85ad1d1e2e7a01ac035222a00d40578a93015e00d415c40af806a00c400880cb15ca05ec60680a7172a02bc31f962d114236dc5b140cb806a00c40b188630196017e1a788a115022a241e4951300be3dea065c0110c8602bc3cb80a995a22f64220840f03ba091434b877d015102e63cb8b8a815f190c05786bd0d8258c41f1948c806b00d45e5820d006200441cd8035178616b45e5818f158a02e45e68b850c8e3a1c5408a7f1b0e34e499f8ccd00f63f6a01ac64900220e6c2d280130062029c01a81f7009a143c27484e70032032c0ec8011073603d607a869b0b5a3a3c13c40f595aa0aca065d11b223d029e0bd8c1f172a1a6c31e8e0c806b02e4124839b09ea1d4c01a817f031a066c74385ad0c7a037c39d8a81150e29fc74789731a8e294469c8699062a0c5c18885e7199a478c8ff85c722ee120c6e740358172092432480350d3616b47478b97157a103c8cf883b0caa2a5c54880a9170e26cc7468d390866110c22280cb056203d201ac0b907362e34610840f006a2f6c2208cfd1c3100d62d2839b0c92029c450840f171a02e4610854f15aa09241e0886306c6032c1638455056214044d98e8d27d603d45518aab1b0e278c4928fb91bde326c01a869f1fb638bc49a8dc51272269c0a386d5059a19dc09792f681eb478c7c98b1b0d9a34d431084d32e5e373a065c6490b4a006401d837f09d2045c06584b910e612b42c640b98c9216943a38803121e4beca1f87d7110a00642c082650a1d029e56a8a8114fe2a2c6c38d39124a3ee46f78c9b199a01ec34b869f0fc23f6c4968c21014e50fc0df803b0e4d01865728c1f04da30ba02fcd4701ea4b7a014cec32541004e018801110c600a4009819303de067c36e81990df60c4c0038405137a275c55181ed1c6210ec71581a1108e11dc56b82a5073601ec0d889a30c86) (ReplayFast.packedGroup 6 0x612c7058697091d004600085a50e8e200c05a915b0a1a077c3b684b900ee08449db815104ce053400c887b0021030e0098025018e1e5c3cc80c3069e5f24075c0cd01cb420c45040c38002031c34a86490b4a03e41f1855d174a2eccb1b83ff0876074a009c025018654dc00080250186004c1aa88a114fe329469c803114de247c8648dbb205a3cfcc0596eb17ca02a45cb40e1800229bc84540c78b8a1d1c06340dfab7a000206dc0010186133206ccf1900010356000857b0d92151a039cc1f213a5ea2009c6430d2a004c33f8072819318f45c440c79dfe0002012c007004a5772059c321120d009601280b318921e44072958f15c22fdc5408a7f151602bc6c38d39124a553478f8f3f017b340405cc54d1d1502ce012878b15ca2fe4af38c2f07fe02cc60f862f2542370c7e38a7f151602bc0208d39124a2d1c23b40b387fe30bc57285d1172a00f452093d31c163f1c05787fd0ff62cba057c43b011102a65208ca72bed029e000864f0a0d025681388b681271a948d54087851e11e2033c033183d01965fc8be308960c6469c8ca513e61144433845312850096012800680bf017c04586911f810096012806718922fdc60e83ff0f22313486e80651725019e012878b17f2307c1ff818b21ba2e54032c63d018e382a02fc5c50c923bb423e80f925f613a4273959d0225009601290328027190c2de86050cfe004c94d4025804a001a02ec001042608249dd8484804b000402f85bd0c8641b402e8ef721ba0a8c14d90c92bba19940328c4917c2009454b8a911d2a34e4667877d205900965708d951e3e1a8434f8025027101961ff878b17c62e5418c80651142019c4de89d720a604ac23c406787fe361c4e48d951e3e0f443aa91b280cb2a0453f8d871c4603a202fc0010b7a190c77b8eed0762062c86e82a30b4a45bc10990590032556c103808c80bb19fc0c5808b21b9004e34a8eed296a1a3a003c25502f5000e19c80018006001c0248449000253f4009819303de0a540dd8199039e0c4402e81a1233e1a6c3738143152e2a7476b8de70e7e3a5449280d901be0bcc4bc87950ef2241415397751c3900060038013000206c40c98449009201740d0919f0d362a5c50584d880bb004c02e40478d3e1a844968b67017100060098193052a001c224804900be00040d0919f152e282c4d9804903261a6c2d6819d195e037c6f681f30bd2011c2528ac280bf004c00384490532004c0cc80030376064c14a8007089201242e186fb033a017c24381e3049607941a5873b106209ec54c80d501b6296c1c7405f8dd635b408a85bd127e45341cc40138006014c003844900ca01240538791000e112403280870092000c61180131731001e00180070326067c14a81bb03321b7441a80c9000e067c14c80070dba000c0dd8199106a064c3c48293052a067c0f781a500be06840f686fb00ce06c43c9879501262a5c54c8a91141626cc5368d3921de4a3430880951272280405486a309b102a62c980a90ff20bf443840a9930224bc79080e12589024e00386dd0332067c0d081ed0df6000c0dd883503260a547ab829303de22dc8d3871f01261f84243886b10d2025417787472c322aa45558513124a47b45b584e10db225ba04ad0ef251a184458f4067865a068400181bb106a064c0cf8067152e2a444d98d3911a6235436684330f26033c0da8649033a032c657818703e6166400c82b128da18841f184e72c42044a033c1a103260a540cf8003116e37bc8cf84870d2e1a542e280af00cd017e003805d800606ec017c19905261e4c06780790369001e00194e50152025400394fd00ba017c01787530f222b9460f8be32c5a0c447448dd51d5626cc74a8db701b2043470d88a1028a2752054c095000e53f402e805f0006315c5768c2317ce02f432a8dd51b6e17544504095800e53f402e805f005e000c04a80a90f222b945f18e891b6e22842678079091902a604a800729fa017402f802f0f222b945f18dd501a6151c7f94095800e53f401780030152555a003c003000e5392033c7470d2a019c059825b2722083c80040078006014c04380070006119a003c007099e001c0328003012a1e44ad3846e812b0924003806500021d4c5408d871b82469c3c88ae5183e103c38f8a27046a24c45ca831513060804657400780ca000c5328003081e01946118aed18ae00043a9836315022a1c53f8a8b1b6e361c6e08a57000e294469c892516c6289c8cf8def19362ff46668f7d08661a8c1968b99012a32bc30688d3055a261c4cb893904a23a2a032c065010e00bc00180a88193073c14b88d519fa067205ec0032c5e2d8a05cc9972b9902d6342880d024d019e2e2869507c2019c13e40af8a6a1a32055c44f04c102a603c91f6812b20bcac2900b02361d1c0a88f7300f60a241f040138b5a004a049d1a70e3e249c497407b81d6097400c40798c9e0c0a036c6db089e235a033c5c5027d019626780032aad017e0018c7e80bb000c029c17b008b1e440be4003808a067c14c8002808b021c0014015847611b2008c80325f62212001c01103260a5400180230012078c22480470092066439d8015036216cc91840158006008c00881e303260a540048449008e012453c8015008a1a6c03381a0802b097c001401180da000c2248023002200540bd80650f2e))) (q (q (ReplayFast.packedGroup 6 0x1241cd8025048e005c039879917f2307c1f488a080e72e0c5d48ba5008b1a6ca228e86802f004c0248025005a0e6c00b824709ea1d4c011808300e62b945fc8c55172a2f8c60f8c2f11421a6c02240738092091c4508a8114fe361c6528073271254c2039c24711422a044f18d871a8e005c5eb8bfb17e62fc439d8d430d36289c50b85e525c6478445a854b00e5021e0008325042e29bc2ae97e926ea0ec474881b90312410c03b87f7060e21442cd96d68107000447c81d101e500a647c80b7005100fe00085c90dd6368c712874911d218a401f811108c501ce157865680d700042de864300d501b6000862b069e16f4035cd751dee04b47124065a7ba0002022c10106322a0453f8d4313f601ac83d8ca5016224348f586ce805b004c011813911f240cc86e85a51e822734016878b17f23c7c1ff8a9d1f8e2494315872d037e11e412f960a805b169447c802302722fdc78f83ff153a3f1c492862b0e5a06fc23c825f2ca1009637588f90059004e009817b004a0112025c0010e8e0c942d2915b0a1a1db444284b904220c24170811307950096000801302ee023c012804b02fe01940ec891f03d240b45528db71d0e0632032c17702f607ec000891f010607a4072404b8002004c0bb808f02f60094025819503b2247c0f4818d205a2a943cb8e9502e657dc06a816a809700040bd8a6f03f5004e02584f90096004c012806515ca2fe462b8b5b1142133c8fb807900cd0196000804b00260094bf783ff0f2239f4237869b0976382a025c001002600940258c5d18060ffc0328bed06321e645dd891f18ca1cec3738c29073643a2032c3ff01c230a49718a970f3236dc5dd80831141012e4318013004a012c864806517f22f8c1ff831900da307c34d92e30dce58245488d2501d21efc7a5406d86320ffc572839b181a01b462a80730c7e2e52039c8a11c163f1c1438db70d3e0bfa036c001123e08a2032c04b2192004c012806500da0ffc03980c3152227549718f1f1b2a2b545ed8c212abe3404350831915460cec729407380020ffc43187b3123e1e645d18ba906324b8c1058a9080db00040128013009601945eb93b1123e2fec39d813501e10196000804b2192004c012806d00e6019445080c30c562a4478f8d950fc21a5c44f8f7f0d6901ce00087471006247c6bc803080db004c012806d2f920354077406d8002009448f93b08097004c012804b17f20ffc0368c1f0d3600cc705406d800229bc01a404b80260094025806d00e601944508799010658dc5d4869b2c11020e000862b064a085c1d893752fd215740c4931d112a091c0d48e91069e03447768e731bc901ce0008025002601b45f893b10d364dd41fb80c91c1501b6000802514de0e6c15c406588762a0453f8a8b015e361c69c89251e3e36548f18f3f0156431c680854d1961012e0008863002600943a987b3123e012c9d880650f322ea47438b8280cb10ec1ff8a81151602bc6c3892525c63c7c6ca8ad50179012e000802510061d1c6bc8b208027004c27c8013004a012c0328bf918ae0874c36862b099e47dc0b4806680cb0004009804b004a1e445fe8be707fe0c6473e846f17323a1c05480988097004c012804b15ca2fe4af38c5730da2aec0638c2f01b6307c27985ab0c5e2a0453f8089192604146c38d3900fe1022025c0010026009402580651cfa0732032c79109e1012e00980250e8e00043cc87910aba2ed2009c001004a004c0328c5d15f2300c614804b17da43243cc8bbb123e319404d873b06320ffc5408a7f0112361c4e48a73194a3c7c1e785af20263f6c0ea8b7680970ffc6148af918ba0d8c0368c650e76012c8658c39254218bc9458a81150e29fc7e3831f1b0e294402b80931fb6261c51b81c709be148c73481a30dbe020c2b987870f3208ca025cb9f1d0e2a046c3804b1b2901b60008c5d123e004415c4065802601b40398bf9183e2f8c0438c5500ca30bc1be9269220618bc0838841108602bc143908480cb01cc5fc83ff0026307c03690c90c0a1a540328a9113aa29fcb9284792596228434b81bf181a18ac9c54087800201cc5fc806d17c60c640098c1f2192218c01287530f66247c5d880871a723294032902d10ce0fca043cbf915ca2a444ea972501263c7c17d80b880e701b48648013010e01cc0618a7f06b901ce000806d010e004c012891f014620bc8168aa51d2a36dc16b8072814700044018747061e0cac44d940d02a1021e03690c90026181434a80a30f2e030c54889d514fe22840758aa3010e128424b80cd17b23014b0483192ae9021e86486490b4a03c41ff80871b2903c65f88e87171103ae8168f3f108e3d5415b40c39a7232948168f3f0efa5bac24a8be48147000403690c9002600943a38803123e028c5528e951b6e01cc45080b58f3218f45c140a38d2a1714302902d1fce219c4178847061e1f643eb89430a5a14cc0c88019051a0a0c1f0848900ed01b6009802501462b945fc95e7183e0ffc05a8c2f2542440c3178dc3150229fc54580af139234e4492806d053902d61ff8ae5018e2e5462a863d1d0e3f1c53f8a8b015e34e44928fdb11aa3df45af40a38002004c0618797016a028cbe48b2101d502d63cc80c30026009400880b517562ea45d29637094d02d60008011042e0ec49ba97e9018a07ac3b9824707ee) (ReplayFast.packedGroup 6 0x34e40c78d17091d01a600980c9018a0182032c0130256047c44a80578e92612c0844035800e006c01a82d523ed00d60038013021600d2029c5bf0179010e0768141025a036200dc007002603343a38137018a03b40b7813f0a42457401840078316001c00d9583085a010c029804900461a6c0324053808610b4003801b2b06199486e818b2bba22845408a7f1512361c69c80570792544c029813920424cfc7e38697011633542d5956515fa01a43c58c4b082238a2034c043000e10b44508a7f1a72577400d958303162a046c3866500a6408434b90dd02724cfc0458cd50b56015c57e8a890792544c055405391422a241e495131502361c6a380130f66008434d833d231a4b8c99f807b0a961d6c1578e8a8087001c00d97590f16019a01ec0530031006e0c5801314f210b486e818b0026010c09c801b19aa01a42d2864f007a3e5c7e38a8114fe0fdc6c38d3900ae408404086970f162e5462e8be32c7e052436685bf057a062201ec52b0f1600f2034d0dd0316004c034903280374374819818b002616f4322806d0b4a049c82c82a300ba01d4086808d00260a1406480cd0d76027c71a801b01f101b60098069815e044c0344043a1ba40cc0c58013019a0454021806d16724eec2d2864f014e1d3c148814b249203dc0628cb509822134272406d831640cc86e8013022a02bc0344043802604542de8043229619142de8013019a18240cf80f700ee060458e96d301de12dc23581b700d9067e32285bd098216842ff9059011904260c380c5025a05b40cf4097812e04246104097812e0a2c7ed9704834758b43c8962e822f03340a881170522090c11c81a301ee4922084c69b25c64cfc084918c83471d1c406834682f32e545cb8e19170d03a606685c50ab62db43a483e302be11d409a812d033e05e407486812da622fa0cfc14d01be366424740998b7a190c0938098831f30a404e955e821702cc0c79045025a03b4086401f8e8e031c78885c904a6007ca19810b1d0102f605e860080f716b431e83d2804301ec06480cd00420f6403d4189819a5b4c035868e82d714743e0416782d605a403b828903cd02066248c530102312a034d3bb0125010e2de80cd015e011478880690e9a06241c18167008502f635986b1021a02f403b400183c200020cdc371000106563e68000831f101c000418986a200020c3d375000105e6113800082e30b8c000416f918600020a5c14b000105b648f800082d728ec00041698a0e00020b3cde10001058e37a800082bb32040004159931600020a7c1a70001053682a8000807300e4000414589f600020a1c50d000105063648000827f29bc0004137a1fe000209ad3b700010236046800082670cac000412b8aba0002093cef7000104869378000823f5fa4000411d99a2000208dc2e90001045eb068000822b5c6c0004113ae620002088d64d0001043eaad8000821b550c0004107a8460002082d449000103de98b800081eb4c6400040f3a62a0002001c003064503c65a0800081df36ac00040ed81da0002075c325000103a61a9800081cb000c0ff40e186be000206dc35b0001033619380008193106c00040c5883a0002061c357000102f610c80008173084400040b784260002059c217000102c61048000815f0ec40004015802a0002055cd39185e307c62a85ab192638a43f99704802b00540a8898a810f0004401874724ce1434b86407b87c200041938021002a01ea041c5a30e4d01ee0a8800500f614b481740738d2a0e52032c8a11b12408200ac00100420052022c0010412086a00ac29121aa1d3c98b8807068d004e00080130716019402496ed02c2020c03982172fd24dd40f58189278e040c15d80150156021c3c88044810f0004bf4937503124c740dc821703d656f404384c881571f8c00040838106004a054c34f004a091a044c001065e0c9437e87f710de5124275838280cb004cb76806523ee0004009816101124dd4bf4818902060aec054838b042e0c9474881eb00ca06942ae80df208650e4139850508b608f42818f590e5902a6000801302c229bc044409b8d0a1aac29283fa813316f43218f9a811301940c5406d9aaa0002032c01302c20224000832500260e2c03693c70f161e5c21e85a5013201949ba891f042e5fa40dc8e912a2a062403b9043047a0c1cb6b926310c102661d68b9281270004197864f0a0e3bdc11d820905460c1c135408f80020cbc19286431dda3bdc02e835902060c1c135823b047a0e62044d6ed0025020e1d6818c80e710b4009406d800210e4009406b8d561242029c0010dc239ca023c59b109a2212019c6a10d3e24b40598046802f00040a882090189004e00b801300a500b60a0869d07fa05e2009c0130092005c0358045005a01b463e869b00e62a5c6db88a10f2200ca039c0012bfa42f445a404597fa308c0228b9880db004c035804900e6133c00b914080d7005c8fb802d002e01e42678001005a005c73e8c56807f368c000402d8316005e00b817b03f6005c0bd80130046066c39d808f01060654127831902c60634024802506e605aa00bc0130046012400b97c90062020c0168355007e244c6dd403f8f2e2e2c6078bd9180e1cec2d9810100b100b60008013005a005c01880832f9223e4375978f00da01ac937803f0fc23cf200bc02d0026)) (q (ReplayFast.packedGroup 6 0x2a742558a0b192224942f4812f014900ce0028413006900ae00280070d3616b412b936d154a2a8c55587fd0ff6282c4d48d8713c64784492831b00a2289c89589a7005624648c685e912d204bc0a3807f014900c632480cd015e032c82f803c805b190c2de93bb024e17e47e080770aa63a040b34027800a00043028017019a06640cb87330dba1a542e280210036078c004800d08660a5c2228443014229345518f93128615c46e7878f044607c405783808037000400281990d2a171401081e30012003400ccf3f01422a8a00bc0010332065c3b480010df606640cb87330dba006c0d0819d002e073c00c98670361006600086fb002a06640cb82490036067401387ad00021694026808a802f00040028199032e092400d819d004e068437d8015015e005c01681b1048e00c4366804700de013c00c86971b2a36cc4b54019815e0974346868f0a6a2b1c01998910031011e00085a5008e013634b83e1045a20241838e5c808f02bc00b80eb04ba1a343478535158e00cc0488018806702bc0d9838702b500c60028001000e06c40cc87330dba3fbc9a8934f154a1ff43fd86a501fa0a84496916706420c7c03e402d800202bc00d8199032e09240ce8027002e1bec00a86dd0c0a017c0278171005a00c434b83e1045a202405b8307105e21144238269061e250c11e80d1032211a2018c05f0d2a01cc0ba868f0a6a1adc7e0402d800200140cc81970492006c0ce80270df6005402f86dd26a24d3c3f082c2804f0014003800103421b7437d843b07fe1ccc373869b0b5a4b8c190831f045a4d3c54b8a9d108a211c36b8a0b124a00b458d8b1f0742260c02084ab00aa178c2f480e502620a9200dc007000a000437d80150f661b7421d83ff0332065c399801b004e06c42d986d1266a2b5c9a8934f073a0c7c5528aa30ffa1a5c05780fd1392024c01981b506aa462a013c00100361bec00a87b30332065c32185bd024e3f04013816100621eb201ac1c31c4d00c60008007000a0ebc0e786dd0df610ec1ff85a505460a6c1838885105e08b48168e99154608bc4e490790065009e057808e8037000437d8015033216fc33f813b01e2029a00ac001000a1b74004800d26cd004e00080050dba078c006935e800f00040f74005832600060098005000205ec3c88a7902f90006009800500920054290802301f6001c84a804d00021a6c7cb83f71b05001e00a852100620e6c0034015800a01240038013019a02cc00a801b08de05542d6869b008e009c54b80fb25c605841fb8034803747dc003801b00b500560028049002a1a6c2d680070026008c07d8161021602a406680471ab62a5c0698074806b5f5c07040158026001401180fb000e042c05480b3019a3f2c5ed806919120384540984b1b0e5b4c077845d23924e5c428859b002a22d43f088a3110a0c1c98140158d2e27340734005800e004c002818d02f605dc3c887990f2e05f405f8173021605b40a6817f03d208dc69f8e86800b001c01a80150a4211bc0598155000a16b434d8027008e2a5c55292e3116a0fdca88818703465afa023ca0b1b6e4b7c7cb80d3023d009e00987471fbe058cbeb810c800b00d400a8155000e1484059846f23ee004c01380050d2e1a1434880f7021a066c0c380d301be3e5c252895e800b004c05980cd000a03dc086818730965b4c077818900d612a444a83fb1e521dba002c013098605742a880df112a1d240af85570009009e00380130e8e04ac08b8158802b00d4003875310c60184b768031212a00542d6869b008e41dc02688a11ab6382c5408a7f004e104c6a38d871a72025a026d095016a019a023c0130e8e050c40196b31f16499c3b6830901ee01dc05c804702a600e400c80ef08ae07e200ac061006a425401896ed000e004c0668065002a013400080e9048e22845408d471b0e01b445a80e1029e1f840ca883302bd013600980f70d0a0132036c013019a034cc2585eb032a12940a24015802a004a032c013212a00c4b768007019a1a5c010808b048e22845408d4700ca0134070814f032a055c0af812d106501362d2804d002603dc0648069102e178405c88332a5a1c2c12d40658026022c1238021019a034cc258065031206542d4909702890196061806880c300d40038013019a0194030834f1f9616b434d806d02c23e5c6ad8a8101a6361c03ad33b02dd01b6032803500c23f2c34d85ad000e04841a7804f02da004c066812b023e02bcc48873101a6612c08e8ab31ab62a8c2198fcf278e3cfc245406180ca001c0b680b3006a004c066814d00d20584070814501a6129403680610b5a356c2f490b70c7a281c69c817880c301b40038013029a0584032816d006a2e3461498a1013a4f644918c190fc2228c030406d800e004c06680b300d203840a6816100ca05b401a86970d362e3461498a127b2306432480610e96228c2b7803b0305018600380b300d2051425c85a500260334070816d026a56e409680611ce60c1c87888612dad019600380b3006a004c0328281024201b434280f7021a4c7c0a2406d8166004c066806d01c2612c0c4406d802605b405980f7018a205c67b80df0e92057c2474065800e00d4032801302da02cc06685a500d203840a280d330965b4c077806d09520f8443088aa80db129401a808b048e3e5c5408a7f1a8e) (q (ReplayFast.packedGroup 6 0x12401181e3001200440d8800b033a091c0098a790df5004e00280070002068434d85b30e760ffc45b8e37152e2a645488a9d01ba035c50580fd1352296c67586511a320c7c41f8b2b074209dc28d87c48017000400981cf00160e6c0da8003009200440d885b30332008c0f1873b033a0584080879b00b207c408586fa80270004005813f0031002e0028001000e000c0248011036216cc0cc802303c61cec00481970026068434d819d048e005c0e781610202002c18e801b152e282c74a80fd1922178c7528ea11a321b3c255811880370004002933f0341002e000800b0009005e0008005000623e40098011004600240cc80490342048c0cb80170b4a3d044e6824701d603ec05786fb07fe38dc069810f01b602dc11f8103030a039a00bc0010f91004e0008003009200440d885b30332008c0f1873b033a004c0e781610202016437d8a790005004e000819703321da400080030332065c47c801327761af405b8307020e525c3d64013800206640578093024500460008005000623e40cc802303c61cec004804906ce1bec1ff8011034222dc2d68a9104be0ee2008c011000623e41b386eb073616f404c8643005201c440c8d752f1e0b62008c001032e00040018199004a1eb2006c0af0c8a0222005c3370341000e000800503321b740098011002e006c0d0800303621b4400e800102da07c44148005000e05b43a387b30da21a6c2d6875310c61694b598143010e01dc41781651eae3db4005841115463a2c4f185450cdd000e00080050022006c0d0869b0b5a005c1e080130ea61b740cc801f03c60024006873b00164cfc49183370dae1b5454b8a990882110c5058a5b163624cc3e187c1033a27a40ed85150a36000c06b92df0bd218ec25a401f8002004c0cc816d03e220a400980171006007c0b687472d6620cc0a180f700ee07e401c401d80120034005401b8002005c009810b003307c40568198802f0004002801100261b740cc86fb0032068434d822d002a36549a7882f100605b454b86d103e23a540d882ab009620a2008c00100261b740cc80170362004400d81a10b5600840f18009001a009c00e81b5114a047c14080570255009e0008005000e1cec0d080cd07821b740e78297001e248c7298aa30d461a9418d8d8714ae22dc3e183f7082209d449686752491007600080050026005c008801b0042078c00486dd001a066439d814d003a009c219845511aa19f4491806b1546144c34b80a107f622540a88157017233da013c0f701de055cc25811100ed00762d288170d0a130c41994330a163fc412d401b800200440098199021607c441484c50086014a008c00100261b740cc86fb002a05b40f8801b105e38c45528e9505560044414401b80021bec00a80a30025006600086fb0026066400a80010e8e200c0b68d790765005e00080130dba066400c802103c61cec00b80e9052e006a00bc001002600640cc810b002e07c200cc0010df6005400280010dba1bec21d83ff002606643a3880302da031c0f881cf16520ebc155822b06523a6200bc79b01aa06d2009c005000e00040098197004e06c436e80190da2068434d8199002e0f04399801d1eae3db4005841108262a9455187fb123203f415089e312d244ac05d8377028d00760008005032e009c0d886dd0032004c0d0869b0332091c2b5877b1f65004e0008005000e009c0d886dd00321b442d980170332065c39985d1003a078c004800d00263e4c82786a10d3e2a945518a491b0e295c3c1970700a21f0c3e08063130a076c28d89eb09661e3c0728762803b00040cb8769000206c436e81152776067400e8f6d154a3a543c681b5014e011405880c1039e058414b822325c100760008005005a5c1c0d885b3105e2114423802b116a22e4209801c805700040028007036216cc350869f003a24bc015402d800206c43688a97152203f469c89f9014e038c0da402b800200140ce81b10da216cc58f8271088a070407f8dfb155220ac4a2862b06aa0fdc09e90d502d100760008005000e06740d887e10082119458f80a706aa37ea00cc0010332065c3b48001000a066436e8197004e00ac00b802103c6002400681b1034216ac0668733033a091c6fd8129003a2c7c1638443003201ac79f89230cfa054455186970a2602c46c383fb116e612c1fb80e0803b000400281a10b5604a400481e3032e1ccc4fb801d005a408454b8a991416296c0b58e58805b001400386a30d4a24ba00ec005000200240f181970e665c1c2088a991522007452d8d39053e1f047c995c300a9006600282c7088601ac00c402b800206640cb87690002001400385d1002e06640cb87330dba008433f81e3001200340158297001e248c33e8aa30a86361cb8380948057000405780930f59009e0008199032e1da40008005000e009c00b8199032e1ccc36e8863005600cc0e78297005a078c004800d1e7e248c33e8aa515461a8433089a91b0e350c18e97070cf100b608a802c8067190c2de812700ba02bc065811320be03d40e493bb0076020a015c001000a001c124819d0782065c39986dd034216b434d813b0062073c0b0829700561b5c36a8033006a211c118892311aa1ff43fd875b154a24c45058e9510ae324201ac005000e1a6c01985ad1636021458f89a700820cdc99f8037152e) (ReplayFast.packedGroup 4 0x200240cc83e5000600040028009000e00340d080130ea6002c0e7819909ea004424381e30e7606740b0800f009216b434d8337116a0c7418d8a9715322a745058a5b124a20f47f5851b0a2a24242e382030bd24e04642849e801f000c0048005000206640f188310e76121c00681a100161b7414b8015001e248c33e86fb154a1a5c34d851300e6009c44882a0802300040048199019e001400080130e8e00340d0800b039e02cc08d803f071605747ef87e1033a129425c81330022012421f869b116a2a5c5058e95231a17a40698125021a186437d40118012001400080130e8e00340d0800b03321b7414b883512464d9c34d86fb022e411a006c0090002000c017400b801200040cc83e50012000400280170092002c0d0869b002222d454b8a0b002606643ca81f1023e0034069824725bd005e00280010012004c0cc86dd106a005c00893670df60f6c0008005034202bc059811f030e046c07980f501a6612c1fb87470062091c82f90251c6e026a008c003000200140048199002600442434017800600240008199002601e41ed400d802e02bc075800d007a1184892401788be0412009c003031500463a3812b019d002e000800300120a4c0cc813f019d002600180010375000e00081990006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h32 h48 h52 h58 h59 h61 h64 h76 h112 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2779,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,Z3689,Z868,Z868⟩,⟨Z1486,Z4088,Z1486,Z1486⟩,(R Z2168 u122 122)⟩,⟨⟨(R u7 Z296 7),(R Z2906 u116 116),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z3859,Z1032,Z1032⟩,Z1640,Z2309⟩,⟨⟨Z484,(R u112 Z3307 112),Z484,Z484⟩,⟨Z1186,Z3942,Z1186,Z1186⟩,Z1836,Z2434⟩,⟨⟨(R u70 Z668 70),Z3489,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1370 u123 123),Z4014,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u71 Z1997 71),Z2606⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2797,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z897,Z3727,Z897,Z897⟩,⟨Z1516,Z4118,Z1516,Z1516⟩,(R Z2217 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1065 6),Z3881,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1685 65),Z2339⟩,⟨⟨Z528,Z3335,Z528,Z528⟩,⟨(R u57 Z1235 57),Z3960,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1876 u5 5),(R u112 Z2480 112)⟩,⟨⟨(R u7 Z703 7),Z3540,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u32 Z1388 32),Z4032,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2049,(R u52 Z2660 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2820,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z947 u115 115),Z3763,(R Z947 u115 115),(R Z947 u115 115)⟩,⟨(R u32 Z1541 32),Z4136,(R u32 Z1541 32),(R u32 Z1541 32)⟩,(R Z2245 u48 48)⟩,⟨⟨(R u65 Z396 65),Z3199,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z3905,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1730,(R u112 Z2368 112)⟩,⟨⟨Z590,Z3388,Z590,Z590⟩,⟨(R Z1291 u58 58),Z3978,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1912 6),(R u57 Z2505 57)⟩,⟨⟨(R u32 Z745 32),Z3577,(R u32 Z745 32),(R u32 Z745 32)⟩,⟨Z1428,Z4051,Z1428,Z1428⟩,(R u121 Z2098 121),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2858 u115 115),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z983,Z3816,Z983,Z983⟩,⟨Z1579,Z4159,Z1579,Z1579⟩,Z2281⟩,⟨⟨Z440,Z3246,Z440,Z440⟩,⟨(R u71 Z1142 71),Z3925,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1763,(R u112 Z2409 112)⟩,⟨⟨(R Z627 u69 69),Z3439,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),Z3996,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1950 70),Z2560⟩,⟨⟨(R u65 Z824 65),Z3625,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1462,Z4070,Z1462,Z1462⟩,Z2135,Z2753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3708,Z873,Z873⟩,⟨Z1491,Z4104,Z1491,Z1491⟩,Z2183⟩,⟨⟨(R u71 Z302 71),(R Z2910 u116 116),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z3863,Z1039,Z1039⟩,(R u1 Z1653 1),Z2317⟩,⟨⟨Z495,Z3319,Z495,Z495⟩,⟨(R Z1210 u96 96),Z3946,(R Z1210 u96 96),(R Z1210 u96 96)⟩,Z1847,(R u112 Z2466 112)⟩,⟨⟨(R u70 Z676 70),Z3500,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1374 u123 123),(R Z4018 u76 76),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u71 Z2003 71),(R u52 Z2648 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2803,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z905,Z3737,Z905,Z905⟩,⟨(R Z1528 u96 96),Z4122,(R Z1528 u96 96),(R Z1528 u96 96)⟩,(R Z2222 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3101 u122 122) u123 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z3885,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1698,(R Z2353 u48 48)⟩,⟨⟨Z533,Z3351,Z533,Z533⟩,⟨(R u121 Z1251 121),Z3966,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1883,(R u112 Z2484 112)⟩,⟨⟨(R u71 Z714 71),Z3553,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u32 Z1392 32),Z4037,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2064,(R u52 Z2664 52)⟩⟩,⟨⟨⟨Z161,Z2829,Z161,Z161⟩,⟨Z951,Z3778,Z951,Z951⟩,⟨Z1546,(R Z4147 u115 115),Z1546,Z1546⟩,(R u112 Z2254 112)⟩,⟨⟨(R u65 Z408 65),(R (R Z3207 u122 122) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1113 7),Z3909,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1741,Z2374⟩,⟨⟨(R Z602 u5 5),Z3410,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1295 u58 58),Z3982,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1923 6),(R u121 Z2522 121)⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z3591,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,⟨Z1440,Z4056,Z1440,Z1440⟩,(R u121 Z2106 121),Z2727⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u52 Z2871 52),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z3825,Z998,Z998⟩,⟨(R Z1584 u96 96),Z4163,(R Z1584 u96 96),(R Z1584 u96 96)⟩,Z2289⟩,⟨⟨Z454,(R (R Z3260 u123 123) u125 125),Z454,Z454⟩,⟨(R u71 Z1150 71),Z3929,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,(R u112 Z2413 112)⟩,⟨⟨(R u6 Z638 6),Z3446,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1339,Z4002,Z1339,Z1339⟩,(R u7 Z1967 7),Z2586⟩,⟨⟨(R u65 Z832 65),Z3635,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1471,Z4074,Z1471,Z1471⟩,(R Z2142 u58 58),Z2757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2787,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3715,Z880,Z880⟩,⟨(R u32 Z1496 32),Z4109,(R u32 Z1496 32),(R u32 Z1496 32)⟩,(R Z2194 u59 59)⟩,⟨⟨(R u71 Z310 71),(R u57 Z2928 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z3873,Z1048,Z1048⟩,(R u65 Z1670 65),(R Z2326 u125 125)⟩,⟨⟨Z513,Z3323,Z513,Z513⟩,⟨(R u57 Z1220 57),Z3950,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1851 u116 116),(R u112 Z2471 112)⟩,⟨⟨Z686,Z3508,Z686,Z686⟩,⟨Z1379,(R Z4023 u76 76),Z1379,Z1379⟩,Z2023,(R u52 Z2652 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2807,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z3743,Z916,Z916⟩,⟨(R Z1533 u96 96),Z4127,(R Z1533 u96 96),(R Z1533 u96 96)⟩,Z2227⟩,⟨⟨(R u1 Z373 1),Z3158,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z3897,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1710,(R u112 Z2359 112)⟩,⟨⟨Z543,Z3375,Z543,Z543⟩,⟨(R u121 Z1258 121),Z3970,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1890,Z2488⟩,⟨⟨(R u71 Z723 71),Z3564,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1403,(R Z4042 u115 115),Z1403,Z1403⟩,(R u57 Z2074 57),(R u52 Z2673 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2840,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u52 Z960 52),Z3789,(R u52 Z960 52),(R u52 Z960 52)⟩,⟨Z1552,Z4151,Z1552,Z1552⟩,(R u112 Z2261 112)⟩,⟨⟨Z417,Z3231,Z417,Z417⟩,⟨(R u7 Z1122 7),Z3915,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1745,Z2394⟩,⟨⟨Z610,Z3422,Z610,Z610⟩,⟨Z1306,Z3986,Z1306,Z1306⟩,(R u70 Z1935 70),(R Z2537 u115 115)⟩,⟨⟨(R u1 Z800 1),Z3602,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1451 u61 61),Z4060,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2117,Z2739⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z2883 u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1002 u116 116),Z3833,(R Z1002 u116 116),(R Z1002 u116 116)⟩,⟨(R u32 Z1595 32),Z4167,(R u32 Z1595 32),(R u32 Z1595 32)⟩,(R Z2299 u61 61)⟩,⟨⟨(R Z469 u76 76),Z3292,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u71 Z1156 71),Z3933,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1797 u115 115),(R u112 Z2418 112)⟩,⟨⟨(R u6 Z648 6),Z3465,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1347 u59 59),Z4006,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u7 Z1976 7),(R Z2592 u122 122)⟩,⟨⟨Z840,Z3656,Z840,Z840⟩,⟨(R Z1478 u125 125),Z4079,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2150,Z2761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2792,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3721,Z889,Z889⟩,⟨Z1506,Z4113,Z1506,Z1506⟩,Z2201⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u121 Z2944 121),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1056 u69 69),Z3877,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),Z2334⟩,⟨⟨(R Z522 u76 76),Z3327,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R u57 Z1229 57),Z3956,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1866,(R u112 Z2475 112)⟩,⟨⟨(R u7 Z695 7),Z3519,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1383,(R Z4028 u76 76),Z1383,Z1383⟩,(R u112 Z2042 112),(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2815,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3752,Z925,Z925⟩,⟨(R u32 Z1537 32),Z4131,(R u32 Z1537 32),(R u32 Z1537 32)⟩,Z2237⟩,⟨⟨(R u1 Z382 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1095 70),Z3901,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1722,Z2363⟩,⟨⟨Z552,Z3382,Z552,Z552⟩,⟨Z1269,Z3974,Z1269,Z1269⟩,(R Z1901 u69 69),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z730 71),Z3570,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1422 u76 76) u96 96),Z4046,(R (R Z1422 u76 76) u96 96),(R (R Z1422 u76 76) u96 96)⟩,(R u57 Z2081 57),Z2706⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z2853 u115 115),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z978,Z3805,Z978,Z978⟩,⟨Z1573,(R Z4155 u115 115),Z1573,Z1573⟩,Z2276⟩,⟨⟨Z431,(R (R Z3235 u61 61) u64 64),Z431,Z431⟩,⟨(R u7 Z1129 7),Z3919,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1751,Z2399⟩,⟨⟨Z618,Z3432,Z618,Z618⟩,⟨(R Z1317 u122 122),Z3992,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1944 70),Z2548⟩,⟨⟨(R u1 Z808 1),Z3616,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1455,Z4065,Z1455,Z1455⟩,Z2124,(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2899,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1019,Z3840,Z1019,Z1019⟩,(R (R u32 Z1610 32) u64 64),Z2303⟩,⟨⟨Z477,(R u112 Z3298 112),Z477,Z477⟩,⟨(R u32 Z1172 32),Z3937,(R u32 Z1172 32),(R u32 Z1172 32)⟩,Z1803,Z2422⟩,⟨⟨Z656,Z3471,Z656,Z656⟩,⟨Z1353,Z4010,Z1353,Z1353⟩,(R u71 Z1988 71),(R u52 Z2598 52)⟩,⟨⟨Z856,Z3670,Z856,Z856⟩,⟨(R u32 Z1482 32),(R Z4084 u115 115),(R u32 Z1482 32),(R u32 Z1482 32)⟩,(R Z2164 u122 122),Z2768⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2780,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z870,Z3694,Z870,Z870⟩,⟨Z1487,Z4089,Z1487,Z1487⟩,(R Z2169 u122 122)⟩,⟨⟨(R u7 Z297 7),(R Z2907 u116 116),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z3860,Z1034,Z1034⟩,(R u1 Z1644 1),Z2311⟩,⟨⟨Z486,(R Z3312 u96 96),Z486,Z486⟩,⟨Z1193,(R Z3943 u76 76),Z1193,Z1193⟩,Z1838,(R u112 Z2462 112)⟩,⟨⟨(R u70 Z670 70),Z3491,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1371 u123 123),(R Z4015 u76 76),(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u71 Z1999 71),Z2607⟩⟩,⟨⟨⟨Z35,Z2800,Z35,Z35⟩,⟨Z898,Z3729,Z898,Z898⟩,⟨Z1517,Z4119,Z1517,Z1517⟩,(R Z2219 u123 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3097,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z3882,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1687,Z2346⟩,⟨⟨Z530,Z3337,Z530,Z530⟩,⟨Z1237,Z3961,Z1237,Z1237⟩,Z1879,(R u112 Z2481 112)⟩,⟨⟨(R u7 Z704 7),Z3545,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,Z4033,Z1389,Z1389⟩,(R u112 Z2051 112),(R u52 Z2661 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2821,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z948 u115 115),Z3774,(R Z948 u115 115),(R Z948 u115 115)⟩,⟨(R u32 Z1543 32),Z4137,(R u32 Z1543 32),(R u32 Z1543 32)⟩,(R u112 Z2250 112)⟩,⟨⟨(R u65 Z399 65),Z3204,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z3906,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1731,(R u112 Z2369 112)⟩,⟨⟨Z596,Z3390,Z596,Z596⟩,⟨(R Z1292 u58 58),(R Z3979 u76 76),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1914 6),(R u57 Z2506 57)⟩,⟨⟨(R u32 Z751 32),Z3578,(R u32 Z751 32),(R u32 Z751 32)⟩,⟨Z1431,Z4052,Z1431,Z1431⟩,(R u121 Z2100 121),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2859,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z988,Z3817,Z988,Z988⟩,⟨(R Z1581 u96 96),Z4160,(R Z1581 u96 96),(R Z1581 u96 96)⟩,Z2283⟩,⟨⟨Z442,Z3247,Z442,Z442⟩,⟨(R u71 Z1144 71),Z3926,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1769,(R u112 Z2410 112)⟩,⟨⟨(R Z628 u69 69),Z3441,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1322,Z3997,Z1322,Z1322⟩,(R u70 Z1951 70),(R Z2566 u58 58)⟩,⟨⟨(R u65 Z826 65),Z3627,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1465,(R Z4071 u115 115),Z1465,Z1465⟩,(R Z2138 u58 58),Z2754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2784,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3710,Z875,Z875⟩,⟨(R u32 Z1492 32),Z4106,(R u32 Z1492 32),(R u32 Z1492 32)⟩,Z2188⟩,⟨⟨(R u71 Z303 71),(R Z2911 u116 116),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z3864,Z1041,Z1041⟩,(R u1 Z1656 1),Z2320⟩,⟨⟨Z496,Z3320,Z496,Z496⟩,⟨(R Z1213 u96 96),Z3947,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R Z1848 u116 116),(R u112 Z2467 112)⟩,⟨⟨(R u70 Z677 70),Z3501,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,(R Z4020 u76 76),Z1375,Z1375⟩,(R u71 Z2004 71),(R u52 Z2649 52)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2804,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z907,Z3739,Z907,Z907⟩,⟨(R Z1529 u96 96),Z4123,(R Z1529 u96 96),(R Z1529 u96 96)⟩,Z2223⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3102 u116 116) u122 122) u123 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z3886,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,(R u112 Z2356 112)⟩,⟨⟨Z534,Z3353,Z534,Z534⟩,⟨(R u121 Z1252 121),(R Z3967 u115 115),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1884,(R u112 Z2485 112)⟩,⟨⟨(R u71 Z717 71),Z3555,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u32 Z1393 32),Z4038,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u57 Z2067 57),(R u52 Z2665 52)⟩⟩,⟨⟨⟨Z164,Z2834,Z164,Z164⟩,⟨Z952,Z3780,Z952,Z952⟩,⟨Z1547,Z4148,Z1547,Z1547⟩,(R u112 Z2255 112)⟩,⟨⟨(R u65 Z409 65),(R (R Z3209 u122 122) u125 125),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1116 7),Z3910,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1742,Z2380⟩,⟨⟨(R Z605 u5 5),Z3412,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨Z1296,Z3983,Z1296,Z1296⟩,(R u6 Z1924 6),(R u121 Z2523 121)⟩,⟨⟨Z792,Z3593,Z792,Z792⟩,⟨Z1442,(R Z4057 u115 115),Z1442,Z1442⟩,(R u121 Z2107 121),Z2729⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u52 Z2872 52),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z999 u116 116),Z3827,(R Z999 u116 116),(R Z999 u116 116)⟩,⟨(R Z1585 u96 96),Z4164,(R Z1585 u96 96),(R Z1585 u96 96)⟩,Z2291⟩,⟨⟨Z457,(R Z3261 u125 125),Z457,Z457⟩,⟨(R u71 Z1152 71),Z3930,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1783,(R u112 Z2414 112)⟩,⟨⟨(R u6 Z642 6),Z3447,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1344 u59 59),(R Z4003 u115 115),(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1968 7),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u65 Z834 65),Z3641,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1475,Z4075,Z1475,Z1475⟩,(R Z2143 u58 58),Z2758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2788,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3716,Z882,Z882⟩,⟨(R u32 Z1497 32),Z4110,(R u32 Z1497 32),(R u32 Z1497 32)⟩,(R Z2195 u59 59)⟩,⟨⟨(R u71 Z311 71),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z3874,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),(R Z2327 u125 125)⟩,⟨⟨Z516,Z3324,Z516,Z516⟩,⟨(R u57 Z1223 57),Z3951,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1852,(R u112 Z2472 112)⟩,⟨⟨(R u7 Z688 7),Z3509,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u32 Z1380 32),(R Z4025 u76 76),(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R Z2033 u48 48),(R u52 Z2653 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2808,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z3746,Z919,Z919⟩,⟨Z1534,Z4128,Z1534,Z1534⟩,Z2231⟩,⟨⟨(R u1 Z376 1),Z3178,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1089 70),Z3898,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1715,Z2360⟩,⟨⟨Z548,Z3376,Z548,Z548⟩,⟨(R u121 Z1260 121),Z3971,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1892,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z726 71),Z3566,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1405,Z4043,Z1405,Z1405⟩,(R u57 Z2076 57),Z2700⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2841,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u52 Z964 52),Z3795,(R u52 Z964 52),(R u52 Z964 52)⟩,⟨Z1553,Z4152,Z1553,Z1553⟩,Z2263⟩,⟨⟨Z421,(R (R (R Z3232 u59 59) u61 61) u64 64),Z421,Z421⟩,⟨(R u7 Z1124 7),Z3916,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,Z2395⟩,⟨⟨Z612,Z3424,Z612,Z612⟩,⟨Z1307,Z3987,Z1307,Z1307⟩,(R u70 Z1938 70),Z2541⟩,⟨⟨(R u1 Z802 1),Z3613,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1452 u61 61),Z4061,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2118,Z2742⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2887,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1003 u116 116),Z3835,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u32 Z1601 32),(R Z2300 u61 61)⟩,⟨⟨(R Z471 u76 76),(R u112 Z3293 112),(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1158,Z3934,Z1158,Z1158⟩,(R Z1798 u115 115),Z2419⟩,⟨⟨(R u6 Z650 6),Z3467,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1348 u59 59),Z4007,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1977 7),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z845,Z3660,Z845,Z845⟩,⟨(R Z1479 u125 125),Z4080,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2152,Z2762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2793,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3722,Z892,Z892⟩,⟨Z1512,Z4114,Z1512,Z1512⟩,Z2203⟩,⟨⟨Z315,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z315,Z315⟩,⟨Z1057,Z3878,Z1057,Z1057⟩,(R u65 Z1681 65),Z2335⟩,⟨⟨(R Z524 u76 76),Z3328,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨(R u57 Z1231 57),Z3957,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1869,(R u112 Z2477 112)⟩,⟨⟨(R u7 Z697 7),Z3521,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1385,(R Z4029 u76 76),Z1385,Z1385⟩,Z2043,(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2817,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z3754,Z926,Z926⟩,⟨(R u32 Z1538 32),Z4133,(R u32 Z1538 32),(R u32 Z1538 32)⟩,Z2238⟩,⟨⟨(R u1 Z385 1),(R (R Z3183 u58 58) u61 61),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1097 70),Z3902,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1724,Z2365⟩,⟨⟨Z553,Z3384,Z553,Z553⟩,⟨Z1272,Z3975,Z1272,Z1272⟩,(R Z1903 u69 69),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z732 71),Z3572,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1424 u76 76) u96 96),Z4047,(R (R Z1424 u76 76) u96 96),(R (R Z1424 u76 76) u96 96)⟩,(R u57 Z2083 57),Z2707⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z2854 u115 115),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z979,Z3806,Z979,Z979⟩,⟨Z1575,(R Z4156 u115 115),Z1575,Z1575⟩,Z2277⟩,⟨⟨Z433,(R (R Z3236 u59 59) u64 64),Z433,Z433⟩,⟨(R u7 Z1130 7),Z3920,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,Z2401⟩,⟨⟨Z619,Z3433,Z619,Z619⟩,⟨(R Z1318 u122 122),Z3993,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1946 70),(R u52 Z2553 52)⟩,⟨⟨(R u1 Z809 1),Z3619,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1456,Z4066,Z1456,Z1456⟩,Z2128,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2900,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1022,Z3841,Z1022,Z1022⟩,(R (R u32 Z1611 32) u64 64),Z2304⟩,⟨⟨Z478,Z3301,Z478,Z478⟩,⟨(R u32 Z1174 32),Z3938,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1821,Z2424⟩,⟨⟨(R u70 Z661 70),Z3472,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1354,Z4011,Z1354,Z1354⟩,(R u71 Z1991 71),(R u52 Z2600 52)⟩,⟨⟨Z860,Z3671,Z860,Z860⟩,⟨(R u32 Z1483 32),Z4085,(R u32 Z1483 32),(R u32 Z1483 32)⟩,Z2165,Z2770⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2781,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z871,Z3696,Z871,Z871⟩,⟨Z1488,Z4102,Z1488,Z1488⟩,Z2170⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z2908 u116 116),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z3861,Z1035,Z1035⟩,(R u1 Z1647 1),Z2313⟩,⟨⟨Z490,Z3317,Z490,Z490⟩,⟨Z1196,(R Z3944 u76 76),Z1196,Z1196⟩,Z1840,(R u112 Z2463 112)⟩,⟨⟨(R u70 Z673 70),Z3495,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1372 u123 123),(R Z4016 u76 76),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u71 Z2000 71),Z2610⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2801,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3733,Z902,Z902⟩,⟨Z1525,Z4120,Z1525,Z1525⟩,(R Z2220 u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z3883,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,Z2348⟩,⟨⟨Z531,Z3339,Z531,Z531⟩,⟨(R u121 Z1246 121),Z3962,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1880,(R u112 Z2482 112)⟩,⟨⟨(R u7 Z706 7),Z3546,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1390,Z4034,Z1390,Z1390⟩,(R u112 Z2054 112),(R u52 Z2662 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z949 u115 115),Z3775,(R Z949 u115 115),(R Z949 u115 115)⟩,⟨(R u32 Z1544 32),Z4138,(R u32 Z1544 32),(R u32 Z1544 32)⟩,Z2251⟩,⟨⟨(R u65 Z403 65),(R (R Z3205 u122 122) u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1105,Z3907,Z1105,Z1105⟩,Z1733,(R u112 Z2371 112)⟩,⟨⟨Z599,Z3403,Z599,Z599⟩,⟨(R Z1293 u58 58),(R Z3980 u76 76),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1915 6),Z2511⟩,⟨⟨(R Z761 u48 48),Z3579,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1433,Z4053,Z1433,Z1433⟩,(R u121 Z2102 121),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2863,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z989,Z3823,Z989,Z989⟩,⟨(R Z1582 u96 96),Z4161,(R Z1582 u96 96),(R Z1582 u96 96)⟩,Z2285⟩,⟨⟨Z443,(R (R Z3258 u123 123) u125 125),Z443,Z443⟩,⟨(R u71 Z1146 71),(R Z3927 u115 115),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1773,(R u112 Z2411 112)⟩,⟨⟨Z633,Z3443,Z633,Z633⟩,⟨Z1334,Z3998,Z1334,Z1334⟩,Z1952,Z2573⟩,⟨⟨(R u65 Z828 65),Z3632,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1466,Z4072,Z1466,Z1466⟩,(R Z2140 u58 58),Z2755⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2785,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3712,Z876,Z876⟩,⟨(R u32 Z1493 32),(R Z4107 u115 115),(R u32 Z1493 32),(R u32 Z1493 32)⟩,(R Z2191 u59 59)⟩,⟨⟨(R u71 Z308 71),(R u57 Z2926 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z3866,Z1043,Z1043⟩,(R u1 Z1659 1),(R Z2323 u125 125)⟩,⟨⟨Z500,Z3321,Z500,Z500⟩,⟨(R Z1215 u96 96),Z3948,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R Z1849 u116 116),(R u112 Z2468 112)⟩,⟨⟨(R u70 Z679 70),Z3503,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u32 Z1376 32),(R Z4021 u76 76),(R u32 Z1376 32),(R u32 Z1376 32)⟩,Z2005,(R u52 Z2650 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2805,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z909,Z3741,Z909,Z909⟩,⟨(R Z1530 u96 96),Z4125,(R Z1530 u96 96),(R Z1530 u96 96)⟩,Z2225⟩,⟨⟨Z368,(R (R Z3103 u116 116) u123 123),Z368,Z368⟩,⟨(R u6 Z1076 6),Z3895,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1704,(R u112 Z2357 112)⟩,⟨⟨Z537,Z3372,Z537,Z537⟩,⟨(R u121 Z1255 121),(R Z3968 u115 115),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1886,(R u112 Z2486 112)⟩,⟨⟨(R u71 Z720 71),Z3559,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u32 Z1394 32),Z4039,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u57 Z2070 57),(R u52 Z2666 52)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z2835,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z957,Z3786,Z957,Z957⟩,⟨Z1549,Z4149,Z1549,Z1549⟩,Z2257⟩,⟨⟨(R u65 Z411 65),(R Z3210 u122 122),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1118 7),Z3911,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1743,Z2382⟩,⟨⟨Z607,Z3415,Z607,Z607⟩,⟨Z1297,Z3984,Z1297,Z1297⟩,(R u6 Z1925 6),(R u121 Z2531 121)⟩,⟨⟨(R u1 Z795 1),Z3595,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1445,Z4058,Z1445,Z1445⟩,(R u121 Z2109 121),Z2730⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2875,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1000 u116 116),Z3829,(R Z1000 u116 116),(R Z1000 u116 116)⟩,⟨(R u32 Z1589 32),Z4165,(R u32 Z1589 32),(R u32 Z1589 32)⟩,Z2294⟩,⟨⟨Z466,(R (R Z3263 u123 123) u125 125),Z466,Z466⟩,⟨(R u71 Z1153 71),Z3931,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1795 u115 115),(R u112 Z2415 112)⟩,⟨⟨(R u6 Z644 6),Z3456,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1345 u59 59),(R Z4004 u115 115),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1973 7),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u65 Z835 65),Z3651,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1476 u125 125),Z4076,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2145,Z2759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2790,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3718,Z884,Z884⟩,⟨Z1499,Z4111,Z1499,Z1499⟩,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z312 71),(R u121 Z2942 121),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z3875,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1675 65),(R Z2328 u125 125)⟩,⟨⟨Z519,Z3325,Z519,Z519⟩,⟨(R u57 Z1225 57),Z3952,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1860,(R u112 Z2473 112)⟩,⟨⟨(R u7 Z691 7),Z3512,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u32 Z1381 32),(R (R Z4026 u76 76) u115 115),(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R Z2037 u48 48),(R u52 Z2654 52)⟩⟩,⟨⟨⟨Z88,Z2811,Z88,Z88⟩,⟨Z921,Z3749,Z921,Z921⟩,⟨(R u32 Z1535 32),Z4129,(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2232⟩,⟨⟨(R u1 Z377 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),Z3899,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1716,Z2361⟩,⟨⟨Z550,Z3378,Z550,Z550⟩,⟨(R u121 Z1261 121),Z3972,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1895,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z727 71),Z3568,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1410,Z4044,Z1410,Z1410⟩,(R u57 Z2078 57),Z2703⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2846,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u52 Z970 52),Z3801,(R u52 Z970 52),(R u52 Z970 52)⟩,⟨Z1571,(R Z4153 u115 115),Z1571,Z1571⟩,(R u112 Z2266 112)⟩,⟨⟨Z424,(R (R (R Z3233 u59 59) u61 61) u64 64),Z424,Z424⟩,⟨(R u7 Z1126 7),Z3917,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1748,Z2396⟩,⟨⟨Z613,Z3425,Z613,Z613⟩,⟨Z1309,Z3988,Z1309,Z1309⟩,(R u70 Z1940 70),(R u52 Z2542 52)⟩,⟨⟨(R u1 Z804 1),Z3614,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1453 u61 61),Z4062,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2121,Z2745⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2888,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z3837,Z1004,Z1004⟩,(R u32 Z1608 32),(R Z2301 u61 61)⟩,⟨⟨(R Z473 u76 76),Z3295,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1163,Z3935,Z1163,Z1163⟩,Z1799,Z2420⟩,⟨⟨(R u6 Z651 6),Z3469,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1349,Z4008,Z1349,Z1349⟩,(R u7 Z1978 7),(R u52 Z2595 52)⟩,⟨⟨Z847,Z3661,Z847,Z847⟩,⟨(R Z1480 u125 125),Z4081,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2158,Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2794,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3724,Z894,Z894⟩,⟨Z1513,Z4116,Z1513,Z1513⟩,Z2209⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3052,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1060 6),Z3879,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1682 65),Z2336⟩,⟨⟨(R Z525 u76 76),Z3331,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R u57 Z1232 57),Z3958,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1874 u5 5),(R u112 Z2478 112)⟩,⟨⟨(R u7 Z700 7),Z3522,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R u32 Z1386 32),(R Z4030 u76 76),(R u32 Z1386 32),(R u32 Z1386 32)⟩,(R u112 Z2045 112),(R u52 Z2658 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2818,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3756,Z929,Z929⟩,⟨(R u32 Z1539 32),(R Z4134 u115 115),(R u32 Z1539 32),(R u32 Z1539 32)⟩,Z2239⟩,⟨⟨(R u1 Z386 1),(R (R Z3184 u58 58) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),(R Z3903 u76 76),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1725,(R u112 Z2366 112)⟩,⟨⟨Z580,Z3385,Z580,Z580⟩,⟨Z1275,Z3976,Z1275,Z1275⟩,(R Z1904 u69 69),(R u57 Z2502 57)⟩,⟨⟨Z735,Z3574,Z735,Z735⟩,⟨(R (R Z1426 u76 76) u96 96),Z4048,(R (R Z1426 u76 76) u96 96),(R (R Z1426 u76 76) u96 96)⟩,(R u121 Z2093 121),Z2710⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2855 u115 115),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z3808,Z980,Z980⟩,⟨Z1576,(R Z4157 u115 115),Z1576,Z1576⟩,Z2278⟩,⟨⟨Z434,(R (R Z3237 u59 59) u61 61),Z434,Z434⟩,⟨Z1132,Z3921,Z1132,Z1132⟩,Z1754,(R Z2404 u48 48)⟩,⟨⟨Z622,Z3434,Z622,Z622⟩,⟨(R Z1319 u122 122),Z3994,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1947 70),(R u52 Z2554 52)⟩,⟨⟨(R u1 Z811 1),Z3620,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1457,Z4067,Z1457,Z1457⟩,Z2130,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2901,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1025 u5 5),Z3854,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R u32 Z1612 32) u64 64),Z2306⟩,⟨⟨Z480,(R u112 Z3302 112),Z480,Z480⟩,⟨(R u32 Z1178 32),Z3940,(R u32 Z1178 32),(R u32 Z1178 32)⟩,Z1829,Z2425⟩,⟨⟨(R u70 Z664 70),Z3473,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1360,Z4012,Z1360,Z1360⟩,(R u71 Z1993 71),(R u52 Z2601 52)⟩,⟨⟨Z863,Z3684,Z863,Z863⟩,⟨(R u32 Z1484 32),Z4086,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R Z2166 u122 122),Z2771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2782,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z872,Z3707,Z872,Z872⟩,⟨Z1490,Z4103,Z1490,Z1490⟩,Z2177⟩,⟨⟨(R u71 Z301 71),Z2909,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z3862,Z1037,Z1037⟩,(R u1 Z1650 1),Z2315⟩,⟨⟨Z493,Z3318,Z493,Z493⟩,⟨Z1202,Z3945,Z1202,Z1202⟩,(R Z1846 u116 116),(R u112 Z2464 112)⟩,⟨⟨(R u70 Z674 70),Z3498,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1373 u123 123),(R Z4017 u76 76),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z2002 71),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2802,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z903,Z3735,Z903,Z903⟩,⟨Z1526,Z4121,Z1526,Z1526⟩,(R Z2221 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z3884,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1695,(R Z2351 u48 48)⟩,⟨⟨Z532,Z3341,Z532,Z532⟩,⟨(R u121 Z1249 121),Z3965,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1881,(R u112 Z2483 112)⟩,⟨⟨Z709,Z3550,Z709,Z709⟩,⟨Z1391,Z4036,Z1391,Z1391⟩,Z2060,(R u52 Z2663 52)⟩⟩,⟨⟨⟨Z141,Z2824,Z141,Z141⟩,⟨(R Z950 u115 115),Z3776,(R Z950 u115 115),(R Z950 u115 115)⟩,⟨Z1545,Z4139,Z1545,Z1545⟩,Z2252⟩,⟨⟨(R u65 Z405 65),(R (R Z3206 u122 122) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,Z3908,Z1110,Z1110⟩,Z1736,Z2372⟩,⟨⟨(R Z601 u5 5),Z3408,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1294 u58 58),Z3981,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1920 6),(R u121 Z2519 121)⟩,⟨⟨(R u112 Z769 112),Z3589,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1436,Z4054,Z1436,Z1436⟩,(R u121 Z2104 121),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u52 Z2866 52),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z994,Z3824,Z994,Z994⟩,⟨(R Z1583 u96 96),Z4162,(R Z1583 u96 96),(R Z1583 u96 96)⟩,Z2287⟩,⟨⟨Z453,(R (R Z3259 u123 123) u125 125),Z453,Z453⟩,⟨(R u71 Z1148 71),(R Z3928 u115 115),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1774,(R u112 Z2412 112)⟩,⟨⟨(R u6 Z635 6),Z3445,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1336,Z4001,Z1336,Z1336⟩,Z1958,Z2577⟩,⟨⟨(R u65 Z830 65),Z3633,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1468,Z4073,Z1468,Z1468⟩,(R Z2141 u58 58),Z2756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2786,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3713,Z878,Z878⟩,⟨(R u32 Z1494 32),Z4108,(R u32 Z1494 32),(R u32 Z1494 32)⟩,(R Z2193 u59 59)⟩,⟨⟨(R u71 Z309 71),(R u57 Z2927 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z3868,Z1045,Z1045⟩,Z1661,(R Z2325 u125 125)⟩,⟨⟨Z512,Z3322,Z512,Z512⟩,⟨Z1216,Z3949,Z1216,Z1216⟩,(R Z1850 u116 116),(R u112 Z2469 112)⟩,⟨⟨Z682,Z3505,Z682,Z682⟩,⟨Z1378,(R Z4022 u76 76),Z1378,Z1378⟩,Z2011,(R u52 Z2651 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2806,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z3742,Z913,Z913⟩,⟨(R Z1531 u96 96),(R Z4126 u115 115),(R Z1531 u96 96),(R Z1531 u96 96)⟩,Z2226⟩,⟨⟨(R u1 Z370 1),(R (R Z3104 u116 116) u122 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z3896,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,(R u112 Z2358 112)⟩,⟨⟨Z540,Z3373,Z540,Z540⟩,⟨(R u121 Z1257 121),Z3969,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1889,(R u112 Z2487 112)⟩,⟨⟨(R u71 Z721 71),Z3563,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1395,Z4041,Z1395,Z1395⟩,(R u57 Z2072 57),(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z2836,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u52 Z958 52),Z3787,(R u52 Z958 52),(R u52 Z958 52)⟩,⟨Z1550,Z4150,Z1550,Z1550⟩,(R u112 Z2260 112)⟩,⟨⟨(R u65 Z412 65),Z3211,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1120 7),Z3912,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1744,Z2393⟩,⟨⟨Z609,Z3417,Z609,Z609⟩,⟨Z1301,Z3985,Z1301,Z1301⟩,Z1926,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z798 1),Z3596,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1450 u61 61),Z4059,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2112,Z2736⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u52 Z2878 52),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1001 u116 116),Z3830,(R Z1001 u116 116),(R Z1001 u116 116)⟩,⟨(R u32 Z1590 32),Z4166,(R u32 Z1590 32),(R u32 Z1590 32)⟩,(R Z2297 u61 61)⟩,⟨⟨(R Z468 u76 76),Z3291,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u71 Z1155 71),Z3932,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1796 u115 115),(R u112 Z2416 112)⟩,⟨⟨(R u6 Z647 6),Z3458,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1346 u59 59),Z4005,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1974 7),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u65 Z837 65),Z3654,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R Z1477 u125 125),Z4078,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2148,Z2760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2791,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3719,Z886,Z886⟩,⟨Z1500,Z4112,Z1500,Z1500⟩,Z2200⟩,⟨⟨(R u71 Z313 71),(R u121 Z2943 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z3876,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1676 65),Z2329⟩,⟨⟨(R Z521 u76 76),Z3326,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u57 Z1226 57),Z3955,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1864,(R u112 Z2474 112)⟩,⟨⟨(R u7 Z694 7),Z3517,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u32 Z1382 32),(R Z4027 u76 76),(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u112 Z2039 112),(R u52 Z2655 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2814,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z3750,Z924,Z924⟩,⟨(R u32 Z1536 32),Z4130,(R u32 Z1536 32),(R u32 Z1536 32)⟩,Z2233⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z3900,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1721,Z2362⟩,⟨⟨Z551,Z3380,Z551,Z551⟩,⟨Z1263,Z3973,Z1263,Z1263⟩,(R Z1900 u69 69),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z729 71),Z3569,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1416,Z4045,Z1416,Z1416⟩,(R u57 Z2080 57),Z2704⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2847,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z972,Z3803,Z972,Z972⟩,⟨Z1572,(R Z4154 u115 115),Z1572,Z1572⟩,(R Z2273 u76 76)⟩,⟨⟨Z425,(R (R (R Z3234 u59 59) u61 61) u64 64),Z425,Z425⟩,⟨(R u7 Z1127 7),Z3918,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,Z2398⟩,⟨⟨Z616,Z3427,Z616,Z616⟩,⟨Z1312,Z3991,Z1312,Z1312⟩,(R u70 Z1941 70),Z2547⟩,⟨⟨(R u1 Z806 1),Z3615,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1454 u61 61),Z4063,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2122,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2889,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1013,Z3839,Z1013,Z1013⟩,(R (R u32 Z1609 32) u64 64),(R Z2302 u61 61)⟩,⟨⟨Z474,(R u112 Z3296 112),Z474,Z474⟩,⟨(R u32 Z1168 32),Z3936,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u52 Z1802 52),Z2421⟩,⟨⟨(R u6 Z653 6),Z3470,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1351,Z4009,Z1351,Z1351⟩,Z1979,(R u52 Z2597 52)⟩,⟨⟨Z854,Z3663,Z854,Z854⟩,⟨Z1481,Z4083,Z1481,Z1481⟩,Z2161,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2796,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z896,Z3725,Z896,Z896⟩,⟨Z1514,(R Z4117 u115 115),Z1514,Z1514⟩,Z2214⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u52 Z3072 52),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1063 6),Z3880,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1684 65),Z2337⟩,⟨⟨Z526,Z3333,Z526,Z526⟩,⟨(R u57 Z1234 57),Z3959,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1875 u5 5),(R u112 Z2479 112)⟩,⟨⟨(R u7 Z701 7),Z3524,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R u32 Z1387 32),(R Z4031 u76 76),(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u112 Z2048 112),(R u52 Z2659 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2819,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,Z3757,Z935,Z935⟩,⟨(R u32 Z1540 32),Z4135,(R u32 Z1540 32),(R u32 Z1540 32)⟩,Z2243⟩,⟨⟨Z391,Z3198,Z391,Z391⟩,⟨(R u70 Z1100 70),(R Z3904 u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1727,(R u112 Z2367 112)⟩,⟨⟨Z583,Z3386,Z583,Z583⟩,⟨Z1290,Z3977,Z1290,Z1290⟩,Z1905,(R u57 Z2503 57)⟩,⟨⟨Z739,Z3575,Z739,Z739⟩,⟨(R (R Z1427 u76 76) u96 96),Z4049,(R (R Z1427 u76 76) u96 96),(R (R Z1427 u76 76) u96 96)⟩,(R u121 Z2096 121),Z2713⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2857 u115 115),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z982,Z3811,Z982,Z982⟩,⟨Z1578,Z4158,Z1578,Z1578⟩,Z2280⟩,⟨⟨Z437,Z3245,Z437,Z437⟩,⟨(R u71 Z1139 71),Z3922,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1760,(R Z2406 u48 48)⟩,⟨⟨Z625,Z3437,Z625,Z625⟩,⟨(R Z1320 u122 122),Z3995,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1949 70),(R u52 Z2557 52)⟩,⟨⟨(R u65 Z821 65),Z3623,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1460,Z4068,Z1460,Z1460⟩,Z2132,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2905,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z3858,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R u32 Z1613 32) u64 64),Z2307⟩,⟨⟨Z481,(R u112 Z3304 112),Z481,Z481⟩,⟨(R u32 Z1181 32),Z3941,(R u32 Z1181 32),(R u32 Z1181 32)⟩,Z1834,Z2427⟩,⟨⟨(R u70 Z667 70),Z3488,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1365,Z4013,Z1365,Z1365⟩,(R u71 Z1994 71),(R u52 Z2604 52)⟩,⟨⟨Z866,Z3686,Z866,Z866⟩,⟨(R u32 Z1485 32),Z4087,(R u32 Z1485 32),(R u32 Z1485 32)⟩,(R Z2167 u122 122),Z2776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
