import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2458062 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 203417839091762) (lf 155653) (lf 155653)) (node (lf 56627600613411) (lf 3219847) (lf 56627600613411) (lf 56627600613411)) (node (lf 11732696719070832476190) (lf 138553901154406) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 48934106603545)) (node (node (lf 385031) (lf 17249050817) (lf 385031) (lf 385031)) (node (lf 7315234853) (lf 12080021511) (lf 7315234853) (lf 7315234853)) (lf 46734412161093) (lf 139103322218653)) (node (node (lf 84022336846697872777953286) (lf 3309861) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339638464533) (lf 11274616856) (lf 31339638464533) (lf 31339638464533)) (lf 972891882211803272) (lf 141302345441441)) (node (node (lf 6375612447) (lf 3227987) (lf 6375612447) (lf 6375612447)) (node (lf 1116998273120780456) (lf 125356808634426) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 12396576851988690042896) (lf 15772246187))) (node (node (node (lf 1597603) (lf 2072701) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 1105925) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 66526426767385)) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 15033171975) (lf 7449485359) (lf 7449485359)) (lf 125908377247941) (lf 69825364418591)) (node (node (lf 31338296188951) (lf 3424565) (lf 31338296188951) (lf 31338296188951)) (node (lf 1499191) (lf 98967321215016) (lf 1499191) (lf 1499191)) (lf 5436448843) (lf 1053968771944300706)) (node (node (lf 14966841503) (lf 3195229) (lf 14966841503) (lf 14966841503)) (node (lf 105015911211163) (lf 17047224446) (lf 105015911211163) (lf 105015911211163)) (lf 12470386349580669698066) (lf 16980484325))) (node (node (node (lf 1122439) (lf 139104060407996) (lf 1122439) (lf 1122439)) (node (lf 101716705222793) (lf 12483338298) (lf 101716705222793) (lf 101716705222793)) (lf 106115557171377) (lf 122610379350219)) (node (node (lf 5570224147) (lf 3326221) (lf 5570224147) (lf 5570224147)) (node (lf 16040452263) (lf 11274616849) (lf 16040452263) (lf 16040452263)) (lf 127007486189767) (lf 140202699579599)) (node (node (lf 102815008776339) (lf 3277117) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 102266661453876) (lf 105015642742935) (lf 105015642742935)) (lf 14832771277) (lf 1612349146650951718)) (node (node (lf 2885984291) (lf 3408231) (lf 2885984291) (lf 2885984291)) (node (lf 11658900734477227884572) (lf 128657088397396) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 121510599237781) (lf 16040943847))) (node (node (node (lf 630813) (lf 140754602934462) (lf 630813) (lf 630813)) (node (lf 102816082665643) (lf 15436128358) (lf 102816082665643) (lf 102816082665643)) (lf 5033730115) (lf 68725718556701)) (node (node (lf 99516339626131) (lf 3408153) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959857203) (lf 1785873) (lf 3959857203) (lf 3959857203)) (lf 99135164195684672269221896) (lf 12986944728738600452128)) (node (node (lf 6241624093) (lf 3342663) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 116560447045686) (lf 66524279021593) (lf 66524279021593)) (lf 100949364644900102929465414) (lf 1621361843396968520)) (node (node (lf 88253503491431971867082756) (lf 3482023) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905971869) (lf 16644784248) (lf 139100905971869) (lf 139100905971869)) (lf 12617996333166656897046) (lf 16040960209)))) (node (node (node (node (lf 548871) (lf 17181909208) (lf 548871) (lf 548871)) (node (lf 56628540137507) (lf 3441021) (lf 56628540137507) (lf 56628540137507)) (node (lf 140200686117051) (lf 139653681234026) (lf 140200686117051) (lf 140200686117051)) (lf 66526426882121)) (node (node (lf 647215) (lf 141303956119745) (lf 647215) (lf 647215)) (node (lf 12684992683) (lf 12482723847) (lf 12684992683) (lf 12684992683)) (lf 97926090784102505085681668) (lf 8265136760400524181660)) (node (node (lf 118208171532435) (lf 3424553) (lf 118208171532435) (lf 118208171532435)) (node (lf 11363446580124630417428) (lf 1572888) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 58829174300739) (lf 9445746397716005126304)) (node (node (lf 4228112407) (lf 3391829) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399019) (lf 138550948364346) (lf 34638710399019) (lf 34638710399019)) (lf 14027448521) (lf 68726792478797))) (node (node (node (lf 172037) (lf 1711436586065690684) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 1187845) (lf 1384489) (lf 1384489)) (lf 9371810785588751483038) (lf 123709622509769)) (node (node (lf 663569) (lf 3514795) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 15435874311) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 140202833862875)) (node (node (lf 84628054144109948558278664) (lf 3359031) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 34638307680295) (lf 109962437656616) (lf 34638307680295) (lf 34638307680295)) (lf 5436448837) (lf 6778560549)) (node (node (lf 53328528777241) (lf 3277151) (lf 53328528777241) (lf 53328528777241)) (node (lf 855787295844155546) (lf 123158724870216) (lf 855787295844155546) (lf 855787295844155546)) (lf 48933972369429) (lf 16980484269))) (node (node (node (lf 1122313) (lf 69826438225983) (lf 1122313) (lf 1122313)) (node (lf 828755251310133384) (lf 13422862408) (lf 828755251310133384) (lf 828755251310133384)) (lf 141300197728433) (lf 122060556427466)) (node (node (lf 10403111059) (lf 3260687) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842879504) (lf 12214255633) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 127008023109831) (lf 9371954918371161194654)) (node (node (lf 837756402579759250) (lf 3277119) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552431766) (lf 117659824472116) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906611405) (lf 131407143297191)) (node (node (lf 11208532131) (lf 3211625) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472891) (lf 14631485526) (lf 139101174472891) (lf 139101174472891)) (lf 120960776315028) (lf 17114718439))) (node (node (node (lf 1679505) (lf 17249067261) (lf 1679505) (lf 1679505)) (node (lf 102816082649251) (lf 16644087928) (lf 102816082649251) (lf 102816082649251)) (lf 5570650179) (lf 123709890977997)) (node (node (lf 810733704834072708) (lf 3162395) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3691405347) (lf 15301640209) (lf 3691405347) (lf 3691405347)) (lf 119311039013063) (lf 141302345490653)) (node (node (lf 14832345243) (lf 3162443) (lf 14832345243) (lf 14832345243)) (node (lf 101717107974313) (lf 125356540198966) (lf 101717107974313) (lf 101717107974313)) (lf 16040730831) (lf 1925227)) (node (node (lf 99517413499043) (lf 3473779) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808194401632412) (lf 126458870415456) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122610110881943) (lf 16040730801)))) (node (node (node (node (lf 1204357) (lf 140754200232120) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 3359103) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117039) (lf 66526963769429)) (node (node (lf 1695889) (lf 3187075) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 13422362631) (lf 15906250925) (lf 15906250925)) (lf 117111478853827) (lf 9298167940976408625308)) (node (node (lf 963857191810515078) (lf 3244331) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 103916265447573) (lf 1785880) (lf 103916265447573) (lf 103916265447573)) (lf 129207314784459) (lf 1925349)) (node (node (lf 10805829783) (lf 3539285) (lf 10805829783) (lf 10805829783)) (node (lf 34638576115739) (lf 14362869846) (lf 34638576115739) (lf 34638576115739)) (lf 15101206733) (lf 13429720636300764741676))) (node (node (node (lf 1220741) (lf 141304224653533) (lf 1220741) (lf 1220741)) (node (lf 89462576903014139050622984) (lf 1089560) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691421873) (lf 136904298930389)) (node (node (lf 1712273) (lf 3211529) (lf 1712273) (lf 1712273)) (node (lf 11879702699) (lf 16643981319) (lf 11879702699) (lf 11879702699)) (lf 56630687899719) (lf 123710025162911)) (node (node (lf 84628054252200188107194376) (lf 3522871) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11437260579666835947558) (lf 123156577386536) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315497029) (lf 15906676901)) (node (node (lf 123708011454623) (lf 3440993) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064504365) (lf 136352864600136) (lf 33539064504365) (lf 33539064504365)) (lf 51133264076821) (lf 1957999))) (node (node (node (lf 756683911430455428) (lf 1720444884026638398) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 58827026571307) (lf 14362386518) (lf 58827026571307) (lf 58827026571307)) (lf 7121298999747529801888) (lf 122060489179290)) (node (node (lf 46730922074131) (lf 3195157) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702697) (lf 1572881) (lf 11879702697) (lf 11879702697)) (lf 8486466157489704943750) (lf 1843297)) (node (node (lf 1946378261) (lf 3490115) (lf 1946378261) (lf 1946378261)) (node (lf 31339772813337) (lf 126455917625396) (lf 31339772813337) (lf 31339772813337)) (lf 6376005711) (lf 6913040425)) (node (node (lf 1368227) (lf 3391851) (lf 1368227) (lf 1368227)) (node (lf 139100906021037) (lf 128657222615126) (lf 139100906021037) (lf 139100906021037)) (lf 1761367) (lf 17114718383))) (node (node (node (lf 1417373) (lf 141304358969537) (lf 1417373) (lf 1417373)) (node (lf 1053937981860438178) (lf 17046741118) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1614019) (lf 139103053766869)) (node (node (lf 1237015) (lf 3178785) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 15704342545) (lf 1482805) (lf 1482805)) (lf 114912455598217) (lf 141302345490641)) (node (node (lf 12684861589) (lf 3457357) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297257) (lf 138550679928886) (lf 136901614297257) (lf 136901614297257)) (lf 14966972615) (lf 13355992209000642732074)) (node (node (lf 125905692598437) (lf 3375481) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576148527) (lf 139653010145376) (lf 34638576148527) (lf 34638576148527)) (lf 122060287959190) (lf 140753462198448)))) (node (node (node (node (lf 1335431) (lf 8389615675) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 3473791) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866551) (lf 66526426865689)) (node (node (lf 1433759) (lf 3260675) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 14362001415) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125908377182403) (lf 53332690001951)) (node (node (lf 18143619768341) (lf 3178801) (lf 18143619768341) (lf 18143619768341)) (node (lf 103366442524820) (lf 15704342552) (lf 103366442524820) (lf 103366442524820)) (lf 981897982156300482) (lf 1892547)) (node (node (lf 12819095707) (lf 3473751) (lf 12819095707) (lf 12819095707)) (node (lf 94905178124557991190806554) (lf 15436611686) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 5704933443) (lf 15906726061))) (node (node (node (lf 73735) (lf 140754468831452) (lf 73735) (lf 73735)) (node (lf 101716168335497) (lf 12080685108) (lf 101716168335497) (lf 101716168335497)) (lf 106115691389089) (lf 1117015867454570708)) (node (node (lf 3422724115) (lf 3195149) (lf 3422724115) (lf 3422724115)) (node (lf 11745452199) (lf 17046683655) (lf 11745452199) (lf 11745452199)) (lf 98531217785703672605851654) (lf 140202699612375)) (node (node (lf 120407194837147) (lf 3391803) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579116744491030) (lf 136350717116456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 13758980293) (lf 1892455)) (node (node (lf 1008911880453079184) (lf 3391845) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 68723570860061) (lf 14631469140) (lf 68723570860061) (lf 68723570860061)) (lf 12544200349672429731860) (lf 69826438324271))) (node (node (node (lf 630801) (lf 141304358756543) (lf 630801) (lf 630801)) (node (lf 58827831861283) (lf 15033475168) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933327044768) (lf 53332555767837)) (node (node (lf 46731190542357) (lf 3211543) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953460909) (lf 14227767313) (lf 12953460909) (lf 12953460909)) (lf 40136939708425) (lf 53332689952801)) (node (node (lf 4093911069) (lf 3342661) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136281) (lf 139650057355316) (lf 66524279136281) (lf 66524279136281)) (lf 7449731147) (lf 8121000009)) (node (node (lf 55528894275619) (lf 3342701) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472885) (lf 15034171488) (lf 139101174472885) (lf 139101174472885)) (lf 52232641470487) (lf 140203773452495))) (node (node (node (lf 253969) (lf 17249050873) (lf 253969) (lf 253969)) (node (lf 4094009387) (lf 196615) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 123709890928845)) (node (node (lf 47830836387863) (lf 3391779) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538661834789) (lf 16912449553) (lf 33538661834789) (lf 33538661834789)) (lf 7969930299079227113608) (lf 123709890961569)) (node (node (lf 1302559) (lf 3211601) (lf 1302559) (lf 1302559)) (node (lf 136902151184553) (lf 116560715481146) (lf 136902151184553) (lf 136902151184553)) (lf 1712209) (lf 15906726059)) (node (node (lf 8412490009117514285188) (lf 3473785) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823216705567) (lf 138553766936676) (lf 69823216705567) (lf 69823216705567)) (lf 1777753) (lf 140753327751344))))) (node (node (node (node (node (lf 286725) (lf 2039929) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 3375485) (lf 30239724216359) (lf 30239724216359)) (node (lf 106115691405495) (lf 139653412798566) (lf 106115691405495) (lf 106115691405495)) (lf 53332287348809)) (node (node (lf 647175) (lf 141304224555201) (lf 647175) (lf 647175)) (node (lf 7315365933) (lf 12080701492) (lf 7315365933) (lf 7315365933)) (lf 55530505183301) (lf 139103053717709)) (node (node (lf 84023517438318590189256710) (lf 3211559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661720085) (lf 12080021528) (lf 33538661720085) (lf 33538661720085)) (lf 1663051) (lf 9445746397716005191888)) (node (node (lf 2080595991) (lf 3277139) (lf 2080595991) (lf 2080595991)) (node (lf 1116998273120764072) (lf 126456320278586) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 114912858317001) (lf 1071986469458493610))) (node (node (node (lf 873787397950718084) (lf 68727731888189) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 1089543) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084410014100092207262) (lf 123709622509781)) (node (node (lf 139273) (lf 3416479) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 15033491552) (lf 3154468903) (lf 3154468903)) (lf 7822338331541218279556) (lf 12913153249393488019486)) (node (node (lf 48930482233367) (lf 3473717) (lf 48930482233367) (lf 48930482233367)) (node (lf 31339772796951) (lf 100066832859176) (lf 31339772796951) (lf 31339772796951)) (lf 5167996997) (lf 1876069)) (node (node (lf 8191210140627843104918) (lf 3277149) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855787295844155546) (lf 116561655005256) (lf 855787295844155546) (lf 855787295844155546)) (lf 1744981) (lf 15906676941))) (node (node (node (lf 1237127) (lf 1153060608667254972) (lf 1237127) (lf 1237127)) (node (lf 6789194545579406164104) (lf 1572869) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171361) (lf 122610379350171)) (node (node (lf 5570256915) (lf 3162383) (lf 5570256915) (lf 5570256915)) (node (lf 16040583343) (lf 11275477032) (lf 16040583343) (lf 16040583343)) (lf 127008023060679) (lf 140202699579551)) (node (node (lf 120407194820755) (lf 3162431) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465954168998) (lf 12886376500) (lf 104465954168998) (lf 104465954168998)) (lf 15906513101) (lf 16040911047)) (node (node (lf 2886000675) (lf 3424615) (lf 2886000675) (lf 2886000675)) (node (lf 106115557187765) (lf 136353669906516) (lf 106115557187765) (lf 106115557187765)) (lf 121510330671253) (lf 17114718443))) (node (node (node (lf 9887797121271134814212) (lf 1153061708313116862) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361732267) (lf 15704342533) (lf 129204361732267) (lf 129204361732267)) (lf 5570601027) (lf 12839366271999003951132)) (node (node (lf 117108525670547) (lf 3424537) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187619) (lf 1786001) (lf 3557187619) (lf 3557187619)) (lf 114912455614661) (lf 12986944728738332016672)) (node (node (lf 10805813403) (lf 3408201) (lf 10805813403) (lf 10805813403)) (node (lf 11511308765289750265880) (lf 117659958689846) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 14027448523) (lf 1621351947657871400)) (node (node (lf 88255274378863047984037892) (lf 3359091) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7084401006900703232156) (lf 16913219708) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 12617969311018801217558) (lf 16040960177)))) (node (node (node (node (lf 286739) (lf 17181909176) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 3473789) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691372719) (lf 138555109113976) (lf 106115691372719) (lf 106115691372719)) (lf 48934106505241)) (node (node (lf 9961593105864873607174) (lf 17248821441) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 12483354682) (lf 15906218155) (lf 15906218155)) (lf 97926681079912863791333380) (lf 9298167940976811344028)) (node (node (lf 118209782145171) (lf 3457321) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464594523139899412) (lf 13422362648) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1486230763086635074) (lf 9445746397715736690848)) (node (node (lf 6375596055) (lf 3424597) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399003) (lf 139650460008506) (lf 34638710399003) (lf 34638710399003)) (lf 15101206735) (lf 68726792478765))) (node (node (node (lf 303109) (lf 1711436586065559612) (lf 303109) (lf 303109)) (node (lf 2751782949) (lf 1089553) (lf 2751782949) (lf 2751782949)) (lf 9371810785588483047582) (lf 136904298930391)) (node (node (lf 1187977) (lf 3547567) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 15436144742) (lf 7449468967) (lf 7449468967)) (lf 43435608825923) (lf 123710025195679)) (node (node (lf 84628054252200188107210772) (lf 3408183) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638307680279) (lf 116559507521576) (lf 34638307680279) (lf 34638307680279)) (lf 6241787981) (lf 59930162274341)) (node (node (lf 10625473221738958618640) (lf 3318163) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 103366643761306) (lf 125357748158536) (lf 103366643761306) (lf 103366643761306)) (lf 51132995625029) (lf 139104127590605))) (node (node (node (lf 40134926082057) (lf 1720444884832075870) (lf 40134926082057) (lf 40134926082057)) (node (lf 828759099802173576) (lf 14227767301) (lf 828759099802173576) (lf 828759099802173576)) (lf 141300197728417) (lf 122060556427418)) (node (node (lf 84672462880915) (lf 3293455) (lf 84672462880915) (lf 84672462880915)) (node (lf 106114751783085) (lf 12215001142) (lf 106114751783085) (lf 106114751783085)) (lf 7896134315035445444742) (lf 9371954918371161129118)) (node (node (lf 981871590655615122) (lf 3350935) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465886920854) (lf 14631206964) (lf 104465886920854) (lf 104465886920854)) (lf 8707854109071898132676) (lf 130857387475110)) (node (node (lf 11476967587) (lf 3228009) (lf 11476967587) (lf 11476967587)) (node (lf 103916399665325) (lf 123159664394326) (lf 103916399665325) (lf 103916399665325)) (lf 118761551593620) (lf 16040911055))) (node (node (node (lf 1286277) (lf 141304359002305) (lf 1286277) (lf 1286277)) (node (lf 129205167055019) (lf 16912449541) (lf 129205167055019) (lf 129205167055019)) (lf 11880072519325024026691) (lf 139103322218715)) (node (node (lf 954848892909928580) (lf 3195163) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3691405331) (lf 15302008932) (lf 3691405331) (lf 3691405331)) (lf 114912455614601) (lf 123710025179345)) (node (node (lf 10805813397) (lf 3195211) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297269) (lf 126456051843126) (lf 136901614297269) (lf 136901614297269)) (lf 13893198023) (lf 61030211084331)) (node (node (lf 125905692565667) (lf 3506547) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298010295745849426076) (lf 128657893703776) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 119311441649815) (lf 17248919761)))) (node (node (node (node (lf 1335429) (lf 140754200232120) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 3383707) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117023) (lf 53332287332377)) (node (node (lf 1302663) (lf 3195139) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 13422878792) (lf 12684992677) (lf 12684992677)) (lf 125907571876035) (lf 1826911)) (node (node (lf 963870385950048390) (lf 3260715) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101716973625493) (lf 15033171992) (lf 101716973625493) (lf 101716973625493)) (lf 120410416439491) (lf 1876163)) (node (node (lf 12819112095) (lf 3359063) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124558541550665770) (lf 1786048) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 15101206729) (lf 15906726117))) (node (node (node (lf 1351813) (lf 141304224653501) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 11274616837) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421857) (lf 136903762026697)) (node (node (lf 1204243) (lf 3227913) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 16644104312) (lf 11879702695) (lf 11879702695)) (lf 56630687883331) (lf 140202833862863)) (node (node (lf 1269787) (lf 3178809) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835947542) (lf 125355600674856) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315628109) (lf 15369543845)) (node (node (lf 123708011454621) (lf 3490145) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064504349) (lf 138551887888456) (lf 33539064504349) (lf 33539064504349)) (lf 48933972254741) (lf 69826438324327))) (node (node (node (lf 900799099506311300) (lf 14093884496544365527102) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831877675) (lf 1785861) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933595545776) (lf 1810525)) (node (node (lf 29139004465171) (lf 3227925) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460911) (lf 1573009) (lf 12953460911) (lf 12953460911)) (lf 1646665) (lf 53332690051161)) (node (node (lf 4093878299) (lf 3178821) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136309) (lf 128654940913716) (lf 66524279136309) (lf 66524279136309)) (lf 7449747535) (lf 8121016393)) (node (node (lf 1400995) (lf 3441003) (lf 1400995) (lf 1400995)) (node (lf 139100906021021) (lf 136353804124246) (lf 139100906021021) (lf 139100906021021)) (lf 48934106587207) (lf 140203773485287))) (node (node (node (lf 1679517) (lf 17249067233) (lf 1679517) (lf 1679517)) (node (lf 1053944578930204834) (lf 1187847) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624729795) (lf 121510733455517)) (node (node (lf 30238247673875) (lf 3211553) (lf 30238247673875) (lf 30238247673875)) (node (lf 33538930286643) (lf 15704662122) (lf 33538930286643) (lf 33538930286643)) (lf 119310502109321) (lf 123710025113761)) (node (node (lf 14832345237) (lf 3490125) (lf 14832345237) (lf 14832345237)) (node (lf 106115288703145) (lf 139650191573046) (lf 106115288703145) (lf 106115288703145)) (lf 16040714439) (lf 13355938164705535279146)) (node (node (lf 125906229469349) (lf 3408249) (lf 125906229469349) (lf 125906229469349)) (node (lf 34638576148511) (lf 126459138850916) (lf 34638576148511) (lf 34638576148511)) (lf 118761685827734) (lf 130857723101360)))) (node (node (node (node (lf 1597575) (lf 8523833451) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 3506559) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866543) (lf 66526963769417)) (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 14362402902) (lf 1433647) (lf 1433647)) (lf 117111747322053) (lf 69825498701903)) (node (node (lf 31337759301653) (lf 3309873) (lf 31337759301653) (lf 31337759301653)) (node (lf 101167217803412) (lf 16643981336) (lf 101167217803412) (lf 101167217803412)) (lf 1053955576194228418) (lf 1892515)) (node (node (lf 14966579355) (lf 3490135) (lf 14966579355) (lf 14966579355)) (node (lf 105016045559979) (lf 15705047146) (lf 105016045559979) (lf 105016045559979)) (lf 5704933395) (lf 139104127639781))) (node (node (node (lf 188423) (lf 140754468831420) (lf 188423) (lf 188423)) (node (lf 101716705222821) (lf 12214255621) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744825) (lf 1117012018962530504)) (node (node (lf 5570207763) (lf 3244301) (lf 5570207763) (lf 5570207763)) (node (lf 12819226795) (lf 17046757502) (lf 12819226795) (lf 12819226795)) (lf 118210990497987) (lf 122610245099679)) (node (node (lf 102814874558611) (lf 3440955) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091751) (lf 138549740404776) (lf 105015777091751) (lf 105015777091751)) (lf 14832738507) (lf 7449927751)) (node (node (lf 1008911880453062800) (lf 3424613) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 68723570810925) (lf 123159530176596) (lf 68723570810925) (lf 68723570810925)) (lf 12544182333624451366932) (lf 69826438291535))) (node (node (node (lf 237573) (lf 140203773386943) (lf 237573) (lf 237573)) (node (lf 10994520702001000833058) (lf 15301640197) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602263833815416992) (lf 68725987057741)) (node (node (lf 46732801155093) (lf 3227927) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460905) (lf 14228267092) (lf 12953460905) (lf 12953460905)) (lf 5436416071) (lf 53332555735073)) (node (node (lf 6241394717) (lf 3162439) (lf 6241394717) (lf 6241394717)) (node (lf 31339638497305) (lf 102266795671606) (lf 31339638497305) (lf 31339638497305)) (lf 6375989319) (lf 8120999977)) (node (node (lf 29140078370853) (lf 3211631) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472877) (lf 15302606948) (lf 139101174472877) (lf 139101174472877)) (lf 47834326425623) (lf 140203773452463))) (node (node (node (lf 385041) (lf 141304224751841) (lf 385041) (lf 385041)) (node (lf 7315234859) (lf 1105944) (lf 7315234859) (lf 7315234859)) (lf 46734143692867) (lf 139103322218709)) (node (node (lf 47832447000599) (lf 3522851) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538661834773) (lf 16912621692) (lf 33538661834773) (lf 33538661834773)) (lf 936859236700815496) (lf 123709890896033)) (node (node (lf 2214846491) (lf 3244369) (lf 2214846491) (lf 2214846491)) (node (lf 864792845495992488) (lf 117660227125306) (lf 864792845495992488) (lf 864792845495992488)) (lf 53331750412365) (lf 130307900137643)) (node (node (lf 8412526040113556504708) (lf 3506553) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823216672815) (lf 139653278580836) (lf 69823216672815) (lf 69823216672815)) (lf 53332287348821) (lf 1007699))))) (node (node (node (node (node (lf 155655) (lf 206716306915384) (lf 155655) (lf 155655)) (node (lf 56628003282983) (lf 3391869) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115691405487) (lf 136355146301546) (lf 106115691405487) (lf 106115691405487)) (lf 66526963769431)) (node (node (lf 385055) (lf 17249018081) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 12214255623) (lf 11879686315) (lf 11879686315)) (lf 55531042054213) (lf 139103053717661)) (node (node (lf 84023517546408279781031942) (lf 3309863) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464596172608782372) (lf 12214255640) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 58829174317131) (lf 8302034753247350751392)) (node (node (lf 4228112411) (lf 3342675) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 128655343566906) (lf 1531963) (lf 1531963)) (lf 14027448525) (lf 1941613))) (node (node (node (lf 1089541) (lf 68726792364093) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1106053) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751548590) (lf 119311441764553)) (node (node (lf 270353) (lf 3449251) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 15301640199) (lf 4228243499) (lf 4228243499)) (lf 8412634141899923931268) (lf 123710025195735)) (node (node (lf 48932092846103) (lf 3506485) (lf 48932092846103) (lf 48932092846103)) (node (lf 34638441930775) (lf 102265856147496) (lf 34638441930775) (lf 34638441930775)) (lf 6241755211) (lf 7315693637)) (node (node (lf 1318945) (lf 3342685) (lf 1318945) (lf 1318945)) (node (lf 104466222637226) (lf 117661166649416) (lf 104466222637226) (lf 104466222637226)) (lf 51133264076883) (lf 15906676909))) (node (node (node (lf 1368199) (lf 2089087) (lf 1368199) (lf 1368199)) (node (lf 828759099802173604) (lf 1572997) (lf 828759099802173604) (lf 828759099802173604)) (lf 141300197728441) (lf 121510733373595)) (node (node (lf 10134659219) (lf 3211535) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 12080021521) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118211393151171) (lf 9371954918371161194702)) (node (node (lf 120409073901723) (lf 3211583) (lf 120409073901723) (lf 120409073901723)) (node (lf 104465954168982) (lf 109963242962996) (lf 104465954168982) (lf 104465954168982)) (lf 14832738501) (lf 16040911015)) (node (node (lf 3422904355) (lf 3457383) (lf 3422904355) (lf 3422904355)) (node (lf 106115557187757) (lf 138552693194836) (lf 106115557187757) (lf 106115557187757)) (lf 120960776315076) (lf 16040943823))) (node (node (node (lf 1286289) (lf 140203706269886) (lf 1286289) (lf 1286289)) (node (lf 102815948431523) (lf 15704563818) (lf 102815948431523) (lf 102815948431523)) (lf 5033746499) (lf 12839492374438441746460)) (node (node (lf 117110136283283) (lf 3490073) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187603) (lf 15033171985) (lf 3557187603) (lf 3557187603)) (lf 119310502125765) (lf 12986944727638820388896)) (node (node (lf 10537361557) (lf 3424585) (lf 10537361557) (lf 10537361557)) (node (lf 11511308765289616048152) (lf 14631223350) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 14027448519) (lf 1621361843396739112)) (node (node (lf 99517145063587) (lf 3391859) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401697964) (lf 17047437438) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 12617996333166656798742) (lf 17248936145)))) (node (node (node (node (lf 548899) (lf 140754200232120) (lf 548899) (lf 548899)) (node (lf 88858040197222780681601030) (lf 3506557) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691372703) (lf 139654620758136) (lf 106115691372703) (lf 106115691372703)) (lf 66526426882073)) (node (node (lf 1302673) (lf 9482770506747171569856) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 1572871) (lf 11879686309) (lf 11879686309)) (lf 97926681115943859833552900) (lf 9298167940976811278492)) (node (node (lf 118209782210711) (lf 3162411) (lf 118209782210711) (lf 118209782210711)) (node (lf 11363464596172608667668) (lf 14227767320) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 6375858207) (lf 3473749) (lf 6375858207) (lf 6375858207)) (node (lf 33539064487979) (lf 13423345736) (lf 33539064487979) (lf 33539064487979)) (lf 123709085556937) (lf 68726792429645))) (node (node (node (lf 565253) (lf 14020088513050138345532) (lf 565253) (lf 565253)) (node (lf 3825541157) (lf 1187973) (lf 3825541157) (lf 3825541157)) (lf 9371806279240076607646) (lf 136903762043081)) (node (node (lf 1319057) (lf 3383707) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 15704342535) (lf 7449600047) (lf 7449600047)) (lf 47833655337027) (lf 123710025162959)) (node (node (lf 84628054252196339615170568) (lf 3424567) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 30239992635415) (lf 117659019165736) (lf 30239992635415) (lf 30239992635415)) (lf 7315529805) (lf 1603340847750348836)) (node (node (lf 10625756950164884652048) (lf 3375457) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 104466155389082) (lf 126457259802696) (lf 104466155389082) (lf 104466155389082)) (lf 51132995624981) (lf 139104127590573))) (node (node (node (lf 79791760533807327459983364) (lf 1720444884832075838) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828759099802157192) (lf 14228168788) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115288670369) (lf 999920078253801626)) (node (node (lf 1220629) (lf 3326223) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 12482723857) (lf 11879702701) (lf 11879702701)) (lf 8486430125394151096454) (lf 9371954918370892693662)) (node (node (lf 1286173) (lf 3547567) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 123157382692916) (lf 1515577) (lf 1515577)) (lf 1695823) (lf 8121016421)) (node (node (lf 1351843) (lf 3309929) (lf 1351843) (lf 1351843)) (node (lf 103916399665309) (lf 125358687682646) (lf 103916399665309) (lf 103916399665309)) (lf 120960574849172) (lf 16040911023))) (node (node (node (lf 1417349) (lf 17249067257) (lf 1417349) (lf 1417349)) (node (lf 129205167022243) (lf 16912523388) (lf 129205167022243) (lf 129205167022243)) (lf 13356277955) (lf 123709890977949)) (node (node (lf 954862087049461892) (lf 3244315) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3959840803) (lf 15435874321) (lf 3959840803) (lf 3959840803)) (lf 119310502125705) (lf 141302345490649)) (node (node (lf 12684894365) (lf 3244363) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719529) (lf 128655075131446) (lf 106115288719529) (lf 106115288719529)) (lf 14966972619) (lf 59930564976683)) (node (node (lf 125906229436579) (lf 3539315) (lf 125906229436579) (lf 125906229436579)) (node (lf 9298023808193998979228) (lf 136354475212896) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 122609976533143) (lf 15906513073)))) (node (node (node (node (lf 1597573) (lf 8523849851) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 3408255) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309487) (lf 66526426865737)) (node (node (lf 1433735) (lf 3219847) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 14227767303) (lf 15906218149) (lf 15906218149)) (lf 117111747289283) (lf 53332690001999)) (node (node (lf 963870386419851398) (lf 3309867) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 103915996881045) (lf 15301640216) (lf 103915996881045) (lf 103915996881045)) (lf 129207314800843) (lf 1876131)) (node (node (lf 14966595743) (lf 3408215) (lf 14966595743) (lf 14966595743)) (node (lf 94905178124558541550665754) (lf 15033958496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8265082710607389065360) (lf 16980484331))) (node (node (node (lf 1613957) (lf 141304224522429) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 11275378728) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744829) (lf 136904298930377)) (node (node (lf 1543675923) (lf 3326217) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 16912449543) (lf 12819243183) (lf 12819243183)) (lf 56630687948871) (lf 140202833862815)) (node (node (lf 10404224882845128286226) (lf 3309881) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437233557518980268054) (lf 126455112319016) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 100344827939109294114947140) (lf 130307497435301)) (node (node (lf 864779649745649808) (lf 3514795) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 68723570860085) (lf 139651399532616) (lf 68723570860085) (lf 68723570860085)) (lf 51132995510293) (lf 61030076833839))) (node (node (node (lf 237585) (lf 141304358887647) (lf 237585) (lf 237585)) (node (lf 58827026554915) (lf 1785989) (lf 58827026554915) (lf 58827026554915)) (lf 9445602264933595545760) (lf 53332555767885)) (node (node (lf 46732801122323) (lf 3277077) (lf 46732801122323) (lf 46732801122323)) (node (lf 106114751766697) (lf 13422362641) (lf 106114751766697) (lf 106114751766697)) (lf 44535120453701) (lf 53332690051153)) (node (node (lf 6241361947) (lf 3195205) (lf 6241361947) (lf 6241361947)) (node (lf 31339772715033) (lf 136351522422836) (lf 31339772715033) (lf 31339772715033)) (lf 5302214727) (lf 8121016361)) (node (node (lf 1351717) (lf 3457387) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 138552827412566) (lf 106115557138605) (lf 106115557138605)) (lf 52232775720983) (lf 140203773485263))) (node (node (node (lf 1679533) (lf 17249067201) (lf 1679533) (lf 1679533)) (node (lf 1417261) (lf 1105937) (lf 1417261) (lf 1417261)) (lf 1630403) (lf 139103053766861)) (node (node (lf 47830433718291) (lf 3244321) (lf 47830433718291) (lf 47830433718291)) (node (lf 31339638579237) (lf 16643981329) (lf 31339638579237) (lf 31339638579237)) (lf 119311039013001) (lf 141302345490593)) (node (node (lf 14832607389) (lf 3457359) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184565) (lf 12886425658) (lf 136902151184565) (lf 136902151184565)) (lf 16040845519) (lf 13355992207901063725098)) (node (node (lf 125906229502117) (lf 3424633) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216705591) (lf 128658162139236) (lf 69823216705591) (lf 69823216705591)) (lf 999917878962077846) (lf 1153052362329948336)))) (node (node (node (node (lf 1335443) (lf 8523833403) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 3539327) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866527) (lf 53332287234073)) (node (node (lf 1695919) (lf 3293443) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 1785863) (lf 3288719399) (lf 3288719399)) (lf 125907840344261) (lf 69825498701855)) (node (node (lf 48929945346069) (lf 3375413) (lf 48929945346069) (lf 48929945346069)) (node (lf 103366241058964) (lf 16912449560) (lf 103366241058964) (lf 103366241058964)) (lf 1053962173263995074) (lf 1925315)) (node (node (lf 12819095703) (lf 3539287) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559963) (lf 16644571256) (lf 105016045559963) (lf 105016045559963)) (lf 5839151171) (lf 139104127639757))) (node (node (node (lf 319495) (lf 140754468700348) (lf 319495) (lf 319495)) (node (lf 97318121808009) (lf 12214902838) (lf 97318121808009) (lf 97318121808009)) (lf 106115691323553) (lf 1117015867454570696)) (node (node (lf 1812127763) (lf 3260685) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 196625) (lf 16040452267) (lf 16040452267)) (lf 127007083520195) (lf 140202699612367)) (node (node (lf 120407060603027) (lf 3522875) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 139649252048936) (lf 105015777091735) (lf 105015777091735)) (lf 15906480331) (lf 7449927719)) (node (node (lf 1335331) (lf 3457381) (lf 1335331) (lf 1335331)) (node (lf 68723570810909) (lf 125358553464916) (lf 68723570810909) (lf 68723570810909)) (lf 12544200349672429617172) (lf 69826438291503))) (node (node (node (lf 368645) (lf 140754603065566) (lf 368645) (lf 368645)) (node (lf 10994736874783114616866) (lf 15301910628) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1597507) (lf 68725987057693)) (node (node (lf 46732801187861) (lf 3277079) (lf 46732801187861) (lf 46732801187861)) (node (lf 7084346957107568115856) (lf 14362001425) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 5973286983) (lf 12986944728738600517712)) (node (node (lf 4093878293) (lf 3211591) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119913) (lf 12886392886) (lf 66524279119913) (lf 66524279119913)) (lf 7449731143) (lf 6778593321)) (node (node (lf 55528894308389) (lf 3285391) (lf 55528894308389) (lf 55528894308389)) (node (lf 139101174472861) (lf 15436824678) (lf 139101174472861) (lf 139101174472861)) (lf 52232641372183) (lf 9372022478413690945710))) (node (node (node (lf 647185) (lf 141304224751809) (lf 647185) (lf 647185)) (node (lf 7315267629) (lf 11274616839) (lf 7315267629) (lf 7315267629)) (lf 46734412128323) (lf 123709890928797)) (node (node (lf 47832446984211) (lf 3195173) (lf 47832446984211) (lf 47832446984211)) (node (lf 29140480991253) (lf 17046683665) (lf 29140480991253) (lf 29140480991253)) (lf 972888033719779464) (lf 141302345441489)) (node (node (lf 2214846487) (lf 3342673) (lf 2214846487) (lf 2214846487)) (node (lf 1116998273120780468) (lf 14631256122) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 53331750412361) (lf 16040943819)) (node (node (lf 1368103) (lf 3539321) (lf 1368103) (lf 1368103)) (node (lf 69823216672799) (lf 128658296356966) (lf 69823216672799) (lf 69823216672799)) (lf 48934106603593) (lf 1007667))))) (node (node (node (node (node (lf 286727) (lf 141303956054201) (lf 286727) (lf 286727)) (node (lf 56628540153895) (lf 3416479) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115691405471) (lf 138554169589866) (lf 106115691405471) (lf 106115691405471)) (lf 53332287348761)) (node (node (lf 647199) (lf 17249018049) (lf 647199) (lf 647199)) (node (lf 11611234469) (lf 12214919222) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 9298167940976811344076)) (node (node (lf 100615985488019) (lf 3408169) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608782356) (lf 12482723864) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 58829040083011) (lf 9445746397716005191840)) (node (node (lf 6375596059) (lf 3375445) (lf 6375596059) (lf 6375596059)) (node (lf 34638710399027) (lf 136351925076026) (lf 34638710399027) (lf 34638710399027)) (lf 123709085573321) (lf 68726792478821))) (node (node (node (lf 73733) (lf 1711436586065690716) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 139269) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751548574) (lf 136903762043093)) (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (node (lf 7449468971) (lf 15301927012) (lf 7449468971) (lf 7449468971)) (lf 8412670172895966150788) (lf 123710025195727)) (node (node (lf 31338296188949) (lf 3522869) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339772698647) (lf 12886278184) (lf 31339772698647) (lf 31339772698647)) (lf 7315497035) (lf 7315693605)) (node (node (lf 53328528793625) (lf 3162463) (lf 53328528793625) (lf 53328528793625)) (node (lf 104466222637210) (lf 14631370824) (lf 104466222637210) (lf 104466222637210)) (lf 48933972369477) (lf 16980484301))) (node (node (node (lf 1630343) (lf 69827243663423) (lf 1630343) (lf 1630343)) (node (lf 792726454291169416) (lf 13422362629) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115557105825) (lf 122610245001371)) (node (node (lf 10403094675) (lf 3244303) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 12080783412) (lf 1450033) (lf 1450033)) (lf 127008023044291) (lf 8265145767599913156766)) (node (node (lf 120409073868947) (lf 3244351) (lf 120409073868947) (lf 120409073868947)) (node (lf 101167352037526) (lf 116560312827956) (lf 101167352037526) (lf 101167352037526)) (lf 15906480325) (lf 15503777959)) (node (node (lf 10699336765825203077155) (lf 3178857) (lf 10699336765825203077155) (lf 10699336765825203077155)) (node (lf 106115557187741) (lf 139652204838996) (lf 106115557187741) (lf 106115557187741)) (lf 990910679573102740) (lf 16040943791))) (node (node (node (lf 1417361) (lf 141304359002361) (lf 1417361) (lf 1417361)) (node (lf 129205167038635) (lf 16643981317) (lf 129205167038635) (lf 129205167038635)) (lf 5570617411) (lf 123709890978005)) (node (node (lf 117110136348821) (lf 3522841) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 15033573472) (lf 3959873587) (lf 3959873587)) (lf 110514274869385) (lf 123710025212121)) (node (node (lf 12684861595) (lf 3457353) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719541) (lf 123157516910646) (lf 106115288719541) (lf 106115288719541)) (lf 14966989007) (lf 1621361843262521384)) (node (node (lf 125905424130211) (lf 3424627) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401697948) (lf 125359358771296) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 122610110881991) (lf 17248936113)))) (node (node (node (node (lf 9518817198302440767492) (lf 16711876792) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 3539325) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200686117047) (lf 139654889193596) (lf 140200686117047) (lf 140200686117047)) (lf 53332287332425)) (node (node (lf 1433745) (lf 3162371) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 1572999) (lf 12685025453) (lf 12685025453)) (lf 112713432342723) (lf 9298154428528259072156)) (node (node (lf 819742003734659206) (lf 3195179) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916265447589) (lf 14362001432) (lf 103916265447589) (lf 103916265447589)) (lf 120410282221763) (lf 1892581)) (node (node (lf 10805829787) (lf 3490133) (lf 10805829787) (lf 10805829787)) (node (lf 34638576115755) (lf 14228652116) (lf 34638576115755) (lf 34638576115755)) (lf 14027432137) (lf 68726792429613))) (node (node (node (lf 1122437) (lf 1711436585126035516) (lf 1122437) (lf 1122437)) (node (lf 2751766537) (lf 196613) (lf 2751766537) (lf 2751766537)) (lf 106115691421881) (lf 123709622493385)) (node (node (lf 1450129) (lf 3178761) (lf 1450129) (lf 1450129)) (node (lf 91277957943850287122169894) (lf 15704580202) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 47834058006599) (lf 140202833862871)) (node (node (lf 84628054252200188107210760) (lf 3506487) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638307581975) (lf 14631108648) (lf 34638307581975) (lf 34638307581975)) (lf 6241755205) (lf 15906676933)) (node (node (lf 106113677910173) (lf 3408225) (lf 106113677910173) (lf 106113677910173)) (node (lf 1548349) (lf 128656283091016) (lf 1548349) (lf 1548349)) (lf 46734814781461) (lf 9298226494919463764140))) (node (node (node (lf 79791760605864921497911300) (lf 1720444884831944766) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 14362001413) (lf 1400875) (lf 1400875)) (lf 141300197695665) (lf 120960977551514)) (node (node (lf 29138736029715) (lf 3178773) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751783081) (lf 12483436602) (lf 106114751783081) (lf 106114751783081)) (lf 8486466154191170060422) (lf 9371950412022486253726)) (node (node (lf 2214830107) (lf 3424579) (lf 2214830107) (lf 2214830107)) (node (lf 31339772813353) (lf 125356405981236) (lf 31339772813353) (lf 31339772813353)) (lf 5436465223) (lf 6913040457)) (node (node (lf 11476983971) (lf 3359083) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021045) (lf 126458199326806) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573102740) (lf 17114718415))) (node (node (node (lf 1679493) (lf 141304358969569) (lf 1679493) (lf 1679493)) (node (lf 837765199746654370) (lf 17046683653) (lf 837765199746654370) (lf 837765199746654370)) (lf 13624713411) (lf 121510733455565)) (node (node (lf 954862087519248516) (lf 3277083) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3959840787) (lf 15436226662) (lf 3959840787) (lf 3959840787)) (lf 119311039013061) (lf 123710025179297)) (node (node (lf 14832378013) (lf 3342667) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184567) (lf 136351656640566) (lf 136902151184567) (lf 136902151184567)) (lf 16040714443) (lf 13355992209000642732106)) (node (node (lf 99517413531813) (lf 3252619) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564735) (lf 138553498501216) (lf 1564735) (lf 1564735)) (lf 122060287959238) (lf 140753462198480)))) (node (node (node (node (lf 1204359) (lf 8389615723) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 3441023) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 48933972287513)) (node (node (lf 1695879) (lf 3227907) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 14228185172) (lf 15906349229) (lf 15906349229)) (lf 125907840311491) (lf 69825498701911)) (node (node (lf 7896026205551422750854) (lf 3359023) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103366442524836) (lf 15435874328) (lf 103366442524836) (lf 103366442524836)) (lf 129207314768067) (lf 1925351)) (node (node (lf 10671579287) (lf 3424599) (lf 10671579287) (lf 10671579287)) (node (lf 94905178115550791936065562) (lf 15302393956) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 5839167571) (lf 15906726093))) (node (node (node (lf 1105927) (lf 139104127525053) (lf 1105927) (lf 1105927)) (node (lf 101716705222823) (lf 12080021509) (lf 101716705222823) (lf 101716705222823)) (lf 106115691389105) (lf 1008925627905638600)) (node (node (lf 1812111379) (lf 3178765) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 16912539772) (lf 16040468655) (lf 16040468655)) (lf 98530627489893313900199942) (lf 122610245099727)) (node (node (lf 1270031589472165906) (lf 3359035) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11437260579666835849238) (lf 128654135607336) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432139) (lf 129757741613220)) (node (node (lf 1008894837821505680) (lf 3375461) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 68723570860077) (lf 117661971955796) (lf 68723570860077) (lf 68723570860077)) (lf 12544200349672429731908) (lf 69826438324303))) (node (node (node (lf 368657) (lf 141304358887615) (lf 368657) (lf 368657)) (node (lf 58827831894059) (lf 15033171973) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595480224) (lf 68725987057749)) (node (node (lf 29139004497941) (lf 3162391) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686313) (lf 13422960712) (lf 11879686313) (lf 11879686313)) (lf 4899528773) (lf 53332690051105)) (node (node (lf 2214830101) (lf 3227973) (lf 2214830101) (lf 2214830101)) (node (lf 66524279136297) (lf 138550545711156) (lf 66524279136297) (lf 66524279136297)) (lf 6375989323) (lf 6912811049)) (node (node (lf 29139809902627) (lf 3309933) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138589) (lf 139652339056726) (lf 106115557138589) (lf 106115557138589)) (lf 52232641470535) (lf 140203773485231))) (node (node (node (lf 918828892453732484) (lf 141304358772929) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3020251173) (lf 1187975) (lf 3020251173) (lf 3020251173)) (lf 1663171) (lf 139103053766813)) (node (node (lf 30238650343447) (lf 3277089) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339638579221) (lf 16644186232) (lf 31339638579221) (lf 31339638579221)) (lf 972891882211819716) (lf 123709890961617)) (node (node (lf 8117414157133615939732) (lf 3178833) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614280873) (lf 109963645616186) (lf 136901614280873) (lf 136901614280873)) (lf 8781650092566125297862) (lf 13355992209000575352874)) (node (node (lf 6641602578041397330052) (lf 3449251) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216705583) (lf 136354743648356) (lf 69823216705583) (lf 69823216705583)) (lf 122060220711062) (lf 140753461969072)))) (node (node (node (node (lf 1597587) (lf 8255266875) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 57349) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833775) (lf 66526963769369)) (node (node (lf 927837191354318982) (lf 3326211) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228259887) (lf 1785991) (lf 4228259887) (lf 4228259887)) (lf 125908377215173) (lf 69825364418639)) (node (node (lf 18143619768329) (lf 3391797) (lf 18143619768329) (lf 18143619768329)) (node (lf 846777897163456660) (lf 17046683672) (lf 846777897163456660) (lf 846777897163456660)) (lf 1679437) (lf 1925283)) (node (node (lf 14966579351) (lf 3178845) (lf 14966579351) (lf 14966579351)) (node (lf 103916399583387) (lf 16913006716) (lf 103916399583387) (lf 103916399583387)) (lf 5839151123) (lf 139104127639725))) (node (node (node (lf 581639) (lf 1153060608667254972) (lf 581639) (lf 581639)) (node (lf 101716168319113) (lf 12482723845) (lf 101716168319113) (lf 101716168319113)) (lf 141300197744817) (lf 1117015867454554312)) (node (node (lf 3422740499) (lf 3293453) (lf 3422740499) (lf 3422740499)) (node (lf 12819226791) (lf 1187864) (lf 12819226791) (lf 12819226791)) (lf 118211393167559) (lf 140202699612319)) (node (node (lf 120409073885339) (lf 3178813) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107859607) (lf 100067638165556) (lf 101717107859607) (lf 101717107859607)) (lf 14027432133) (lf 61029808136231)) (node (node (lf 2617548835) (lf 3359079) (lf 2617548835) (lf 2617548835)) (node (lf 11658617006051033448476) (lf 126458065109076) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 121510599237829) (lf 13503516619794991923246))) (node (node (node (lf 368669) (lf 140754603065534) (lf 368669) (lf 368669)) (node (lf 96218878664867) (lf 15435874309) (lf 96218878664867) (lf 96218878664867)) (lf 4765294659) (lf 68725718556749)) (node (node (lf 83418980732527781374738436) (lf 3375385) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3691421747) (lf 14362484822) (lf 3691421747) (lf 3691421747)) (lf 44535120437257) (lf 12986944728738600517664)) (node (node (lf 6241361941) (lf 3227975) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119897) (lf 109963377180726) (lf 66524279119897) (lf 66524279119897)) (lf 7449862223) (lf 8120770601)) (node (node (lf 55528894341157) (lf 3309935) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971885) (lf 15705260138) (lf 139100905971885) (lf 139100905971885)) (lf 12617996333166656897094) (lf 17248936173))) (node (node (node (lf 253959) (lf 17249050849) (lf 253959) (lf 253959)) (node (lf 4094009381) (lf 11275395112) (lf 4094009381) (lf 4094009381)) (lf 55531042021443) (lf 139103322218701)) (node (node (lf 47832447049751) (lf 3227941) (lf 47832447049751) (lf 47832447049751)) (node (lf 33538930286629) (lf 17046839422) (lf 33538930286629) (lf 33538930286629)) (lf 972891882211819656) (lf 123709622460577)) (node (node (lf 4228128799) (lf 3162451) (lf 4228128799) (lf 4228128799)) (node (lf 1116994424628740264) (lf 123157785346106) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 53331750395977) (lf 131407411765419)) (node (node (lf 30239321546787) (lf 3187075) (lf 30239321546787) (lf 30239321546787)) (node (lf 11732412989545260630046) (lf 136354877866086) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 66526426882133) (lf 679987))))))
set_option maxRecDepth 524288 in
private def p2458062 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x4840c180f103fa326c68680fb14760e2c6608d2319aa299a691c7fd147628cc0fe8d22871728ec51981fd00b6000c0008a1f07de0aa41068903112a23ac09a839107160d241b88a67005633fc51b8d259a0e0c12660c0f11936343407d8a3b146607f46608a671a230dc41a34cc181e2060c09081231936343407d8a3b146634940fe805b144e000450f8cff069628dc1708a3f026a330420c88eb0a9a29bc44a88c5100a022c4f882ab1a21349609081231936343407d8a3b146607f40788d23805600a467f8d0a9a4321f44054d1f8cce192a68cc7bd011522ae45589269a1b060c02d8001143e32ac5278c9b1466048c09080f1065a343468c8a669a3b0de468dc2db049534665218d1786f2327a68ac6c30fa2027a689ca4b0b7634144c44d0d946607f45148a211a1a297c3878a5b0eb2291c261874b0f961f342fb809f0d76294a688c8ad14222132687c7a10ff134360fe802b00521d3452d8a4305b6338c685ca371a130c24683c91f1a0b228c681c9f3100934061ed807699ff0da41a34cfd9152263a67dccd9101533e62dd8cf7937a27844c64cd990e221f466c4cf58b7633ce1848cf1931e33be4da892499db281c4c44ceb86ee203a674cc5d1245339e40e8a6e99cb17c43528a5299c70dcc0f9824499c3213466fc9f119bb284c5084cdb83e60c5a66bc6b90bed326e0788c9b01f628ec64e8cd714cd3366537881514d5335e0fe8cd5868e0dbc5214cd38c622022668ca11199f22b44f888049937060c02d8001143e293c64d8caa999b21f4665c36f1015326e64e8a6701e2081c64d8a5e999332cc4054c9d8eaa327452f4cc7997e28da662c393198722b449b4cc1869628a45108417082a027a65fc2e1197b00ac014830899770dbc4064cb9948e32de2618c98996b127c2804ca9811632a44624cb386ea0c2451b4cb1912223a409b4caf8f3620ea656c633101132ae08288d9195322544758136994f265c652c9f7142d326e6458a470eba326a651ca37148632861ba8c9f910e202a64ec75b19371c3c52d495f93de257a64cc6250be5325e3e487f6992b21dc31486af0e1531a6634891e99270f6422d4c9186d60d1a647c62b191b22144044c8b898618b42f9491391de27744894c8985c20ed418249bf942626fa643c54500ed31ee29d8c7a990b189c2f84c8388c2148c285848b190325a44ff895298df15cc6374c7f8fb615cc04f4c7d8f96027a63cc7870edd31d650989ce98df0b0c04f4c3190da217242bc71b00451dee3bd8beb102e2fbc40d8bf118de30c463c885718de1dec5f5881b17e2205c5f78bd915ce2a8c52c83d307a201dc63e864d0a1a31d44324c7d8ef62fac63c885710362fc41ce886498f31dec5f5881717de206c5f88ae717b2215c5518c570836312a42bc77b17d6206c5f88aa315ce2f6442b87d118ad215e637877b17d6206c5f8881717de2f645738aa318f2215c63a856f0c9a0e7441e4c7b8a7a20e263cc77b17d6206c5f8881718e62fba63bc261075131d620e841b013d31ce434886098df1dec5f5881717de2f6433a8ae714b219dc03b83d110362fc463783a5051631c6434883a98df1dec5f58bd915ce206c5f88aa3083a106c04f8c57102e2fbc40d8bf118db21a4635c7cf10b931a650389f281fb03fc07e8c5e98cb2c4c06d8b4c938b27844e24c5f8412082c612cc25001d3136434885c8eff03342dc477b8efe1dec5f84c4b90d2217a624c41d0d8621923bfcc5f17de3124626826b04da099c5738aa314b2312c5ec85170a2a1444011809f00ee051c33b8c628ef72b9c6268c4904ce296462f8bef0ef60f4c03b853b10d21dfa3bdcc5f17de3134624877b108231346248c5f18ca2fba62fcc49189a09ac136826715ce2a8c52c881517e22f6428b85150a22008c04f807718be051c20e8c6782ea0e9a632c26715ce296429d80770cee2f62631c3a718c306843254c5f98923134135826d15ce2a8c52c881517e22f6428b8c57004620fe0a3864a8eff3134624877f0ef609ac62f8bef107e0e6c625885f17e1317e5738aa3102a2fc45ec8c5710b9317645389bc98b703ec1994c59840e0cc2629c5e10b72313e629899298933124627865117b1313e626826b04ce2f645738aa314b2193c62b8bf1102a2fbc627867700ed315e35f86bd013d3156451891f060d314e4568986987b003c0ef8c3c989f19d43274c4d95ce296462483ab189a313c5f8881517de2f641e983d10c9e314633a8076989f313462483ad15ce2a8c20e841b013e2f6435e8650989b31241d583ad15ce2a8c6258bf1083a106c04f851517b1312e40a8bef07a6312a624cc4914b22a8c6204c4b95ce296440a8bef17b20f4428880769893051c5ec4c478fae1f5404f4c45918a310e03188951171223e447800e98831c7438f8022987f003c61ec063111e27fc45b4c3b93e230e65098928986f219c42e4c339866230a61ac7a900ed30ce4ff8976986321a441e479d8f3e1e7403b4c2f8a2a30b635e864898570f0c1d34c2987ea2132613c4c30bdd3096045889314022312611c8c5011530864138c1f914a282260ec49f1751306e60d8bcb0c362e9260dc6050c122ea260ccb5d182f0d4c5a14c15979a18145f34c13982630545db86051775305630885ff1795304e5e18bd30bf62fb2608c031018e05940a4808d00ed) (ReplayFast.packedGroup 6 0x9c098830d1b0f04944704d1590be34544304811857e027a193c98f105622a4506413586d62032091ca4f00ba060c0788029004e28ec5218123064a0cac193881114ce04d46d74d5991ca22a44fd88048aa71a6c37183a38aa6212a09ac3ef0266016c5138001143e186430f86211b1e292c52b8a4714de0fec1fa8a3f026a23ac44a88c5011615342fc8a29144200ac0148c990be2130c25d86930d62297c04f87bb1ab2288401283c3074609a401180e5019520465218029004e364c09888e11146247c664432d86ea2032193c029004e221c5338da31b5d0496503891e824701740788029004e367c0928327065a204409888e111ca228c454891f13f63324091490787b2241a664c02b0052332268cc6a50be132ce015802919662032408cd950bf2204453386190c3e18845258a57148e07f45148a21193217c42b884c30d261ac452f809f040e28cc167884f142222b448e802b00520c243a68a3719c6296a408c5f91a32292c30b8a471916204452f83791b2134660158029190a1a4c40683751b0e28da092cd9f00ba04cc07881251a320d341ac880b14cd361650389b89a3300a4013813111be22b4494833105be0b9c51b8a3f1b0a34c453741259b3e060c07885f9024a20245338621148e34646c78a6e9b3f01740c180f10052009c6d383271b3e04c446f88e5115a22a450889fb1b42295c6d28a6f10e2048a6d2c05b144e000450f884f109a1a6c1558ca89b4322240914d9f9b3e292c6d08a470bf2369464c84c314be081c5198dab86f2203a6d3c05d01e200a40138da71b5629bc4388db194ce0d646d7c805026227ec6d6c9b511c936ae6c28359110e299a6d4c62719d536160168029004e04c446f88e111ca22b445188a9125228444c489fb1b09369e0c180f1024a369c53788711b1e299a6d3cda1148e34662fc8d189b3f18643098d9e9b4b299c6d1c61f1b07222c52b4ca5994a213268cc05b000217c42f986930952130c4278a5f142e229449689c306620b9c68c8d830269368630e86211b3f295c4448a669a33289c50f8d190e8136566ca8a6e9b3b130c2fa4d9b8f661d026ccc49b0b89365e45289f491d327fc4744d958bf2363c4048a669b2717e44044d91840e28ca6c7c6190c3e292c6948a569b1b06842154d8b909e157c4264d85909e0cc440286930ffe299c2dd8c851495360e4628cb1940223aa1c5c8610d72294a091c80514cd01760c1813301e20484091838b00ba03ec51d8a431962315e62b840f080629bc6c0c81d147d315e5148a211b0629ac40c881514a628fc53783ad1b0221841a582b918ad360e5148a211abe28fc40e881f14de298c529886b10be21843eb8c569aef016c00081369963290c51d81a51962295c6bb83ef081e29bc6c28d829b1318cc4074d87861235e66bc891c9b0b1a5c6be4d77948628ec6bb8d8394ce35fe1b78c9e9aef290c51d802b0052009c40289f313f2228c453891f121635dc6958a37061a0ebc22a845706da0b1c6ba4d779476290c6bb81331afe28fc6c0c345088a0e9a6bfca6b100a27cc451891f005632246958a369aef04cc4408d77146e35fc1708d5f147d35fe01580291a1132c602d8a2700021b440d68cb111e135f64028cdf109d35ee2ef855d109535e64568a11109d35de1ec836708a935d61188a329ae70f3c1d34d718c62203a6b7c02d005235a26b6c36b101535ae3598c6c9ad3165c2dd4d6786d60d126b2c8a71215358e400891d1426278a6b0c6b70a2a1942623ca29144210242088413147e027c40c881f0d8229ac531886b188e21726afc3c9074d353e40a8a6b14a619ac352864a994712542e2490794520094435883d10761a0c34283918f5a01da02ecca3149e060c02d8001143e0e446558a4307de0e2c0908183026603c402e805b144e00ac014802700020cac6a78a6f07ea0fec51f8135185623a451b88910612246448f88a3120e221c6ae8a33059208c26aec3791015356e32b85bc9ab328dc184891d1aa322b4508884a9a9f06946a7439199460fbc52781230242060c078805b005600a40008a1f14ce290c6a88a3b020a34ac46c8a37112a23ac09a83911a1135460788d509aaf0b6c22b4d558f92217a6a8c32b14ce00ac0148d511a15354e34188389aa3290c1f781331aa229bc1fa8c2b147d35461f781a50266353e5298a2914421ae432586510bee068c43284730a7615ac623851a9a9b27cc6a5ca07140935264518a051055351e3158d459112202266accdd1239328e66a8a67071604840c1805b0002287c6518caa9a87189c4074d418c4e203269fca4306de103c1a24d198f76346269ac8711015328e69a8ca29a7b21c469dc375101534e631688089a6f221c5214d35805600a416f8309066234ce61c891c9a6310246154d2f90de202266aca4f0716048c090818301e2016c0008a1f19aa32aa696c6930be134ae1b383449a53188c35785f099ab335464ecc9d1465349e35d85f69a27289c50f880513e222b4508884f109a157c68c4cd5805a00a466a87ff05be0b9c51b8a3f1a46297c52183730786344c5108025062e0c640f981e501ca296c01184c70eb232645234d2394860dcc1e18d0d8e9a336c52d4cd58662333e667892899830b6c22d4c9b9452288464d86c10d86027a64dca29144217dc2648749013e104c431438b8246)) (q (ReplayFast.packedGroup 6 0x23244ee894880b7000407d8a3b12c6299c07c8cab01e2290c02d8a6f100a0b1e2078d2b146e00ac014802713e627e44fd88a3114e22a448f890b11ca0c3409883af034a0d141a5836d03fa28cc11882c710ea115a02dca430052009c40289f313f6228c454891f11ca04c402d8a37197e28fc6db836d1939016e40289f9114e242c4f888ad1422290c02d8a270056009c50f8d2b06ce0fbc1a3884f109a369c0fe869f035a23c444888c30716022c52f82a1043635d236cc593196900064b18a6701e2293c00086d9069a0d7c1ac8a371476290c6db8d2b147e311c67346d9800203c4655896314ce201452187fd0ff600b40158029004e27cc4fd88a31152247c4c488e5061216ec0988a3714961b64537890710ea326a483c7550e9a28cc52d837303e6360c51f8819120e29aa36cca21004a207440d8a3f14a6298c62086a381ca051c065400181e232ac4b18a67149e000436c8a3b14860d7c682802d005600a448f8989197e0c2451f87ff1b6e16ec1b68a4b0d4628ca36cc96314ce0d7c655805d805600a416f8d088003258c533805d1476290c0788a371a5628a4510840d0816027c1b3834700020d84519821b14be374421a8d0c8003258c533805d1476290c0788a37149e34ac2078a6f07de32ac02d8a270052009c0008a1f100a27c44f989f913f622b445188a7115228444c4896711ca213c098818b0db204140d688d713fe23c2351c7550ebe32e21d1c55107450e2e68983ef068a0da46bb405d81e232ac4b18a67146e34dc521835900ba00a401386a314de0e2c53583d9107a194c6ac8131126e00b4014880513e6228c4c48c9b198d24de1ec8d8087170d645278029004e356409881a50716295c4028d2914961abc0168029004e27cc4fc88a3114e26244b38da119c90e2e013802906b2293c5218d59026220144f889f3115a228c49b89891ab6292c64d8d2307de0e2a64dca4f034a28a4510802514be32dc523875f00a628cc1b982db08b2092c2088c9a9a4706943aa8d231466269c1d783c3072a28fa351ca371a6e1a8a660c4c309fd269e1b98cc08d47009c014896314ce0d646558a4f01e203dc5218d590262069402d8a27100a27c44f989f9115a228c4538a111312242c4b38db3109a213c2af86d9035a23c444889a70d4536ce015802707de0cbc1fa8a3f0786115c22a82c706e635d26c0c7551b0228ca6d0c6290b7a291c32985f70e1212a42bc84e09a6f34dc5274cb99972297a69bca431a6e21d45374d5b805a00a46ad4d8387860c5a691c75514660b9c6918a3e9a6f34dc51b4d8186e6343269bca431b06009c014896314ce0d64655880513f622a44728131034a27e4453896713e6228c4c489f1115a284407886d9109e0fbc1fa8a3f07863274466c37305b6114236cc02d0052009c34986d90dae16f452585f10bee18942548da09143022c45088cc9353232444d89a90d4533ee1f78da699b30ed41ca4cc98b2e33d24b1cdc112c5331e2de8a4a92c732ac0788a4f12c633ec6638a570c563392663ccd90ffa1fec016802b005234dc3138a4b0b76263c4548925061228dc5218375198e33246238a3b14de36dc6c04d379012336666c8a4292c736ec5278cab00ba03c469b8ddb0c56189c52b8a4b12c60fbc5218cc79b66263c4548925199228ec1b78db71ace331c51f4db3945200b40158029004a16f4329865714d620f441c83af07b20f741ed8785146e01dc18687ab1246296c45389bd0e5934fe3ff85ba92c7189c525862b14ae258c5378a43005a00a46ee85bd131e22a44928cc91a7e28ea664c80b19920dd416f8a3692c718ac52b8627149618b45238a43005a00a40138db31bba16f44c38989115a228c5088963109e1a4c36c8dd509c1377601580290ca6195c535883d075e0f641e48a37147e0c341708921072a229449d4db3805a00a4013813111c2228c4c485bd0ca6195c535883d075e0f646d94ddb9a6e20226ecc46d0999375e16f83089bab12a42fb4d4f86d6203a655ccab1a9d37261e788409b87051c1d64db18f4601da6d7c84b0f621fda6c7c3d91079353e6a78a67149e03c430f85f919ca295a6bbc7551465353e52185f91967221c4044c5786de203a484c7bb109523ae4fb8908912b0dc440741239b7e20aa02ec0f10266048c02e80fb1476315c521405d830635dc475889511b2017401480270002287c0828d4f1b62353c0918a4f00ba32cc67dc34d19f6290a659c7fd0ff600b4014802702622384451891f131216ec5258627148633646594d4f949e048c09980f11b5e299c30f8d8f14ae353c5374daf8246290c66c8d9282470174078812301f628ec6558dc314ce290c6e48daf069a0d841af8a33146e28a45108d2b19fe102c206821b013e374452f4dd38f4e1fe26e8ca29004a1d4c3a68d0d148e296c1ea83d70862162403b8dcf8f461fe26e6c1b31b971e9c61a4dc99b5e0d341b0835f1466371451b4dc7881e34aa6e2cd2b19fe10d410d8d0d14bd36be01480271b5d370e0918dc181f628ec6bf8a429b7f307c4904dbd983e262a6ddcd371b730d344054db788060d126dac419074d36ce6c88a369b4f1a5c4274cab8bf218343038a67191a295a091c18300b6000450f8123064232aa6d2c5730fed368e3ec885c9b4313845234d9f843633fa6cac84b19ba26b26c8c02b0052) (ReplayFast.packedGroup 6 0x26e45028c790ee2212c3968e4b104e118429182790aae0584031850b12d222da712c0af01560d341ac8e249ca31c8c3a68e5099ef33dc43487231cd633dc0328a2d1cf539fe3a68aee9cf720f42e080eb003a007c64b872099ef33dc5714e79816202ac3ae8e0699ef39847358e771cf639fc06685f9012202340348065145a20f432985c115b603ac00f80c70a3619443668e7915ee38cc3968cf70b7939fe5718e7d8cd620f273dcae310fe39e443c8af69cf317e405780ab1cf226e445189f30e9a2014577835906c22b4c5658dfb158539e64018e771cc202c40558091011a01a4396874d0eb211e45778ad71c8213ec31c86cd097a170428d86489cef2bcc3c38afb1caa39d64408ad29ce7146c3284e6d90d220e2735ce6b15ee0ebc0668e610bf239b4563835f1ce3341c1864e6d862a0c4405780ab0eb609345614e6b819a39842fc809100d201945168e6b15be189c7198adb01d6007c063851b1cda1cb44de88a7131a16f4329864f15c539b65798e47816202bc3c287871c8e2bea735c3af016202bc7358e6d0f0a391a736c0cd1cc239c47368ae69ce30ebc7358e7115e602440348065145a207c5678ae3079e03bc07485c1003e031c28d864e9ce30ebc73588791cc239c450888ad123a39d44054e7180ca28b47388e729ceb0ebc066834d06220c345634e718e4602c4057874f15de39c43fb4e7395ae18cc0778311101539ae0668e6115e61c8c2fc80b1015e01a40338afb0f5e205c3c38e6d15ce39ac56d863315ae393450188ad14221d3c57787f31ce3325c3d88aff1cdf1a5c4254e6b8b2e195c73585b89cdb17e431a863115ae2b6c2cb848519f333e43964e619cc22b4a735cdbd105939a6433880a9cc3398457b8e6906f20dd456181dd158d39a67308c9f15ed399e07d8abe9ccb0b9c1994c1f983e26ea730c5f91c62228c4f98e609cc70fbc1fa845707922b3a730c1d5015e02ac3ad8ac3049a0d344024e4f8b3a223a718ce311586393c3ad8af69cbf21fc4214e578b32166c61f4e4f9c622b0c0ee8ac7140a27944c481d50e52393c72b8adf0c5a397a72bc5f91cae2b6c3198e5f8eba2b5a72ec8791015396e0978e599252284c46f4e578b2e16ec066831a9c9f0dac565875d15ae18cc3168adb15be165c7274e55816202bc729c7850ff1394664b8aee9c9f2bcc2fc85bb019a0c741d78e45159e0f3c57d8e4d902e392e3c3882881a329cc51480a101a2036461f4e49816202bc723c8790ff1391640f82e7100138c60ea80af015638c457b824d1c870de45694e338c5a189c56b848515b532961988ca5125938c67198aef03aa02bc055824703fa086c126834d159617e440289f1115a24a4718872300d228b455f80fb15be1d6456b86251c8211c42534e31869a0cd416f8e3089b3178c26c812c912728044494e41816202ac71fc4c309f53116622808a9c7b12a42f14c97816202bc03480670f92325c71dc7af0fe538e616f83329c6726247194e378eee1dc4293850a9c6b035c1834e3383aa17e405780ab0e9a1d3c394824d15ee2b5c1bb86330c5a2b1c56d8adf157e35a606d8d689c632b1c1b98ad2992f02c40578869192d38be35c8ae29c5b1a4c3254e2b916e018a714c0b1015e1fe2713c7290b7538961258e2384362b2a710c5f90c5a2b7c55f8e1f8b2e387606d85b89c370d7c4024e198bbe16ec448c4a908f213ea447c891111d385e1f783af08ad38563528ae29c2712c42ef4e0b9c162b2a708c9fb19fa16e2707ca091c1b22944fa88049c17103c22c4e0981b60c1a703c4fb15ad3816426884f0abe1a74701c08b0f7e232c4d589de92d327fc4b443e788de14e425343e587ce01c41f24e0183920cfc18d4d53910237fc68087a71aa537fe41e883b0d0a372a6fec8151056280c4568a111851373e2c88dce9bf70db46fcc21b049534061ee8d009bef0db41a14df19be237d633f87ab107137c61c88df09be706cc34087069be320e441d86811a0137be2a480770d021eba6f6c545094537ae6f58ba90c562e926f5c62d0c6a2f2a6f4c545094d379e3e687f69bcb02b40588adf15ce18ac3854de38086011c2fb8a9a9bc3019c03480b10f5e1fe26edcdc50f561eb46ed4ddf94921d5c3ae8a610e1e29726eecdc50f521e9c6edcc5100ee37461ee883c9b8b20e441d83db18a137061ad804b026136ee5eb8627178d36ce6d08bad0eba2cd26d0c74f0ea22ca26c0c5f109d217da6bbc191033a115a628c67718a135d62b785630fed35663e785890fed34de20788609a470f6418c4d13875e0c62686c7c90fdd342e356870298fb1f3463e4c3582de152461a4d0985b6114a682c5ff1add33fe16887f699cf0b3c1254ce58ff2331e15b87ee92cf27844b34cbf8d5a12fc2fa4cb987ea369a655ca630f0e296a64ecced13e5326e1a6880c988f07f41a34a27915a264c2ef4963904e24de66e8a0292171f0c6184907994e177a454c9f7132d0b1e0008a2e80b7284c4c9400181e2258c533800101f628ec02d836106be28cc51b8a43069a28a45108cff1a56085c10d840d013e297c6e28dd080b7000407d8a3b12c6299c65580f100b620144548a6f058e290a454c7fd005600a440e8815103628fc5358a5314c6342c016802b079e20144f988a3131226e46b78a4b0ce221043c2879b0e5a296a1c5c08b07fe))) (q (q (ReplayFast.packedGroup 6 0xd341ba8af7157e228c30680fb1d3e20141d789f108ae22b41f78409125239945674ea3816202bc7518ea590b61fda751cd4915962b1c16f8afb015e02b422c8457069a0ebc74f8a03114622b457b892906f2217c5618abf0f9203ec577820706693a7e05880af105620bc40b878515e61f0c3fa48a3869a281445189f315c62014354860515cd352657d80af015a103c22c8457069a0dbc1d78af7157e217c30687c3100a2bcc4f988171a91045e44d811701220234338867b0d8d38ce44d81170122023436686670d9d226e44d8e2f1c662bec57f86930ca639ee40a80b1015e3aaa4a4c6271011226e44d8a2915ed226e7178091011a1ba4365864315ce226c5658e3315f62bfc3498803111a3a644a4843b088a39ec40a89f1115a284442783f51d3d252644d8acb1d3238bc7198afb15fe1a4c32989491cf73a8c4024949902a02bc05689f113e622b44518a11140a213c41583ef075e114244dce2f15fe38cc57d8815022e1a4c32980b1015e02b4048808f14ee28b473d834d15a63ab43748ea515ce226c4158827075e1e1422887f308062b3c1da8ac70632039442b8c410fb9226e569832115f6205453980b1015e02b40508a7700d2019c0328a2d1406281445688a3142226bc425884f0dba1b7c3d882ad07de0e8c0bf87f308a2022c464889b12920ffc1c283eb1a560d0c08581d11882008c38987ae9d5b205405780ad08b2116c1f783af109e3a8649b882a9cf73a847178e3315f639ec57b8aff102a1a4c32980b1015e20147528eab8ff21fdc3c287b11d53209c753c93710953a9673d8af70dd22b9c751c61f157d3a867178e3315f639ec57f88150d26194c05880af015a024404689f113e622b44518a11140a212c427882b104e1ec41f783af0f0a1fd4374888d0d9611443218367158e0ed474fc3a7159d3a0605880ab0eb23a0273dc1170c4e39ec4074e9d8dbe20ac723cd4b135d38ce08b8091011a19c433d86ca9c2b115c5694d0f87de217a347c0e50639045e0348065022e1a3c35786b90d111a3e347811715b61a4c70a8ae71a1e1e5405880af1d39343e5798aff1036343c42587b11c6302c405787f710621fca711c0b1015e21e43fb4d0f816202bc5088a15115a228c4db89f11c462bdc43c8e311a1e2baa718c7691c8e20247188e330e59388e05780ab0c2220141a68e9f15d61d343ad8aef1586092c74d8e229d3f02c405787a11d3b39d43fc4e9b900a3a661ac8abe9d2f130c31684fe9d2b18b44074e9381b60c2270ace15022d3a4650b8e6993ee24b24e1c9f71385314e3ca87dc8d1f045c03480650d221a9434741178122023408b8c530d99045e0348065022e1a44354868e822f314c08b86930c72194c7348e2195b62b7c57385fb157e18dc7108e8f958e0dd45694e218b2e38844c388ad1326386473d8aca9d1b266c4da892e9d17007400f87209d13265450389e49b5f165c25884850bbe313c2db48a5816202ac0488a7700d228b426884a709f504d6433875110162b0c6d78377026a2292448c5df112216da42bca77145a1c6442b4c538dce314c5694e878fee1fe43e487a11b8f382c5774c539d0e2b6c56f8c5315ee1a4c3298abf1b8e2b7c2ff80af015620141a6835f06c22b1c5618e25049a2bbc0f98e0b8e9a2baa6e3c5ff0b2e02bc05689f113e622b445189931312281470c89cf1596036c563836708b2116c20183af07b22b3c57d88191055045e7438adb15be314c57b85ff022e165c3498653012202343668ad3157e382c40289f113e622b44518993131238644e78acb01b6371c5634e0b815e02b41a683591c153a1e048808d00d2019437486cd0d2221ac5694e85875e20aa629cc531d071ba44044c538122023403480650d9a1a444338808822f2b6c34986530122023453b806900ca045c57386cd0d22314c57b8867101a045473dc36f15a5314e56f85fb01e239ec0668e83026b2b1c06d8abe822f2b6c32986930dd2045c56380f115be165c55f860101b6314a08bc08d14ee045c7418af7026a0452741c0f115be165c0468a770bfe17844c988ad130e16dc08a84791d063a1456b848515d60c6c0f9875f15853a1605880ab0a013a0e05880ab06d22b0c3af8e818a022b5a08bc0f115be023453b80cd018a045c09a8af70bfe39ee2cb8c529cef016c4f84e1981f61782453c8a7060d36be05880af0f861e543fa4cf78f621fca4dec5970b6d229655f8e610e4622944de869310da325c405886115de0d341f7875115860dc41bb8acb158e03ec16f83091a660cca4dec8a519ee18cc56d8597157e398439185f910da325c4058aef069a1d44561837106ee2b2c56380fb05be0c242f088a780b62472452ccf70c6a2b9c57f86970c662b6c2cb8e6115e617e405880ab1c8e22944c3898d115a229c4c989bd0bbe224439648a58bf218cc56d8aff0c6a2b9c34b88a515e6206c05880af139e195c57d88791b5d22962cb80b10156284450b88ad114a261c4cb8e1899ef33dc56b4e4386de2b2a67bc75d1586390c514880a916f2afc73087230bf202c4057806900ce39dc67b87af116e2bdc735ca290ff139461bb880a9453221c56949cf8b2e16e24dcc1a70dc522de57d806900ce1c8c3d78af31ca22bfc40b8a29016202bc050875b0e9a2b0c57787f30f62389440289f113e622b445189cf1422) (ReplayFast.packedGroup 6 0x17445718117016202ac329866b0ce22b9c6098adb0b2e325c577875915ae3afc7188aff0f621f0434b8af31036212c50b89f71316265c4484c9781a2314e7058af69843022c08088c913ba2372514c2e10609071620c834a826b04644e740d195c603443388adb192e2bbc42b8cef15d628a409a81c49453034443c8c9718a5071671080d195c603443338ae710ae325c57781170ca607143198abf15ae2bec6108aff14523792610cafb016202bc4368c3110c21f0c40587f907de2bcc3c2881718420d34496875715860dc41bb8acb158e0b7c62d41c5838a2bfc735c86d101107163298ae310ae325c068866715ce07145778afb016202bc73588150f0a1e4c57987b312c63a3a767c7dd0fe507162e881c515d53ac640b8787104d3a3e40a8e6e9313205441341c595de1d3c75d8ad681a32bec42b8c97022e02c4056806500d2194c56d8691110a1c2c2fc8635157e2b5c577859709621d3c57580b1015e1fe43fb87850f261ec4579880b01a2281c4ca85e301f61d5c56583711585034640b8989140a27444f285b70b7220b43b88801090211ec0e2827901a1325e38b8c969cab27dc4c54c97992e3b12710c8791011325e5148c971c4126ee4fb89ba9c43202c5798afb102e17e442b8ae3016202bc3298e550fee1f2457f8e2115ce199c56d8abf0b2e209c50489f7131616e406d8e8e9c43215c57d86531bcb1a5c73d4c9790ae174457186530cd619c45738cef10f2325c4058aff0d2e3882649c62d0e9e2b5a42bcadf022e324c57b8ae31bca17dc758862d15ae215c5778ed91daa1c4c7674ed9822e2b8c56f8c9315ee37942fb885715de3ac43168ad70e223b3a76ac5f710ae2bbc3168ad7012201a476c8edb1d9f1d3c5754857812201a442b87171db1379656f8c9315ee3ac43168de514ee024423a8ee10999238e4fb88e29d63324c57b8de510f2324c4048af69c2b21f44044de59bca324c57b8adf00ca01a4313862b0d2137963298ae319262bdc57d8de5022e2b7c7588e149d8b32cc5694e1595962b1c16f85f101e202bc055808f011a019c5168a77012201a455f810f06a203247628aff102a3854199892b140e2814451882b159e0ebc7678eac9c2b02440348e149d8b17c4064801d1db2194438887170efa07ec113885d048e21c41bd880e9d63324c7588af69c2b0fbc1fa8e15159d3ac656988870659385675683ad0f031e043284de599262bdc08b8e150da237944448ad29c2b2b7c6498af7022e019403486910c4e32142f7810b0c4e215c4078aef00ca28b453b809106d60dc40748ac30b96376465a875115d525964fb896499272b7c08b80af015601940348c931c2a3ac43488ed715a62bbc6fd8ac30ebe2b5c761c625184d3ac608b80b1015e02b40558ed50e1618a456b87530ebe2bbc5618dfb15a53a665718abf0c3e1864573866715b539d63ac8aea9c2b3ac457f8afb022e02c4056806500d2194c73a8e991d862bbc70a88051dae17e438586909c2b205405880af015a27cc4fa8a0713ee281450b882710561e141d787f50f6221341f78e149d333a645654ec395f63ac457f88150ca639d472a8827141227dc4fa8ae3022e3b0c3338ec515cd3b0e73a8eb115fe2bec40a8117016202bc056806500d2194c348870b0bf220144f98a07140a394c4134e7595962bec03280691d3239d476186911dab222c5694ec39d622bfc57181170cce2b9c7618ec59daa2012761c8150ca627cc5038a05104e1c3c75b8aea9ceb2bbc569806500d2222c76b86909c0b039418c4c9395c619ac573867115b6184456f8eb115fe045c05780ad1cea2b2c77185f701e23b0c76f8e05069a0d4c5698ac71102324a702c73914e602840488069100a27d44f889f71426285c4948ec5066e0ccc15587fd05ce381456787691d5a215a498c94d126139d656f81171cea17dc771cedf1dc31d0c7184edf95de3ac404780911c621f743888e0a9ceb2b7c758810b10ae39d46294eb19d623a1e4348e869dbb11dc28d4ed381e217da758ced3022e02c405688730e16217431487c91d622b5a769c06500d23b4c3484edb945a29dc38a80229db3007c0648e729da73b5c7698aee9daf1d343a98aeb15ae189475a4ed58bf2186c6138ad69da7045c3e4889b10b93b4640d884c9d9f19443c083aa9d9b1e041d64ec387de2b2c1fa8acf15a60f247614ecb81b616f2764c01f098e043c2fb4ec7890a16f2762c3330ffa2132761c08d14ee043c760c0c9074d3afe4348ebd8f92217275dc0b1015629dc04884ff0a0212442684e6388ea1332629c0b1015e023c0488e3118a61fe2721c0af015a0fbc7318e4308b13ae63d88e229cc702bc0568e629d6f02c405787850f0e1fcc3e08af29d6b1d4c56b8cb5816202ac65a4e49816202bc75a4c9d993a16da677c7a11c91263e4c78cef060d03f619980fd0661231e463808a9d0f02c40578e869d6b1e843fa4eb386c238945614eb18ea62bba757c86b1a6d26ce4da89b29d5b007c0a38e729d571f0c4324ea58f0a1fca751c4a901e2179274fc7fb0bc1399e1a68e670665399643880af015a103c1b784589c67183455f48a390320ed441541179c66045c44dc87515a5045e08b8e3311362b7c32988a315a535263a98ad6915b016c4d648a395f602c405780ad1a922b2c75188a31d4a1162451c0af015a)) (q (ReplayFast.packedGroup 6 0x3cdc3d88adb149a3e941e383c51eda01da7d2cf3708a60de45e18fa51f3f3e7c5d14fa58f623cdc7d1cadb1e523d027acc7b1177e1ecc3a687f117821e4c5de4f378f6231045b08adb149a0b6c43a88871102222c5e38bc3178a2eec40a8f59075e0f0c1e3844508960f145a38f1b00ee0b7c7d18ba30eb2186c5de88051b6227cc3f98a070a7e247c79b4fa397861ec456d8a4d1e42163c50487f313ee3e342a389f5178220143d985f918262efc7d0c4c309ed3d664438bc31eb23e7e3a98759177e3e763878bbc9f3720547bf87b70116231450088b91efa3e663c5878900c53d664458bbb11022f144438bc310ea2f1c16d8c4116c22b6c7ac8bc10f661ee43db87631e75230e16d8f3a8ec720541148ad914962a541a68373161a2d1c30f880513e627d450389f7140a285c7bc808b118a230c50089ff1172271c7be87870ec53d667ac8f978e2e2efa7acc875178e221c5e1874d1eb22ef27cac49d0e6d3d267a489f29f27066c1d34f918b221c227c7c0cf025530d641d8c3510793e363cb879900ed3e2e3ce883a9f1313242bb4e319c62022a7c3c28b04e13e1635788609f071cfc1984f818cb62094031828106093dfe32e83bd10553df64148827077a0eec32d80629ef70ab415583309ef30ff47bbc69d109d3dd606b83bd060d3cde79b87369ee7057c1834f718ffe0cd24d4c9a9011522fe03189ab117d3dbe37f87f89edb1fc42a187f69ed73c7c5a34f69832a11627b3c2df01f60d4419a8e8d0bc93d966a589949ec7051c5dc4f61865e04aa7afc6970d3e022c46488c313ba27fc47b88af009e04b409780d703593b4e76983349ca72b6c5268e529ebb06cc22b4f5b902a20a2449c893001d3d067a084569eb31ecc4abc71117810a7e4f78956853b0a7c14e83309eaf03341834955940225527aac3c910753d4e0e581fa9ea315e425484fe9e9f073c1d24f4d8e221c5413883a49e97329c70c4f49940e28144144f4785720eb27a2c45308b20f1c0ca81b69e871e1439b4e53875e0f241e383c5178a01dc40a858f1ca620a27a0cf2f074d3cfe3d9884a9e7b1604619cc3301153cee1d38f2f08a13ce625d85f29e6f07541824f358c3e04ba799c6b910c93cc62c981b31e453cbe0c78163036d3cb60d8814503453cae7938bc29e4b221c5e14c4186da310464f8bc298830db41a18213042e36dc6208f251e4f2edc3068b0c9e4b17e454b8adb149a04340858b0d013e008c30f84c517761ab42f74c4198822edc54b836d068636dc52682130216008c10d8bbf0e9a1c4c5de4c4186da0d0c10d8bbf18823c763a98ba2988331045e3836d0686085c6db8a9715b621d416d84591ab2064404f4c4186da0d0c10d8bbf1b6e2a5c5268f1d0f662f046208b470ea62e8c7928a4d152e0db46db83431e3a1ec410d8bbf0f662f0416d8c41168e174440180f1161a3ca45dd863906be3c9a794c88b0b261fda793c9fb136a23944f88a13132627d44fb89b113e6281c50286970bc217943fd84a91e42069409786e3009215e427f4f2195b6293422c845111020ebc1e383c5178a20a403b87850b1e1fca620cc2b0192310278ec36d0686086c5df8db701e21d343a982db177a2e8c7908b471e3a3a7c792ce1b16193c7656d8a4d0d2e3c745dd81b31116164c791cdb10ff13a7e4f88a13132627d44fb8a171d3e212a790c36d1e3f0f0c66d4f1d95b62934349869717762ee44458455078e0f1403b85910cd21c2278dc34d06a62d1c1e184509e33177419a4db18f4a36c24adc9ff12b53c5e10d83429e2b0b9c1fa83949e2730a45ae4f11843e0d2a787c671107a3c363258649052e059c63d8076884f06740d08c84884b109c04c84249e1728244d8865d1056056436f4f0987fa1a844274f0781f6182c2f14f05899615942b987f29e070af41384d258ffa3492780c6850d0601da77fc67f0d0201da11fc23f0a013bf6222843506853bde039807507c53b960d084289cc717ec4de4de386360c5c0b880ea9a2b150c2ca4c939bc62a7c77b8c9310da345477b886d1a72324c73187d1056a21743578ee493cb27944004e6399263bdc04f886d0d86067477b8efd1a72398a776cdb317e62eac3ab8b329bc73bdc649886d0ba21ae4430885d1216378c3e8809f0332067432586510bee19d47764efd9dee324c43687c91d7e202442f86c30bce1d2c408c04510213bee3e88ef98836217a77bc6c118d93bd65d38ef38e9e2e62778c2d10fa21fda777c031006a172a776c4730a353bae54f809e9dd310844304ee7851e0f8a772c7f10fee1e9c2ca4ee3951e027a6c3cd87060d3b8617082df16b53b7e31385c89db7150441c4c9390da02bc0588cef15d61fdc43687c915de324c4044ed988421b0c4304ed59566027a75bc74f17493a6e0ce85f69d131d3c5d14e639cc617da73dc1670c9d39167228e891c3138c64ff88c29c4b11bc28d4e0b97c218cc5d34de5806205c46e54c9790023a242ef4997806200d42e6498b95de262c57f889b816202bc3e4889b0fed262e577889115f6034457b8aeb10ae2b8c329881513162b9c3338adb0bfe1d6c5618eb7104e28244fb89f5100a389455f498b9122034457b8aef15d6215c32986d10c0a1a5c57d881515ee211405780ab0eb62b0c75b8e7b104e22345048dfb13ee2b2c4fa8e9a9123034457b8aeb10ae) (ReplayFast.packedGroup 6 0xdcc78f4d15816234526ecc0471bb131f601a8dec98df00d46f444d1808e1342265c0470995133e02384ce899b011c266459581621652074c03101d103b601880ec81d700c407542dd815e0b720dac0ad036906e605681b880a3010402841bb815a06ea029c04100a506de05681b693eb011c637410f8086043a088c0430221045602181148227010c0894223808a088a251c035094503be01880ee844f01141134225808a0892253c035094d129601a84a483f700cc0fd41f9806607e20fbc03303ed264e0568f2e92af14e471243e7806a0f9a494c60d01f620144f88a131252264c19b833303fa1ffc71e874a925b183470c48c582ea1a44225c07507d910d628a8648885f112c54b8adb080a101c04f8435085e0b6c63e87f70b123e845d148c38c761c0a217cbbf086a112c2018b6108122f1c54b8adb080a101c04f83ef11862eec2c58d5d1786394c4ab843906e610bc5868b4705be3a7c49689f7142e2314426492d925a27d4199880501f617e45db86ad0e153a7e16d8f5892af2a5c56d844b080a101c04f82db12ae2b6c526874d124e36c45de4e538896100c620cb6106b22c324abc3c70366116a461c43515b62934461834d06f22f0c586861f100a27d44fb8a1712ae2f146ee8bb8986b1e5441d4957889610245e383ef102a394c42648c385b610d456d8a4d11862f141e48c3508b5230e5df84350896100c5b08409178e0fbc40a8c411786394c4268a1713ee27d44618bbd12ae2752729cbc305b6112c2048f59178d310621a880a942315d42b387f6924f1fc42b487f8918b20545e28e7d177110d646284351779231638788c4886b112c4628887178610d421f844b15b62a5c2038c7d149a1c5c38d87190046249c502c7591745249e2258a9715b61014203809f0b121fcc7c38f6307552316225840316c210245e38a9715b61014203809f07de2efc4438bc3124e2ef44ab8f1d11022f1440a888b17762f0c2c488c5142e27dc4fa89d5900a187c5864927910e2f0c48fc74d177d23164268da7109e1ec43d98bb70d262f0425f8bb90a2a15da461c74d178522e61a88c5a8897112c5d188c3177e3e7c6ae844b1746230c5df891f1e6e31045b08a9715b2292c54a8adb124e2ef44438bc312ae1f243e08c7d1102222c5e38bc102f22f145dd88150c3620144f989f5140e27dc5028a171da2212c1fd869b01162ee44628145140230ac45c8b471efa3dfc7cc49278eb23c92461c7531a2e2f0a225c2db08951d8e4f089d48897230c1e18b4707922f141e28adb149a0f1c03b844b124e1ce4269891f1e6e31045b08d5d17860d4c78d8bc7102a3c8c5de87c11ca6163c5e08a091416280c3fc89f713c2284c2a3854913ea27545088e9f100a31e4768884b088617e42ab83fb0d261c1c3b18bba9e471c3c4934e9f8896357479188c307922f1478d8bc7102a0f0c5a38c4116c22f0c1a983c515b629341e38077124e3cdc2c68e9f098618a427b4f23889611644938d5d1e362f1c46183c3168e31045b08bc306a60f245e283c71e6e2b6c7b584c3036e3d140c885f69e37249c3e4891e91cb3d2440248c385b6247c493844b08ae35746208b611e6e230c1a68b0d06e62d1c54b8adb0f921f0463e8bc7178235dc0ca881b11ca392e26185f691873424225c927123e31045b088c3075e0f242258449178a221c5e18f1b1f3a2f0c43a888b0f822f1c5dd8bc1102a392c7918b0c9187249c39c84d3123e3cdc6208b61110e2f0c43a888111161f045e38bc517762f0440a88c3069a2c3430f880513ea27dc50b884d10960fec34d876291872b6c4614e9f961a2d84472cbc309a608a456c8a4b152a2edc79580fb100a27d44fd8e9f13ee26d43508a1711ca3d7c1fd884c9e47187c707492795b629345df89271e620f1c1e280771aba2f0c3a682db0b1e3c8c5de4f31924e2efc56d8a4d1f022f0c3a682db177a115c7988f409f030de4684492798822d845df891f1e6e2b6c526888717861d3443a888111161f7c5de8bc7178a2eec4ab88151f020ebc1e183c7078a2d1c03b82df093a1cdc0ea8305124e253450789fd143a20ac40286d310953e0679b8887178622045e2888b10ea2f1c6208b61177e1d345de89571ed6247c54b8a4d0e2a1c4438983a500460af476087dd0aea15cc2fb4f2183e2093248fc91f1e422e8c7c08bbf1f4335747cfcbc30eb23e727c0cadb149a1d4c3a78bc3177a0b6c3f883791b620f1c2294f2185b63c841e28adb149a0f1c03b891f1ed93dae5dd8bc3176e304c79dccd11d1d3c8616d8fa3123f0b6c4438bc3123e3e7a4abc34d06a63daa48fcc4116c2221c5e18adb149a21d45e3891f07920f1c222844b078a2f1478d8077102a3c844ab492193ee2482790cbc31116163c79087f31412151c4fb89f5100a17e47d08c1292af2b6c5268bbf0e9a163c5de8db10fe5247e43a8bc7110e2f0c48f888111162f1440a8bbb0e72134c6208b611e6e2b6c79d8373161a2d1c30f8e1b13ea27dc50b884d10960fec34d87630e2e2f0248fc875178e31045b0888717863cdc56c8a4b152a2efc3a6888111162ef45e28bbb102a3e941a68373161a2d1c30f82df100a27cc4fa8a0713ee281448f8a171efe21344258f7907f61a6c04588c5140222e47be8f8110560eec031878912ad3e9656d8f3a93a3281c4e84f3785b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc4a88a1510953e962da8be316963e945f24fdb893e2ed27d2cfa517a62cb43aa870f179d3e967be8fa49fb3365c70d8b009f4b2cbc7e08bd914aa2b8c5f0860506ba20144f88cdd10962e4c7d28fd597be1ecc7e5c70f17b916d65ed86c5070a16d47ea8fca9faf0fe41fb8c449fab3df45e485a31f822f945298a9d165e2d2c0ee82e117263ec450b89211cd225c42ce859f1fa62d941fa834f06620ccc514830903fe03ec1d980df113223527e9cccb17253f46406836f16113f3e07883449f9b234c45d4fb3815202943714fa59f7e1a14341879d8f3a340441d45b59f4a0fbc7d985b516f93f2e7e48b2e8b6b16d440f8bdb165e2f7c4858fc98eb62f82775cae31dd516d62da8c1317722f245a58597165e2f841ae82e11f8f20147e2c95113e516d66c985b517b53f0e245800f12b116d65dc85b517913ede06d8b0e8b6b0fbc2cb8a53153a2b845978b4b17c60774170894d100226dc4c3891d0b6a2e4c2db840f08fe2d941a78fb703fe24c419845b58ca620e441e8785075e1cb42da830a9f672df45dc8f7d17923f042cb8be51696213c7d78a149f4b3e944308b7d1f823ecc5a54fc1903a2f927d9cfb317713efe41c883d07ba1e727dec8db118d3eee55d8fb992a228527dbc2e1061228a406e80d5075e0ec444b883d1176194c7d54fb58356227c47b44b9807e155425c800f12c13ece7be8be517922e4c2cb8faf142a3ec655d8ccb16c93ebe17089509f5b19547d5c4870b6d3ea63ad8b2e9f4f23cc0d54fa597c22cbc7d1c75b17b53e8636f85530caa31127cfcb2706ba2d0a7ccc81d16f93e0640e8e3c9efb2f945ec869717913dae173833084c7098c3c14f638b9611b42f94f5f8ace15c427f4f599e4611d42f94f5589de1fca7a9c0e707ae0c627a4c0fb0bc93d167a28b2306c22c127a2c35906ae2c027a0cb6d0f0e2da279bcb310c362ca2798cbfb0eb62cf2797c195036d3cae5fb8e4d18093c9640c881717093c8e02380430be53c7e0cf81149e3715c42684f05902e2f7a71ece3d16e93b261fa8b5c9c7b2aec5ae4df198121e1c5fd4daf833605226afc091011a1b3255dc3f5109d2ade04c86cc8d9300cc018831a8d8b1b2404d86c49567025c04986cc955f206440a8b8a9557067c0884aa79d1a0cd254fca9f15472a8c30d862116252a8e5d4861f16152a7e5f68b1b0c3a2ec253dca8314f52a6e5f3861f16292a5e5b48a77167d2a4e58880fb16c92a0e5418bcb0c1a2c4a547c5cb02e61712545c10b06892a1e40c8b7c9507181430f8b0e94ff27ac302802294eb007453a4a7b97da2f4c3038b1a8bb7176c19a4a258396289253bc1dd191129d60728a6d86360c6414981f8944b0a1c0fb4a21910637c2509c5fd1b5d008e528802293ff29344ff49f7948a27da4f7ca3d13dd27b653689ec93d729644f549e994d227a24f3ca7113cd279653289e493c729244f149e1947227824eeca3113b9272e53089ca936b29744da49ab946a26aa4d0ca411341266e52a899a940f100c6af409f945a027a4c2ca2d1309260e5158982808300bc0204037944600da4a5c025129528060198e3c80a300bc0284053805e014a026c0a30099013e051804e809b00e4026404f8072013a04fca25013d006e00d809e8033006404f4017802e027a011ca9b004527fe54b802293ef2a3c01149ef950e008a4f6cab7004527ae551802293d32acc01149e79576008a4f2caaf0045278e549802293c32a0c01149dd94f6008a4e5caab004526d65538022935729fc01149a19516008a4cdca9f0045261653b8022930729d40114095812a008a049c0930045011e0238022808b011401140418082008a01bc0370045252e5108022812f025c01140438086008a031c94b00c5003e4a5800e916b252c45a408b9356022a44ec9ab113922f64ee88bc913f277444f489993ba226247cc9ef11f1225e4f78896930327bc4e548ff93de23fa46dc9ef11b5234e4f788d2916727bc459497f940226824b5ca0112d5243e500890e91fb280447e48d19402234248bc9ff122d250e4ff8942921b27fc48648d793fe235a4b8c9f712e111ae4fb846a92a3281c4f241c7940e071a49cca07127125365098950855f284c15748c1929a230249ec94d1279239e4a688e6919726d446548c9936a23224bac9b5133515864f085608a6b278429a480193da20024b9c9eb100125c64f3880092a3278c400494f93d220022d0c9830b41245e4bf85a091f726142d048f9930216822b0c9750ac114d64b88534919725cc29a446b929e11aa464c95108d50abe48b82ae838f23e40e348c191f6071a045c8cb011522f6464808a80c7230403148bb9176018a44fc8bd00c5003e44f800e913b227400748999132003a44bc897001d24a61ac892898bf00f462f4ebb808e3c1274fc01b1d9137764408ddc9be718cc75d4de1815e378265cc81d197131fe4418df280bb0d4c02e42c9808e31fa081c03b0205029e05382c8835702940d541ad814a06b206fc02901bd30a640e8c2883c300ac0f041e38056078a082c03b0209040601d8100841f00f4107420d807a083225bc03f096d12e601f84b8891700b42454c83805a320a244c02d09111236016848c809b009c026458181521602027c027009d394e40a884c98f3205c63c4e3d850e3d4a712c87d1ea937b61ba8d829bd3) (ReplayFast.packedGroup 6 0x411c5228ad3206a35e281ccfd505c2212c50b89211fca40f481c8a2906120ebc41e883b01a240fc81a503987f2212c50b892105c2286c4d98a15127239a40ee9049207620f41d78307072a036c0bd81830666413c36f85f91fa22b2c81c504f8b5a25c281dc1dd1096285c73480d12075412e41c80d1209541260ee8b970f42411e1709046a07b3f544258a1712420b8481e83f52092390c82081dd209b332c81c504b907620e41ed8c51006a1cdc52e50499096285c49082e115a6412451483af107a40d441d504983ba2e5c3d09047942e248441d83af208b0c1c821c0db161140f67ea884b142e285449c89211abe0b8465e9043075e28a4183839503ae035406d813711da23bc47488f10356411481e8a732062225a822ca1b13662b4444f86551b261b7a821cfd51096285c49082e1107a20ec0689035207a4106184903f81b628c46ee503d942e39a40ee903b8456332c7b5903996d228f46ed50378c5a140281ac677206729146e550318b3225c2817ca3515863772816c5970bc13f5651a8fd4a05703ec58050218b2e25c26afc2e1076603741834c118b6a0e14608881d103e2bfc59e8c0f178e30243388e7b107230343cd875b17f530462da8c111abe4082814c19508ad409e00d80170089409618381510729149e3b885270eed408e4ef87bea0432cec80fcc0b20262fe43aa9014a03b32c4487825d072e406e05b8136a02b1c3c60050138eb6302a7f1c61f1639357e7f18d5ea0231d6c5de4fe39fc619c441c83852022404c3ad87a10ce2265c5758ddca02719c44cb8af71bb94046338883d10720a5c4cb8ad307c635e40b381710c9e17342b6879512ad3ec61ee8d0118f6151c3278fb10b993f8e33889971fab2b0c6ee8b269e1f24846cb8307100a03342fc85c8982316d46088bc5181e3c3c34b894917a93c3e59d8f0f1fde2f141708a171cd225245ea8b9f19962dc41fa8fbf866603ec58e4f0f86b62c72608c38518222bfc73d8bc6982330446af4f0d854e32a2716cd01171d35e641e8f0d1071357e5268adb1bba2e3a3cecfbf0cea19dc3ce4c1185c20e14338883d10720a5c73d80691abe3b7c6bc8c111c5939ee338883d10720a5c4cb8f0f1cf61e6c3d5807702ce05c432785cd1c9315b44ab4d5f8ce220f441c8297075e0e140328adf1abe0f8c3258e430266369c72483949cf719c441e8839052e265c7878e7b02e201dc63d864f1f63031c6d74e7b852e19c44cb85c90b9a18cc2a384a500ee11bc73d4d79852e0ebc4cb86271dbe171440680cd02e2151c1a683e300ee0c1c7218d788b6b2d2c2da8bd89c2338444024e49927a28722dacbe51c9216d47e08b2f1f620d747ea869d0d362ee45298a9d15c22f8c3ad861117b620144f989f913e227ec676812513a2359466e89b32026308c4638e3111e224647f18ff5201a38742db85b901ba310c29481ab0dc9403632c865518853fd61ae8fe585c23f927f1c8b3177218445708a9d14a60d7417085990b36225c0eb83091452037406d85ad076206ac62186e50af215fc290804d014e08c43888ff503862f7c3d887769fab2cbc1ae8bb90c2220144f88cdd10961d6c5ed87111fa93ec61708fc11fc63ec434e869b1772294c54e8ae117c240345ed90131846231c71888db1622404480a90199c3a405e4a68986a02b036c1ad82e10cb2195471583b103b6358c18650118d3a0b842cc859b20222a74529889303ae32c457082e10ba2184c1ad80db0612202448e89250c5a330c67e8dad174e16f46e0804b090206a40968c43026e04141d88f14a0270fdc42687b9201140465708a9d14a61b4c36b85ad0cb2195480790111621403e0eb81db1cad403617081dd201a403c8038b10a01f403436986d71622036c7d788e1201d4036170901316220774309835b01b60c244928cfd0b7a121480650138da61b5c2d68b1103ba40461ad8309124a36b4807cdc1201b34e45d34fb19f823ec45f0500786b633ce06d8cf31c393f8e5f08a171fc62ee45708a9d14a624844718e5505c2202440585f90c5a0d345888ba701b60c241838dc103ae076c1d986d71c3a16f480584811c553f8e5dc900717b63f8c804c71117bd3f8e5708a9d14a6286c4d98a1712420b8440485f90c5a2c445d3835b01b60c2418381d703b60ecc8048e2b1fc6402e2cc859b111d402632a8ffea00f202431690058eba2e9a70ec6131c39400e06d8b009c932cbc72485b51f4625245f0500195da2aa46224fa58ebe2eaa724ce490d263e942da8b2f17c23fcc7618ffd8eaa2f727f9c75f174d08161028201184939267248be49daf1d545f44e499f4a16d45f18fc11fe6392450b8d9717c23b5c2fc8eef1ffa127c65a85c51e021eb439b829310753ff63aa8f369daf20143aa8ed71f3e28d46a94e4990961ec43d98e491ffa3fea7ffc57f0db93ff63888a651aa53fee3888b9a9ff32ffc59a8ff786ba20127f9c70f1fe53fd63d087ee9fe729845778d5317313f961d881db06093e964a485b58b6a3e947f24ff18b2e3ee27f7cabb1fdb2dc46658b9e944f289c4f84fe597ca2f247f28b4a9fd72aec7f4cb3f1fcf332c5a14fe58e223df47e082e117722f7c2cb8fe39fba3f2a7d8cfb117253f860ba86889f4b3e945f28b4b1efa2f241708fc117263ec450b8e6910160d341b78b6515263f7e1fa83329fbb)) (q (ReplayFast.packedGroup 6 0x387481dc5990b36224a803c0db05c20d6c81a8c0b1e960c1c4928dad123a33746618613103a2be455a9055072a0e4c6d3884f109a061c1538bd50d261a6c6118cb1200e37040958bb301e218b42f85007830e06a436b81370b36401a7dcc0bd02093d2e06d835b0c2620741d9903b20aa332c5b88fb917aa1a5c2cb8f4b1b4d3ee60ee8bf9103a29ac57c8ab505c220243168bb320a641c47dc884ca0e31c3c60090598f661c44603505385c216642cd900f20a6195424089870b7940ee1ad80db05c20c244928cfd123a337461c83b10766184c40e8a6b15f22ad482a884f109a1a7434d8ccb16e20ccc1988f7b01e607fc7188c23118e225c715900d08f940d606d835b0c2620745358af9156a0b8470d89f313e204943ad8cdd1abe3f941848bf903ae416481d83f907ee212481a8909202941be4958a150666213c836c0f11a59414e40e8c3919863374198884f109a3de40ff869b20a541561fa8ccb16e1028660882e10b6a02843fd881d103e2cf46048b1f06b6036c82a892519fa3874329906b8f2a20e282ac30706120ebc0ee8caf17f502860509054a0d3165c5eb5067931e273a82acba115fe29c46ee5041860e40be06d8b1e9d731d7c5da40a19d7202848178ac3146a2ce46ee8f9ea0670d7c580502f81423ae47d0c35d14e70d6c58d49198542087c2fb86b7204d0a8610f84c9204d028675c82e1206640bc82a90670c2220144f989f913e227ec09289d11aca33744d98cbd1abe3f945148309075e035406d875b014229cc15083f907ee0e247d0869b0d2e212481a8e311846003445788f1123238ac80681ab0a4e1b942bf804d014e08c4102904114cb32bc5328ddb10ae20f2820cbf50e2e2fca7d0c611208206ac7d042a185c2184440289f3024a0c2406d80d51fca357c65e89fb136627c466e89f91aca24e4426884f0d3a1a6c15090351c62308c45788f1123238ac658900d035604dc37283990afe070c02680a704610a8615082a7055608c41cc81370ebe23b4459804ca0cf2bdc5348ddca0cb184c58d50638ea22ffa82ec2a718894156170802b03ba075c0ed90550c2220144f989f113f6049466e89b31abe0284539903b20b221241fc83f7206a0e8c82e86dca06b184440289f319da40d2539ca2314e6376c55250598c2220144f88cdd109e1a6c34e884d13e604946af893903ae00ac170905900560b8482ec655201e2542050ca2b0142376c5745059a092414c2cc8950a0a7226444b88ef118e04dc829505594d22bdc6ed8bf6a0a70a9c1cc504f9c62308c715900d090e16f281dc611100a27cc0928d5f13e23374676884b109a1a7434d83f7206b38c44638c231c56403423e9049112d40ce75c8b27206640d4349869d0d362e745698ad1151a184482788490eb640ec40289f3024a357c49c82e1107620e41d78653072a0e4c8248f0ca09f184440289f3024a3f946af8ced14862a3456882e1109a0fdc71888c7184638ac806847d2092225c0eb904ba0860c22824c59b01aa384223ec59908fa16da823c75b16353ef61998f7b1f7a040a81ad03305c2213c1fc83f7173a2b4c5688a8d1486184440289f313f604944d98d5f1fca3e8482081ab01b640d482a8306a08323c44798e31201a40e61d186dca06b290c5468ad101b60c240eb9048a067285c6cb8b9d1fab18444024eb99b723f5481c904b206640d434b8eb9208d40d681a80d11c8620f442783af142e24845145035a06a2aec82b8ddca06b0b8450b8921208140ce7ea903920960b841c2905320661a4c424904f20b224ec81a883d075e0e54826c1330c9540ce1c290531faa412c826903300e619dc41e816720ba41863d08b96a0bb20f41d78a29123a3f541708751173241745c8905f8b2e253282eca451af2193c35b879520b71c6428d5059924228a482ac3af206a20f2826c7b1070a20ec41c83af0ca619dc51483e3124a0a3c4d98b090c261b742bc87f4a09707540ee904d207e412a826c1db03ae07740158385209a1a4c829903b209d414e032806701a20f8c41e503ba07635e433b8dcaa09f1ec41c2883b107219dc1f1828f0fe141361708ad1151a2e5c58487a1209320ec41c83af0ca6184c06d8307124a33f44d98e1d0b7a1b7c36e900b035214a4715503fa0763ae46ee503b8f42297281ccfd520721a4c34e869b0d2e40ec824884d18520fbc1fb904f1c864134170903f20a624946d6905520af332c51e5055a07e35e4329883718a20a44229845706de41440d28a851592184c06d9007025622f42cd88dd0209414e1708a2906120ebc06d883d20a2114c1488a3118a141461b78b04a07f20ec41c903f07b6194c4928c5119fa0044009801514a228f41b7880d0bf218b451889e301b63b1a827c84d07ee30a41708a4515a62b445468b91117a2c2446e8d790c26036c3298309200e24942cd8dad020a04b40258d391719412650b892114520ebc41e883b01a240d4823d0471bb940ee81c869b0d3a1a4c7ea802b03ba075c0ed903b109a30a48248e432099412642683f705c229145698ad1151a2e5c4638c23201a35e462887ad10760ebc58480db060e249467e8e1d0b32166c44b503b9faa40e434b869305c2285449c903b208e3774068883d075e192c0998e430729411e5288d391bbd40fe41d8839075e0f6c068830718a240f606d8a30a077) (ReplayFast.packedGroup 6 0x2a8c7618b16a153306c5e690a7893e1cda852c5f917862fdc2e5849f153d15ee30f8a79076a28244908a2903ae0b841838fe5197a28344d98a0319ba330c1fb83f90af6196c369908b188638ac4258397184624347d3c7b704b915ee30f83f707f215ec62188f3184606ac34d83a30dc115ee30f83f707f20b841da90a51096428c2bd87b70dc240747d350a58c3e0fdc1fc82e10d36428e45e90a191aa428a255c2e1100a12ac7ba8b1a895720141da8a2903ae29dc17083071fca32f485086530cb612aa850cab107ee0fe417083b50b6a022c4638c23139a310c80e878921421b74425857f0ec31ecc3b050a19562212458d80cf112e141c3b7400785c20ed44518f7f0ca6196c8478007124225946cb8cbd1fca0c1c44f80cd11aa12ac2fc90a10c3e428e06f80bb12e142862e48bc28957423c1708cbd1fca0ed418380cd188629dc1fb83f9100a2f0c5588bf71846173423c849f176215f458d80cf0096425425584e0a11f0b841da8af515b21d6c574908f0bf2186c84b8ad4a11f20144f98125060e03342e6849f0ebe2b52003c2e1211e001c014802714ce000465e861f213724946d6812c800f423c50b893b1146196c1da88291efe0fdc1fc82e1213600ec00380391562187c40289f313f604946d68fe5211604bc45f83970dae2454425876b04b9426e8478a17076a228c7bf83f707f2426c32d8653105217e430f86d3153e2f0c84b8bf71e561e3c6218c23213b242438b8bfea137426445589fd142e24ec1da88291146196c3298f7f07ee0fe4402909b10963e6c602909d0f1e427e3888bf6a13b285c1fb83f91886308c48487171ff1426e1fb83f905c20ed4349869b18464136621827b209a0e5a84cca171276228c32d8f7f07ee0fe417083b514523f9484581d7188622fc1cb8c23122a1a6c12e8f9b1095423e451865b0ca63dfc58d8b0d14f228bc3ad8b15211e17e484b8aa2a11f0fdc1fc908ea12f127c2e2509594523f94849c1d7187d42462cf80bd0bc1423e40289f3024a3f946218c230d363d2a846c4990b89422e1708fe5060e227c05b908991de04da842c00b001a16827a5ca17136223cc7a58c22a107341c7fa5041942e26c447788e9117a23c434d8f4b874606ac3714c9b8142326c5f88b3d1e96401e1ad8b1e9fa305fc36f4f4b8cae228c504892105c20ed48204c9b81420e145578fd119362cc48038f4b20ff0d6c5894f4b85c20ed483f884f1e96285a83fc2e1076a061c1ca893b1e9724847a55007a00e2cc4842907f15ca295c17083b5210e420c42650878f721ef45f5871717d142168038b311542295c572908520ff2e541a7907ea10b0b841da90791b16420e50b8a151242352c49c8d5f1fca228c1ca865f210e23a4715507985c20ed445e8e3111de41e445188290cbe19847158cc59fca09ec662891ca0f30b845048a031242330c8438394a00f2cc45f6835d0eb62f9c83a89f119ba401c4265075a0f22fb264dc2e1076a195c4518a09140624846618cdd072a0e4c426884f054e1a7434d906520ea17e43099083158229f445e88ef1936421a841c5f914120ed4841834f20f5420e49082e1060e16a62d48970a0eb195c4518a0319ba213c34d869d109a0ed41708cc307260a9c1ca8a0d136628244908e551ab6420483a8ac114fa22f461188ef026e037418585b9038240ea83ace552102213c34d869d109a0a9c49082e120ea0d6c55e8a79117a308c4779082a0eb3954840884f0d3a2134153892105c228a46af8fe5060e075c06d9074a0cb1a6c34e8657114628246cb9065167240cc7ea5065a10a1844832508785c2357c18380d5026d421632b88a31412248472a82e1076a356c7ec835d15622bd46118cb12102420e09b80dd061616e40eb903aa103166c06a85b89fb3195c4518a091caa356c50689b3140633746cb892105c20ed47ea8a291abe3f941838ab115ea075c06a90389fa30e140508aaf07ea3f647e88b9520ff332c5b34d7b8d3e35ea83ec55d0bbd241e34f890712113f461fb83f507f20ed432b88a31412280c5068e5511c624846618cdd136641f4591907f210217e43098fd0a1032c9c591836f14fa28cc560880305c216d47188c23118e24cc65888db06c6036c70e830b0b7a273c2cd903b165a04140e08397026e3a540d48b290dca137c094507f85c2400c183507da0fa0d6c584907d06b60fd46658b04a0fb195c4518a0d1366280c66e8a09124239541fb83f507f20b841da8cbd1452357c7f2830703ae035406d90750bf241ee7e88b04a0eb2af453c90389fb341d45988b390cae18444518fd9141141d683a8bed06ba41dc83cc8050c322c4a83bc35d05c20ed44f989f11a96049445183070b5a253283acfa120e141ce3ab8bfea0e3195c4518a091b2e248417083b5060e036c7ea8b1aa07311f42dac69b207111f6718847d184502862da80a120e13ec63388839107a3ec46bc507196ae2b1c51c8ddd1685415641e883b0f5a3142829c3f51fd111f6715847d112540d613d839698231a5c81640a18b6a02845f78c111729401e387871117d23fbe3d98bea9e970c1c06d8b1298232b9c52c8ddc814330440508b3b181e2c745cf90351816036c1ad881d14d62be455a82e11e960c1c48e89251986337467e900703ae076c7f7869d0d36414c61183f707260a9c4265053a01a))) (q (q (ReplayFast.packedGroup 6 0x241a6835d06b61b5c4278a17142a286c49088a9127226cc1ca83931a960b841da8385155e228c7bf88290cb609ec58d8a79101a17e48208fb3145e22ec44f88d311de41324ebc01913d11b5e34b8b1b20822032004cfff05c20ed479a8d65000a282450189211986337465e8307072a369c42780b70d3a04dc47688d301be25c447c80091f42252456e40059e6a0b841da88a31052194c32d8cc5000a213c50b8a151436238c4908939136632f41838395019a02dc2e485f91f66310c45d908b12f2234c043818302f641ec06f400591461b5c36986970d26194c17083b51b2200140518add1dbe321455e80cd01e2361c097400591461b5c369869d076a20a4662865b1e6a0b844eb889f000a00ec01c88ef026e29e41ca812f11c624ea79ac2e1076a40926b2c2e1076a3cd46b28a09140624846cb8cc319ba32f418383951b4e213c05b869d026e23b446980df12e223e40048fa115ea407630f8e1a9acb0b841da88a31052194c32d8cc5211e35944278a17142a286c47189211cd224e44d98cbd060e0e5462188bb016e422c4bc88d3010e060c0bd80df06662dbc30f907a9acb228c6b286d314ce28ee02e8a3a9e6b0b841da8321203a282450188e31242330c66e8cbd060e0e546d3884f016e1a7409b88ed11a6236c06f810512e223e40048fa1014a028c79a8af4a03b0b841da88a31052194c32d8cc5211e40744278a17142a286c4718921127226cc65e830714ee0e54621889f019a02dc845897911aa021c0c1817b01be41ec30f90a4a0f71b8c097804b0b01407645183b50da61b5c6b28d919b2228ba6b2c8a30da635944eb880515613ffe4ea901d069e3ffc5b0504da122037c09b830b0306075c2f285e108ce225a80ec2e1076a3ffc5b0901d204b3dfc5048a031242330c812501d95b2292c17083b5203a213c50b8a15124239a46a589390666228c1ca81830cb6422a80eca9515b2292c7d08b0c9fff332c5c74fcd9efe36fc7ba4fa18d361a7417083b513ae28245018921198633741838395072621340678f0c93af1a6c34e82e1076a228c414865b198a310c45f8c2313ae3e844268a17142a248449c908b07293e8617083b50f720a9c1c987911276248453b4cc585c233127cbcfcd01bd275656c8a4b17860d744ea8d6585c20ed44f989f11a96049449c8cdd11463dfc1ca884f0cb61a74845411f870a028455783f5023e2c8c5938d6519962ce27c7ca0d13661b7a7a5c65b1ffd359681986db94fa28cc56083f707f20b841da8b010c3e20144f989f113f6352c092893919ba36b44518f7f105228a4183865b0502033c7c7889f1c5622fc42588ef121a275c7cd81370f220e5c0ec825c823f326c1c280a1155e047c6dc86da939b02d42cf85e08ec3310c7cb8c228db702841c28aaf19363e8408f456186ba2c6a283c2d90ff108be3d98bfe823f001c6c983f5023e2b446658ac8823f0fd408f8d65045e2a346658a84845f0ed41708921060e033c7ba8a2903ae29dc7f28cbd10060fdc1fc822f1416280c5068763198633744d98507109615848458e2b072e24347d38e308ac3212c1fb83f905c20ed432d85b50dba022c611857f139a1d8480e450787ee0fe417083b50d3621244638c23112e310c80e85070f121dba117c3b505c2248418380cf1eea29dc7f28a29197a0fdc1fa83f9114620a432d908b1c5622fc84a8e3113ae1a6c1178397127a28744258f9b0f2108be4908cbd1eea196c7158e310d36243444f88dd03ae238c12e89711f361db42ce84671096041450c85610db608bc0974d6592420ed4170830707ea359450689b314f23d2c32e81570dbe1a5c586907b2083189c5874f4b9aca28344d98a0319ba24847f282e1197a0fdc1fc8f4b1f2f1a6c2da83a30cb63ed43714f4b876a248417090a3060d35961da892105c20c1c7f28cbd11463dfc32d889f2141047e49d89b11412285c45186530956248c48e89251aca016c6d68f4b023e00fc01d8039152a04b409780cd0dae3b7c2f28a98823f09f4451865b076a20a47bf8f8f023d09f60148027000204b208fc84b00b60ed441488a30cb63dfc1fb83f507f23e6c7dc83a3121215743718f97023e2db438b8b6a823f0fdc1fc83ef076a41340ed827d129241042f280f1023e08c40fe834aa09b0b8471588bf117623a448d89d7014e1e440ee8949208217942ef80f5023e167409b8231112e070c1cb504199962e427cbcf9717813ee61fb83f9117a308c47790aa9f2f24247cb4f8f87ee0fd41fc82e10d361a5c36b88bd1846364447788dd188609ec1cb81371f723e3a7a5ca790956247450488a30cb6194c1da88291efe24ec1fb83f9208241347a58a2f2157228c32d83b510523dfc1fc82e1188609ec854c397026e030c4a6504d87ee0fe417083b50d261a6c6118a2f209912ae50488a30cb6194c1da88291efe285c49d83f707f20b8465e8a291fca0c1c84c908b03ae38ac0668a95072e243476f825d15321dac7474007800e28246cb84ab15ea201479ec61f157912ae1da82e1000e28244908307019a28a40eb81d514ee3f9465e8a0d1366280c66e8cc314161d8c6cb896507ee0fe425590a50c3e15ec3aa80610cba034c0ab8151072e29e4551c61b15461b841d18f3c9547187c30286930d36212404588c7122a225c12e897108d21dbc3c28b0d2152) (ReplayFast.packedGroup 6 0x11f629b859488f72d3432b8ac5150228dc59089df16aa414c23e8a091406352c72a8e6919ba369c426884f1b162d2434e8b030c262d0c6658b3f05ce0ccc7b5906f1ef603cc0ff862d1846231c81d8897168a11ec2db447d969a2c844ef8b5520a6195c5628a81146e20ac41383b707722c0c309847d109e285c50d8e551cd226cc36f86dd0a5a38ac7f38b3f05ce0ccc7b5811903fe402c2dc4cc5958e005c00d801913c111f65a68b2113be2d5458186130cae20ac1dc83b7104e414c5628a81146e1a7434d8fe7167e0b9c662884d142e395473483331ed603cc0ff820308f933165a6869b0d3a2b145408a371b0e33126a0c8f702fa06aa4efcb4d0cae2b145408a371faa18444f989f113f6352c66e89b31056209c2da83b707723504426884f0d3a277c6c3c7bd0f722d4438b8b5293bf308c0458c4313be1e243aa87be9a832b145408a3707f20fdc662cc2318861e343c48b4f0e222d4a069c75516a1002600480d317c92a8e3028bd681a7002459780d306b6002458846d58cae2ee2069c009165e00245ec8009070a028455780d30af62f845708a9d14a63cd436a85a316223e844b3c84f142a352c002457b8eb62f6c246c7551f95034e1fa80d31fa62d920abc8bb053e1232069c6d507ee0fe42d182e1076a294c54e8ae117c21d6c4b38a091416280c50689211b2e1d8c6618cdd136628a47f28307100a07540eb857b0eaa018432e815701a60544551839692cf2b8454e8a5312ce22ac4fe88051937187c58849679146194c17083b51e1e426236ac2e1076a1b545298a9d15c22ee432b88a31406330c66e8393109a213c6c582a70d3a41e23b6c937109d1b561f88bb905c20ed432b88a31412248465e8a291abe3f9418381d701aa195c4518a0d1366280c66e8a091caa0fdc1fc8a9d15c2364c81c43f197720fdc1fc8fd90c222f82004c009167a401c64d8009178e2cf457e8a6f17e20b8405083b5070a2abc1f88f3512ce303436a891d124a22ac6618dad141e0e541c988a3105209ec32d889f11de02f458f88090bf218cc5da804b025e04b40d3901a817b060c05e81368dab2f1c4b38c0d070a2abc79a8afd157229bc17083b514520c1c36a8a09140628347348cc313660e5405b8b1f0eda422c84a8ba103060ccc5b9897106de16746dd880c8dab0ed41708307019a0e145578f3515fa2ae453788a30ca6196c76f85c90b9a2f5c2fc863308f22c7c5da80cf009642542ce84ad0daa0b841ca908b030e325a4b3cbc70eb62fec4b388ab141e27f445188050ca633124b3cbc7076a1d6c5fd82e1060e03344b388a31412365c6a0880492cf0ed41708307019a3f945e3875b17f60e145578f3515fa29bc329865b1e1e17242e688bb127617e424f88d3072a20145da908b016e27ec0c1817b01be36b4025812e87e3326c0048bc7167a2fc417080a1076a0e145578c1d181a0fc45048a0d124239a44d98a29060e2c7c3b68fcd12cd1db632d876c92cf0b844908307163e033c59e8afd157229bc84a89710b3a25245eb476d978e20242fc8633176a15fc3728119174208ac665833516e50fc65e38b3d183a30341da8385155e228c7bf88290cb61db4491891d124a259c02d8dad07e21e2c3c78c090e222fea464c75718050fc65e38afd157229bc62188bb053e2c7c40485f91b7618cc5da804b1fb612341f88ba119962dca246c8c9184612bc6c385df0e4a118c2464fdb831205fc0974d878afa12bc27048c9831a1a54611476d8ca62bf455c8a6f05c228a47f2830703ae22fc06689151dbe17242e68bd70bf218cc23c8b1f176a033c02590950b3a12b43b688c9072e1b5649d89651152138436a85de91930614845476d854a09743b688c912e530765e382e1076a1d6c5fd8c1d141224846cb8307100a03346a0c5f90c363f6c2e54c1d8eb62fec5e388a30ca6307445589fd100a33162fc861b212e2ed260ec3b5178e1d6c5fd82e1060e03342e6849f1d71002664d838501422abc0048b31183a41fc654cae514ae2a8417083b5198a28245018921198633741838395109a213c6c58151016e421c0c38ca8998b0b841da88a3105214cc66289a502aa057c1ca8307124224ea60ed07f172a0fd45b383f90da6332c5f649a58cc6227c4d146d397760b841da875b17ce1b4c50489211b2e0c1c40280cd0bf21d7c60e85ca8da72eec1da875b17ce2b9452b82e1114620a43298f0f1276047c0af8307115627f440285f90ebe425c5d4411f8a660b841da8663133e269447480631fca09ec854891c8013326c17080a1076a0e14557811f00122cac5608a330da635044278a17142a24846a5893911463dfc41483950726196c13d88bb11a623fc6c38b3916020d445938ccb1645361e1af8d869b2300644d54d8784f6364406f830b0382361a6c8c00b016e0c2c6c3c72703c535061a68697165a40cc6a08b388da728cc56082e1076a3cd4369884f142e28544908d4b127228a418388a3072a0e4c13b81c1016e196c45d88bf113e23fc48a88ef03c604dc726808504b91b4e79a8a7d15820b841da869d0d361b4c5048a031242330c66e8307072a0e4c42680b71e191b4e34b8b2d0d361a7479a8a7d14662b041da88a31052196c36986d7100a252459c46d785c227cc4f88125127233745148393109a0a0482e400985c20ed41c28aaf1ffe)) (q (ReplayFast.packedGroup 6 0x20743878c0120b2212c34987030e0e164c0d28dc11765434e44590d31b61439e3ad90e6a1a706cc86950e790fe045c8728b9714ba37745ed50e590fe438e3d0883aa1c319ac58850df85b2115a86cd0d914d22bdc6058bc31aa62e7286ec75f171943661f78c1d0eb643645e28adb149a2e3c5de887f0f4243741ed8d011dfe164438684471b9d437643f88431dfe436e16c84570df61fe286cc75b183a41843ad8bf915f6014436c9052a0c321fc33d90a9022e20e46a99060a1af014436c50d585b21fd2850c87f2141434e22b87ed0e19434646c88f3020a06b409550cf95b629345c78ddd1771433643f883ca19719ec3338be298d3186406d8e1b18d20c1a864c5ff2059431e0e0827704b943162ff85970bc239dc40250c381b604b2860c0c501d142fe40e893b142e42fa84dc88919950b1e0148027058e32f484d8a2e9977222465d50bf87261dac42650bd93e6352c451881d076a20a4092835d1ee624e41fc9077023d42ee40e90771fed04062cb80d50b62040285cc93d141d42de80b85baa16b0d4458050b38b2e2caa858c6670b9142be3358a54a15b1a0441e4cf5890a33d2664c35b01b6121466450ab8c6a2022851c6b10d5a409a1c8c7ab0721045e08b90a2a15300c401a8a4d0cf6173a08bc0ad0162045c38650a58cf61722851c0ad01621c2a850c67b1079426601f803b0bc54256031897ca1232e647618b90a11f036c2dd4d878c5e199c84b4c278c52309a60ec009183a361c4438b42a1171d445a850878cba0ee441541359152395409a902ca107391c4134d87983a361a080c1010bc141fe1038f6aa0f711bc29c84a49f73406c2e64c1d801200147dc8b3d183a2e827c7cf8f1145307660e8887181930765f8835d07e23072832c8b311753f3609983969f730014607800911022e827d0c4ad19513cd624f8d518c4a1712003c0b5020500160048007000a221c5ca4a739eea2692002c005000e00244438b26800b29cc0038009000a3542704cdbf114535461da82e1110e2e3c32b88a314122484584896786b638220abcdbf060d0016539800700123cd40ab86930d2e259c58485a3103a0d6c002881d05c20d6c7e683b51412248482e8ad1151a3e824b3cec917262e4431385ef190a2c2436d810b06b6194c33988a301d228242e5892108da29dc4fb8715172d055e58485a3103a0d6c0ab89668957127c2e54157951a2b44521835b0b460ed440e82e11aa212ac4258a17142a24846a58307114603343298d890b923b7c5c685f902ae2e42255ca8d15a2290c40e82e106b63f342d183b5101e17e4313863317222e342558a09141a248445489b3060e3f947a580cf1fae42542ae8ca98b3a177a255ca8d15a2290c1fb83f9103a3e6c5cd8157123a330c66e90651f71055e451865b103a0ed4414804b07ee0fe4170835b1f9a12ac7f28ca912ca22a40ab4d51876a207417088071aa20c1c53b80cd172e172432988a314061c3c388907999ba41d65cc90719e7e2e6a6a8c81d123a35445468ad114860fdc1fc881d123a22ac6618cdd141e3e6c7dc8b9b20cb242438b8b98a0bb00a4015830aa09b228c72386dc9e6b001c44380089e1f165c2ef4d658c5a309a654c35b1c6a3f946214a738012001c43c8887173d1b6e76f901b0c951b4e2b5851a8a13413432440078da62ce42848a7317da2ce41da881d05c232a40038bc30cae228c5018cc319ba0e541c9884d0db6213a654cbed167235945f046d791263fa2369c509103a1b5c598835d0da62eec83b90748da7168c1ae881d19520fe436946d78dae27561ae90328db70a9c83246d78a120ed440e83f10dae285c50a89211b2e352c644880510520754393878513aa2cac79b90a716651b5e28489d514fa28cc560881d0db6213c6c5869d0dae407458046d7903a3cd41da89f31a96228c414865b0dad275628483f1103a3c3c00389d487e3195c7ea8d4d1145001e40e83f120e2001a787c5090af635962d1881d000e3cd42d1881d000e3592284cf0f1816142400450538ebe2eca787cf0f16763f9c3ad870f17f1401e0cd80ca9e1f401c787504d8336193a787cf0f0011401e8038008a08306ac45e88f6a07303c40965025843a0d0a80dc165018e03a2803c7550eb622045cb870f17313f7e7ef88049fff18942f848d791ae04127f3c75518013dce1708f729e1b0b841838395072603540c38f0c9fbf27ec4d98fb28f371e6c4204f7387663dca7ecc1d706113c3e4408b269c6b0b841d98e348a1322045ce447b8ebe2e8a050c35d2105002600480a1070a2abc5ac847b168e2b145408a37169a2c847878fdf142e285450d8e691a9624e44e889b31fb2196c32e8fe7167e0b9c1fa8feb188638ac474890d16060d541998f6b01ee03cc05e81ff04060e541cc888f1846209412e87b70a121dba7f5c3b7105209ec1c94fe987f20fdc6114fd99a9620ac1d78b431fb22c0c4a48b490c0e1b7c0d28fe919962cfc173835518b53fa61f783f508aa0dbc59f4fdf801202841c28aaf16b211ec5a38f0f169a3fac34b894916913f6634986971692189c642880d01e20d345a1836f167e3f4e1738fde9e1f00246c3cd8716a936ee42783f707f220ac41386dd0b6a0edc2968c449b0f2c843ad8755169e1c3c5a8447b9b0e2d54590847b16060d547f44d8788f62c844efc3611605) (q (ReplayFast.packedGroup 6 0x20741da8829024a0d747b982e120ba24e41fc86d1157a047a050c3b50bf23fdc4f982e1024a41741ae86d118d202843178ad921790f962b090470ac20e14664882108f60f9460e85a91ff115862b08b1b0ac2332423d88d721ca0d7460e838510420f9444581170b2643845048d97100a1d542ff8051162e330458748d786ba1584664847b21ca30741c2882107ca222c08b83b505c24384504892119120c1c0ea80cd161a1b6424f802f0b9e1cdc33e8db08ac330741c28cc9104211ec1f2888b022e0ed41fb83f905c21b441ad805111ae31a406d896715622bd448e89251156016c6d68a0f11461584329866117622f8430b8dc1034a06b438388f10d261a947188bd3095e3c3a46bcc1d199211ec46b838510420f94445811700a22f0c36c907291af30741c28cc9104211ec1f286d111ae0284310870f1fd9235e60e888b022e01441ad85930db213fc2b08a091b2e20143aa860d177e130c5db4561876a207460e88290f0a390a23dccc9076a20741708c1d08f61584788835b18d2235c7168bf69e232c6c2fc90ba91af17e42d183b507ea0fe41f7881d05c21b441ad8c6901b6259c5ce891d124a22ac4458cfd1b5a283c45188290f0a3cac31d8bb10ba23c4446b85bb20bf11e439b4f2b903a18a482f8bd28ac311ec6648c1d0ac2411c2d4c3b5103a0b841ad8c6912ce299c5588af5173a2fdc48e88ab21b6222c66e8a0f0b26228c4148f2b0ca6197c330878f0e063f5c349909c8ac311ec2b08b1b0b5243963af8b0a8b532c241ae8cc9076a207417090e1141224846cb83070b522012870cc1d1116045c1da881d10521e140288e428ac311ec2d18cc9076a0fd41f7881d05c230741ad8c6901b6259c57b8b9d124a22ac028888b1b5a283c45188290ca61e145f08e431762185c6e08f11034a115c386870705a6162c2c886ab0036128c39b447b9992307423d8561202218bc86d45618bf20ed41fc881d0da243942b08b1b1fee28bc55e90e0a1cb17e41da83f9103a1b441ad90e517862b645258ff713e6352c0928939114620a471a811ea1cb17e4368862f014241ce8398bb0a1c71c4460250738e1e41ca86ecfe515ea299c29989a481430d6c1da881d05c23fdc05089f31a960494451882920ba38d4299875f15aa269223dcc1d08f643745ce50e193e6352c0928939114620a47b9811ea1bb1d6c5cb8b8f15a6014436c90dc88f711ec7fc9047a08e2c527fccc1d1116045c664805120223fe486dd0db17621d745fb50db8eb63e927fcc5931ff2436c3298a09114540468088bc2a1b70d6c4908d9714ee2fdc40287550c1a13fc5f984c317993fe62c9888b076a207438186931ff224744558cdd141e212c41487b121af1e143f74ff986b60ed41708307019a172223dcc1d08f62c347fc8b0b0ebe2c6a869c031006a173a7fcc88b022e435a23dcc1d1116045c028847b149a1b646ef447b983a222c08b805106b633241da881d08f622ac50789fd10521e147218ff917862e8c31088049ff33074445811700a2332423d88ab141e20741da88290f0a390c7fc4f11915627f47fb9073009622ac4fe89251b5a0d6c7fb8dc1025a2dbc0d280f108ae3c4416c81f69ff333244558a0f1146194c2e485c509323fe2685c58b1a15235e025835b1b8204b40ad81ad0182235c4784ff98e1e1c547f68ff91e4603142f890cf8be615c46ec4ff99ff24166310860b17a53fe645589fd0eae3fe27f6cbb11f631d545d64e439116164c7d884fe88f73074445811700a20d6c66483b507de0b8418380cd1c863fb423d50579146414e4b88a0888f711ec5e14fed9116045c2e4867d0cf236c486d80769c87222c08b83ef0b261b6427f8e431f631c3c3fc87ef05a615cc38887dc9c8736c4869866d177133261fa8c1d15c622147f683f5103a0b8466483af1f6232343158e4316122e444b385971ac5390e4428e4320ae0f741ed88851dfe372c41c501f8882373a67ac70d08862032664c3f505c23ec464685f90c5618d46648b0917222e341ad80db0b2e407c5cb81dd19e9407e44290e2999318d431585f9110a0fbc72190e5203e29745188a5114920774664501f910a407c8768842a03f22146ee8dcb036611541b78b649f63323431890ce95c70b8460e9059203e0ebc5718c0b06ba414c5e28c6916392b8e57190e69c5b259c48e894d0b2e1d745e9862917612b8e1d785f905c20d747fb875b13e604941838e2d01b62c541ae82e1075e17e47fb89f3024a0c1c71680db16121e8443f83db107229563358ae314a938b63ad887f070a38b45cb8bbd14ba2bac7d88bda9c5b438433d867f0cd62b8c5268e2ca03f43bc80f50538c5e414a877c3ef219a1be43358b930cd62b8c43f845705b2295652a8efea1db1be422b90d985b23bfa82ccc1d21b2416460590e7a1ce2e72875c66b17c1439e57b8a691bba2f8282cc2e106ba41641d78c69163a0b841ae83af18d21d6c8738b14a1d3164438650e790fe045c170835d075e31a4870867f0cd62e4c5188d00a1c31e84868c87f107141661ae82e120b21d6c6348b1d162a21fc170835d18d21e848708842a0b30d741fa83f905c21b441d9875b21ce2ad45358bf9163a186406d8ff713e627c44fd8ced024a33746d6830903ae43443299058a1a3036c30c90491c3e384481d90d0a0b32c7406d8b9f1116) (ReplayFast.packedGroup 6 0x40ec44c889d184623bc48a869b017a214c02f8fa682a3004c0088015224a278443e8a4107ea0b9c89981511c2a18ac52889dd133603ec06d8e7d06660ebc62a4151802a004c00889ff0c6242a205aca4121ba28f40a880b51472055488f8a6882ab28f486e80b5147229c4891881d07ea0b9c5158a2321ea20144f989f11b2e352c49c8cdd1872394c55d8d8b06660cc47bd818b0116245440e82e707ea3fac018801500260044019831b063a0dcc1d789ab10520e4c0ff90bf04b902d63688a71103a0fd41738a2b14460054009802500220ed4899899713d238b405a8307123a248466e8c39198628247298abb1b160ccc7bd83951fd6228c414818b1c6214cc0aa8e2a816b0ed440e83f505ce28ac51185b1114637f45048a031cd2337466183331576362c1ca80b5023a060c2ea8fbc8b6317e400a80130022194c2d890d313fd38b61da881d07ea0b9c5158a23004a239440289f313e2352c092893919ba228c7f58e531576362c7b985331e1a26924cbd133076a29c41fa82e7002a004c0088d450c5618c45288a4d13ba03ec06d8e2c82a343745388a41103a28f41fa82e71456288c00a80130022296487089e1076a265c4518dfd1412280c4908e6919ba330c7bc8d8b072a0e4c1538c2319620544899c35114610546183833302a202f2870d0dd14e2290451e881d07ea0b9c5158a23006200540098025002200cc88f831b063a27a41a683af13ba187c40289f313e2352c49c8cdd187220ac8438feb07263de46c583310cb638ac1518e30a1bb005400980112266438486e513986a60fc289bc4610a1544d66a68fd4a1bb21d486e885ea1c3104420990e1013d44ce86e913190ea2172897c61314613f4634c8fd0a1cb03fc2f043bf913e25041df50dd802a004c00890dd21ca27a404c802f00661f244e582270eaa44b651a82db048d44ae3878a60a25312c478350e588260054009801110e2439288fc0310066447a893c03500661cda892c03100660f6418e5123869a0d4c890c6c91471447e1ba831aa23b0f0c1d2511b8c92266a7bbc81d07f23dda88cc35f18d1445e2ff89ce8a5714a429589bca22b05840ae89cea227086416782c4a2231aa4430510f876a2392886c21708160d22885c1df060944266218c23220f0fec7bd884c932f005400980110ca6195c4cb89fea20b004400980151335440e6c589a8a1cb439443051018eb627a287fc75b135543d601a80310bf2172c87a8a4ca1fb0c2439585bca1f716040d486e4a1df00bc01990eea1f329642c98500a1ef06840cd83a8a1eb186451850f3996202f2873d0e70b9943763e890dc865b222419650f19456288c01283091abe403a877c2db049943b64b989751e0d229e2cb860101b6229c70c50eb903a2902873c6711335439635f899aa1c31af44cd50dd8f9e027a86dc40910e2218286cc48708fe30fa865c5fb0b2e38646278e1ca17b15b43274ddf9bbe26aa85dc3611009428631185c8a13b01cc03887aea11f12cc25a8c24a0ef0f7c1f08076990f20ec41c83df07c2321a839c931100141861f783a6a0bb165c300908ea08f04fc32750358f261fba809c5970c02036c4c785baa023164c27f4ff988da13427f6c5930e193f9630386951e913e1e6018f2b8ea22cf2788c1690755390e3008e1e9c5b0ccc62acc55125537361d382890759332615181c304b533061d383ab05763e1a63fc195036930f62918488933f2b9c00c801713d525fe0ec8c3c92cb0eec3c7882891af0dac1a14561807e310c2b046d9860e33c42dc46d78d821f644324663832e043a2d4c7190e3627922b0c55b031a308a290c33305520cd2256c59d095a178a270c21b06e20922235c0cf05ca0c1a08fc88b022e0d6c40e82e10b26047c23580db0a420774184891d115633744fe884f109a1a4c3d887030e1606cc2b0861914d2138460545619fee43ac60545219116045c5fb8bf914ba18647fb89f119ba213c42686930f621c0c63f84e19dfe372c86a446ba022164c445881d08d61484270891d19ba213c34987030cf6404a270c35b09c2428480945218b26222c08b8bf717f22974290860d1a0219ec5e6847b89363542235c59311160d6c40e847b09c211aa290c88b022e2fe452e867b1086373438644e1875e28a40ee906117f111ee48e88ab19ba27f44278ff70d26302c33d870288d7164c8508c0b1fee27c466e884f0d26432c381411f8b26222c08b86d90a0211e401a849d023e302c5e280db0c323fdc4f989f119da33742de884f07cb194c3498702823f222c3d08d01108643643fc40a1999230741f280a1023e2c6a0adc0190036010a08fcaf514ce17e41da83f9103a0b84368835b023e036c4b3891d124a22ac6618dad141e228c414865f0cc23cac5d8804b1b8204b40d688f111e623a462180bd2069047e1ad8af51562299c2fc83b5103a0b843688bc30c5e188c5d88bd30096047c5048a031242259466e8c891fca0c1c71a81d7019a033c5f086670b9a11e40ad84e107463fa47eb88930a421674235415b895a12bc36b411f80960d6c57a8a67076a0fe440e82e1114620a4299811f123a24946618dad02b6370409780d70a66198c4d2899f04f623a405e839682b7056c0d688f312fe198a08fc81d076a20a4451835b1c6a4372050c5f9103a3fdc05090770bf23fdc4f98d4b1146)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27e44180090816027c2c390af0e0500d60048693006a0fbc20190eb109d00d60048035005e00441a28343022217b435684f9013e1bcc15984589c2b00242078eaf10d60d0c42f82c11c293e9e4418e7c89bf291426f8c9f14d13d863d98ed0946b28d44f44c4781e2311a7a1c58b0fdd3c3631a88129d8f03c45304e7b90e6217272cc87310c129861f78344946b16c452e80090e9a1d6c5308f17146938b60098011002a0d3436489e113ba0d6c51a90ef13ed38562ba809e9bfb165c2f141818faa1af4432417f82fe06044274a65857e08922d8c5b114d200246bf8a448b630054009801114ca16c44d54ddf903220a2684c2250695333e40b882a949321d45244a65802a004c00889f700120db48774a49881e217a51ed0ff13d128e6175859b12a1154637285510b0128c61f78d54945b194c3814a2b902e2542511c6011c31268e10c874a932f195c451498f84d60eb24c6c2c308552036135841b0759199613883aa83b7076c84944df89be29222eac69f095e177a26cc89f13461992004c0091489060e881884e82ab043c2fb406d82560694383405f8b2e180406d9013060e2474492805b1b5a1362019c0db0c02263c70f40258c2e3b1a004c01500260044004805f14d200944f683c910fa055400480110026005401289ed00be29a443e90dd14e228f44048a5910fa004c00880150066008c316806c80670f2443e883d0ca6004c0088015006637b44f08a31002a004c008898d030500960098011002a017c534802513fe004c00880151dde18cc4068dde804b0094037c06f14a21804518406f802a0044009806f13c6277430985d514b101be30b8a30804b017c534802500de2962101c12d1cb20cd2037c88921560054009801100db35746ef406b840e12c47b340258026004400a80330012017c5348ded13c2277451e8351040629742d1882121ba29c4035806f0da2195c348898d0046009400a801300de0044349899b0c921c44325851b0cc615ac2fb40258cae004c0088015006637b44f0881505be28ac5118025132e337461c8f791096213c7bd87b107de01b44d78d4b1f361c444f2406d80da1b742bc88870fee202c22082d31e99265e32b80350066280c7a18826931b1a5c8654203840628c244ec8871025080e51e801300220054019800900be29a46f689e121ba29c444e8a61101a26ac10187870e2e2792101c2df06a2036c0ee8309123a30e407b8921141224946d68cdd102a28ac5118025131a259449f882704060ef432b865f113e310c47b8c23035a3d846c5498d802a004c008891d124230e45048335104e03c407d8657004629644cd862b1a3124fe0ab8828913b1d4451a880d86f243ba02fc009006200cc02f8a3907860c7202fc0150026004402f880c91331edc718480d93561d6c52e85b18eaa44aa29ac8811075062e1fe83330316213a02fca3d21ba29c402f85b1001214d45248815002a004c00889dd0c420b6c406875914b920361a9880513e230e416f806d005e004c01991270f26091c3c281fd11ca0cc41d783ef074a0ae413840f787fa03dc19945c7900a39dc2f145358ca60d4c16f8035006200bc00a8013002200cc16d824703fa277429a89f118720cd407d80230baa296432b89ff0c4a171a2eac035005e164c31485008b63017c86e8a71147a00d401780150026004401982db0b62296426f89e30b26091c79484fb05821d2411345b18b62187c51845b1902a0d4c16f8a2b1446009440289f313e227ec6a58cdd187226cc41588271efe3de42da83bb0f0a449c52e878d221114d601a802f100a40742fc90f889bf005400980110eb22974387829d8ea6272a02fca3d06a60b7c004838521ba29c400a8013002227b41e489dd1102017c526861901b6441441e86530cd6296480e8c691c2227cc4f889fb0ff633b40928cdd1b5a26cc2de83091ef216d413f829d127e25dc1e0806102b21b9409884df0b010abe4b9880119fa22ac2dd872906110a7661c8a2b144600948058e31037e07041fd829d1ef60aba0a8c3c1113e250205ac8811a11002651e90dd148202d40048151146114162ff880482a30054009801113da05440c1c05f13fd05465388011002600544f689e906b20fd4173803500661864667833102a229743d0873682ab39f44cd4151805e00cc0fe875b2259017e01a8031002a004c00890e6801328f40088013002a02d44f6912513c221f4004834f030500260088013002a02d44f6887d147a43745388151145a266c73d8a4d224a27845208009207a017a004c0130022005405a89ed224a21f451e90dd14e20544520880d06f2002202fca5914e228c443e912f0026004400a912513c220741fa82e700be0c1c1d7883d1076194c3c2901905ce0c1c1d883091abe005400980110b2e008c3168a4902aa24ac67685bd090243c40c1cd5d146905562cd859905ce28ac511802506660cc407b81bf2076402c44c889d1c5623bc48a84810afe02f42de8987131a330c29a83990546431c2828c2280bf21f489780130022005489289e1133620741fa82e71456288c0128923123a24943b18cdd1872330c67e8333066203dc07d80f3004618b4524894d0b32017c1d783b1076620f441d86530f0a16f424084851176297481f889714ca070c3b8405f8b3220745158a23004a0e541c981c30546) (ReplayFast.packedGroup 6 0x1c3c71d8ece9d8b33bc410806700d21c8c3d78e79815a2bdc05880af01561d343f984ff0e862bba677c0ad15ee1c5c3888dc6822f045c4108e2315de33bc56b8e3b18a702b46294e3b816202ac389872f09f614042f38f1a9c47019c03487170e1e1eba677c0ad0ea62bda563d0950b0122964bc8580822f02c405787f310aa1fe2056c0b10156024476288a515d61c3c3888713015a2b5c31684d109f61cbc56340ad914a2bac3878711158e1cc45778ec5016202bc05580ad0fee201c1268116815b2294575870f0e222b1c6778afb011e02443ee87df015a2b4a563c0b1015e023c04887f30ff221b43ee48a58e463b1403488a50c662b5c567874f158e2bba452c7231d8a02c405580691cca2b1c577874f15ae18b44524ac78e463b1405780ab0e2e1c6c71187450e8639e45618ac7100e092a711c0b1015e019c0348e231c752296452847509f544ae31980ee9ccb11c42534e2f8c923baa6f9c1470c9d32a61138246959f11c42524acb88e22b8a563c0671ca207ec65440d192a224ac62d40ad815a34ec56340ad95de034456f8d3915ae20841788e2f015e02b4033806510c210241f5845b06f2045e3ab8ac281a32bbc7328acb159e0344047808d012201a42e881170b2e2b6c7758df315ae2afc258860b1ece1a4c4858edd0c912b3e05780ab03fa081c56183790495045e7328acb05be2b3c430885f0f862afc5798a2b022e1a4c733c9951c31045e2fc81170c0e2b9a567ce6515960b7c1788821015e02b4033806507de102456783eb1032116c4a8892b1ccd38ce7a78222996b38cc65a4fd985c63f6265accb515ae44ac73acaef0e1e39d2896ccf7109532d68958cb5131644bc5758aef016202ac27f84a9225a20144f88cdd00b6177c2f287fb01e2213c1f78abf1e922b2c1a5821b0eb62b0a897c0b1015a1a4c34b870515cd32d68958aef016202ac65a84ff0a022b6c2548479226625d44fd912ea267165c8958aef016202b42ef86930d2e2b9c38286530b6e33b44f9912f900a44b67598abea257174439c80b1015602443a98ad71ff313fc7fc8500a24f100c8928165185544961b38318a2470b6c3f849d986e2202a2edc7ff0bb520be40b8d4b19da1fec32b85b7210203744ec882e94cb0d1c5328344a24305cc63e911f803e03aa881c31b062e05c48815109862e44161e583cd00ed440e14b8076a2030ddc02850ff8c6e43e602884faa1eb0dd48288e43167d43c631385c4a1df15240ba8076a1d743843408e151b96439e1e8883aa1c320f441c83d31b9543762c9862f0e05434e1da83bb07fe250c71550bd9e961b7436f857d02b23112857c41310c142a643590a58fb6428e208885ea1272b2c00c8017003627ba83fcec3196e067c08750779102415616d87f8a07f199c850503d8b26222c38649d9850225fc298879180c627643c85027a17a192a4eecabf0032006c00b89dca0270b7c64b4fbd95560d2a7c6cf8b06620ccc10380fb162d3e2e5e7907f16f532a605780ab048d13e60ef84f8990f117c65440098012321a7acc00920ed3c8e00490a282b700240ad439180120e42780c0091f1535e60048d789dff002482a479d80121e726e2c0091b890a8600482a09ddf002481349198012246204ac00901292ace0048ab28127002404940438012010a04bc009012d011600480449d5f002479140478012011a716c0091eb1387e0048f009b6300246d84e1580123bfa704c0091f19378e0048de29bff00246ff4def801237ba6e5c0091b95354e0048d529bb700246ed4a2180122882680c0091a0137760048ddc98a300246284077801201da69ac0e90b9934960ba816907512b8e2a384a494e314e428c4a6982ce052252ec67b21a12966143826e94a305ac22b4a4d82de06da522c1690295261600489851bba266a520c319063a0ddc0fc4a3d8d2e1b724bfc48708fe25fa51ac1b50e1127862c984fa8d93178c2ad85e08b630db42018f1680df0024022804305be0b844f781c5134100560ec82e30611004e1b68348802303ec0954009802201bc004401180120054009801113fe17e477745879c12322227cc9650776349226fc197022100be3f08708801316c452e802f00120054009801113ee0dbc1b68a3c823f13342fb406d8bc607f4078834a80631a7c484402f948a002400a8013002200bc538840f1a6a28d2017ca4521de00540098011135600bc26f8a450b6229740048015002600444ee8031134236dc078806d2201027e0d8845880db005400980110d9222744f086330c6a18b45268a5914a2195c6088c4f1c3d00c601784df148a38b400a8013002200c453486c9113a278431986350c5a0b841da8a4d14b2294432b8032806300bc2d88a5d1c5a20144f9812514ee4482017c4df148a38b42d88a5d005e0054009801113da44944f0806d14e234844f4880513e604944ee803114820b8487789ab183a0774571811f061218bc06d8a4c806300540098011148a34844f48e2d00da29c440289f119ba27ec6d689f30012100c6db8a070792065c018899311021152036c009081e3abc70a819f068900c600a80110026291489289e109be0024018862f0c52293452881110b2e36dc520803585c220744a84031948a220c00a80110026277489289e109be38b40048031006a027c1a280f1214a293406d90af00d9)) (q (ReplayFast.packedGroup 6 0x9ba8d8c173063114ae50b89b10d2e205474786571ef200c43de86dd1e1620ac4c48c230a560a0c6215007833e401a8d7c0650a2201dc33681390c9546b6085834aa357132c8d4c01f0221469e3ed8864a2c3065c8b047eb8e0e1fac38251a582d606d28d1c13f075546863a68b50a33f0ad43f9519d897e17ba8cdc7b316a546661ac8b3ea32f222c89151958842107c662519388261044662519185b2116a70ac0650fe21fbc16c85911c2a3404421518f8212024a8c6c19d01952b1e32b8697142617ec2cb8815142e285450d8e551152352c4d989bd139e177c4c4882b147a121c0ae84b50f1e2b1a120cff900ca0904028447d8ac611f28c5ca15185146261fa82e706713aa640a8ea8a30f019437981b31c121fd28c2c2171bed460e09a86dea303165c5a486b9169545fe3168aeaa2fb0854124517b8f623a9a8bcc951142a214a753c8171d4e3ac28bbc5fb15f545d614983a4a2e701942c98635113a1c0c1bc80510a0213fc2368c6ea2e30b9c8b4516f96820b9c59f516d8a76146a8b5c59722d3414c4135167970207745924a97952e2c8a8b2c6510c9205a40a4516380e21a428b0c0c90291457e032801702b5457636a8bd8a2b70f9c328864902d215143485159842e0d0a8abc17107d945561b883ad039e089207ec5970bf6325c40084b5096624c407e5153883e45328a8c6c1229f1f5442e514d8fae217a62acc5518b5452e03280190036005c4f6514989fa13fc29f84a6a28f077467951458ea22cb28a1c2c11ddd450608685f09ddf0194777482f860620ba050c2f1014100161788004914f0b7c453468b80ca059403b46878d0e01cc3454761902a1d82417c029105d434e1de90d28203036c08040a184520282448c619112125fe015897ea11f00fc84741358c0204d27f5c8191fd5403e015900e800b21140024fdd90363f72102c03d0409229e1a888a6a0830294820500194be40027c0c3851f013c4e40e8f12a10f206484350bb8c1a42ea25cc4650971388e40c8e229577207455d4f15903a3c52886c36d221930f62308c3c95d715ac5754acb8e5e2b2a52cc1cb14b1198e06486628b531c5c2d4513f89fa1594280513d80ca006400b801b13953b8e0328ee289bf032426f481180ca2042777c0191ddd44ee5e28c0f15e62f5289ac8e7132144ce1e4883ca25f195c679512d9d2616f4887c1d520bd425624f85cca0fb213c1f78d2a9ecb0b9c5154ecf87ea3daa75ac6571cc53ace00e81ed1bc53a6606685bc9d1b0f6429a4e8788320d0a653c5e5194e369a740c01d01d139fe6f188b7003a299273cc657226a262273ac819221d398640c83b5127d390606d8351060d38fe34d89089c770fbc1994e2f8c7a172a714c63d0b89388e1da88289c0f176c70c4de1839607e26e3c213068535ee25a8fe49a931f0c43a8d3f8812217a677c01d0392378a65ac2df066931a648e8c391ed522e616f88b898a7007c0744c119d42213257fc65713112bee34b85970cae177c7b2898895ef14cc29686e495e717ec6084aef942e22a48164aeb88e61332573c6970c0e316c7468f4895bf00740a44adb909e2b5e0c485e095a719844154ac38cbe12042db4abf839e0eb24c5c0f90d421782058c36d1e2d02be2af907c815b016c66e8d7a815707b418e408f8f7a394a034c0eb0639019e28b864880cb023c0338aeb015a2bdc0348e651d022afc4c58aef00ce2bac034808f1cca02b457b806515f602c405780ab0eb22b5c27d874310fe1fda55fc98b15de01a4033808f1cca02b405880ab0c7238fc31f498b80ce314a45bc31b018a378a448c35f18d2036c69f4857834e1b7a08bc4750999024623a84d0811f02440348067011e2b3c0568af715d602c4055811715be13fc2618e7e822f02440568af700ca2bec65a8116812301a4033808f159e11e40568af715d6019457d85f90c5e18945738adf157e33bc5798e610e9a2bbc759880513e627c46c28cdd0e5a1e1404881179d0e2bfa048c0b1015e1a5c40d912c811f019457d80671122173457585c5116e02b457b87171cfd019e387871100ca2bec0568af7016202bc04780911d0e1e847674065815a2bdc05880ab0122019c32988570ba23a644c58aef022e2b6c561871309a201945048e55137a11e43a98e0680cb2b0c03380690e222bcc40b80651042262c08b86910ca602c405788270f0a2b4c44587f89587019c4c58c5315dd262e39c870f1315045e0568af715de352403388570ba20244577811715d61c4c26880b10156127c27d4117815a1d3457b408d828e0eaa033c067015a2bdc4108069011a2b6c2e2811715d62b3c3a68aef1c4639e208bc0ad15ee1c3c75a8aee811b045c047808d012201a456180670b4602b457b806915d639947404067822e023c046809100d2019c561c7110e26146c71740679042019a44dc3b5060d019e57580ad15ee02c405780ab00ce01a43ac874d0eb62b5c5778ac30e2e1c6c44d8e231bc21fcc3a287430496091c27d81fb1cca0dcc317888c822f02b457b8821011a024403481171cea38ec5758dc71c461d647148ad70dda1b343128e651c81371e0568af7022e38ec6e34ec586da0d1271dc0ad15ee02c4057808f01221c3c3888aef0fba1d4c56b8e3b0fe539d60568af71d8a2b5c3a98e749d8b33bc08b80b1015e023c0488ec515d6) (ReplayFast.packedGroup 6 0x2e8a7c5cb631f162cb2985c3d706394c265c38b5505c20e52983c29900ed4c1645b834684fb09f4517530396ee2e0c980c75716494bfe60e8b8aa5fb2e6c7b08b98a5f7027421152f98f66214a97bc95708de025a8b3d1671681466e8cd8b50a5eb301c5b88b5717aa300458e87b311723a4442952f38d6e006c00b8eaea5e317c42f792efa2be042c2628046a37f301c3d98c008ef7337402d884f0ff61dec40d8baf17fa46fc5e852ed942a213a975cc1917394ba644087f4a5cf4b9c40e881b17094b9e5c5881f18114b1e06392c69e4b3c945c4881f180d4b965fd8bb50e9e300a971cbaf0c2a2f02970c07300ea0fa27c3cf8717f54b7e2f384caa5bb2ecc3a98c00a5b7106c20e8018a5b32ef45df92d78ea22caa969d2af25a54b56557881d17114b4e95f8c0ea5a3222c3fa52cf8842107c00c52cd800a4b2e592875b17014b2696280e703d201da963c1650291306e60d8bb117a6180c5f64cd985c233627f3cc0b1fce2cea8ecd1d916614b161eb92c386ce0c5a960cb7b0b2e2de2953d2a717794afe40a881b180d08be1178c04a57b2fd43d98bf2a57727c466e884f10362e6a95cc37724214ade1bb8316a56b2fe4600875116754ace6078bd50d2e2fba954d2a917994ac65f48697179d4abe40a881718114ab65e9869717d94aae16a8298982b30545fb4aa397e22a8c60652a98d2e2f9a953c65717cd4a9695292a7161a181c5dd52a78bf6180458952a597962edc3098b0ea5470b7c19852a1904e4a7e5c7929d8cae2e5294dc4ef0a7e128a8d1d10523454a6615f842aa15b01cc03a83ea9443220c8568a20a52f1c3c2f985f10ae2045a92fc01924bd43a644590e8a52b14fc2a2870c859f0b3c2058458a5270f7c3d4883a9c0f26544958e06a523409c947c9570c9d341e2e685c5019a17e46838306a51b1f143e3915ea2fb07948be528b85de25323e9c7d310c94a260f7831ea50f130c3a55285857e088a941c38306854a060cd83ad1f260a24138526f844249ba8d6c017044246b293fc045069549f61da8e2321720e5293dc3ad05720d2a625c7d1189549e6312919ca4ef085c1a55275883e108400d52738b962a3c07446e98dda1ba42e25271a4b61b0c93851ed8fb247b249fc0db127d49c692d86c1002d49be1a591ad1bc5498630c86151615497692e9260a4db0434206834aa4af1324206840b24ad49ae1b69228a4d3100c1d35267996e49960858de2a4c705ac0db5261834215d4161925f802e006c4f3525d8aea06841618018a4b7042c2fb5259881a20441b3840b22be0d1a92bc019249949563e587cd22bd494e3fb87ef05220b72928c7c910ea218a927c3691e2d493626384c9002e011a925c16d0369492600d80170032008a923c221054217da922c8af009d490e0b980ea82b71f443e7815aa4830da48ac523f80ee12842e24de38e361c640214a0f9bc603ac03881f891cf239c507523d8aca132a91dc221083e0d0a91cc41910c946be35591aea46f1f1c6cac2d10fe51b866ca86e082a3432c74988a70cae196432a81df02a148d62cb8c96a463152443e923108ae05bc03b923385160e92918c549052201dc917c169074d48b63c181d304dd22663dc8898a4573bec42f87cf22bd48a610d8346a44f186470d43d787ae0f5403b52259dbe43c40b8854700ed488e3258649027e144403b5221910e34e290fc37100a1487631385eea43718cc44a510386d2440a90ccb0906b22d7263fc70d18fe1c0a90bc81f16f948563198e6aa42719f4704521183ca0c5a907c83d107248363d38f58a4171f6c42f5209878e0f1403b520785be28aa902c3d307a201da901c83d10720f4c1c8520190d243827dec4191f7a21928ffc381062d43ae43f90eaa3fb100c1a151fb909a362c70151f98f8a1f1c00b51f7a3ee2ccc3aa8bf2a3ef1d343ad8b34a1df2fe43ad8b3a80cb0194877510180ca4402881c065220544260329108a1ff019487f50eb80ca43aa870c06521c1002603280089eb301947ac4f2380ca3c8a0adc06502b50e4603283909e0301947804d7980ca35e277fc0651dfd1e76032879c9b8b01946e242a180ca0a8248cc065123100660328018802f019400b401b80ca006a70fc0651c3d36c60328db09c1301947044de580ca37926ffc0651bfd37be0328dee9b9701946e54d5380ca354a6edc0651bb528860328a209a0301946804ddd80ca3772628c06518a10b2603282c880a30194028405380ca014a4fac06513e901de0328076a3eb0a0c1df4a4587560e940cc8a44a3e7165c7e28504a3e316642cd8c5ea3df1f2c8f6c4c10e9547ae0328eef002e006c00c80470e9547a63ca8782a3cf0194339866f00ed479614981faa3c701947ac883b23c30a5418e49d780ca006c4eb4ed580ca1af435f8ed4a3bf217c8a1834aa3bb151c2a485cca3b717b478f51d996ce081c5f451d780ca1abc7c2885d083a27d42f7510580ca44128eac17507d1474e14b8295063d474632b8eb0a1f3019487c402f8fbe00ba6c8c065003636428e7c56f239b194466b8649239705a48b051c98be2471e062810e9f2706847c951c580ea07ea8e1c5c90b9a18bc25251c180ca19e433e8076a37f180c70951bd8cde193a8ddcbe5102a2f8a8dcc755164946de0328019002e006c4d051b3a3661e0a8dac7c30f06217c8d9c71f0576))) (q (q (ReplayFast.packedGroup 6 0x3f5c42754b3a10e3f5a4bbc9770b0152c69d38ad90c222b92a55c3a7074a04fca5550fb92ee43eaa57c0f1025552b61b384bf09764964545936ea957099c03b54a98a22152a569c3bd15a537861438de0a94f198488a882aa94b155c89b45278a4e119425b850b294725ac4ae45d78ab6175c23384b6a9430f24421549f831e52760b181b4a937164c3148702a93333243bb54978cce4372a2dc40328b5525608584bb008d49869308b0d0c422e8aa49d2590689440e88192e1277952465c187b31709523e07285cca91b1aac325548b8ec62862868c7a10cd64342a44cadd153226a28dcd1b91705521ea3b91e71f7152165a2835316bd520e5a3835316c151960739464a9030ed4170839293bf0d744ef547f8d42214aa3ecb2506ae2d6aa3dd20924d148ce1e29232a8f3479c8135477a3ce192aa3ad44f176551ce1038336a8e3146c6f9544f9746195c5d44c2da89e30b2a37c6bd18d551b63e787f4a8d70f446285349882e105400c477b99ba1dec9588f61269151a61d682c5028a0062a33cdc903ea31424b1c963109951968f385cca897051ca25883ea8c74e7c2e554618c96192409f850f00ed517e0a3883f1b9a0e9c32891e7267605d4a2ec53b0d21516e12783a493af005c4eb54598032006c00b92490c12278a99dc669267545d68ba81f6a8af2bac2fb411f8036457c08f5455a0360eb2a10c4052841514e337931ea89b496ca2654519b9a479aa27c513012d505e289801aa2c701d48b1540da82e1844a064f4d8e261c5404a8f4ca89b50fc2fb544b8ca214ec8829449874e0eac15d8270a88f435403b5445815a4002a21c29307d951064e589e90eaa26aaa1fc7130e2a010aa1ec01b028a1942a1dcec91741437e86f8076a873441403454378df6115aa1acb2b040e2d829a7c58b269d504698f8287282150ce02380430be950c616c9209053150be90483a89b8b21f46e2542d87a231daa15c7b31d4d50a635b86bb00354d1e3139346a84f2d9c32b8b60a7d74fac5f55425874a0ac42295423975e1d7459b542185a6115aa0fc5fd0c022c2aa0ec7b31735506e16d836d08a14dce5349372a8330e0c1a254179746186c5dd5415968e077459552e3a5c62ebaa09c0fb1969504688283a485970f1413082caa81f085c162540d8c2a2ea2971cbc117fa2f44971940b8b2e384aa04c357164d501e2b385750fe950164368efa9d9b3abc55946478c8e3b32a01cb350f662cdaa00c5971fb94ffe61c8cb4a6af1f4443a9356a7fb19243258539027e01da9fdc043008a0d341a9834913dd4fe61e88840a7ef300c59e875717694d669ac8b3aa7eb099403b53f384da0eb29f8cb9727df1e1c5cd53ed89424c7a9f5c65717814fa63ad8b36a7cf0514355864ca7cb2eb43048bce956f027455b53e385260c629f0c22106854f7e9cf8a64a7bb285c71e53dba6ee4a444ab93d981364b1a9ebc36b0636073453653d5a7362efa9e9d3a517a94e6e9cd8c00a22321bc88853d1955e20aa9e7caaf279b20ac9e5d32d16e94da607d8fd2a0b34da482c860d17494f26777915f06914f1e2b884cca78b032402153c397122dfc32b8b78a55b4ab46065069a0d22f1a165c2cb05314f06021804500254efe5bf869716f54ef61b48316a7773dcc4d253b9830a04da9dbc05306fa090a9dacbcf1c322c5a9d9cbd11c322c62998cf2717a62f0c3008b1a9e4f4cc479353b1872e0e54152825ca6ff20649bf53af96f64e9445153ad8f86218a844c89f21114eae65e8a36a7532d7c7098b6a94a305c452853a79f662b929d2cbcb0cae2eda9d1c95727061af443153a185ce2dba9cfc0c500854e761c08a6ca737195c5f4539986a60d7c5825397970230a45b4539597062aec5b55393802e44f400c874d13694e465ea8bc516ae35a458e538f8286024a9c6cbf927171d34600538990ca4e0c324538783de0c5a9c2c6a50bdd4e0e2b7895685130a2418e5381836240f29bfc3b5072d4df62f980c51d5d4dd60a193749cdf2e845c88b9525aa39ba9bdc5f326f3042c38f8042a6ef19249b5864ea6eb1c7c0495373a58e0c729b8cbd51802384c5d9516f9dc245ba9b7c3450686010c10e915ea6db0fd45b0536b83364b1a9b4cb0f0c122c2a9b3c7cd05a64b429b2c22106954d8e5f68b1b0c262f0a9b0cb8907ea2dc29afcbf717621d7459c535d8c4634629add07b094a1514324535983ba2d5a9abc2d30fe94d5600b8148a6a7264c22b5351972e3ac45cd534f8d4e15da9a3d21d268e17ca9a6c2bb056a0a62332c4150cc94d2e5b48353169d4d265e8869717d54d1e35b915ea68b10ac992c1a126494d0e33185f4a6571c7c995528da2be4a3428a8782a6831ae42f7533f983a46da85cc819265a42e4451533d970e228c5aa4ddb90fa376a99dc66d00ed4ce65e2859717a94cde59f919b18514cd60b98175063910b604d842ca6670da418d4439887210ec38553318c3217fc587532f90d6376a85cd0b907254cb61da8b42a657032c04953299f3e2e72993c3d7063110b604e842ca64b026c0cc89570ca14ba616c92e8a6470b9c8f9532182d206640a4531fa20a0c7221ac435002d4c760cc864aa6372da41ac8b14a63320fc97b8648a62f005c2b68df2a62b3b7c31380c50be54c4e5da875318054c461eb868ea4fb0b8493e530f8cc617da986c6090bfe) (ReplayFast.packedGroup 6 0x3142a2854103f232446b38235057e13ec214809b09a1244e5ba8b8f069a30741b88912ac332e3c5cf8aaf279a282472a9614ac2f1d3c5855615971a2c2406d8024ac274f34504961192e258262cb8b90ac03284c5d954bbac022e64329880b2c1234e4a5d95d51701583e5c08751164952ee5ca94bb069a583c1bb8b8f12272e8496a8b9f1d9245bc9e7932d1412280c490897119ba330c2cd8f611eee21341c98395168654d43de90c71abe244ab07cda1172d52ee1b5837129763684af35609ac1a58245ba560d86d60dc4b05cc1d16e958265ca9607973258165d08b8f173e2e5c5ae8b9114862b445638cb8ac070b9c82956018ca6332c405834d06ea0de4af395e12bfa57eaaffc5490a821fe2afecd39183a36845c055fba2de57dc60e92c11682459c6798b06abf3303c5ea936122de29ac55a8af9181e2dc459d92b316ae4b541a780fcabef30745bc55f589a213eaaf9c74f168957c600f95990ca157be0b3864aabdb3bfca8c8f58abd739f43358d0118f61922af4cbb50eba2cf2a90cc510cee19d41b88dc51a020b54a90845b081a06daaf3cc1d1705405e80b85b6aaef21ec3358e7d10723d6429e9576abcb0a5418b55e395e62cb2af0cbe72bbf1d4459855dd90f24a4c628920ea41b483441e55db87de22e2aecc34f06b62c12aebc0fb00bd57563a78b76aba7192c3248aeb261d574615f8226aaeb55d458e55cf978e2f5c0198b1eab9b024c04b80951ce5572e33386310b895726258859729ff081ca7f55c7822a032aae2d39f14d9570e146828f0639555600b9554ab8321c469b54ff9e0e03ec1aa94ff133956fe3ae8b2ca1db0b9c87655bd92ea25caaddc4b10d2e3d22859d0b316594dbe92c936eab6756cc2f855b986d61c7c9eb8a650e3a4e7aadbc757166d4b5e96b8bbcab6b007c087536da6da2de2ad9c5ef15d6472aad8cb6905ce2e02ad7cbd70f662f42ad6cbaf0f662ed2ad5d2bd17f556a65e087b3178d569e5d98757167556965d187571655568e3388d78aa331eaca8c5583ab06218aad0c4211dc5472e32491cb0ca1567e07d835506695676208841313ad45ae32b916aab3740845e9504b971e412c5a155998ade146aacbcbd118b62c62acac1f32665564e8f98b90a5f7026c97d5591883e2192ac7c09b003e144c0a48650ab1b0a4cac5c16700ed244e4898136ab132d9c5b08b3f1c3a2c123cec86b0f39561e43b8d36ab0b2e0c3a98b76ab07199cab1558190ee42ba8d7d33b235e19228e7c573239d55fe56683beaaf30b0c20991b700360064924801721262064abc89feaa8f21841619546a64f0dcc993557d8822104c8a5557b97122f145ea8b712af3165c173894ca4fb206493e55778a921922abacbc517aa390c5ab55738fa210444315571902e209aab7c41d28be024aa9cc7a51b6204fca3b51b58f861e4c8da95390fdd063e325870902c7063c0b19354aadb07d48f38e28aad7059c1f455698a761942ab3cb79286a3dac5b05565998a0ed48db548190325202ab1c64b0b9a066496350e798a21ea48735561903e55628f4c2bb23d21904835555f90d254daaaec59f0d32317aaadc421083e51bc4eb5503903e540aaacc2e712a1555e1ae8a76a4572edc5e591d117a9477e20c922b23bd555600c801b1369554e9008c510f520f44638554baa962eaaa28c64328a155462e68a6d063607a48f3554fa7d6301aaa6ceb1172d552e5f98bbd28162f32739d355003639caaa4c41f10bd551e210914aaa8b4d4495393eb171e47445ca554383661c22aa0c71f012954fe4f98d4b16ea377e9968ddeaa7b192c96385ccaa77005c00d89f6aa7354dc35e8594a36b01cc03a91b4aa6f1f0c42e553599122d0a3c0c1470f020232a32c07128c954ce35c885ca36b46d403b553188261afc431552f883a4b6c00d801713fd46d628891b4aa5b4ddc2e648b5916a2562a95d01b252154a630f86191775549e32a85bcaa4b2d3430f8b02aa472d041af8b06aa43314441882d508a5547e15c81cf044d54760a38096aa371ffc2dc55198cea20e2a8bc51124095456286850f09a1544e5f48605179d3f8e7f18beeaa23186458a4e3986a638e2a87c65b131105ae0b5816d063154361b684030691542e05d80deaa134a44a47550780ee07bc962528ba0164a2c447545d8ca205cca2e5029834240a2a82c2bb074d540e170894caa030b4c3e39186a9ff24c419b54fd84c20e926ffc6711bfe41ac41c8dcb1bca059ca7dd2910b9953e63d483db1085267e00d899ea9ef38243e38262a9eb48242028456a9e7007407554f186e607bc12154ef975a2ebc79fc81b1e7d53b61b68dc715164f02a75cb7f05c22d32a74cba50d2e2ea2a73c0a9014a1b92a72c2171ddd0bf617e85baa9675364a5954e387de538616d837311160f5c22954df8cb61e344c44e578b7a16dc06e8e56a9bb0b7c83754c98f325322a6dc3cb270d53663c783b71eb5535e04b851aa9ab209c71193c2a9a7222c4d354d1a676488aa67c9ff0cae27aa8c6d45f231a005aa66d1b100ed532e09f8650a347468c03b54c987960b5c13381ef0531531e0a294c59b9a51daa61c14728be35841d686bb04d6005a4dcc063188625f46118581137153068f39222a97f4414a5554bd8f2e14442c7849b0cde152aa5dcc1d170152e600b8d90a96f3d6442054b59212)) (q (ReplayFast.packedGroup 6 0x2f5c58783f5076a036c1a88307123a30e46ae8f8a945b464c444916f145a575c5668b8316f22a249608b4116b62e145838a2b0c02036c1a880fb11c224ac4ca812d01ee148465a85e30d9238c410384b12489575e4449193145a45bc87695d716a22dac58b83b507ea3152aebd193111228b48768597155e45bcaeb8b3f16a62c0c1fa8a2b0c0203ec49589950666178c1a684b1102618d45a255d78b2e22241da95d7160a200445589671aba2c8aaebc3b50b2e22241fa8c55163228ac49595d70c6a2c2c6ae95f8abaf204c6d5834d1f1a2c0262ac0db06a2315297ac7b31456285476850ed955e45bc5df8a4b15b22a545a38b6126da2f04ad48b0d076a22e41a8892b1cd2049449c8a2b142e11ac64494810b3a214c0e082570d3e1a846124a2d955e45bc5c58bc716b22dcc8768b1f076a18d42c98351145a00ca8c9c88922de4444ac08e6b2ae6202ca378019002e559400d8635069a464c849924913ba27fcaeb89e29b233644489805f2afa303c95992d50e224d8497a557d910e2184a37957cac1f390c58f55c9ac1e2f1a6c8d16f1226017c6c88aaf0e2257245c18bbf17d22f3c6018b6b1fe232e2b07cbbb168e2d849b68b0d19723a4445c55c9922645bc6c895c916fe2dec9608b8b170a581e34b8fdcab93244c8b78d9127ef345c60e4eb7925622e26c8c88710c255cc405946f08260d34ab2801b2326492400c801713ba533c01989fe92272e7c02f8d9112263ada981c4b31b35244e48988851d1235b40299605260635b4029960527ee3b245cc8b8f17222d745848b8d2b922c9ab02c1f306ee57f638a95fb849a09241688226abf31d5c58050eda1da300a489d11110de21746b68912a93b1c24a4e864c9d6f36444428e891d6e2764af9cb992b832e34996c757164d45ce9808b769d6f3a245c8916f110a202c1a68b75171e2c245c68b5d16864cb4aeb4e89910a42aa6c8cb9f16ea3a246c8836b18d35634634864a9b23017c6c88b8f172a1c4458492a51722165c5cd8b5d17421a5c7224e8996ea36445c78b950cae584a6d0d2fb10c906e60bb819303713646436886118621f3c3e895a110da218402f8c3112271f3c3e8890b0846066432586510a760906389851a80bf244c647805f17f2300448982412c3a22248b9424180be244c6c88bf91802587444286350482204a6c8c05f18022fe4489886f101218d4b0e4d69895215e427b405f92262214744834d1b2235a41b7917306ea0de46a3916f1b662e045b48bcd169e2c545d580fb076a017a6b4c913110a35a431588089ad32e5c489888510123a246b48371122618d46d94d6992263a246c88da117024b046b48b5a9bd72c943ae8b769ad32dec5c18885160e35a45bb86350b2609043859111186251bc0c987d1236d35a6300848509621d5c7838b25132a0ddc6768d69168136865cc8b9712263a246f58da11d6e22142c982410e164444618946f03261f449244da19b2220641a68e6b04823684b0b4241910a164c385870302de4cec0da809b01320904abcc7f90fee1e643ee4deb92263a246c886d11bd618d440c9617069a55e46d0d0ed1d923682abcc34d22220fbc6d0d57922de0ddc6d055798b2e25444958c5b0e9e2d7a6c8cc8d0c6a3642aa3c2db049609340e491e503f6116c14a8f6ea9ff12c4a7f51b185b6092c12681c9044e0b0415f87f70dfe1162876d069176a2f5c58f8b73096243b2744ce8912253efe1a88b089d1322144054d919d122efa634c65122c614ec8ea91b10d21244e489886d18622184a3787d1101639ac1a693d718d257041ba83792afa104c8c99579002e006c8db8019123a364453b89b498d3244c436886128de30c43e88e6b27ae202c1a683ef12163c946348b89178a551c5ea8b710b2e0b9c40089311f7d31a6489886d10c251bc61887d11cd64f5c405834d07de242c634836b06ee3c94af98b83177e2fcc9ea8bfd179e2dac3c3859722e157ce79295451412280c7348b912ace165c4a6960f28af0b9c5ae4c69922621b4430946f18621f4473593d70f62242c7928c692a894f5e316811f03320674a2b865098d356848b7842318d20664281865098d3282450589710ec631a42cb8bcd18f22f42634cbbd18f22f02489cc6917322e546348b9f27ae31a4af98b8f0cae244aaf9c3772ad72e5ca5dc751164d37ae3a78deaa7af4f5c6348b94a7af31a45cc8c69173e52ec9eb8c69171e203c32b862d2be552ee6348b9f27ae31a45c786572c262dd29ebcc69173231a4a5d93d72ad55636075831906364b84ac653d7901e18b49eb95d2aad731a4a5d960527af192c075831b06324f5c0f7956aabef195c5c74c69910e328464f834d06f20dbcaf395f717de2f9c5bf8bf1169a2cc45b391d914ee0fd463455f7abfa57dcafc86572bf503f61a880fc81d7031c0b280eaa97752ec4438b99172a586c40794bb110e194c48996072c36203c2f791632976221c8ea91012b6612ec63785010a821a440b99335039a2902b0ccb3d1fa62c8aaf9cb972c3257cab0dd4bb110e586c5cb561d8e9e2ecab0dd4bb110e581c316960c8eff1ffc3bf8318ac1b1d3c5c64e899d122ef2b03d4bb110e581cb02960d101d5816b028b74ac0f201c5ba86370ca62e3cb03961b2c272e8496a8b4305c2584c5cf561ba2c6475418c831702e603ac348801d003e) (q (ReplayFast.packedGroup 6 0x3f6aad80fd2c213b1e208914c81fb377434980fd16f62e249608b7916fe4f0c9d78b8b155e2c1c2fd8e1d2196261c5ad8cdd00b60dbc6d38ec720594ebe35e86bf2c7246da07ec2f11bba1a4cb1d95c91afe03f45eb8bd516c64ebc49b8aba81fb03f45898bef16ce0ed445340fd85c258fc5358af9156a303c58e936116e2207407e563f8b2e415ab1ecb1f1c322dcaae4c887176e57244ec8c1cac771a4c35e86bf2c7249244ee96272c76424c1b7840f279158ee45383b51bba452ab1cc4112c6d589e00b801b2c4d58de43696358fa2217ab19c017003600644f156318ea22c8ab13c01913fd58465ba955b171e589c349963105c20bc45cf8c1d10f2276427a92e7174238f4b088a16ac63556cb138b8f10da1afc35e8693254a2e7c5c88ee31612165c3e88c4b083e47a45ae8e45173558be14787f49f6f21e47db8808ac4f2dd45c79627172158a63c287f0ac4f165c82b8b94abd716742598c96aaff11343fc555baafe589c02f95eb17ee288402f8c0b00be57ac5fb87112ab5443e06d905d221e0c2aaadc05f17862e1c1708bd30b2e20644b88a17129a280c5ff8ab115ea299c602955b2c523032b16c2930e6d58a61da881910522b4c7b080310f161e247eb555bac4e55fc445805f17862e1c1708bd30b2e20644a6891d076a556c5b78e41163557aeabf962700be2e1cb1488832bd558ae3b1894eac530b846058819076a2f0c5e98597129a24744c38b1b01b64174394830aaab7556c430562780be2f0c5c396232afd374e2c78dd2ac4b037432c85b8ac472fb45e9859720ae58766ee8c0aaaff017c5ce452b8bf614aa7cdc7b91f3554863359520a1730bc485c4c5585be3152979c6bb25e5461e20f926e9c4b06848c34837906e3892995c71d265548960329224a24f0f348934df590fe4a4c52a920e9443220c5108df51a0136ee7d98dba93733ecc4dc415186a2054285ecfb3217914ae6ad852aa727006c9c955479116551a8c6c147231939be4228e6eaa4321f4a9054d180e2534285cc2e12171028642280a0920f12d448354258cd658729b7c36726dd4a0651f957ea4631014a12518781324a0241bc83724611bd637a9186a3c701d48f150f586de43d2a80c6f52a0150c603a9430a82301d4a0853db8b864f6a98ec1a12639473635c91cc9c2b222c70a4e6185c2398248cc221123153de03894f6a81717f4a0555818d6a5602a78c2d529e14ba63d492e8a6ff0b849bf53858c464e1298bd317107d336640c8cd8a44b0a5c91242cf86da0b3a7ecc35d1fb10a8611082a0a9f32204a7c557390ea55caa52c6710b89148e29194a4a5d70bc497552df86ce348a82cc80320b14b562b892dea26f148c89b51218b86448292ec84525a929c642d925c88df11bc5384065852e019282bc2e10cae206482b417b82f604dab10c74d172d587e601874d17f557be34b8f3eabd3108473940b7816e4ec2ac9d053279955deac98b9ca2ff17c48bf85f6906720cc7ca8f58a92b2d345818b3f01f62bca9dad3b516d535e631685f1292a17ba61bc66b2aee39f441c82972bd657bc1f143b3abd22fea02fc3b300be21e4aee8ddd186e41ac33584f513b2582a27ac87920d61e5441d8c512bba19acb0e828f0fe21f1c3fc82931bba202c404837b09ea091c38f8226986f017c43c8c370cd639f441c95ef1b9530de02f887910123edc61b8d392c3a35e27dbc8791dfe1e8441c871318a20a4c147873725361fe261bc3b300be21e461b8fb70cee31446e5883b051e1fc449387dd1d16026416182c102220d2ab0ec6750cee31446e5883b051e573ab0dd5e117d130de02f8ddd2bba21e461b8d39101635e41bd86750cee314416b8dcb2b9f1fe44938594986f017caee916f07664b9c6ee8b752876577443c8fb7183a377461b8b8e9f6f21e46bc4c379bba194c33b8c511b960b5c41d87f1124e0ebc14987b10fba0b04122834d1686573c4268a17124225c418385971f6d0ece02f8c3710ce2184161946f1bba56841d95613860e540c48e43b380be37744338c3710c20b0c211819907655836591875d16bd579e5cc957dac1a2e5aa11d42317e90ecea37955f1af2194433a8edc80bf0ecc647805e98d3042ca1f405f80be32cc634805f076655f41bc83750c5a45ceaf38c1d22e555f643893d7a7ae202202fc05f076631a4b0988070e2221b42f880f12afa0dac1a68ec996ea2e847648b5d25fa585e7488fd2ac27017cabe8c6906d60ecc404862d2bf22e62abec05f0e2255f44369612aafb017c38883b3101217e49eb8b9f2afa2e3a9ebc85d10c251bc3e893d6ac272e7c5c7957d172a581e3098b0898d3202c4438c68abaf2e0cb02930098d331a4aeb55f980a65814ae055d79016221c02f880f0bf22e3c8c98711173e55f65cc8b9517423c9432b93cf1412282c5018a0d1caa1d8c66e89b31ab616d483a8b9b0d3a1ecc5a18b7519ba3b44a8183f715a22a342cc8c2312d640ec9c8c2591c6d464e436880a9c9f56945df4d9183e64ef2489c59f1c9d0ece4898ca1122635fc1d94a2d9626581c58c43b39226017c8b78d910da228b45c48a6b15f22f145ea8b5716e22c74300835101f655f460793611fa6315449583b1076633b472193910a5e1362876c3f525e93e2e1bc8f0c951343b45e34a2d911245bc8c98711145a2edc5bd8b631692) (ReplayFast.packedGroup 6 0x441478d8c618b1e13ea433d10910631e8c7ca47ababda0f3c43387112ab61eac418867718a2519c0348147011a35cc13093450e6d1eae1e78dc907221eac3d6813f234635cc660826918c210aaaadc711079e0dac38a831728ce0e4409f8cc080df01bc5c85519a80a21b4a378eff249101be5cc8803045601bca8c954117423fee3d98ffaaa9751bc8a541c59dde457c0e29092aa3301bc401822b2a32285c5ca8fb7173e3a3c5d09541a80a21b4a379235275f4ebc771552f9b9a09c2a8ccb8f00de39545a18b951f6e2e7c32b8e43161122d602788b5091553be16f8b72a8d756dc5d7541fa80a21b4a378cc51dff1afc20e886090cf219c77f95192409439ea02886d28de439cb1393af8d7e2182980c65903521b7a949c83928d620ea8f4c41d252520368f4814710194a4e0a293f301321afc906956ea46b106c20e8ee2a41b145ca1e51e98e3a5502873c41b2a5d01be401822b00de391643c90e721c101be5a18b9f172201bc5d08b8f172e200c11583851c8a2e52809c71d0e3e025a722cb990bf6195c40a901314862b445638da71fa2062472289b0a2ab0d148aa834aa027165c40a85fb120e290c5468ad1158e369c74782ad07161a5c2cb85fb0e76404a037c80304565014436946f00de1afc771406f90da5014430841d198a01bc8a54cfba296005c89e96271dde457c00d8019133e492440a834b136a252c4c18ac719f501be436940510c2242c96d841d002e589c00d924900de26d44f294cf0b2e1e1c40b91689ff3017c3548b59103a3da45a38b4916a2017c35386931afe55fc8b7941e9ed33da47fc8b40a3032d6c5118b069ff3017c8c086a7110a3fe46b68b7700a6575a8c0c05f0d4e2e0c5c095d51ff3221431a8593102644047fc4f6996863da45c84fed903220746074f69971e017c3548693110a35b45d085971f762d72115c22b1fda30345e98b87182600d45aa8f69255a2fb48c08ddd103a2f0c2cb8bff18163eec32b8b6f06ce36e450a95ef21c546065e18c1317fe2fdcb0e8bd30b2e20744838bed15622bd45338ac71096213c8c08995232b1cec2ef518199da352c7d694b29f7720741738fba9fdb3da41158fa790ea3e9ca378ed52b3a58d27d3c87510c251bcace4f6984562e72752c1f32bf93a16434929318a239b69068e6c845700d4742822a954f2dcc59e8b1f2c7a081c1aa80fb154d3a16650805f16823da435e86bf2c723312115cb75006a08ac5c74e4591522bca6e2c7112b7136e66768d4b12a23a143bf4a7190b245649e4422b80be08ac53895dd168529c655b8ee50d262d0c5388d67033e457c2b38575173e359c46b836b1722165c078880f0bf2178445b89950392352c112890504663a92538c693173e4a9440c8b091722165c5ae82e711b756f470c422b80be1a4c35e86bf10da08acaee8b49169a460466285fb2c6e1f446dc91e9167e2d4c7228b028457017c35f86bd0456017c5cf86bd0d7e3714436884511b658dc77148db94e2108c15a962911b537166dc915f1dde32426dcc41f2c6d236e482960911b5241640c929d104d236e40c8a0928ae25c2115cb4d230233145ab96371032195c8ca916f2b25083611281f3116d040692095b8806b556c07e8bc3170e37146dc86a9181a20741708bd317fe566c4e98a091bba1aa460686ab0d4e275c3498c0b076a165c01a899528162ec4170881d129a247450a89c105362ac457a8a6711160b4c2c98f290ff21ec43e3878510a63014416877107ea0fe432f866104a6096445f88bb1fae241446d84b502021d04185822b0419393e3eb887505a61e4c3f84dc581fa2e1c5e196231b7303f45ce4cf5a3d2312a544c379102503f6aad80fd0d522a245cc8cf51bba300267ac889177e2f3c2cb8b8318062074170894d123a0ed458b80db1b720c1a544d55b01fa1aa435386ab0d262a245c58b751112393c3358ddb1b8a3e9c5c08d010e9e150c67a8b769c9f2de48db8b7b05e24974abf8b77096217f491a916f06de102c1a1821726012a26aad80fd0d521a4c5448ddd1c9d33d631a8cf49c9f21ec335883d05e220e414b83e302da0b847db879525ce2e3c7278fed174a1d3c5e64fed8b2e25cc4ba940b1719393e31a8fec95130b84aad80fd0d521a9c355869305e24ebc5448e4f17aa303c2cb881d12e625d4a05957f1765507e2cb941f12e6325c4ba84b1205a2c2c6bf80fb16bd393e35586a70d521a4c40c83b505e24ebc54482e11c9e552cabf94eeaa970b845eb8b0f1afe2d8c55d8cd51c8153be2cb941f12e6254464b8975142a12c4aa58bb50e2253baabfc6350b2636aca5ac0511ff1393e39182f11c9e52d45d280532a8e56faa5ac6351b564512727c81905c2165c3a7894d12a2280c50a88a315a6388c4b286530cbe1e147278bb515aa291c54894b49c9f222431a8593207a55fc44e4a89978a2edc7278bbd1afe1c445444e4f8e46572439180531c9e551e1bc95471b55572631a8dab25ad4ebe5c78b910b2e0b841788b9f103225cc4a689751406502c6ef8ee30f0a2e34672c8850b2633928a6c2d10fe13da660e888706f20b6c50886cd03423da268ac7f71a2a1fc207ed55b0d2603f45548be9177e297c5e78b830bf6165c1708b99229a300c40e803512e225cc4d78a15141233f4b128ddd273636ec600514d8d7a1afc89e96391731))))) (q (q (q (ReplayFast.packedGroup 6 0x4764a0e84d4a3b32e3c32b8b9e8afb507432984d50d3a1a6c5c78a4315a22d745c68b091686387406d91d889ab4e9c36f86dd171e290c5ae8b8d16122d0c2be8e1d034e036c8f885bd09aa1d027a6cfb725a63d3483851d9a3e216f426b87409e9b1a4c7db806f2ba6458c462916d07de517c7a6516d9ec22e6a8acc7e704952a9e1b88f930e261c541cd814702162a2c0658417154e4c5c35b945ca28f3f4c5ba4c91992220446b351458eba2c92884c6bb0d6e0dc444a85e929ca0d1a87fc66321eb19448b6864aa1cf1adc35d85e91dde3442829ce2d205b07441a54ff189fa11c48a44fcf8d6e1aec00c92f29f2710548ac4f2b97fa1d4459b4f1b81b6080a701c1470216105406583a701df05c40774ddb967e2db45b58b051e7e33547494afb8bde17c42398aef8cc61942553c10b082a105c77783468f570a5c1f6452b86e21c7438f839b1516051c08584171ac220441a3439b808601141a3415186f6202a037c80304560544a8c815100de2f3c1cd8bcd1a2e45121cdc06f194205445eb806f1bb62f5440a8bb727a62f3c401822b169235fc4438b6305be1c44ad78aef165a0d3c1038b0f01b6055c1d78ca507de0e9c0a3899308ae0b647a6415782ae20aa192c5d71b3505460a88ca100dd05460378ddd110e200c11587ab073601bc6ee880304560e1419292d302a22efc5f48b5117e6300c5fe8c0127aa1e1c4c4916b14120b7c72a8b6b0a5643d42018fce8a5717ec2cb8af315f626546768fac864b01bc6ee87691e3605445548aed177e2fa45a88c0318024f545b585970bf6205416f8951125626544d78a1515e616d47478f791b4e0c947bd8e0282a30e6c03788030456054421792d682a30e6c037815117ce345caef41519e360e6c0378ddd100608ac1c281511a2e3e4c29586971e5514ae32b8d170bf6165c7f88aa7102a58c416f90cb129a25c455e8a79130e280c2954ff1958a2a045ac8b3f292a26544548ced1a9614aa553d4ef154d3e4e32b8b4f16d22fec34b90cb162905465ab8bf914d64acc0a84f1b9afe01ba0a8caf916e2054458e4cfb967a451c58f4afb8cae17ec40a869715e626544548ced1a9626c450b8f0b1ade2bfc41593a70dbe3a3c6d391f502fe0ab4869415185be165c5118995024a05421cdc06f19420e6a516c5150c9d0e6e0378ddb100608ac443839b0f5710248739639283e51bc4308eff0d2607148a5899f13ba195c865439b80de35fc6ed871115de0e6c5df8bbb168e2f045958bc716c250d416f95ef069e1a5c50b8fdd1cd2270c2ed8d9a873735fc2cb839b169a2fac5f78b3123b22d9c16f8a2b069e24ac65a80fb16250e6e2cb92d31afe0e6c3d58a5f15522bb45a88c0317fa2dac16f8ff11d1e3c248298f9a8f5735fc1cd92d30f5617ec5168b5916a62c0c34b80fb020128b632b859705be25344c38e43145a2c7a577cd1700dd1eae32b88871afe2db45b987b31d1e285c72a90f510150e6e2cb92d316ae4acc5b882df12e625d45118b1c82032bbc79f406f97221eac1cd92d907361eac401822b00de5014436946f1dfe44f4aaa8751297101be1cd87ab00de57740808b99256a4b4caf08b970cae4fbc4138a0319ba3cacaf78b9a873701bc3bc839b171d284e61e872c8ef321b4728439b973201bcaee810106ee1eac5ca92d30b2e17ec1cd8779173d0e6e2fd839a8ef3195c6dc8a1517422bec39d8e8e87370e6c9f78b9e87374b4c2cb8be717f62fe4ad586572ab63a3a080c80304561c7caa0806f100608acace84f3156e200c115806f0f56577408095b92b3a0e6c8fc84f3028e10ac00b93171b9a0e9c2b3806505ba1fca1cdc4f30d263e4c0d09007254a0ebc32380cd1be6194c1cd44f3828e1e049a68650820301bc401822b299256740a38101156e09ac328851123450406401822b00de1eacaee81012b3a051c1bb880f0bf21c7427991f90856005c98b94bf28be0e9c3298c6f00ca16143498f1b075e1fcc5c7877906360334adf4779862a08f406584fb01e2165c81689950ef236e440a8c0317f6284c5da4779980258045fc44f3900608ac03787ab2bba0404ace814706ee203c2fc94c9013643fcade8637256e57ec88480cd0b1e13cc1d787970a2252a432886530d260e6eadf8b8e82031c74aee8803045633ec1cd841502010e6eae491f906ee1c7400b93170a2a1de495b831b00ca4e7c3c1839b1acd1de6ae48017028e1454328856723f20ddc38e928d011a0c643bc939f0fe608cc648528dab92005c0a385150ca2159c98b91f9062a0194065928d0fe60e6c11988d6ab93105c0838d6699f7404c4f38095012633eaadfc597139e261c72a805b14122e7cb1e8815105543fe04d95bd062a02347c990feab7b051c0658f1f2319567638e9013012a024c77154cd9bc207e4149808ca69b144488250ff828e488ca2f865107361444a66505f8f0a417a6b9c58f0ff11eae401822b00de1eac3888d7321fe1c54adb81472b3a37343d281f522c60f2c98e934d262d56de38a871313ed5676a2581471e3e512418880caa1ff01bc388880304561c54ace80750e26203c31b8867093a163c0f990ff1e36512c023559da20a442418c81f501d65122abfc7571751556e6dc8a14a8cf1d5c5af4d73900608ac1b58715101e1c4c31b886703e607d4399805114ca137ca1f94492896) (ReplayFast.packedGroup 6 0x1c24a4f864a946b01bc2a187110a7645cc97292d7146a19a4336933b1d5a45fa51ac885107e28d48ed81ed03ea4bca9a6c83f04d20984979d461012928d688283cd0b2228d2972c88502a145ce037888500a63b8c1688dcf1cfa19b4760c13f0c9539f61688db100ee45340f89143048d150e03788850136026440487111cfa1f7433686f71b621fba29dc06f21d622144ec8d6d10121c442a186a70d561b9c96b841522e614ec76080ee8a7745cc38981470a7637ca2a1c06f110a27642a192e5013a162c929856f293a19a4336933b1b621fe414684a38e6e11c425152e580de43ac2a1888513b24b9420a92d6a5cb517c8b952d7ac6644f43ab94b89ff33fe45a052b7911232ec201836f0dde11641a182b327914ad61b88d1110220d1229dc51b1b9a14ea949c8891ab949fe26f864aa41b0b540f891f980a609324b1c81512c5390616f8e40a2ff07d4a1c51738e2a1c4ca1f927ea25b44b40a2945f27e6024a896c0990136483273ec1450c95150e0a284171b9a4ceca46453b80e60fb20dac87b0cd639f4949913307a648142a18c7b0e124f9c0da406f80de14ec35c886d27ad41e620488608a771354037922109aa345c29d8ca122e53b2606d830a9d4b58cca5c875d2aa914ee037853b244213524e5d5a9177d14ee03784d51d9241e4752853b0d26221c35d912d1d161adc95a91f9139650a41698d15080a1ec415e917f075e4d4c1d451f980321014169826903a20b141d287b1075e45fe96992e5256e212a896c06f09aa3b2429d88870d761adc38a8ca1101217a40778713139503be0a38017019603bc7e749cb93c626ac3ab89ca94c7298c5568af11889324652d8aa515d2311229dc4d5110e41e40378c912ba63a9429d8e8b225a00840e991f9080e1014087811f22fe17dc2b2865113ea04fc34885490fdd47e644383a5075a4824032930f0a8213348c6c5730fdd44b68fc91088a7701bc44395d3101614ec21b8407080a57fc08f86911aea532a884c047008617da752c06f09aa41e4752912d22121aec3168c910e3e2bea896c62d0bde17c425f84bb0e3e50cc9cf94c3080a4632752d0791d92324426a806f0e223a9438e91090e3e439a884c6bb0d6e530c2028016a1cf26ac4f18ef78eba26d2752c06f1dee1c7c0378ea50a22439c38e80469d4b01bc75295d2a0f3377426a4ff196ae2dc416f8b5716e22c747a6c3511d2514ee037871522c6517c29d810f0bee47e4023453b813602640a28093287a09c429d942e9def530c0a38407080a358408f4ec99a2e1352752c691027e19448bf85170085324626a840319220dbc1a181d1044a0acc15c83ad1326221c22c483790fa20dc8994c9180de13541b78db7021a100c54583431e9a3e4c6e38eef2782144c3288649027e548434885410a92221c82a44f585a2085c12544d589aa017c349806f09ea32447528ef70e222e649738ff1069a57e43168ec901e217cc2548ba11c7a285c4e18b9b1b362d74829c207164d40de7488e3c9fe33a54afc4ef7aad62e62752cc9109ea01bc67583770c5a014c75295e6992313d403784d500be1aec35b836b192217a440744f580de135402f86b70d263fc481b887909ea34e4a12883d10723bdc6e581671dbb3b74327503797422e7c92e8b951c7a28546a595f7279d13d627a8ff180de135402f91092c15380e5cc8f3f17351356896806f0c5a1354722880f1c0640dc88090531fe212fc25d84f325a615f474592b50e421a4c35d8019039a476c1d790791f0d4ade49b90fea3b701a409f8fce89e71c7c023814709e61aec8ed801701960c447e750538c5a1c4438a87130afa3b3435b86bb028e005c7e79105061e20c281bce03225a01bc316880f09aa0dea7e7d5050755380e037912d0c5a203c722836b243e3f3c7018ff11d1612fc25d80472692074c1d29053118a17b4324915b0a3614dc81b4e038c5a1c4c38a8eaf1c0635e27e7c06f0c5a1c7c38e8d791d9a380e7018fcea51b1fe43f782b705b947e623b847521cd44b626a95f297471d5c5a2452b971a2c9c3ae8b9689ab2e8429584d500de2e8c3168d39112a21e42be8b950d262e7c5c7865717322e5ca158b9a9e731e1c5a94781821a457a295c06f174618b4675852b0e3e34e443c8b95173e20543c086930d6e1aec57d94c3028e005c1f782bb0756213c1d78a151a9657dc4154afb9d5e043c79c478195f650cc41f88c515f61e04a195079a1fe41e450150ff90563d6caa78787254d439e98786509f6f0b441254f4d86e23e4c7a68fce983f307c3964ba397462e627a6c3711f26439a5d1c4d52af92a9e3a78b1489ab2e840378fb7154e1354269862d19d63a5438892d30afa1a4c83a834d0e462e545d19607171d2e8e50d89b3142a352c50b88e31caa2e549d3827d171e2e7c5848b9b1686195c4c48ccf2602387406d83bb0f1216642de806312b2122a2bec5ef0be22bec25f90fe89ab2e640378fb7154e014cb028b950c1e1c442be8f4d142e285450d8e551242352c4d9912d0d261352307c60f1746184c585460f8c1e187458644d59386395426a8b94a25b0d347db95d30ca62bbc2fc8b8f16ba2e7c5848b4313120b7c06d878522593d363888f4c95df17bc2f88aeb15dd15f65ca8fb700de2a9c388880f0bf2014cb028f4d142e286c72a89c3136615f4ae9869309ab)) (q (ReplayFast.packedGroup 6 0x3bc0a281a122fd03be0778d7f036a03bc722805f0e2e1c6c38c80230cca1adc9118017082a46b2332c6cd156e2acc2b885670aea051c98b874b0dd6458c10d82dd0cca128e03287f2836b03bc02f870f0e32008c35286a7256e3cb40da84a309961f34511c2210e9503be02f871b0046288c75088871a2e328440490e723461adc2f480eea3471b3455b8637044647ba873c70f0e361c646f18ab31916439a750ca231c8a017c38b871b0e32008c9118147235e02743e68ab71f9e2314750874b1022468a750c5ed0bce032c188880e918b112c46294709447017c3878023110a202431a8a231a2e3a842514a2380be008c37388850d4e288c94c80171b860ac46f3529980be488e38d871913ed476ea458776a363314446251af88561baa8d1c2b91b8506d602f80230dce06d4353870f0e2e1c6c38c86351012203c43d91a30e86011c8f581471be63f3c724851b0a02440422551a389fe13dc02083e71be545fe04c86ea9d431f341698de71eda1bcca7a4e83902a3a8442546f1850a09c2375d52f07591b9e37586f1101106d63738e828047017c01181b50e321c6c38b870f110a202431a917f1a2e468c4f5809501263a928d1c0970f963044a2f517f910a202c38b871b0e3245fc4f589f6a2ff22140da809b013a025c3e5858b28be494c215833b067a34428bdcb4f179a2da445c8b14a25b2f5c5ac8b7311722c7a756cbc72c1e2f5a011c05f1c8a1c6c38b8023028e20fc4f5865122c602742868eac8047436c01149eb828e27ac41f444b80e6112a756c69104e205d404649ebaad23ab24f3c4ed048d06ee40d876f29163b42011c7190e361c3c2d489e713d627fc0228023008e27b44da86570d2e45ec3a54113822606ec0d1487d90fa3572888c01b0032442286dc7190e3644227fccb4f05be2da2453cb8f17222e545d08b4316ba2c2434b88a680bf01bc07686a900be436c888886f28de48d27b7c651028e03f2796cf0d1e593da6ad68bac9e5b457c95a4f0d86e23e4a73ec56b09ed03b60378c8f01d9331e44483751e192a264448635151252d2076c06f1d1203b2511c98d1cfa10aa2a1c28b011914ee3898715012911365c88b5d1612080e2cb8a2281fb1c4c38a809681db01bc40180ed01fa3da46508ff881db14ec650853b00de03b42038403080a331c037888500a6150c101858b0d4e304422689270f4a36c499d81b3005d080e10196269823162c35387f705b210f499d8708840727749249633227a331484994b901f6180406d835100960b7c103820281db01bc29d80ed198e0b4c03788851b9e53d40d98db11ede2022076c06f01da14ec6088cc782ee3bb2608c06f110a1c443ee858b0d4e11346e789272412133e7ae8db0889b221416c933b0e12113440540ed8a7601bc076817721d6221466584a328be30440898f2d1d4a162c3fb87ef05b24cec3d794610a1a133a608c4a3225a3a942c58c110fdd128e35386ab1d4905de029954681db01bc4428d7f00a6150c0768591241205dc2518a25074905de2c892090f4a36c43f6933b036604fc528817681db1fdc3f782d90f4636c499d9209036604fc0bb8709291a03b48e386a701dd150e4428379236236aa29dc53b0a863bb2267c4cf269d3046a688e08946b1d7459d493f8eba58ca409c8151821150e037888500a6150c35386ab1dc60b4449f83771026092c37582c10fed24fe037888513b2150c35386ab1dc60b44029893f131a28d43fb493f85a243ac44288090dd624fc3fb4c77852a07ea2a1c06f110a014c4ec90eb0a8602641688c7706ee092c1269299042207bca2f80952676518263bc54305a20264037888500a6276429d90eb18ee263494c914d1eda091c14a933b24461eba63bc54305a2026404e806f110a014c875880918ee04fca4f8cc70f5645fc8a1802f048e0a5499d517f8fee1bdc9a683a4998f0b44037888500a6331a8b9c597129a24748254c77a2e6192c99d806518ed45ce1688885198f453449fc099013a0af48a183ad074a091c09f94428a8701bc4428e5100de22144ec90eb0a8610ac771858b22e619b499d82d7124e0a2c3d583a48a8701bc442809b028a150c0c9893f0fba323466387090fde1fdc148933a998f1bdca46493f80de24fc3cc91ae927f01bc4428809127e0b5c8d7493f80de051444287f90dee192a2a1c145110a2764875945f0226068c40486f9291914ee03788850a76150c35386ab127e4b5c9728cc7131a0ad415d8dcf0fe21e948d14cc7a2fe04fc0758db1282201dc2c88cc71b9d45fe1d383ad220a0ac46e74e7d856a1fda49fc06f0a861aac353888500a63b8c1688dcf1cfa04fc49f8ddb875e3f3a49fc06f21d614ec2a186ab0d4e221402996051dc61c4496982d11b9e39f409f866d0d26376c8bf898d2532453412582470f0a0d340ea893f0c9e140c8ed517f80de150c44280530d561a9c77182d11b9e39f409f917ea3b72e3c8ed82df16062d445a48b5301f6180408051db96c62dac5af8b6d28161ecc3b789d1132945fe4428ee305a2202437587f7057a0eb26edcbc717ae2dcc5ac88a7163d24fe9698b9f171e376c8bf8b49127e2c3a8bfcb09114e2d0a51ac6eb1011150e29d806f21d622142a18a35013a162c215945f23b645cc334866d267645fc0a851db8b1622148b9866d267636c416b8926a2e7) (ReplayFast.packedGroup 6 0x65c8af866302b630b491c953d0e2a41ea717d439186e38bc92d54c7927233645ba54a58ea62d12a1cc2110c9250e492d548590ea41e2a1cd07b0e2a4c629c2c74d270950d61088649013a255c04c953d1c531f4420d886498930b34a1a454388362182108c6a90d7a0844337859523ce19cc61b82c90d7e150c4eb8bb117fe1f4416687f31b6231222a1c2c90d521af435f829d059230dc35486bd042219bc2ca91e70ce6194c6ff86b91836150c3e882cd1a2a1fcc42c8db105160b14a4e91f70947085c9d742118d521afc35e8c370422275c9ae8b9c84230b2435486bf0d7a084414ed35d094508461648c37053a37fc35c86a918364fbc71493db2522126425086bf0d7a128c35486bd0b2a50e43c28db10e6a04f404a821102ce0c72108d2dd2a7e20141a68f9f04220b4412254398fa21fcc1668077027a14ea9f7c2c926bd4ede3a69554a6bf4d7c5f993858ea62eaa9afc74d0eb22eb214ec2c9186e0a749a786bf186e1af414e89d70d521ae438a8e291c9212646f98094a69f4d3c5d8535d8fa221d41698d14a69f2ffc624c74f17ed0a7635f86bd05920a7443a8efb09450a761648c491c9237cc9a784990e2a0a729a7c2c913c758845cc429d853a278a96dc74d2279496e61b8e28a1b70b5c12682950fe509a600c826925b60e9274fc74d17f139665a883b5180138be9ed863d0b91312635c8c370d5238a22a1c6bf0d7a128e89e87532c650b2638b870f09461ae43e493ef09461ae42a187c91e66312433791e70ca654cc43a8dff059230dc6d091eb1022165420f82b50e32436c3f98ea5052a0a5c2f8868f276e17e49af4da18d7202742648da124b64d3a624c54309461f2479986b90c9241ecab1454389461f2435c80ef287231248f584c90bee3a7c331810f28ee00742a14ae3828643d2164c6b926ba347c9c280c9032e132426382c9008e3a9496d8f3289471c5c3878ae3094638bc333864920f6558c72c53afa4322012717cae3275e1f24a4286710cde194c61b8c1b15c6128c42e886510ea4fbc717935f294a531c20f934ea98f1c64a63535fa6be522c7cf8d02a98f21942118da1057e132c3a54e2f95c64fbc25194b51c5d4fbe04d93eea96b2194a5a841f043647ac2b5874a9c5f2b8c43284a3186e19440cc92c71c5d52d62118da128c14d2e5048d9726962012a42cae3186e192483d8e289f733ee4325534ba90a1d649a554a98e321c6c04954a581ca38ba571c70f1bfe1f2461b86a918361afc35e91eb28c25254571865323ce19bc1668595293a34543f9885905160b14110935f28522014599835716d12b8e35f86bd0f9247ac61b86a90e32132c3a582b31c521294571853f0fe55276a4589f2a92b21d4852548b9a9651c69a88b9e9bff21a46ff54618fb64f9e10c93e70e9550fe20d94508947128c387907b275e1af435f871b0f9247ac38c8acf012a051c8de44a3894603bca1c87c910ca10748f58719287e517641f941ea87f47ac8f3943d8e36150e04b81470ca2158c2b5874b04460b5c3f982970a8550e60778321247210643ec94c70389507e38d8c2c9df3507c4eb44a3986e1af435f86a90f923be48f58859094638a2a1ac5950fe550ce6028bf70f0e302aa17cb9728571d6c59354298eb21d6c59444a3a3ce19bc3218261059a165425183a8a83f1d64aaa53c98eb62cc261bd215186d468e490953516e93a968e5851b21ea01cc8b04c379d4a468c61b941f10da1f249e48e6aa84b558c43053c990ba217c35f8423057e4f22a0fd1a310da51bc3e48eff1df33be48f5541da63e0f2c14383aaa7df21940cc871921e936863ec8da0a7cf1c6426553d796ea2e445cf8b5d16122d0c6ef83511c0d4f263a5871925a9482e3e48c30a303007c0a3956f022a20fc2e080ca822710740a281129d4b468c38b91a30e1e464c8d18ea520f646049d786bd0d7e2b3c039866f237a4ad49aa880724154ebe38c935aa30341ec8d1871b06421c64567935b0cde1af435f8df3012a0712752c36b06e2468c9d793c9100e460490593d70d7e3a929ebd1a324164604a43886100ea01c4af453c9a34617142e592730cde406c06293c90d7a1afc00b93d5883e4d929e4d5f118614ebe1b58321234610649d7880723023bfc90581c4a75f52942e2927328a2517a905c41f24154d3e8b294170e36535a8d1c86d23454d36a4381f1049a0a4439b4a718d7a1afc53852f38d7a1afc00d52d78d7a1454328871d2a394ade00b801b00814ad69bb85c89c0f28246a588a91c0e3d2294cd07b0c9d46d63198ceaa35b41ec5658782a347468c61b946f242a1f0c48586bf0d5246b468a82d11dc546b68d1890b0d7e4854a3791ad280a4b5a8d6d1a312161aa490a91b51dd9468ea379215234630dc8d689d92b424a628d6cc372a82468c61b91ad275e216e211885b0332194423b90f4a533218435f92d6a35b30c442f86bf0845468e8d192150fa258dc15a8d14a347199cae586a912ae19228c0c6bd1b4530de61b887128de4854b1c8d17297258ccb1c86650eae44f261bc8710d7e42ba43dc87b186d283e5078a6ca1cf2dec5bc92c1230111362268b8e9c8b194432481692b1d1f4e02f80231c8a1afc20e87d30e363a860a2841d22fd3916011805f10da5014a3786658f9247aa0dac719012903be20d91a68047017c011871b0e2e))) (q (q (ReplayFast.packedGroup 6 0x9a49ed8daf0ca6479c16681e904be4c2c10e94d09b5f1af435f811f0936124404a826927b6392424f86b91bfe30dc9488aab282636bc53492b526e6427418c84ef03ca4d5c1c04c1b853a1afc35e811f28ca39149798eef0032011c95b8e4709f6163c03b8c1b2699503e0fa8736a69b1af435f913d186e4edc76a4e478f921d2a722c53b053a519435f811f036e1ae45558c3714f61af43498dff1c8a194c8f382cd0512391c43a841107aa115a723d48b083e0d149a68091069a014427d8579281e20145f68c0b0dba391c9a8540f93e627ec6a589b326a20b22722c29d28ca1afc0db85cd281e21d4169841108b20c4422b438d972e2e7479293af243227cc4f88d4b13a230e45cd8b9f16ea1e1c726877516ba2e44584838d1c890a7635f86bd023e30dc14e849f28323b54aaa874d0cca44f2831d1f717ee418c59c54d194f6522ea4589f328734ebc5ce421d883e087416254198fa25064a12c8752145506614e811f093e503aa09c41f043a0d2a69acf550b910a7635f86bd0d721a4c08f8c37053a3b54979899f0032331453f8047256e13ec2bc858f13ba146c70d89fb13661b74329864f1a6a05942e6429d8a761f4414e867323ce0b34a078f2f90ea10443f880651e5e115aa07cc37173a0a244f153f9a69a506276ec74d17310a7635e811f1a6a0a742e681651db94fbe4f18b9ca7c70b44a0753b9852e0a5434751e180ca47829bacbd5163a2d5c5b8835f28254d7604d851522c94d3620f9276a3334e648cc8b02913745bc60c8b4316ea226c5cf534b8b9a03344ee892d1e9200442cf84670bb612d40d38c5ea62319249c49383264a108c42e83d708760c6296ec1f1048947a62b5847321e94606039850f0126052285cc41b29f9427e08f8625003a460273dc41d028a37323b9c24f0ee539663aa94b89c8b0e2462d4e2f9cb22e0a640c8171b8637cc0a3824f0a060e9c3ba83af0ec6282c7264c49987a320489b4269a20a09a252cc52f0a521b723cfcc071712540c5ab42c98dba2fba14ec073093634d2144c7190e36025208fc289023e1f0c14e8e7a8513047c3888c37213e047c14e87c30512026c96b86730cde38242ca87ef10ea2e72144cc37213e047c14e955f18161f0c1648b870f3e194c33991e70cde382452c851505121e0c5aa824f1f4e06041f790b894b331244eb479f823e0a7471782c9a13e0a7408f8c37298220343cf82c923d2275a144c71f013a145472280970f06039452c8288a5af019c9ba864aa13f047c38893ee9c5f019c9ad953c9a3f1d645f9479f8e3e4b5a2a1c91312a10b26338879f27f10a762a186a90d7a30dc14e935d1da90a762a186a905921afc35e829c98234ee41cb4543986e047c164854318222ffa0c7d07b094a1e0c29f818e98232ec43a7909e8a870b24a774211a70a2e620c7c2b10fe5047e08f854310ee084433386491a3e55cc7178c110f9e4e0c0b1818f2a7a16443f48139082601dc22b83d51f71304643b86670c92560c4318c1112ad38be43b90788a87084408f86670c92150c4398e2f0b16255ca1245438422047c68f81450cce19244398e2f0b22162c28d8543282d38be4398d1f0cce527c3844c1b83ea056e3d28736823f30dc08f8fa7186e2e7408fc2110592306c08f8c1b0592084498895b302b617042fc8e2f23ce19c496e95191412365c402834d27c60c6a988c211290a306c717815b0cde44148f38211059230dc6548aef0b823c8698f94e5063138be60d8211059238bc08fd57310ea2184a378413023d0b5616a8f209c5f056c3388c1b0ca608441648e2f2b663c942fc85bf00a64b749e68a091b2e20141a68f9f17324d349c24e2f82b6306c33791e70ca608441648ca92a0a4c447179385175a186c5f45311aa721c541428713221138be60c880513e6352c16494d099531064a1c4c1ba696056c337952107ae19c46548f250592084461b8c1b23ce19cc329957310ea0b64ae787851b620a54988952f0f9e39cc2098453069a20144f98d4b104e38baa97c8750fee3454a98856322c954869a582c9042232a461b8c1b02b6479c33995052a3228246cb8805069a014ca8e91f71b6207d439b93db0635547616b81ef049954663388f250cde479c339865326a220ac0fa87150e260ebc34795ccaa0b0b240ad867125b933de2bc8cf6a697056c3388ca91e4a0b241088c37183619bc8f386730ca653bc43a82d91a6e4b74ae787851b624d2c41354ef973250463a98b8c99530844a428ca8a4b721d44304ca982b619bc8f38c371952170c92d910528224c7c18c841929cb07bc1c0525b82b632a461b8c1b0ce219bc8f3865304220b2492d841923fe54e424c871513ee0a160a389eb2be219442b187f3050a0a3c046525b85920844a2f943923fe126438a89f6995330dc60d815b0ce219bc8f386730ca608441648ca90832496ca7295392ada1cdaa72cc1b275e27cc6a5938d29a34e14a1a54cb80a6091aa1acbfd1d622fca92dc2c9186e08448ff95390e6e1c4ca2181f1050e023438a9440a3ff306492d880499530b2461b821128be50e4a1a9105074a0984143828504ca014c65491fea8730c8491c8dcd0fa21f3c0a281c4a86b306440295b724b727cc6a58e2f173255345d7874f17e938be9c28c00985b55c45cd415b84220b24324864b15d650d471785f70192) (ReplayFast.packedGroup 6 0x37fc24f865309d90e3661b910519523c82134c25f23ce19cc08982691b62503a134c269023e044c12f866f23ce19cc10e838d0f561f243e887cf1ce6108443087e50b82427c04845c189ee13ec2e0805103de4cca3d5c66f0ce6047cac88865084239cc3d58e8b01ca47b46d7833b2aa11eae339958f0b1219bc8f39165029257348f48c1503d213ec2e0933300a10e3661b8dff04be194c3d54269823e044c12f866f23ce087461b8dff220a32a473d90b90afa3b8c3e7910521723b8c2c48269263e478414687f284d329ec32985c10a02014416b87f30f0a50e44f98d4b185a2e7a12fc113043a047c324864b04be127c4ab809b04d24f6c1c68e8b25ee29a40e6831c871b4f6c325811f0c92255c93c84df013a126c24f93110e36367c8f69389067629b2134cc37023e0874324825f12ae127c6ca425f8226047c10e864b0c9230dc6ff948f0b8a35442fc84df04be1f243e887cf04d2558c1c687150e264604a6b438d8a060e341a5847703a21c8212fc21d04be558c432425f8226047c6a8948f043a192c324814504be03f438787150e2614ec04892b718c2535a12fc21d186e097c6cad45d27dd097e3258145186e219420d91eb2aaa4b6c4eb4113843a047c6ff8113093e126c12f957310ea306c69a86490ca219cc8f382d91ab24d5499288609a6b21d49c189570b1235643f782d90f5d306e43a811f0936482420493a30c9219448f382d926a5097e08f81130936124424f821d186e097c60d87c927061f443e786490ca2472c329867326aa418c82693252b9a3654109834a9837097c08f81130936127c61b8dff043a306c32986731b2a564443293251cf9306e089825f1bfe047c24f8c37043a19243258957026649e453d8c1b27120fbc5cf8b9d1a6a391c4f98b99298e391269acdaf13ce27cca638b4298370874089864912ae097c97d938884bf044c10e825f27061f443e7865104d30514771425f823e044c248849f186e087491c825f23ce306c2be8a7b10ca0fbc20d8269247250f48f5425f843a48e408f8113093e30dc324864b107e255ca0f927914f6406c12f83ef04d32e749d789f118723b748bd425fa7fa4c64132811f074a0a5c1478d3482270874134811304be21d479787cf1f7219cc33791a3a15e39ca797c875023e54c4a9e867323ce19bc16c8d591ce5097e0898269043a047c12f867323ce19bc7978db10e2a1cdc389828d2b9a41343e785890fe541365718e729e5f097c33786730ca6044c134821d1bfe047c61b8d951e5e21943e487cf1ce6413484fc6252281413653d8b9d1fcf391c4f98d4b26a24e32797c11304be194c6ca866f0ce609a461b8dff043a047c2108e7d9ce649e453d949d173a279c6d78e47973207ac722c74d169d36be10d91ec9b2b37fc61b87ab843a13b62be94d0850b47a432841eb8e9a386c58a4113843a07aca42811283d730dca9c8fb90e1e1cdc8f3866f03e207ac38982852881044e134821d04be19cc8f38ca90afa1eac27687cf02263b8a276cc37023e087412f91e719521eac1348dff183613b23d5cdff023e427c6ca44ed86fa479c3398ee30b121eac27692728f57014427d84c120c513b62c482d721b61fcc27687ab051615dc32283aa9b2b27ac0a38c150ca1306e20e8864982b162473e4269986e37fc10e87d12ae6097c329867323ce09a479295910afa29eca458db10e1e1cdc0ea81f126523f9c9e691a3141115f608f86250af909a610e8e2884bf3ee410ec11f0d7a1afc10e80170fa209a4724825f01ca306c8f38c15059a478443a87f0982b30dc08f821d0d7a1afc00b82690fa2392412f8c151837126c9488df3256a04f403b82cd27723d5212fc6bd0d7e087400b87d1284a30dc08f821d0d7a1afc00b826904be305660a8653093e1ae46ff94d0982b479c166811f093e1f4420f8e8b04421d2c16284e305161fca164cc150e9a544a14ec4e30fe5097e1348e49023e126c35e86bf043a005c3e8929104be04f403b82cd053a21d43fb84ef25690a7635e86bf043a005c08f826909364a4409e8077059a032412f8c371bfe39243e886b90d264ad453d84ef1eaa1fdc3c2828b10b20b1460d81fd27ad09a610e8269053a523c07291e723c2503a14ecc370d7208741348a7b0d7a1afc00b87d10d2637fc14e86530ce6479ca1f8db1059a3c9439b87f30fe207c42bc8daf10ea0b244f3cf9f10090b264f989fb1a9626cc9e682c8853b047c3e8801f003a097c2e680e326ee36c428d873700ea163c6ca81f684d31af435f821d002e1f4435c811f04d2523c07291e70c86172c06591e1059a3c7c7458221053a391a134c6bd0d7e087400b87d104d219cc8f382cd1e5e279a6d7cbed16aa2e1c8268c0a93cf1af435f821d002e09a48f382cd003a007c32987d10d7237fc08f8c3714f6522c745841f183648ec1108e47273e0e0c16285cb1402279a134c6bd0d7e087400b87d1003e097c134887505a63db428d952c84d31af410e86bf002e097c1344c1b883e4fe214ec4e90fe509a661b86b9043a29ec35e86bf002e37fc2e680c526ee140c1c693d51d15097e00f8dff023e051c6f9841b074e146c2c7853d26ae112a10ec6bf0d7a047c61b8c1b093e124410e8ed51dde0064aaa80470e9a391c89e421d823e306c24d8491093e0a7435f86bd0d7237fc61b87d1012a)) (q (ReplayFast.packedGroup 6 0x1f5c14d86930b2e29c443a82d31c9e3db43f887f70f3e15e41a682c913e227ec02d89b31e1e432484c86dd0cae06d2462c6570b2e27cc4f889fb1b2e33b402d89b31e16273c78790c921321b7436f854f118929c605f880d0d72044c251822b022a2fa43a68e4f17cd1eae2cb8fc48e43044c05f880d022a128c5df86b90456393c39044a3a92a045608986b9182602fc406829b0d2629c411587ab14a22e545c88b75173e2e642cb81150946191682b8b42822b2dd45cf8819172a195c5468b9113e627c44fd8d970c8a33b402d89b31e1612d408a89ce89471d344028755069a128a3d5c7ab017d29c638b80be94a3044c5c747ab8fae21a467a40bf817e10443e8887510bd1e7e229845924120f5c14b816d07d506d62cb8c0117de2dc425a86dd0dc6386407f86592081045686488c50dbd02fe35e81130fa202fc02f963710da0afc15a88090e9634542748de6817f1ae45c881b50d72044c08a822b18261a4c3d5879f171e02fc282834d17321d343aa84a3972e2c9c16881f30946091205fcf2513e627c44fd8d970c8a016c4d98b99219252c425a8ced1ade00fc2cb829b12a22e5405f86570dbe3c2c4e788c582fa046482040bf817e0a6c5c482ed211e03e458e479f82261eac0da86b9022a08ac60987d1171e165c21a89e70a0a0d3460c8a712a9110d64f989f11a9610d45f58b8516a6265c60344359e4a1e7c21a865727991eae0da86b9022604541158c130fa221a47429549183220145cd8113022a3a145c7859713e2190e5ba9503168514ee3a68b80886b2d34a818b7e822b2e7435c81151721047e3a68bcc822b044c08f81150d7206d460987d10c8610d429d88c523ee1eac9d748c590b227cc6a5938d2c42226e9cd943490b32efc390c74d177914ee21a853a8c87044c35c8c130d7e1af45c7864313ce14141a68c1914e2477a321c1130d261ae46098b8f0b2e0454269829b13e627c44fd8ced00b626cc78790c9213252c45ca86430cae3ad436e86df14b2153c2c0817d1865190e08f8b9e822b044c35c81b5022a1c822e0cbe90ea62ea208acb9d036a1ae442c86430b82106c1c281131d0a0bc435c81b518261a4c9af81150a0a0d3444d8dc30a75226e60982b91d0e4eba08ac59713e627c44fd8d9719da352c02d89b31ade4b8c08a93712962195c75a88171e16333c4138a5923e9190e08981b50c85170635c81b502261704390d4ef0455170635e87210b8214ea42ccbcf0ea62e92390c1b5269e044c08f81b50d261ae432187d10e423a2c8fb87ab842e3ef2390cc1323fe3064a3a93d327360b2473b940a823f106c08f92008c872f0c78e8bbe836b1c3c08986b90d2606d47428b9718262e3c5ce87d10c8650aa322c9f100b63c3c5c84643934612a45c88f0f132a15f66a59545173d10d63e8841b028e370c1d382b1220a163c3f980650a7a37ca1becfa5166509a66a6922a836b1af435c81130afa1c6c0da85c104d20df4110841f25050df621a916f06fa2e745cd8b911f3e207c8f9437da5962e1a134c71b0fa20b4410c89a30c86091c122837d09d6107c9f182690fe5190e3e88a0103f60b1414a88590fe1170600f81130836051c62588c51f9d15f635c86bd28c214aa276cb810eb22dda21acbc3059b2ef4139c75b165509a61458272823f3144321942c822b2fa45dd8ba928162f2a089c11f02261aa443994968227044c3e181150ce6479c704826910ea1c8208ac1150afa30dc08f8113297a1f0c617864b25ae47ac4eb913d086a264c166887507ae269c72c4435822630bc61b81150afa1f0c96b8dff22960064325813323d610d40338cc5059a21d443183ef081251048db91230f0a49f2166c113185e04542be92d71dc504562be8c37023e044c3e18dff01322034ab9959109da19cc8f38e090e3a53dc166871f0c8a1fcc04a85c1022a0394ae345c18c4a17bc2f884e328c50b261648804822b2e7408a8a7b275e032c4f980cd024a226a276c5c10afa55cc27645c1823e17042be81130e2e55cc24f89e28b83044c40680992a7a15f661b81130f861a4c35c86bd0d7e09a443a857d1daa4bcc00b899f003249244a5898314fe170433991e71c121c8616c87f08b83047c2be87c31492424c8f5913d297a170466289dd06b220144f88c3900b624b47a487ff0b3a167c25a85db18b6317c1f783f3297e46da2e0ca492126047c8f5913d06a620144f889fb1872016c6d685c106a647ac9a5913c8afb21d408f94bd0f860b4c208857d0fee19cc52885cd09de17222e0c49f276d15f67048077059a1fc2276cc3717390e3638b89e284d3044c61b87170e224fba12fc0e30b99087600f904c82c704bc55e41139bfe047c10e811304be55cc43a8269093e124424d8c1b07ae34d432486510ce6479c16c8d59209a058c990845684d3087412f88752ae6044c08f946504d2479c33782d91ab2468c1ea84091cf6293422b4269843a097c43a8d37023e044c2be94652ae61924325899304d23cbcab187c9071a0f5c86f438d8b1e14f4a8a87f909f60b6c0284269823e21d4ab9840907860514466925110c6115ca0b80510f9e1fa4afa425f8226087408f825f0ce6479c3378269093e12442e1838d09da4784ae185c10f924e0c3e7872123964b3c81645c1823e564443287f3264a162473944ed843a097c08f8269186e) (q (ReplayFast.packedGroup 6 0x3f405f80ef03020714115c19d03320a1466b4181802e44420bec0fd01de02fc4f59111028a3a8401090f481fb044c07e826902fa1c5c115417d84d203f405f817d0d7a0604432c5150faa044c9ae8c2f0ca2458c09e8e092365216e09b81c1072d1af607e871101de1af44f1885b08264e4a42dc0fd0d7a278c05f881f90ea4eb235ec71701f91ae60e7822284d303f405f82690a2a194421ac147202509a61348409246909a605f8eab01f905f605f955f01fb05f47d380fc82fb03f405f817d10ea34da0bec43501fa044c42d8c1301de1af40be8bb717962f545b18bd1179e2dec89c8b4904d221943aa8b2c84d32f3c5e6826913ed05f621a86bd10b63c9407e8113182603bc40f859710d21ae40be8beb16da2e14173913916a6219459b835723e505f62cb817d100a273c3aa8a5116ce2c8c5ad886520ae2cfa528c34d0b2e2944432947d16620b9c32b894d130e280c88b8ccf019a344a528c35906a62c0a4f3c1c9044d273e5f48b6b170644e41ab8b5110ca2cd20bec59713e627c44fd8ced1a96274460c805b136635bc75a865729ce308488b8827199e1e243c5815d1886018c4bc896f139e28ac60d817d1dc244dc61191f504ae1ed43bb49cf96d62e0c717932310ca273a35ccf250d7227dc4f9895113ce2db41738b8493ef20143a6931a8d733c945b58b832c061ae24f3cd4b183225448e895b090d33c946008b7117120b9c8f9835706a61d3459d8b5710ca2fe240fc0bf1e4a03bc0898bc5177e2de43a68bbd103e1914432c2db19c61c54113481f822621d45a39483076a201473a89f30eaa1e146a581251656448c4158c890ca6075432493830e6d1e761ac8b168d7b03f420480bf24b519163aa8b2a886b03f405f820c87370d4c616420d8f9244c207ec0fd173907163e4886481fb2e4440f81c5017e21a452886bd0226216c077859701fa083404d839b17321d343aa8b97164e044c3ce81f322c647549de439b8b2e2e543228b74841b304c402834d1e4a278c21a871507360d0c10683448737108493a8017073510d694e93cd1406190c5cd40fd94a2165c40f81c5017e21a442d86bd0226304c4f984351a962e64aa289f7013603f432986570f3a1d5459840fd8226352caa28ced1e4a03bc05f9117137a20ac41387cf019a11e41d7878510ca56544f3831901fa0cf48b180cb05ba04f43f985850d2101b6036874093ef044c6a5954501de02fc389871521ea27dc0a1953a93cf03f43258649027a14346d8940f00ed1e763ce959490d32e4452881c50d7a044c609881f253a1c3c07787c9017e219421091eb022655145048e551b2e445c40280cd069a21a44f38c338e3629b2434c865084236bc91494b52395207e42d8b9e838b1af419080ef017e48e420c87cf038a3a840a281d307591af6089885b10d21af45c88c13171e165c4f18b9f1e4a2e545ae8b750cae207c17387852aee405cac9940908f224a60f987368d7b2e445ae81131826216c5288385172a2e7c5cd86572432205c5688a430a0a55dc4f982df19da352c6678827222a1af2434cb910f9202fc43283ef16ba24a4584485b9bba216c07780bf18e631b4ad0417d93e2016c34c817d28161602143c28704e1216eaa980bf01de31b44348c7310b6217260dc4b5183530b616f91f282fb27ec4d989f100b61a64864817d0dc5308601f803b1bfa2a6260dc6951e1d30665e58b7f16ce165cab04c15a492005c00d8019236e33142cb950313c927365d8848517ed03be08980ef00be1f6c05f8c30903f2e7c5ae82e722d62e42077c0ef1f4e03bc5ce472197d21d345f342c996f218445bf40ef81de02fcab98711071903be39080ef013a02fc4e6881f0fa255ccac893af0e4202fc60a87d1022603bc16489cd1e660ad4ab98b8f17322dd44f98d4b057e278c5cf89050f0a1fcc7928755172a2c9c32b93cd03e61cdc12384f11135305608980bf01de1c844e6809d0e323a9466b8a718be2130c31f49cf86ae2cd24e6d5731721226e089863f2b65207e08985f9281a4d042f884bb1d4903be05f81130ba203bc40f8e290455207e2e881130592304c05f8721103e226c2cb87d12ae656445cf89cd275e27cc3888b9b1eca2d724e6d57316e9226eab98b8e903f03bc05f957313c5203640c95588f3b4b1c3254721817e38a235ec78923e91ae644d8c008ccb1a6487240ef82260b242e88c13017e469c0778411083e1c3c38b8f250cca4ebc5f68bc3170e302c5b794330b2e195c8b846659e4a27cc4f88d4b2a8a55ea164c0bf0fa2313208ac81f192d02fe08986bd0d7e02fc08a866500bd045635f86bd017e00649798017133e1ae492481132c4e1a4c76a81150592452ca678721212607148db8ee326de103c66293fb07e11c8689e81132c4e17ec00c80171dde3b8c43a874d2aaa1c84402875506a652e466282db19c51c862fd894b006e27cc4f889fb19da26cc75a89cf0dba15e43ce805b190e27344f2940b0e411e763e190348e4317ec2cb89f313f633b451589b31d6a0ba452c8fc2859302fc35e86bf022a44f476a86bd0d7e3b8c99793b6822b02fc35e86bf0cc902fe05f82c90229128e01d8c208593044c0dac71700bd045605f87d7022a292405f880d0d72044c251822b022a06d45e78e4f023d06d639080bf101a1ae408984a3045604543ce84111826) (ReplayFast.packedGroup 6 0x32845c94ea599423a9475e95dd1cba0d3473d8b7d1f8205f275ecca11d7a3b56650842317293af673d8b911742497434b8e2f1b4d3aae5e5859717753a96b048b8e9d43577472c44238e32108a745d069011a312a722c75d165d108e4428e511942323c40486351c8a108a743c3ef074a39ea722c4cb247a02747224423910a202431886351ca21c3c21187d31cb13a16111874a884722146b68ca11d0a1f24618885f0e961ad415f84229d0b22146b68e510e2e202c1a688090c6218d4647870f1942391c5c78e7b25ce39f65c8859702f939eea1d8b749cef3d045b84df19be2303a739cbdb17c61e1c5ef4a9395262f2272ccbdb1c9f40145974e479bd62e02722c7cb24a538be50b88a90899312e6258bb89c5350ec7b54dff8d6218ac2f84dfd8d5e1c0a6e1ce6116e934ce6e69157074d11b62368693190a03c46fe93cf0ca63b7c0668dc31a6637fa6fecdfd141111b640a86271c5203342e4865313ed03a631380e90b92172c2a284a5003e11b47b1810f033e17ba074c6271c5e1a4c90e8c85018a49cc074846d00e61292717c627101e0de46b58b9f1c5e248450489251366247461c8cdd024a189c40783791742406c313880f06f20d345a1881516ba53745ae83fb102a2e5c4b28a8d14862c245ae8b8d172a0b7c0c5861d1c8a42f44154e2f9ad6189c407834d06f20334717901b00a62e845a18b9f16122d745cb8b95102a0b7c00a8309060e3dd40ea827f1c8a391c4d789ad1a9633744c4884f27e20fbc5c9871f29861c747574e478c4e203c1bc8b8d0c3a35ac5cf8a43151a2b447a586df1c56069c72383fb2179391e313880f06f235ac5cf881514862a344a4834d109e285c7348333066203c407981fd190a17cc44782470ae211743f382d1099a47ac35d8b929c8b194c8789299172538be5d08e29a4ba38f450b8921173e37fe8b78b43060e0ed45ba4d6f9ade471a6fece691b85379e7898b749b87451c5ae4daf90362f7a6d0d38700ed365631390cf190935be04d819f1bb248726b5c879129135862e59273018a007c64293c70be534d602f8be499eb07d403b4ce788be12da66bc60f1752185c5894ca9833e1b1a366c58f186e1f2c2a387f2823f047c5e746c78d8e02343664c618a921a22626d4f100ed312e2cb8bc8987f08646734c378982160c27d4c2fa2ba2f8a616c3d7251201da2b4c5690aea1c2a05cc0b902ba30fa60dcba106ea3d4a60cc2dd05620ad41d24c13852a01da534c7d317c927de71e8937279d273602f8b7c91372d6c7118b3e90cb2e1c7308b548daf07f43a546a99e121fec332457d972217fc5c741499e4e2012089c9cd17850236089814900be0234354920a82fb2d7458482e702f90c7e7df83308293023435481490afa54da115c291052e115a0a4c1490afa51bc2be86d7011a1aa418f8f850456060218fc6d7011a29a44fb889b0dae15f418f886494a32c1c7208b40863f044c046831f10423c945288c132b0246dc7778019227a424c17392b723e61d541a68d1b2971304e5ba8b5d05ce48648f9431f811a1aa4ac3831f1dc529a6924958117212946b139581171d226e2be889a93ef15f4a37857d011a1aa436b8eff20f23b8a4fac7890f1622ea4f2c41910c1273e00d801700322792434cb2706c22c22432c6d7011a1aa42be88651f0a2174115818113ea15bc8e78cd70ca2106433148658dae15f443281131136273c434831f2a9521a65ea8bc510d22e7a4e7c6d70afa219477f954a913702343548ebc90cb226c36b808d10ca35ac86893929137023435488610cd60664a464865811a1aa475f46d7811a1aa42be87d110b91afe3ed885c8afb21cc046443584b20e4a18fc6bf1dd102fe3e89548811b02fc04681132416017a034d33500d105f60688b9082ab25d42f1408d811a05267d38b9c81fb079c12240ef828a43d2046c0fd017e05f44fb808d02aa0524077944c84231e943f940ef817e473c799840f013603bc08984bf0ad613142b291650c9219448e5916318fa04f46d887f30e6e0b7411d8233068d052604680bf01fa05f48e78f3302aa103c4fb88650422044c04d80ef22b610d466b85ef239a49c419e85f90a1a158c44d84fb00a20524325865322c6475434887af02e61fcc11e831f1fcd052602892c714d2052484e87f3047a0c7c723857d13e510d68e78f33081e2194108809b0ad6273a108c09b0992368428691cc82ab02fc07e817d011a473c42e887514a102360be80bf011a1f3c91c408d84221c44108843501fa05f404d80bf13ee055410889f702fa02fc7b787150a26023221ac9f702fa03f407780bf022612fc2b9856b098a159479986490ca210248b18c7d027e02346d887370fe6079c16e421182fa03f410884351ac10556204945f02a9084607e821119ae05f404d86d71d16043a108c6d702fa03f425f85731e66102410846d781fa27dc0be86d70e32102438d808d81de02fc0898097107e458c138944b23620232528d1cf25f63cca4fbc17d017e31b24e7ce8b22c91af623c85bc838b54a45868611162505f607e80bf01de06040be81c51d56044c0cc864b0ca2144434881730332067499541c5817e557c0bec0fd017e03bc0c0817d038a473469384771d49071605f80fd01de06041158861038a21d44f18117097643d40a18715008d09a694e93cc838b))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x457c777874b1c5a492453f89e9101222143f2899f09fe180cb194a7f802e00648af85f91c5a29fa77fd5552c6613f427f849f0b2627fc308899e935720147718357869a006c00c801700823bbc4d5801b0032005c7fb8357198a4dbc4f74a7f8032006c00b8047008251648088a7e9dd3337caf74c35910230d2772c59d12a13b5600d8019002e213c6d38693221249224d5cd1b13553af61bb80c895df15c425f8aee9d2f17bc2f986bb0d6e198c7e7915e9cdb172c2a28ede9cbb345c5cf49e793ce09326cec6291b3939165e38657181d3886064836b1d4138069328d9e9acf1ffc1af83068a6b0f643d085349a2715cc27f4c8191123e2a565c37329b52ace0468b6517262f7c3e18a4895572b840468afc941f1a5c5b98919811a2d9246bc631216101160228ca10fcf2e84347c08d172516a66f8844d811a39ca022c82101920ddc1b5870f1942211475e85a91daa11340228b96889b1ce4349869721210116064836b19422d7442280c906d6113476a837710423af42d4863322020114650868f0fcd1a8e038868c8d1f282450688a913662c245c88607147a3d447a4444d9daa03241bb836b1042211475e85a90c662024880834d0846328474b8ec3098632dc83f85890fca1d2c0cf931510221b2ca28844c8b533284387804501920dac1bb8821108a3af43518b93102a1c6c38c88d7142a352c41583af0d1e16a475889b48d1f533434748d78e2e1c6c40a882111ae0fbc9f88b9b172e488ca2f94511901235e38c884f109a1a4c3d8935b05120394a669453291d1a8e064837706d620844228ebd069a108c6508b95089b1a8c2268b748d4701143878ca1123111364228e7b102a280c6a58cdd1b4e515c4228e7b102a2e445ae862720dd03266508e5d173e113438b8ca1008a0324387880f0c5a2e3c9a88a09137639545848b97171a2e6c24280250f0e235a226d193084611346508b950d4632845c848d7819a1cb40ea831a889b03246508b8f084632845ca8ca123262e846508045101e39745cf85f905e22054226898719da395466e89af14123c2c36e8989105614b414188d7151a290c6dd928091af1c3c72e80c90fa61c5c739444d994211345c88ca10e1e01144078e5d01922e7c40a85f90c5a283c2de88d7019a28546a58d131055283e5cb84851719235e2de80cd109e0fbc7748e3d1ace3c5c46b8a8b1c02283a53acb890fa62f8a226c42319422e54650870f008a464c72e880f0bf203242268b9f05e22b445468a4316122e5c5ae8ba1171e205453a86df260204d45048a17131220ac6dd878d23e929d64d68cdd135e352c40a882b1b4e0ebc1f783171e2e235c6b381c914d911365cf83210ba22e842268b93102a22a43e993dc8193108c6508b95101e189c8c98ca101922e44351c6971741032672e919319422e7c5d08ca1084601148c9880f0bf2202c31386a31b12014c064951d05e2205453a93a70dbe1b745558a151a9620ac41381590a5a2d745218ab3070a47d2555ce3d1726479c9118717028e542253ac0450e1e32844d78d4b12332e5c3f3ceb10e2e2e6a351c0c91b12014c4078627101617e472e919308463284927821b24520fbc38b8719049603c426f92d30fce1d2c25492d5050a3df45ec8be5194e2e42144c71b29520a2404b91ea81931c3c73640458e1e1a8c1b58919019229d4a5486a306d61c3c48c80c914ea353c3138111068e087c38c804481931a8c1b589191b12014c6a786271cba464c32984230e1e3284927922909ea54748be83ef033a1c5c6f180c9085209c4969931707563df41d78be317be2aac4278be4955728546a58e4d17b5246621186a306d6397461787d32326353c329870f194256345658e21155617a435d8919068d388621186530d460dac72e8c2f0fa6328477f4a6d94da03145074aab86d62adc77288d71ace087cae2801f15552b2e914864b0c9e17a42b68ca88d47108c3878ca115960ddc3bc8ceb1cba1a8c3138c2f1c421f4c9e18e451e3a3c7c38b95449e3f280c66e8abb2bee2fc278ecc2f0fa6194c3498effab1a192a722cacb06ee397477f4e21a84e2dc2351cca116ba32843518e210ca62e4c41f92229c4332842118acb06ee39745ca91d919d617e472883770ef232848da805315672c245d08b9116ea1a5c07d8cb9142e39a44548ab323111a8e650842315961de41bb8e5d1ca22e5467585f90d263c7c5cf8b0917422e4432b881501f62e3c8da805322fa1a8c73d8e3d16ea285c1738e6911520ce4559cf4903fa12a48ac874a8d471b1438c86a315652b2e3878e21159639ac04688031c1639145ed4acb8ca638845658ca108462e4c2e485c50e36039438c87171d9a4c649ed4acb994238845658f1d0d1e488a78ece210c4e18cc211870f0e32194c38b871b03f201d425285cd01ca2acca6b911a959738843878acb100e39b653a8ca124452b2e710863308461c3c650880b06223c745658e6d00ea570cae74f1d9c423a9632985cc9cdb4a3429f8ace9c43108c3878e6d1d4a3af4aee8e211c9f2f6c3168e4e9cdb194c046886d1cda30ba750cea51d7a3884316870f1d413af675e8ca10e1e3a943e98f1d0e2e3c8450494709e432dd47348e7b16122e5c5ae8b2705ce0d5419980f119161d745c64f1d9942476476a4eff99422e7a774c7d317253a9675287d31d7b) (ReplayFast.packedGroup 6 0xdb46db502da20a0c442e485450b95263e20a898ea027026c04e8428a0230eac1d28199085521f6361839e8d0f1f4c5c987d310fa1a1a802d0cb16213f9e339805e81c7038c0494fc5a4120e9a7a6c3c9074920fe16f8f4c80cf019c41f80929f7b05ac0db4fb984da0eaa7d3c7bd07ee21327d2c88b2a85011e2098411008d3e5e219924a9f1712f47c2c49109ed3dbe82c8bd31636182c5d84f63a38248fa33ec0e70cfa1722062d3311ec617e42f980c51bc507160e29362818b007c7b193311ea217e42f785f3033e03143878eff22921d2c0288239046a0c6a7b2c29503f13d8e99884c31ea3498458d8bc30c2e2ec27a0c827181d3cce20383a49e5f101c1cf4d2387b20dcc4408d2311020f641b98f2f1b1e1524616816f134d3cbe44080952486363a691cd23062e038414a80770a92363a793ca9b1e4d29c653885f69d37068474d4f27a636201204ac0970a8e1524a478373012a3c9610a81e505b609126d0d259249d025638c809381260252478c8f10359025e1b98f5307ae368204ac097012a0e7a790cb7306b22c7a78fc1390c9d3c765fd8f018eb22ed2500ca01048d3ab6904840708ad279e4ec805313ce092a627ce8b17ae3ab4627963c9dff1f343e5839e9df31c2438385930c753bde79185f69ddf3fa4a3f8c229dd74b3497f4ee3811a2f22717c8451efa3e647178e3c9dab21c46654eaf811a2f82669c877214933164d1839e995f334455d4c8b96f60b9c5b14c158eaa2c9a522d06d1fa529063a98b9893ff07640058015060a05747cb49ef912640ec22f85ba93db00ec01e8cb5150927a642582ad109d277630286de93af56044378ec7073e1acc8a749cf8c1a20124dace4116b926865c88b27133f0bc45cb8b8f03ba45ca4cdd2fb10be15d443049858a8e17124c1c09d0855045e2f8862d022d01a643c80688f5b0f3c1d5944900e201d414586891b9101a61e7883d0f5a01a4046867100451eb61e7883b107a15243d6801d12963c0403b8cc1018e478a4a5c07102e62902034c3cf107620f42a487ad148a0a2c70f807700d205cc0e58a40908f052c7e7842b074d1eb61e7883b107a32bc1c887ad02d24cd40f69448873f01ac4eb801929721d6caaa80470e1e44f21abc78b07763d6a0c0c65f01db1e244c44047803252e4035875513ad0106201834a806f34ac60e401b8c5e404200ccee3002f005c00d8019006e0dcc4c2403780d6275c2fa801b0032005c662803706ae0d4c4f889ef19ba305201bccc501da267c03589d713d2497c2fa801b0032005c4c1894b006e20144f989f11a96049466e8c391336305484982df13ba03dc64589a100820f141e49209075e452c28f83051c823d6c40a8f7f13fe1e141408e2b008e273c7cd8ed110960fec34d8e30808f479c28894c10c9e1a4c1cf884b0f621e0a020c01b002e006466289dd1336010403589d70bea20144f88cdd13d2497c00d8019002e011c4f6884a808f27a492f80ed133e1a4c34b8181249101064f4925f0032006c00b80471dde1ec402089cf0f6626d2020c0ed133e01ac4eb89e924be17d440289f11872337460a909305be3dec00d80170032322c4d089f31a96266c07b8125130601044a580371dde334c1f7884705b61c5c6ee913d22961eec1238f7f1c62075418283bb1c56147ca554cd38036006400b8cd313db20546ee89ec99a701ac4eb85f5100a27c461c8c5b2492337442786930301322e03589d70bea20144f88c3905be03dc66e89f31272049400d8019002e260c01b881d18523f4c1fa8e351ed61ec47bd8d8b184647ac658890f227a02f47b0820907323c5413c825c982b03b44cf89e924be006c00c80172782100c1f789a1103a3b524dac74b227926160208eef1a3503b64c280ec93570b6c79449858032006c00b89ab130a27b24d5cc15108a01ac4eb85f50032006c00b804700823bbc40a89ab13e233744da8c8b0e96266c3d8884b0d260b6c445859313c2525c3fc8547094d322e02082db1116164c12582472af20dcc0fd49b5982a3bac03589d70bea26ac4f981250036006400b8d8713fe0b6c4da4c15ac663054387806b1df13056b19913d00d61d4c4eb49b58036006400b80411dde092c123834d06e60db40ea8cc52126277416f8e9281db27a492f406b9dc627a4777801b0032005c0208d1d00d63284662406ba4be03b403580231dd501ae443806b19a6267a035c93f2c66277400b80190036322c92494b91d5e424c2fa869700d644f43878ef6927f18cc65940ed9d5e424ca5c834f05be0bc492f80190036005c4d083f501da322c92489dd117224ac092899b1bba452cab28307019a235c99f40ed8032006c00b89ff1d5e424ca5c834f05be0bc4076870f0e2e26d40ee89dd127e3a4c60a891c9d5f35fc77140ed81da3baa716c88519a5322e3138eae927f52e400c801b002e457c3878c8b127e26d253fc635202127a60468eea8b6716cc18445f58bf2006400d8017008e01044f4913d0bea275c3a687531dfd17d62fc80190036005c023804122be29fcb1985f52292326453f96330bf2006400d8017008e010427f8593133e492430389dc8beb29fcb1985f90032006c00b8047008213fc2c9899f09fa27a48af849f1cd6017c4ff86cb0bf617d49244a7f8bf220244ee88850c3a267a4f4c5f90032006c00b80470082)) (q (ReplayFast.packedGroup 6 0x9b643c8809022a08746e58107107a0f7483f86330a55045643c821d020e20f46f287a720fe045465682b0822b045410e8dcb10f2041c41e83dd04da1e540b387a709aa2e4a065c0cb0125146680394a889ab1354327864b0ada416a08ac11510f2202408390e10c5618c4625887b0d56017c35386e702fb3bfc67f839e822b08746e58879020e20f41ee90e113b209b43ca880910160d340be862b25ce39ec08a417d843a372c43c8107107a0f744ec826d1012483c1d7817d0c5a18cc453417d843a372c43c8107107a0f7487089d904da1e54973880b069a483c11483af029a41fc28c8b970a3a1ce473d916f12e2200449d88ab12622d740be833306620e541c981c30546083c87989028a3b017c77a4519843a21e4083883d1bca1e9c83f82b084db21e440485f910160d34083920f21c2276410e8dcb107a37941ee83af0f4e1e5483f826d242a0ac656785cc84db21146498e8b011a424c8b7880112e622ac4ba8b8f04da0fbc5848c73136a1a4c5a48e19167d09b6849811482fb2d6c5288b78822b05f45ba4107843a1ea43ca907f10f237bc70f81070fc60454649885f10ba31b44058437056a1b1c16e868713b2266a08ac107043a1ea470f8c5120fe1e546f788790a3a045434382db13b236d208ad07f043a1e543d48def18a2147470f81071b9605a40328879022a09b44a58653056214645f28c4b1b5e20dc5a7908b164120de41b8be7177a406458a4837a5b225cc67e8e4316021d4458b4519965a2f343a88bce856345bc60c83a7086e202a136c519022b41fc10e87950f5237bc628851d1c3e041c3f18dcb0ca621e44058e211b26045416e82b505623494b054115869a3df4625836f086e20dc8b790931bc609b408a8bfb17e233ec5e3426d86de2cfc5b3905120322d8208ad16f11b62c1c58c83f5022a09b47c4c4a90dad378e5a48bb717964064587451d843a041c3f687e31b9605bc0b487a918a241fc3ca87a710f234e4405880921220dbc68b82d3086e3bb438c851d25aa1d2c0e882228a3b1c6428e8f89073e068c084c1091bc5424610e87a918a22e4a083c21d0f5231440838e2f9a2e2e4a6dace2f174131b642f81a110b9041e4a58879101641fc10e87950f5237bc0838c9318da36d4727c39f0d8e1f446184db58f52387c3ca834d1b9605bc0b48c5100ca35641bd8db51c9d3afe5a789a11701393e8498b7d1696268617089a09ab3104c22b4c6d942231b2083c21d20fe041c4a585191dda1e5483f88791012202c3d48e1f1b9605bc6288def0ca61e9c3168c4b1efa01441bd909129ea3ab41cf85890fee15cc73284fa8a33087483f88790f5231446658bdb29762e62274cb8b05c22d62083c21d0f2a1ea46e5816910f2202c28c8ccb101205cc70f907f1bde1e9c7278106851302fc3e48ebf1ab20e7c0d0885e820f18dc14484e90e861fda021c10700850a2684c874b0e320a2419f80caa1331f8473290f899f733ec5ac4e4fa0fe18b42954519929621e44058809043a372c0b787a91c3e314483f87951bde0194329837b08ae393c2fc86370a321fdc274874b0e364a1228ccc4b07de1ec43e48eff1efa101c8b7909322f214624a5c21d20fe01944a58dcaa127485c5ef494ba66a07344a55091a5ce45bc4b88973142e33f44ba92e7254a562487393b527661464847c3f525f13f861bb8318843b21e441c883b02ea202484780771eb23404902828f0ff21fc449386f72b9e18cc8958fe1011a135438b8eff0f9a52a4803821ca11f21e4405817500ea57fc33f86830a82110494686871ca20f8a83fc8790f4241fc4058839107605d4147844100ee15142a0873704764a3283fc7a110f21fe4404883910761bdcaff81752b9e01dc277962c85670b0415987f0a0e72184209839ea0db152414a8e091b621eba359c0bf0d6511263f984490fdd40ce59b8787166534de8198b2087b729541ed91908d6734dcac086b29cbf19ec72f50699106210a630c83d18c220ea359c6b3073d3b668a891531db20e7a35ec6bd09f5418e5a48b4b0d2e02345ac505980be2f8a7f0c8391fc220ea070c0e101251ad635986b49ecb38943634da58aea1b1a35ac6b5073d132e265923d1b493b3668b8ba0989f15c40cf839e93071c644c18aef06da2e820aac15512e52bbe10d8f172452067492a8de30e361d2c0858aef247a014c86d81fb04912bbe10d874b23de0e7c16884f5048a13ac63b87f29307086c1b48d9f249e067492a874b1742346c6d084c100a524de0298df8908f1f143e3839e8a33313c5ac44f38136260a136c2e720e63daa0b2c84d126e377a0a5c74d1805045e0a58717022d052e577809d04d63f3c1d284150586198c0a5831d06321c7c0b281f91eca1c74313807504c61f4c28c4165813a1c7c2f981f91eca1c7427980750a32098a0a5cfcf04d60e9420a866308360264063816501d6211c313871d190a1a9438f8ecc822f045c18b83191bc20e941d5819902960e7a08bcaef06d6418c6f0826d063a1c74049939f018e0e9c82c839f0342045c74d5059813641642155063874a0eac80881990cc60e7c82cc6c122a237b640385f08297031c0b280eb0296189c35b95b923912bbe6f683c306ea378418c83a51e660eac2018405073e031c0b280eb0cc6052c31385f30e2e2bba826c85d10be3bec0d0839ea06b) (ReplayFast.packedGroup 6 0x2e24a6a878520b62e048e88b850f82448c8a2505b8e1e2732828cdeb16f227346508b4101b63afc72a80250e1e2e026a2c6311a89401e8e085ce9fdf0dac0644fed833a04427d3c71f01253afe7d38b791bd72df44e6870f0e2e2e0400f8ebf195a37aa7d3c5a31f4e1b4405f93c29f7f16ec89a812c9f4f3e9c5bf4fb98e36042a7d3ce8916ea3b1e44489cd1aba1c3c72349cd9d8e273277ac10b1b293b1e5c18ec7164a2dd44438757195a2dda763cec706f22dd2763c80b1d7f221c5ba4c479e7e285c45489c30bca311c6cd4ea1ab2a3a1638a8e7d8e26024a714cd950b9511b631380bf19d6345c212846c9c43459c41f4dbb9b76424a709cb89155e023454346a980b633743544e0784360d2a702c4c90bdd005e16d859313561fe43ca87a10f52372c6f78fa5036615d481484570586005a6f9c66101b238424f3c50513e6352c32f89e70a6226220d5c17f0355378e34e817f0dbd215e34e88569b77023497348618d6a21826dac7190e364e7a0c3c187031a4c226c9c1b10e11359640a8dba920b20844824ca7a57e43fa639c5d118e521ee303887a817300a405c47c78d2e329a0c7c7c7031d349640d908e9a470c847144cff9d7a3a82309c81d1f4d05060a0917e828f184c98040e59d7a3882049c0e5012504ee09d809282830504049410b8216024a087c1470125031e0638092816702cc049401d803a043a088c01d022133ee59a8cd78ebe2eb2307c60f19ae2eea3eac8711d8e217443087d5082601aa64ec10d0689324e1bd8d8898e74ed49d485e11c2603ec5854c6d96122c9c1aa8b5c8faf21bc430885f0fae1ad2628cb9917222c245938b5d29fe2e32482d3c3120a2e3a60cce4517e12bee32b8e1c95c72fa480e8b1687b70f6c5bb4a8b9516371c049413d827a024a55bc71501c20c62557cfed155e2e22513c663141d034e0698b20941f17c42fb8629099928062cb85ff144e14120b7c16f08ad27de2cb85ff015927ae0468fcf1f724d124f3c5ff0b2e327428249b58c5232fa4cfc7ff0c2216e24cdc373270d23162a4845508a605bc1488076900f0f64691883a8d170d1c0e88a648a5718144f888c519ba27a228cc2831f69139e40e907c82b305640b089dc8897021404387be8247048c182431fa3ce17142e4929109361a2a11cc23917d1097e716802284733fbc5f841fb86f236ac44382db0c66279c04e8d14803f3af400f41659c0a266a00fcd170046007c31980530c62189c05f808d114e08e438d82c7063e201c0fd8ba100a6091c168871b05ae09c48f3808d173e10940b2825f089640448b784e720f6521c2e68693019a38f44fb8a17104a24841838b4289cf1c64324850925aa138677f874a84bf479c12f416580a6091c16b91e702ca097e03b899b159e097a0b2c053048e0b440b2853d23ba406c8de41658896023438c90111d0e05943d8874b247a1fba0b2c16516e907ee11d8c7703f601d4ae742c786e2138211cc01f004607f410d8b43011a02fc3138631173e229c2fc842504722d7416f82c717422a345688b9b16122e545c8869701f6381c65a8f9b1cd2285c78444258a562d7218fc24b04921c6c16b81fa84732d74313808d017e18c45a18ba1173e2c245ca8b9101f63a3c7488cb481d32d9c5078b62803f008c07487cd0f96007a0a1c6071c0d03a6011880f01d2050c00f84c10e9608e4162c58909fd007e00f839e828703a4011880f06e20de41a68ceb017e023404e821913464a1c4cd831f173e2adc16889eb084a050c16284e714010c7e46b95cb0cce406c94740e9804603a418f809d27cd03a6407837119d6023407486a50cce1b6a18fc023101e0dc41bc834d017e33ac0468b9f0e32266c00f842b028641ec252866f1be64ad20a1c5cb019a406c6998b9717362d0c3c38dc2803f266c38d80bf011a203c1bc8371173e33ac4538143003e1a4c0d085190dd64f6c2e2865313ee3b32011cd1700be267c011831f1aca4a1c35d8efe863f26d44cf80bf191e2e5c5cf9545141239545ca8b43171e195cb0a4023811a008c02f89b5133e294473d916f017e07f46478b9f2a8a28247348b5d063e2d0a528c3711d2a1c6c02984e189c22b8c6fc499f936a017c0468023114e2944029899f06e213846fc871b15c70a340fd499f968639ec5c78b5d1f7e267a528c0bf136a02340118e89173e55145018b9b171e2e442cb8642803f007c04d8ae2936b3af402f49a1813a3a124cfce7d16e9266e38c871b0125252e0b88293062a0f8a453c8a7011a02fc96948db9736206c5d048a7817e21e235fc8611b461afc20e839e90f71b8c4568e1890f33c145f148379b5e2f9237cc6af10b91b9e161839e8d131b0463546878042007c74a862d09760dc42f785f3033e2bea295cfbf1685135602f8bb884d32e7c5578269171d0f6e583861d16fd0ac637c83da84db19fc680421d80ea01c434494f8822b2e9c597875717b9041e9b68bc6817f41fc43c821d0f2a372c08390e1241e20f41ee8115101620241a6826d056218b405f884525ce2d0c5938b9116ea0b844cf4289813602643ee40bf822a21e4083920f101608746e5883d07ba2024158837b0c5a09b41a690e10f521e5483f84d5011a02fc84982dd05123afc597851d8ea22f7226ad2e716b226845c542b190f2045410e8dcb020e20f41ee907f0a55))) (q (q (ReplayFast.packedGroup 6 0x50cc35e87ef11164fc235ec2dd0676424c4108f171ada1ec43e487491be24abc1a583ef19c2273a27fc5930c6a22147168c6e85bb0cec84988211e2e35b43c282dd0952130425e907d00a2137c27f94330d7a339431a8593110a38b46278c6f8a0231bc38146bd904232a4316d0f51ce513fe07888210c1a273c2e389f100b639cc2f2808d1be242944108597212239cc317871b273e42c219fc7090ff20b6499d8e7285bb1c6c16e871900850b7638d8f170f0a208477f874b0e3236d4110833f06824f14619839f00a21bac79c8ec70b1213ec27f87f30c5a0b7403a8e650b7e409c739462d911635fc5248eeb28650cee38d911110421e1419d8f170986014483e8d6d196e17dc2f990910d2617e4314862d213250cc32b8fd513e627ec9f88ced136634ac36e8f390af2036c35e433b89861c6c74d8eff0e96088419d834110223a549238ef71d8e1624360888d227b10fc3f94f178f0a065c1b693f0832f086c8f78f17245206741cf8eff056a13d44d184eb0fe5028641084d3014220146b6821b104235b41a680531a364fc2050d093102a27cc4f88d4b19ba213442583ef0d262f6c954869f032e2e5c0508b3313370db410d825f80a6346a0cbc1451b9a4cec32540a197ea1e243c58ae914b62a944018845172e2e047eb83b901424f4479c865306ce524c0cb864a83f721d4a36416b812e4c9c0b98690806344341b682db011a20843c281fb286644c43f9888b006244e46c085f700a61594266824d0b2a524c01091c48063426483e861f0af220846f8910d06da424c12f90a5211e163c2c4908b073e05e40188e1b1e720f5c466899b02d601da018c61f104237c495789f113f6365c66e89b31e1627a436e911b0a661e1c867803117f9097e8499099104237c48708e8f0eb24af20fdc02304be07ea89cc6bb0d6e0e7a68fd08f270a347a89ac08d0fba15cc35b85f6a2631fc449387dca1ff208473990ff05e21b440468c1ca22f2fcc3c38bfca1ff345c9f8444d90421132868d3691d233a4465c50bf910e1e1485f8eff21fe1fbc3f8809d0aca10dc2208e330e9542fe203871b0e320502544d0bf104241fc3188dab00a240cc5f988870f0a25243ab908f0b2629fc8c68a88a0ab41548fb4d0d95d22fd43c48a5b0f1620844028d97102e42647858e2b13f626cc4f88cdd0f0a446c86891171be215e443a8d0ca2571a5c5ed808d1be1446e5fa87890f16205c5748a5b10423c2c0318e2b12fa445c2c083a30b51445e5748aa517ea208437181a71ce602346f888991d1d427e3c28f430362222c84f87f90e1a0b648e0509fa066164c84f50f990421e1485f94330b26423c445912321e71d7c8194f4391163bfc7a190fea17f157c4458d4520fa42fc855908ea17f42442118f391042134c0bb85eb139a351e3e98e728bd740cc4108d6d2126165c3008bf50f121e2c40b8ae914b62a941da82e11ce6259c019808d123a24843308df1188602b47f490be8abf222c41087852212351c26490ff0abe17ac8798809286543ce3c2888b1a8e132487f81b12212130c847855f0bd61c2c2c888211f7239dc383907d21e637c487c862106b2470440282d913e21fc47568cdd0f624e5a2afc82121e637c426384c90ba21b442f88dff0bf250cc83e855f24ae1d1e3a3834aa1e7104c928455f904239dc1ac817915d22a9440289f121e6337461c80ef17024e5c1738abb0abe3dec4d44d4790421e148848d47286617dc61385ef211e188c93290f8a2231c64085510991161ab435890fea1f341f43c290f91116067c35690fea1f31e1444590f90f963d0a87cc8211cee1e1487f871921f143fe77f839f05a61fc287cc0f106b2424430a8821033a49446f8880513e243cc61c80ef1fa62e027dcc4c71f7143ce4108e72a1c3285c6cb875909a620849c28bf321a235b41a68b9705b6014c6fc8f269a83434430490a5213220548708a17142a286c4548d4b13661d6441593a71e961b744ee84db14b60a0c0ac85e5113e04846a050e1904243446b68609214a426440a878510961ec487086dd0af21d645cb90e585b61fca870c815214a213c1f7882121a235b41a684d31362365c3ac938517e63c5c79350d18c12429484c8815100a27c44fd8d9719ba26cc7858f4b21c216d48685099a1322f9a870d0a50c122014299881513e23374425865d21a21edc86dc75917e9434640a8609100a27c466e89e9109e27ec4d9805b219e05fc0c486e309b61792867d0b917ea1e3c53150b98f161e1c64850a58ba21a5c84c92a8a13f1d7c84750998f0e2faa56dc6a115b5424e5e88787179942465e087871779423e5d787871755422e205840d073d41fe02f8e729adb35b49f88d6d206641f41b0943320fe35fc73b4f399e722d3a6b6d07f1cee2cec58e836128660d6c5ab8b9f110e35b283fd07f16760d5458e507fa0660d5483ecb190f0e2c5282dc88b07ae115422981b305b201da828c6b510c53b1e2c487ee9a7f21d43e48d3e9c0b188c7024d598362356275fc545094938861a982df0315384e16d91230fe6222c23e422b85b208ac3fc4deb8c1a2392528ce0114a127365ba8cb320b637ac4e6862d25823afc583863516fe2de45ba8ca1168238744c888ab1afe345c7108b5a939b2dd47638b0716ee2dd48288a091bd62de44e68ca11682221c5bf80bf1c26) (ReplayFast.packedGroup 6 0x1e1441586531ce600c43f982891b4a08843ee856f0c91088693f910c806332ac2d4874d17ea1e2c19d8ae90ace426422692af104237c48528f3f142a352c415865d188638ac739801b23ee56ac2538a171b2e3c9c50d89b3127222a41a68aa50c0a1e142bc85890b1e1b8c0d286c10fca00c4845941b01e248242f085e504421ffc48984b51fd210d2360c2db224644c416184588d7f1b0443e462d91160b6c2f5c5930ff116a600d91168acf222c00d878520aa006c2c98d1e8abf0b4c3e887f083f7162c0fd405d85be358c720401b90420174a198a230035054608780ca8037208402e94330ace2734410805d2866157c410805d2866006c1788e73003e0544410805d2866006c85f880a8acf208400d8e77089a37c41fa8567213241f4410805d2866108c79c83b51c5a424400d8e7718aa323c849456790420174a1990ff0abf011479c444f90da1afc2b3904c867f3bec0ccc6b510b901769f8833f2132313c19f9099104201743e48df1255e1ec40cc801b1cee157c0bc833b104227cc4f88d4b19ba39cc614884b1ca6088434d83ef07f6113c8678f7f1e71157e3168804867f208402e87c91be24abc0cc801b1cee1e1444581b1067e157c16d87f90b26164484785eb100a0d341a9845b07ae3ce22afc821003639dc0cc805d0f9237c4957833f206635b4402875b0bf2157c84f90930bfe424219fc1b111161ec43c2882113e23374614884b04421a4c19f80a18362222c3f485911d5901763c2805d2132222c3f7859321f21d64847405d904216a4368819900361e1441088451ce6028432986572122017411086fd21261aec761908f21e6384c284405d8132101c0a2844f0c963ce489c805d212502864108e73102a313c368819918de20144f989f11a96337441580a1075e101c0a283a698df208400d862d1ced066641081991ce5313e30f907c83331e147a1801b0332313c8478c6f142e365c3ac8f2698df20840468df1255e423c84c861b003639dc31680a19042006c73b822105ce0fd484c8739100a27cc4f88d4b1872441c0504c4f80361e147a1808d0332088437e9093104239dc6f883f521323bfc39c84c30e961c6c0fe8c4f1ada088c7b5829b125639a46a58a170141313e77f82db13461d1e3f98589073d1bf64108df1213239dc8528605195e18b61ac907c833302343c28f431dfe208400d8e770c5a10141cf854d0dfa424c0cc908f0b1244f476346fd9dfe13fc89c84c90ca21d2c38d856321ca088a316c7851e863bfc27f83a7241211242c7847d0a82193a02ec8211cee0d4c9578df121320cec8528605094e017440289f313e227ec6cb8d4b19ba30e402d86a913663c2c4f489ed1f66433c7cd855d17ea3d243c78760833320846f890a5255e42646a090e10cba066227fc7190e36043a227c1451855066619d8f79089d02866dd8d8b109e0cec34e90cf00aa421c0cc80a084432e140ccc7871701028655691fa803720843c2801b09a602840cc93f109fe40cc1108d7f27e113fe16d87cd0e323aea19dc78d0f122fd216ec5710ad619220ccc19906760b741508fb906950b7619d8199021a1d1a110c75f2865066619d8821099208841cf819903420b72110c33b24ae02843c288210132088420f82b50c5a3ee43f884ff068e37b444644ff89923ee427f87f10dfa17c2316c33b1042107c6f892af082a08841f7801b0d2617b41a3834d189e426464794330c5a213a627c01b1042313ca198fef139a43fc79c4c4f8c3635f219dc33b27e129fe35686b1073d1f3610d874a86771c6c888833a889f27a4867433b904217dc19d908b0d6e39ca19dc5f710424d9489c8e7281430cec77f80a121262084086844e867720843e48df1067650cc77f80a1212604343d8801b0e920d1c1a5834d07de394c316ca171b2e20142f5c62120f9113e6938e7286773bfc0509093021a3fbc79c8dff213243fc31640a1867602847f78f3910421f3477f909921fe273420b8e73028a1c6c375433b81423fbc79c85d10036221471689d90675028641087c91be2174477f87cb0f62006ca1986090eb2028219dd0912066134c410907d0eba17ac6a38e4685bb0a14739401b8f0a423c78b833b21260b7400d809b0f963b1c2c487f314fe113c7a193f0889f2084a198d6d2132181440289f119ba16a44108845102a369c44683ef089e0d1253fc01b0f96423c3c28ec71447221c9f8401b8e32006a316c9cd082e0d141b793f0894f181479d401ba11e129c00d8eff14460e7a00dcf1700a241f419d8821206618b479c8c4f14fe50cc637801b21221d6c2f58b8098df0cec4108f171ada40cc84c901d13e64fc40928c6f0f0e29dc5c24c6fa132424c30688212256343253fca7f139a43fc84c4c4f8e36105c0a0462d8c5a0d9c9f8462d90420b741a281a1033218b235eceff10221d2a27fceff233e0e7a253d08f0676424c4108f171ada40cc83e84a72132181c27f9433139e27c44fd8d9719ba26cc739808d1be242943ad911a89ff0cec84c88211fde3ce487f89cd1ce61c6c0878f6521e9129e78b805120fa1e14410859309fe1af4a198ce50c6a2214716839f0a02065494a84a68d7b1a4c2c982dd0676424c4108f171ada1e1435e87ef10e6273c6f892af13e2337442783ef069639cc11086ab073d13fe2c98f1700a241f4410878509fe)) (q (ReplayFast.packedGroup 6 0x1c6438d8092865b18c419640678e3a1c7c033810f131e193c813839f263a191a4f5c3b51c8124663878a5090fb1d3438b8c028fcf1f9c7e7864b0c9e15b41cf47e7828a318a2c3d01b1a650fb65a187150e2617142e58a8f019a031c21283ed0e6e1e140328549072201dc5cf828b0756370a1f6c7e7173a1c4c38a85cb084a031c2e28653151e2d0c38881d5101e0dec0f88e1f173e0fb42c3944913991f9e3878b9916ba200c3f38b43182e0b7c3aa8753164e2e3424f90970b962a3c0668db116121cdc0ea81f1061247040928b9513e640723f3ce8510f90ce634b87e6816f037c00580b6822f017c31981171a9e2d7208bc05f0c662e640468ba10642246450b8e6913860ce45c891b518da2c9c1038d23139a203c8168e970952366c5cd8711022d246605f808d1742017c5cf881514450ce60468ba100be2e6473488a90672572c5ca869712322c243038f491c3246d41908b2718da081c2ed433991520c845cc808d1742017c19c86530b86199c3388b95173e1a5c40a8919093e2e5c5118a151a9620ac1d78fe1297524665cc8b8d159e2c2219cc9c3115239a45cc808d1742017c5218ad11612246407d86930d2e1a7c3508b9513d62e34258860b095a3c1c3ff859f18be0ce4424874093d72214a4b491991522a247348321011a2e8458480fb159e2e3424d8633092201dc2e4809313d607a45ba891926d2462418b8c6d03fa0a3c1224acf8962182c7a44a89811a2e8407386730b92235c2fc8633172a2c24add8b8c93d70c840468a89220a2b3c09f89eb074d2b3e190910500ee4ae41328b09164e31b474380fb28e52a2624d84a12af9275ea5f871f13ad288e83a8e3d109e1c7c1f794bf13af144433789798c9e1c740874919869a4da4584487d973a1c3c5cc85cb093e50421efce1f07be387c0fa8e85063921be3aa8b208fd31f4c4e647798e6e1c543898db10f4a0f1c09d94488843314c740937c883f01dc8e087030a7e171220dc41b1a5d10760d8839e8837106c31a886f011a39646ae8b9288371c3c315808d17921de420d841f08420e7c437840f13b2162c3e792528837106c3bc83ef108a18ac3188e8b0c6a21bc046841d1256265448c887d1aba1fa243ec8451d1621f45948b0122522cd243ec9cd05ce02347c68355162110760468b65011a2f7420d89cd108a18ac3188e8b0c6a023443e841d174d21f617388a712a11076258862b108a18c474585f9011a10743bc862b0c62211474589d707de18d4437808d133a24c43f4cb11117231447288b42883b2a4c2f1441b8ef2107420d839f10de1ad463547798fd21de23f2d5d916060d5459f47d7845239623bcc7d7011a1de45ee47d790de35523bcc7e50fae229c31586310c6a21bc046877910fa0dbc5c948b59622036c5dc487d90de202a3bcc8451d1617e4046887d0ef225cc4ba8b651c5e2c048948b288ef327348b782e70ef22c8a43ec80b0e722114745808d069a21f41ba916f12e6253c4008975138a24c4639869310c61ec45b282071e321d0243ec2292b811fa6437940510c11f963158ee28dfb282450b8f791f351b065b48b5d110e3574656960c8bc33cac5fa45a99a261f722b3d4991b35149e25d8f84889b1ab493c44358d62450219dc545159d0ca603985910a8a31fa06cc6271a9e3582018d3f10037006c41080312866221c21a80d91cee276477640d98b5210d48478821006250cc194844d0c4e424c258805320fa17e419d8f3901b21d5c7b3903303fa3472226c821006250cc6d59033086a423c3ab85a8886b0cec79c8821006250cc19480d9110e229c2d4801b242a18cc69c8d7f20fa37c46d590931cee40cc6b680fb040e32d47348751142e56ac425433b904200c46509432865320840189433003641fa0d3cc8102ed036641080312866006c83f8821006250cc2d480d921322a243188dab0ea240ca06cc821006250cc2268df1110e1a5c4a49092806316a49c28567213216a400d882109a611346f892af00621d345fa8aa515d256ac06c89f313f227c44fd89d1138a33744d98e3f1e7e3d8434e907d1536069c15482a51b36149c3bb42219c6e528c25b41a78676433c718865d21f503662d4874d0ace3c9c00d91f70062424c2d4836d044220140f58f3901b2422ca4992410f01036679c907d0b521d345fa801b23ee0b6c3aa80312126113495788211be2134c2b3909906761e1404d809d0a9a16243f985750ade49e484892a70652069c0d480d9086a3954471899f0b7a39cc81888b5226a03c409444358b5220845048a17194e3d841d783ef1199069e2b385a90e9a4a9c8488bf50f162ba4552844d255e20846f884d3213232ac19d89f51c560a7c2f08127034e38c43608a09142e10d2360ce55133e16f4818848a8bc3134c19d8cab0b521d345fa878b15d2310c4bc85811c56159c953844d003656ac55292af104237c484c86e10dca1a744d789ad1c62352c66e8435994e184c8fa4329932629343268e72844316a43a685671535056619489508063159c410844d1be2429484c860509a616a400d8cab067647dc3a682db17ea2ba4ad5878b1e7e129c50b8a1b069a365c4d98f2700620ebc4128159147a277462181a512f211442c0854d211500c6410801b0ace47dc2d4874d089a37c48528bf51e7e285c6cb8f27142a352c16d85d1255e) (ReplayFast.packedGroup 6 0x21cc178834d06ba34dc16d81fb0fe21f441cf8413013d30966a58e230b461e2c1da8819105614cc3688d6d024a0b8465e93ba951316b44d246f990e61be431187e11bf925d622990ad0f3d24be0bd8eae8df321cc37c486190e61f44430490b9562299c612485f9216217a2afc08d17be011c43987c31216157c828490b8822066242ec2db0e6e249c3fc84a1093e1652237c2db06da0932023c047011a05ec6b681251a9620641da882105c2388c41585330ca630bc5ed8be114a62f647bf885d13ea1e2c47f8e2b08de3224183870f17ba28ac06685a31a0e02ec24f85c9174e18f42e88917001a1d5c0f1485d811a011c8048bda8dab20647d7446f811a069e1af8b10808f023402388751725011e04687231a9605ec5f08bd91c4600c43e18819076a20ac36a86530f0a24e417081a710be1c5c42e8bdd22a23b64023846f25d6341a0d3c783049e343c1c9417b82f6069c6a58e23006224e4438878510320ed4415865312152176497885c9217106c436921512161f0c42f83ef034252041278783235a15b48788e4e90e321c4709492f90be0fbc0d094810d8e093c2b68782834f069c438c08d02f705ec1d9cecd0765069e6a588a302f6069c5f2841b100620846178e0b172621c46ae8b2f0fcb1d5c7e5426f9afe2e4a0d3c1251a9620641da882105c22024407834d10560c1c32980cd0e1e172402f8885185d05ee0bd8e2d034d063e17887e5216a2c8a0bdc18f172a221c52b8aa1034e24e409283b51afe32b44a48b6717522c4c5e58f1507ea03ec1a8860b290222e46448e3508d6070449781d51b5a25d46d584ad1662225c02588ed02f604ba0c7c1a71ada24e46a58819076a0b847bf8e2310561e142998653031e1c8c13781d500560a0439b8711117e240400282291b56078c5c981c11f9a4a42137c18f1a9620641da882b0ca6388c3c281a7024a0b84514830b019a09bc1a68d431b120bc42e685c9094217e4544842517222e343878697173231be2588c469513221cae782db000909be0c783b5024a0b8418580290e46352c40c882b1c4614cc7bf8d6d12721e447f583f50e222e6c6bf8b6c84bb2e4c6bf8b64831f352c40c83b51056388c2998f7f1ada24e417080310ed2063c5cb8a5b110e1e447f583f519962da20c7cd4b1c4600c43b48819076a20ac2998f7f034e35b44b2818f14a62e4c45f889f110e245446a825d03aa07746d58b2e84bb168c49c812510320ed41708a29061602dc1a8835b1c8d063e6a58e23006220641da882b0ca61e140d3812505c20e1438e825d061603342e68edf0b9218cc252907b031e4d6c039807518de46f4284857515be09bc8d6425d9a96388c40c83b510561c744b287690a663dfc6b6893905c200ac0ec88bf113e245447793b10e3e02cc09b808507f20974a40426986a2585c55d41a79a96384c02f81a704d22a244cb870f17cd2a266a581a70e46384c02f83b510422a22134c1a71c26017c6a583b5104209a43918a898e2e329a134cf9d00bd069e709805f15123e745448269024a0bc439181a7161a396c1ad8b2a951309a4709805f024a2a241da82e1069a0de41838e5b01b61c3c58a4269908a352c41082f1070a09a45c78125076a0b84442880b069a411272dc3b505c20c1c64482f114ee400ca0a4e13824a352c1da82e117722e4c7098889162227ac4b38e4796ca27645974e13904230bc4514df1901e17241a68f569adb2b446b68ad91be22bd405180a5110e384c6bf8cad12922b2456a8add157a2aac07d93690c16396a6d5cdab06f20b6c31991f89c27345c55e835b158137c602c805500f601f402b80791be232446a58e23006201f403d807900b2015402b87171bff1d348004df19ada2b6403e807b00f2016402a8057024a352c40c83b505c20e145708e2310561e143298df10b9a127c6e18ad49be3033418581d50e6e1c449ed4ded86be2af26e1c70f1afb1d4c8004d6d9a96228c092865715ca35b457a8d7d01b62af26bec3b505c20c1c55e835b15824a4c5684d6d876a0b8488c8abc9ad3127c31785ca9ac3023454e446388c625426a3d1e728a237343318c849a83124462985ca9a6b396c65a4d338e3a024a697c10f0755349e30f8b1e9a4753d41cf4d1f8eaa2cf2689c3b3167a0d746064d0d967a0d8458f4ce5a63239243274ce186be2c7a17dc2fb133d32ae7618cb7033e0072639cced1a962b4c3fd962498df1424363864898d7086c1224c6382ea05c478f85170195315633381452919313e149817100ed306e1b6910d068a44e484582dd0bed1f9e087864f2a2e1f9a534d1bb0fa62aba528c58d0fd3127428044e99cc617ec23c86dd1ad23c3a1d9c3b309d21fa45ac8a510c66127c6c48c1b220236c428087370b1e33d2528c4e90e1e34d23f4c0bf181e0ecc6278bf1167a2e846598d7f244217e43198b732bb22c7c5eb8bc718320b7c06d90cb20ce3df41da87e89193172c280901b0b1234cc4c78417073d13a65d083b324422cf45fd88c916b207741d98c4f17e22c7c1ad80bf127e303c5e38e8b225e29a427448c99f0e2f940228a5087672ed41d988c9167931463138cb2989f38b469a8e8907671c3c1d94c1783623ab207cc3a5082e10541cf40f581f203d46124a899112202a528c08d017e303a511c71b0e32024c619433b8c4e3b7c19d85ca8c8f)))) (q (q (q (ReplayFast.packedGroup 6 0x23bc4a880c3006a002c0e08c10830f18b403281858c5e40f205bc09f010a05ec60681251a9620641da882b19c23dca042c085016e352c40c83b5003220ac09282f11f3e1b540024085816e352c40c83b5003220ac0928229010a3dcc09bc35f161102166a58e2310320ed4415853300520a040158d6d12720b8444f88ef0109030e01489392902070401a40b782f600645ce408592a200d400581c10d1e0e4a01ac0291a96388c1408819076a20ac2998d6d005622fc48a88bb11fe227c477893905c2078c72693b1018604dc04281850abd006601a8019016e352c40c83b5104220ac61785a3000a08a4711853300520a040158d6d127204941708b1117b20d7c7ba846b203a227c45d818713e223bc47f8e4d10b502de01a8019000a0b6c6a58819076a20ac3298e230f0a00a40ea8ced016e1c8c39b8479092e09a4388885d214e1264250870f00a61c54123824d08de4a442228227027a0ae49834269800a08a46a58e2310320ed4415853300520a040158d6d127204941708bbb161a09a47bf835f08d640744fa889f13e223fc477885b99ba078c7bb885a816f00646a58819076a00d44158e23005233b40188769016e4a9c3958269092f195c4488b1284d304941da8b0d06be11ac0c340b79a96388c0188769003220641da882b0a6600a4140802b1ada24e409282e10b4609a49cc83071ee6227c45f88d5122a254405b80bb030d09a62d18d4b006a388c40c83b51056194c018871d0ed2006400282db0a6600a4140802b03aa35b4170836d048a084c059818714f22c4c58a8f7f03b222ec44b89510b3a2c3c0858c1a830f352c7118819076a20ac2998029050200ac6b68939024a0b841af8f75113e22fc4d2879111de245480e81d9276227c409b8cdd1eed00666a5817b104200d47118819076a20ac299802905021e1401581d5013e35b449c82e116362fb44cb8f7f178622fc48a849716720b6c4a8818716de0db4126824500a6084c8538bf728660764726871d276202cc00c4187805200ac6a58e2310320ed44158533050235b444f88ef02f624e417883851e2a030c09b80bd030e09a2461c36d18d5125e1788229183900d6014817b1ada20641da82e1092e00d458d8d4b03ba2fdc092896706b60c1c066846b1eea274446188d3105a14943888c050e1e2ffc3d9876e91a71e2487148c397862ac401581db17c240fc7728bd2806b05ec24b8b1b006a208417883851672234c5b783511185234e445836d11a5230e24b817b163604941da82e1060e036c2358f75006a1b44014802b1ada24e46a5881916de3c541fa948104ee230c41689a51a960ed440c82e11ada05ec0148035092e049458d8f7508d60c1c06d8bc312722dbc78a83f52902070413b88c3105a194c0668b3905b6075417883850a3e23a44768911026e05e4042818701ee0e7c8638e69142e214c69287b117fe3ca410c94ca91d32ac401588ff112e078c22e87232385230e59c82db111607543c291230c5a014c123914302f2230c3c6878921c62fda461c02b2111125e01a86d1024a352c40c83b510420e14415849711861b567b986d49187222c178834d2732234c69b46d590320b846b680290056352c1da882b1c4614cc4a882810da204945448306892f00a46a58e23050220641da882b0a6600ac6b6812505c20d741838f7315121b5201ac58b0136222c368802903aa05ec6a58819076a0e1401a8e2310561e1432989270fde0b643e285750ade15cc0188fa5125e1cdc03b8497093a230c474864d15be4f142fb48e98052352c711828110320ed44158533005635b409282e116220d7c88c8a72806b162c445802903aa05ec09283b510420b841788385163623a45e180db12ce27ac1838b3916de0d3416d824d048a1fe4029821b12ea0d045f089b5006923a60bd8b1b0b16222c01481d5127204946a58819076a28a45b78f1506a204cc474892f17ee29dc59c82db1aea1fe43c2882d0ca619345f04a2983aa28a459c81dd17ee23a4497c58b111624bc493873705b212848e08fa500ed28a644582db06da09345088053292e2f82497c7a51b6247047d248e98d4e2f82469c2db211611644ba81b10c5a0e7c02984f4872f162c49387f714220194017402985c22064014895082bf010c1cf402991d2049417083b50616352c40c882b02be388c514809f02f635b449c85ad017600a43c5827b1fd60e5c0c2813711da234c06f835f21c500a605d85ad0e46057c32985330f0a0334014834d113e1e4446a876901be0d7c1a8835b17862dbc5ce8b3905b617342e484990942127c029870f09ea093489881f103ce222c03b8be10c7a04f408580ca91d3049417083b50616352c40c882b02be388c29980291452027c0bd8d6d127200c43b486d50b5a02ec47480df06be0d441ad8ab1181a2fdc5b78b9d1672259438b88bf17fe245400c839526fe4ec47eb800d03861eec71589a5122e38fc25a8a1713861d0200cc89f11de194c09989a5026e2f8436881790e3a192c813871f0d8e0064085910c91d3352c40c83b51056388c299809f1ada24e417088cf11aa23a444f896504f63fac5fd868f872e0fe409b455fa18e520204fc047011a04946a58819076a0b84711882b0f0a1a3c497809f060e157c40c82e1177216b44a8455f808e352c71187850d1e157c4978c25013f) (ReplayFast.packedGroup 6 0x2b645729529100a27ec6d689b302621b9406d86531b1e2b121eec55f15822af405a83dd100a17e479e86190e9a2b9456c8ae90c5a1e941f2d1c1212d0f762af8ac1157a04745668739016a200c05180a513e627c44fd8d4b19ba36b44d983dd158a1a3c078812f0bf23cf4572888b135618b42c985f50f621e1457e881513120f94425468f957a0294054868f15ca3cf437186e5089a1a4c32b8add1ffe2b62347c821157a157c5608803111626ac2c987b110b617e430c860d0bea2b6456e8afd0a4e32fc40a868e90b72af405a80a3014a11340988add01b618a468c8cbf23ae2b648dd8afd0a4e1a3e4258693141d0f762af8ac1023a2b3403e807b00f2016402a80571bd223ba08ec3dd15f21a3c2af8ac107ba2be416d8019159202d440188051e7a1d345728ae90c5a338c3c28ac5157a39846b685f5023a24ac7e98afc8d1f157c56082db00fa01ec03c805900aa015c4f98029158a338c47743dd91021a3c68083dd0abe2b0416d8dcb1ae51a3e3478afd10d620ec3a687a115d11a3e4978ac51aa62b6442d868e925f157c560807d00f601e402c805500ae0dcc1ec8cdb11dd216e00c8ac90abe2b044f889fb19ba26cc61487b113562b9430894e715c2195c6ee8af8898b18b400b87a71a01113600c8ac9016a028c052885a80332b442268add098a006457288ed925e234e05a8fde803301e403d805700fa015402c855f158223b4469870f20020db449c8af905b6222c6e7862d00321e7a469c55f15820db456a80530ea62bb42a8c21b1a351316226855115b911362628ae51e7a157c560836d089a2b1405a80a3014a234c57c88ff100a2b344fd8db71b5a058e078816291a7131457280b5100a234c4fd48ff816a35b468144c580f201ec02b807d00aa0164476855f15820db4387900112ea2be400c855f1582371c1a283430216043410b8f23073e131447f85ee803323b42268ac50abe2b041f78403081e422c5668afd003228547b082db1116249c3c98af092eb2884476493991da157c560875315aa1e8431648ed80ae016403c807b00fa0154648855f15821d343ac8aed15aa086c05891ef2115234e4408abd136636b42268ac5016a028c05280a90c3e04c437180db0d262b64ad18ae0889b11342af8ac1016a028c0528abd11a62b944768ae92b2a03340988dad13f63a847ea8ad891db227403e807b00f2016402a80571bfe157c560821b249e367c0ce91ef11d924be34b8aaa91ff18a43a98ad491db157c4768ac0889b157c56085f9157a187c30c86210c1a2b9456c8ad515ba10d422688ed873e49048458ad0816b02d456848e99036213a36ad13915c102d605a8ded158902d636a855f15820b6c1a68abd06b22b2405a8aed043636846fc91ef00a502d657e855f15820d344748abd06b22b2405a8af9102a2b9479e807d00f601e402c805500ae23b432b8ad91d4223be3a68c9091db23a4572834d0abe2b04a7389af1a961d344158ae9075e336a05ac2db25be0f6444080b508b6103493148e991d22b241ac8abc91d32af41af8ac511a72b442af8ac100fa01ec03c805900aa015c16d888b11a6239c800874d15d207cc6e792c491cf1f2c6d048d38abe2b0416d89ab15aa014c3a98dfb15d922763ac8ad490f71634280455f80f201ec02b807d00aa01642af900110f61d5457a46af93f626cca7345f595ea1884306861915aa2b7456c85931a521abc93c8c952ae606442fa489181b6185c6e0487b95a201e403d805700fa015402c855f200221ec562889d112201e403d805700fa015402c855f2002028c05292211afe2af4aec8add159203ec1038d34913b221c44e9221157a2b743008cad15b121ee2af8ad111a62b2443d889d95aa01e403d805700fa015402c855f0eae400243dc375014a02a46639221113a34f45728abd15ba18cc57e869700be312c43d48d39afe2b42448c75715a921f624885c48d1f489c55e455f8abe1a3c57a455f8abe02fc57c455f8e2e229c43e8ac500ae01f402c807b00aa01e453180a3014a2244568855f11a62b944748887129234e455e8ad90c1e036c32b813111ce209a474c717114e2b1402b807d00b201ec02a807914c6224456888d315ca2b744748ad90e1e015c02c807900f601f402a8c91127e1d7456a48d38abe234a474c5fb0cae420ca7348d3814602947448e2d157a2b5456c80db0c2e04c44708d6d159a1f4c570489180fa01ec03c805900aa1c3c85c487d8d1e2bd405f804515f121763108abc8d1f1d6c347485b81f604ba36ac84515551a3e3878ae88abf0d6c55e45518c1a2af20ebc3b3181a1c440eb45438aa21b7a299c1b10df6211c96844ad97e218445e34497876621f460644459a3e300a134c2670755075e43e8bfa81870dcc6c140b780ee47046cc409faa56172201ac4b101f60d4461c805b196a3c1c2568acf1af65572014c125013e021401a8d13005238d458f4029824a0ed4170809f010a00d46898307019a05ec6068b3d2aae2fec1788c1d1a96206401480b7105a197c5e38d691d7102de3c48711181100a604f8085024a05ec6068035167a2f941da82e11a260c1c066802903ae3fd41788c1d157200ac6b688191c5602dc5e390b10c46150c5eb40b7805638ac0eb900b12a100d605b8229005200ac6b689391a9620641da82e11c4620ac1408533113e)) (q (ReplayFast.packedGroup 6 0x310c86989db1c9a1efa226ca7909a60acc226834d101e202c4428636889b056c554844d0e1e2a92226c2b315322a542fe859702b62aa401c803b090a3efc06d8a810eba3af453e42b383f62a943478d3915220acc2268a7902b62aa43478d39152200f401c803b1ca224645408949150a109454a82df0c2e3c6a226c68f1aba1a3c69c8a9103f62a94159c75d14f907ee0ad870f1551056e0ad844d03f62a6439c89490abd056e55886f90e9229e40fd8a9905662a043a684c5154a17e430f86210c322a845488a950daa127c7b181f102b5131601e803f0e9a386c2628aa485672a3445182b291a71cdc38a87131b62038418e48a386e6336c418c37303e60b6c12683d70f461cdc24e8052889b2a342268a810d1e2ac43a987550e9a2a4453e8aa503e60dcc66d883107ad218631284aa90bb127c74285ca889b113437c485b86be29e2226ca8d0d1e2ac401e803f0e9a2a944458aa1089a131626289f8889b1a3c2268ab08e931d5453e46f99ac22ae2347c8871519157e02f8a9c83f707ec54e400983e6002439b4337a14e07c470f41fb83f62ac419b8aa10c0a023455c803f00761a5c2f2874d154a00f44cc84c5938a366c3888aac889b407453c433783f62ac40468ab90ba200f401f875315220cdc54a85ff18421d543a6899914fa2a944e28d9b155a1e4c3168a8c866f07ec55887531522361c159c74d154907ee39c81fb1c5a017a0fdc73900be023455c803d007e2a8434b81fb1332267445489c51262285c6cd8aad017e2ad440a8a791b4e181c1f782b3150a35fc54642b3811a2ae401e803b007e3d9c8c48a8113ae27320fdc08d15722a8434b803b007e17940ccc60714f1058e02d90c919ba213c195894c816b0da46cf8db5063102a65438be2814b4c345d28615176d028e8318b4c80fb026404d80f9202101ee05f8be080f330a4074884a80b3228c1da8a0912423b2202bc65f1f55009e00b802720ca013a02ac017004e00e462240178abe2b0400b8af51a2e2b4200bc0a915ca015c02c807900f601f402a801719221d34576875915aa02d405180a503322b7426181fb15b2184440288d313f61a4c6d681630bed07ee02b805900f201ec03e8055002e32443ac8ad50e9a2bb40548ae503322b7476186931e7a234a054c05700b201e403d807d00aa005c648874d15da1d6456a80b50abe2b042c980a915f22b4416d888b07ba26ac3168afd0f623bfc3c281b10dc22af442d88048153015c02c807900f601f402a8017192221fc2af8ac10eb22b542628ad08143222c22b87f703621a3a00cc3c91869005e56880a90abe2b0400b82db1116028457e801903f6448c8a1841310c100662af8ac10152222c0508afd07ba2b541598ad905b6373c00b81fd00322b2405a87a510ba470455e86f915ba113407d88df187232d419b94e31589028605482b315b2157c560888b05b6373c27f8af9002e07f400c8ac9016a205405087850f4a36c48e081b3030a2b5442e880511ca27c41d78c3929a6115c56283ef25451b864f989f11a9633747ad8e171ca51abe3d887e1005e1c3434985f919a2212a050c88b0abe2b0416d801703fa006456480b52246249c3fc87b12286028456682e707ea329227fc7a11a02397a159c0b50566201430c8abc8567157c560801703fa006456480b5014602944f889fb187236b45688aab1d9e2b346f48ac5157a036c30c813081532b44572807d00f601e402c80a500aa02a402b82b310ea220457e8af9102a1abc0cc8ad915ba13fc56a86250e22127c38790970b96298c38a87132002194c9cf87b31a5a1b8227fc01703fa006456480b500fa01ec03c8059014a015405480570c36201446989f113f61a4c61c89b315c21b943298ecf159a192c27f8d7c8567157c56082db15ca02d403e807b00f2016402a805711da2be40cc8add0e920acc3c287931b62298c40b86af15b21b5456a861b100a234c47289f313e20ebc6a58cdd104e2b84555865311de1a4c3fb87b1109a0fbc9a9864a91df157c56082db0b2a284404b8ac500523b0456646d58c4a127c54746af816a184432b86af1fa90ace572855f15820b6c4768af90e92066456e8017124e448c15987f92b9e450c36a8d811aee2af41eb92090c3e2b1447f8acc8e93066456e855f1582005c0fe8019159202d43d18f6d05661fe42c7853f15aa1cdc30d81e703e620144698227158a27c4349874905be30e476948ed8abe2b043d090771db6340441d489d8b162844381468f8b160e7a2fac84f10a21ff47c1412f87be17342508f590639005e00b8ad5025e2ba403e807b00f2016402a80571b8504be44e801780322b2405a8803002e2bb40978ae503322b7494384c30e2e1c6c38c8eff0f923a6c8c78afd028232dc2fb8acd038a1a4c65741998c0a23b2097c55f1582005c576812f1dfe17d2097c12f11162b42097c05700fa016403d805500f2157c560801715da1c5c531819915fa206c2c980b50146029434787b115a206c455e885b100a27c44fd8cdd1b5a212c226812f0d262b740788d9c90b717e4306870b0d622b72347c55f158217d64d58ad08333164c43987c91de206621eec5931de21ad44d5862d05b61f3c1cf81b11ab201943844017802e2b4208ece850b99005e08e8acd016a157c56080a3014a02a455e83dd15f20f244408d53002e) (ReplayFast.packedGroup 6 0x2d2a019c0331725063e0cd91548067357459780330fca2e9a019c25d1aba200c6568d3916222f2469e8ed516962d940c7807b05be2ee420d8bd917c630bc01990cb076a1a4c83c89cc84bb200c03d8ca104ba2d2c53990ab15d929ce4018fcb174e2f846ae8a7295db2f646568d39177230bc5888bc91efa432a574c09d01321b1a0b9c17307c20c62572c35518b12b86680906895bb34049554ad9a352024a56acd6f1b292b462b891c889fb042c5324091893e13f4280856501212b3632e86de8d0b43dc36540d98d0a126406c468581b21c5477a43378d0a0cda564cf350daa0cde1c883368d4701d43514ac783ca4cca562c0930b910b1e163921b00a52aa62508aa895832e943ab8bce847f127c2a48541047e429a55ecea12c092ae667a92c4956b1d545944ab18942152a556cb451c462dda555c10f19c91df63be839e90cf07cc1b4886695531e8c39b4aa583ca030a306cb170c1a2f3a45fd1051f9d11de0b088be81df1d347934021954a03bc0108145013211dc0d086ea88ef051423b80ee850b44e4142921c88ef11dc3284aa58e3a03ba3bec4170dd51426018882681df0514284864b0ce23154a3b8dcd080e0234552888d01de099c03e828f00ca19443be87f0954b0514284864b0ce251dc0468dcd080e03bc133807d075e31541f786530766109c5cf88151056280c66e8339109d142607781a1033e5144552850881df026c07781a1028a0eb40e98140954f302c7268bf6954b05141d38dcd0a224fcc631807695431c449484a9d8e261c546974a9982220d2a431c875081e218a54ac48512992a463c587890c692a3675792ac951326cc2744a85912e2282540c3150622093253ec88f0c6929e644f863494e71d5c5974035a412114a00bc0170069242e00b890a8f23005c3c840f5802e3ed201cc039002e03d20c1c039002e060a37ec039002e1bf21c5c039002e0e2a4f7c03913dd27fe00b89fe94c7005c01c8eee83b7005c01c81da817300e400b80b8947b00e400b90d893eb005c4fa44a3802e128a489c039122528a601c8fc2943f00e49454a0f802e00e4a5944d9802e13621dfc017077d26e601c89b89353005c01c89a893db005c01c8e5693af005c01c91fa913300e400b8898934b005c5634999802e47d24bfc01723e125d600b90d2927300e485e482f8072005c417492f8072005c4bf4561802e158248cc0392075241601c900a91ff005c80648ef802e00e482748ed8072005c7f448c78072005c80748c3802e00e47eb48bf802e26923b0c039002e1d8245ec039208122ee01c8d64801f00e400748938072224a44bc039112d223e01c888e915b00e400b8c22914300e400b88c6913f005c01c8e3090b700e400b88a08f8f00e400b88bc811700e400b808a8f7f005c44f4749802e22fa031c01700c51be600b88ba8d1f005c6214635802e38aa102c0170409185e00b80391f35180600b8c5e822f045c19ccb9506722e422fdc8a9159e2a9a2afc8ad1fa114ee482882686fb50a41be452b8eb22eca28cc3471fda0d0a194c5c506521292262c3cf1e223182242d3a1170d11369ca8c02856730345c38fbb16dd07ee29d8b82830f21d434484c482b73b5c5984081950e20aa01fc0170bfe341401f407f8aea1fba01fd11523e900f640a852a80771d345b5403980722ac401d803d150a0d6453c403d807e00f401d834d010200e45588a8d02b62aa453c836114fa02540cb403d807600e4558885b150100ee01f815b1552020401d8a991d861a4c0fd8aa5098600e4558844d156a01fc4f88cdd153a023489c8ab9102a212c3d889a3090900ee01d8aa100fe27c402d803c8077020401f803b030e0acc53e407f80fe29f428c8aa1030f020401f862f151a056c55482db1116164c4d58eff0362061c294d0290e15146601c8ab1100a187c53c4081952207ec04044c5aae60e7a040c081154912163ad8a7c889b2a346a9803e856700e4558875b154900fe01f8a8c83330db49329228807f2a5401c8ab114f2186403f8a7d02b62aa40fd8aa5007e489c402875915020d645488a85043647bc6d0403f82b62aa403f8a7d03f600fc5508aa514f22a5401c8ab113e627c46a58c3901022a4438b8aad23a22ad44408199150a0d644f688071501066644082db11860db40cb871b100e31da01fca9500722ac453c861900fe29f40ad8aa9154a00fc913880515021d641ac8a91150a239c4d5403f80fe29f454a815b155227c402d8081007e2a4461389ab01071ac477f408180721d64558407f80722ac43ad81fb154900fe01c8ab1153217fc610403981022a8401c805b05662a6401ec199010500ee6c38a9c807300f454882b3153200e401d88df151a00fc6408cc70c6a351453e8a8119762a5453c95d901b61804096403f9ac22a3401f8a810d1e34ea01fc2b315322a8455c8697151a00fc2268a950bf63c3c4ce893100fe3484666834d13d901fe00b8a95130e0acc54c85970bf6589455c8697135a280c03f8a1f007e2ad453486571d6a45dc57d8a3d10561b7c2948518889b00f449f8a90810700ec01f85e50d2e1be2040c03d1d122a4201ec6f9002e0acc54c844d02b62aa47168aa10c0602fc55a8083010200f403f803b143e00fc34b88150bca1f1c4ca88a91a9626c450b8f4b1d1e29e40fd8aa5008a3c2c54089651ece))) (q (q (ReplayFast.packedGroup 6 0x82c1f784f3084e41bc1cf8d4b04d620ac1d7826f9a5e3f3c34293c50be1082e2c385c90b96351c2a2868d02d2319a0c7cb5d05be0ecc40a8023171e0bc45cd818f0a1106d624f83ec831f0ecc5018d4b19ba41bc79f83ef0d2614746a386da82a3008c5c79215076620846c4863305e2225490f8b27183a27340a88b9b013e063c5018cdd1e7e1d443498b970e2a35e20c7d2150766205431982f1104214244c4849f0f0a172c547913f0e2a429c80d877d28863f3a04fc6531726027c6a840ed8cb603b20bdc023171e01546c48b990c6617440bd8895243e2c9c04881b482f705dc0118b8f00aa48545cc83b3172a36241a68b5d05be2ddc40a8a431612181c07d95eb02f6285c73488a901ee32d470c8d7b0b3e18020bdcb090c0e2d745bb8815148624244f4884b20e23de444f8711172e05ec6a58f7f29be259431a417b81f624ac4ca8cb50e7e3d2202acb9900462e3c0bb82f1171a01542fc862708fa2e442588afd076620540c789cd183a05ec4ca8a150bca38f442780f106e229820c7cafd02ee2e5428e83b3102a2e345cc8023171e01543138b91096211f458485f9031e2b3c5ae80671736311c1b8932c831f2c245cc8a4305e226744548931142e242479f8b9b00ce2d7421282df03163d9caf586010b3e325a02ac0552be5019e010871f108e019c38e8fe7031e479a02acb8d00462e3c5cc8a4302ee2e541788e6b076622545848425102a2d7430e82df04de194c32d865d15aa172423e8b91019a12c400b8acf01f63d9c573891d11be22a410583fd1be204b450b83bb12120152137c023171e39ac0bb8b950a3a22545cc82f12afa0fb40118b8f16ba0b7c0bb8b95171a2c2430e8b99076620541788425148609bc23e8b910962005c7b3871115ce280c4d6820b17360ff44158357127109be02983b308da2b546ca871123ce198c6a3873305ae0a1415f8246836b1d445cb41779c5a017a05ec6310cce572c550908d0e2a043a02fc4d50047008c2d180bd08461b0a011c033004602f444289d906ea09bc2d1805f0fa6202c4e6909b069a1c5c0188ddf141224840bb8b4f16421d745a241778b46396c5cb4023806609bc1ba85a3017a106c1d9802302ee22244108a690da2017c3e98c8d101627348b7862b069a1c5ca11860f1412280c0da89211cd233743db87b9152e2aec0c590212911183e018916f1c46226c5818b4907ea165c06841b59412280c4908cdd18522a5a011c5a3004606d4019402386ea168c05e803300464b921bac0330b461c3c02f426f9d1202f657e80bc81cb461c35f40bd817a168c137805f0fa603944e68c1d0e1e20220a7cc3f073d032623c8e98817b02f406492211729032648880330b463aac23e8bcb011a1f4c07289cd169a21c44ca8b95254a2c4c70c814e817b2e5405e8b4d06ea168c06486c2817b014c2d1860f16262e545d48afd076600cc3e989cd076a21c4470892b017a053e6bf8b66817b0bc42d180330fa653ac4e680db06a2390407b8fd307ea3dac48e81fd1986347478a8b311b82053c05e81ad196223ca488c5a30d851f5e1dc88c28f0702fc34446b9912e2442344cb9f15fa1f5c35c80e516ae1e0c5348bc50d122fe44438b1d1a72036c99c8d1716764d641ad897705c229d24c7c7d3006525de6b183089193285c5448a1a9013017c38b80228f071a245fc8bb31cba28d235ccafd0fae1ae20c7ce0904ce043c3c1898f0a2a0e7a0a8c6271a9e315c44a8051031e232438e80670e3e170c08581508faf1a245fc8e5d16761d745d9893f173d0e8e1d1889f12ed1f567488fd2827704ec06546898d122e7a361cafd0d711a2680a86891a2e569a35cc05f0fad1a263878b9f196618cc82c42b985721ae2112c1c90449179e43687c910121f5461886890d86179c35e47d590da355223ec47d06722cf44228f7d00de1f4c02293f7139911f619c8ca100660ce468b808d07660ce460b847d0e1e4aa449f875d29d111f660b80a3011a30744e687d501d20d3c16f847d07663044453869325621ecc1038ca507de1d44954871518351f5619c836f193e0ce223ec3390d261f541d9847d139a211419c8ca127ed11f64228f7d06721a4c3e98887127e11f2610c90f1159306e389810f2989305e5988b77165930465f58bd116ef1a5c59ecafd076511f601094c10e3e211c3cc82670e3a1e0c697847d2c5d2bf6046803295f33f047cc8b8a95eb163c2804af18e9a2fa2260c0f127fd0b1626082c484930924146824a95db1d345ed4803965e0cfe0198fa317c109760198fc880f70cfc8dd40339c5e2cbc0198bdb10061d4403d8bdd17c609740198e2f0fae2cbc5ed875d174e21b43a88bdd1622464c1a692151a72312c20d880300f630bc5dc8bd903ba2e4c6798d3f1daa3b823ebc51d0fae2f623f2d2d10b16164460b839e8faf38bc597803317b61d743f2451d972609bc5dc893f0a39063e319871d0e2e4dec38f84bf1af2042c3658099082e063a28ece2f165e00cc3eb426f900601ec5768bc90da23df42d18c2f04de2d9428e9005169514762d1826f1c5e2cbc019851d17b52bb65768b928a3b33fc28e4aed9c5e00cc9108e58951339544548a8895ab43c456a8ede858f1c6c16340338066221c5c94a73944a45d2397c7130e2a36c439780e30276173403283a68fcb3a245d3425d808a) (ReplayFast.packedGroup 6 0x3fcc59742b188620ad421f83ef0af62d2c16d8b2f05621a4c35a8be50d9e100c5be8af904ba2f6c4088be300524bb2408c1b50f42210a367c2b1056a1ad40d08a7f0d9e2f2434982db07de10b45f290eb2376213c66f881085630b6c597843d086e10fc0198be10af62d2c38587090bf20ac43298be311762f947fb89f31a96435c4c448bb87de00cc5f0886308122d945be8ee1005224ac62c88f28fb32f245b280330fb22f822bdc03317c222ec597857b1ff91f665888a931ee224b22bdc57b0fb22f9245dc57b17ca22ec3ec8bdc9177222c2bd8be507ba208a3f3c0330ea62f822bdc57b16ca00cc5f0891100662f8416d88df11ce2f744518aec8af722ec1f4803317c224c450b8d97100a17e43f38bb90af62cbc5888621174e19f43168db1012a0cfa2bdc0330af62f82498c88b117601ec49887b1109a30a41f78b7d078625dc4cec2db06e6114a4bbc03312222f8249cc78d0d1d24c60198be111be0b6c488c57b165d23ce3ad8bdd11e31c3c5ed48df911600cc5f087f71e522e9c3af805309d62cba42fc0eb24d11f6643b885f19a656043ec839e917737d45f148b184ba2cba401c8a3165d0206588803317c22cbc0408ff2867f2bb45ee408180662f841f4833f17b2187c40289f31a96200c89283af07ae0f0c040849b1d49200e742880290f70d9c84584511f7a0644a49433f86ce3d4c597887b062e22c455c833e916322c433c803317c2226c0f68fa290f72cbc02883d7116222ec5d3849b10f522ee019875f17c122c60198be10c5e3fca44ac0970cf2082c44590e90e0622542198dc71137328c5624895812e0b6c229908b130a501a278c759174d0fa60198be107d22cbc1b08b1087d300cc5f083e911122d921f4c85d07d22f6c5c981f310624ef21f4c85d069a20840198be10e461d643a68ba717ba22545b284f1032e493c6cf821b213a06748f78db51b420e7c18c91d31f260fa244ac03317c222261ac8b1090e725f42a148719326506a42ec03317c2069c5a54823806620245f0481180662f8459790bb1621202e0e0825a8ab72f6428ec03319362f82280c52d0d1d106680e8b10833710643e78da51952066c28e44f180662f843a684e38e2e2f7203dc07b150d122e4f988212376352c56985a305f20c0c245865f0a0222c45888821237600cc5f089f31a962b4c5c9830313f636b4278802916fa168c46384e3165e013c81c9034891727cc41091bb17ca352c569812519da168c52989890b7216f487e85990a621be4588829f09c6122a197c9f3024a33b42d1832f104a22d4a8d8308865f27cc09285a3116a0c32095cbdd13e604946a58be505be1f9c095828187760c141408f5a82572e4c2ad820914a600cc5f08be5104246ec4f88cdd1872388416f89f31a962b4c4fd8dad0b461cf4729894d065e25fc48288b5162204ac71f88f08ab7294c0198be117ca20848dd8755165e27c466e8c3905be441c71089f31a962b4c4fc89c519da32d440589091c7e156c3a6875317b2366c5ed8ba711162f7c16d87930bd5202e2d1889f115a1f1c31a850111ba279c4c490490a623b2c08148098ea62e9a3f3c03317c2186458847d3900a27c440a80ad13ce29e23e1c2df102a3f1a3d6d01b189e0eaa39fc693290e3df236dc9fb136609bc2da838a8d0f19c438e87e68d0b0b6c22989a72246064c77f462b8d0a1a1c5b58b690c5658c2342c6850d0e2dac3158b2328ce1b066c48633196621741bd468596c2008c3424687817e2dc40118b610e1e1b02342c0bf16e118ae68b8b5c8c3b055c06684aa8c2b2dac45180ee8c1f20544d88a09142e3c2c36e8827105622ec29689988a3b389455f834a898b0f3c63084c5266a05a40e587ac8a03294c5dc865f0d1d01ee41091bb1e0a21cc3e1807a89e3186406d835f024a33b42dc84f105f22542278c7fd10460c1a271c9d1024a2ee40198be101b61d645ed835f0ff61ffc2cc859b1ace3dd418483bb09e233b40198be106be2ee430a84e3100913c60ea8a5308f2120439b86f900c61e143c9889712de2f7c0e087710eea156489b44e393e230e4092803317c20d7c5dc80db0c2a208452985bb0b7a1ffc2cc859b1ace194c617865f0cc20c241d783bb1726076c37c8b2f112e06fc09280db00662f841af830903aa1d645ed84d300a6222c23782db16ca373c123833109c60fbc2c58457031e06c48a144eb8b16164444594e107ae269c0c981b310223132271c02916fa00cc5f084cf05b6222c3fc8db103663e9475694f514220e7a26ac7a1099f1d645ed44279c12211c3f744258c52130c38d8719021617ca211c1f7214d106e316863a87db0b7c29043e58e2a28940fb8a9d0d450dd624f862f0b260afc28081f100a10afe31783e484df27ec4d989f119ba378a105c3670b22162c845905a836b4ba452a418f91160b6c267912282f72cd479f8b3682ef38fc3db8bfc82a307c4853409f8d0e2254388871f041657442798427073e211c168826b04de479491282470fe613ac278937d0b9501560bb82f100462e3c5cc80550c6605ec5c881510d0e063c3298b93013e35442e486db0e3e4df4071913909c6382491b415185e2008c5c780550c6605ec5c88177173205440da956a831f0bc40118b8f0c6605440da8b5d05be208490a8d89069a0ecc40a8b9506f61a1c236818f0e3e)) (q (ReplayFast.packedGroup 6 0x1e8416d821d224644c46e982c31a0201dc0b788428153005c6a98be2802f088c5a5807b17b200cc5f0882107d2005c5be80a905c200a41da83f113e62ee421f81870bf2186c3a68653174e18745ed401780662f845768017006604ac5dc80e5030e27c466e8be103362022181c2a90715066e5f2807b093e1c446a88bdf1efa3cfa0c3c03300f62f645f0843f0c362a0c3a68ba71e6a2f6a072c03300f6088c5a58bd917c2106400b8be500f62f6432980e50d361a7441091bb00662f841118b4b14a627cc4f88d4b19ba3dfc413874d17b6061c5b2808f113e2a44804418780662f8403d80170ca620848dd89f31a9620ac1d784030eaa2cbca0d903503222932072c821002e46ec5f2838500f6088c5a58bd9030e066c4f88cdd109e03944f486da833700cc03d822316962f6420c8be0830f20848dd8be500f60fa45ec82df030e3de450b8e6901ee2c420c3c03300f60fa45ec8be114a6326c40289f313e227ec6cb8d4b19ba26cc7858827105638fc4f486dd077614044564017806601ec1f48be104462d2c5ec8a53030e2f24541880513e227ec61c8dad03360c0c00b859f0b3a1a5434c85d90c0232d200bcbc90b3e1674190805b187200cc5f0807b15062f645298b110fb222e46bd8017040e0824197c601122649147ed430384462d2c0cd82df006601ec5f083e9030e2a0c40289f3145635245ef419b830e21d403d8b65156629244f28769033504ae019807b07d220845f0822316962f6452986111faa195c4f989f113f633b46a5812518e6016c4d984c5060604ac3fd91bb10f2205c57d85b91566061c204881f105e2f2434983050cca27741dd80f4825700cc5f0807b17b2088c5a583e91faa27cc67686571a96131430885a30e72209c41583bb12a2312c0c3812b065e122c5b2430380662f841f4807b17b23f544fd89b313e6352c67686570c2220841118b4b0d5e209c41585310b7a0c0c197c03317c20fa403d8bd91faa1844111832f16951abe3fd91bb10f216dc204881f0d262962262c7fd05f620aa111c2230d5d023e1fd808e83f30f0c18e831906e607e2111c2230e2e2f7a111c6af00662f8403d822315062f243b48bd90d6a22042628b7d0dce2d941738b1115260d6440287d513e22f9461c8e3b1aa91b9e35783d900662f8405a8b2f0eb614d45ed46b58d5e1c3c11186af00662f8403d8a8317c60fa440289f31a961da443c8bdb0a121d6c7268c2f165e0ebc1b981648a3b1e2c1db88e4899f2264614418790ea061c35f87d12145061e43a90af030d088e0198be10d5e1b3c35a8769099e1abc1118be3006601ec5f083e901ca20144f98d4b10f20dcc3878bdb0a12393461783af02c9088e357832100f613145be82231b761f245f283f50a39088e44086af00662f84387874b04462f6c10c8fa88a3b00cc5f0807b17b214743d8884d142e365c444880484471d2c38d88070445131644091331aa61312267c4cf09861aba267c6af174e1c3c01984cf17c11ad635786b516ca00cc5f0821b0d9f2cbc3ad88f08d6b2d942ad926d21161abc26484e08d5f00cc5f08bdd0e9a1d544018bda8ab70d9c1a1443f80662f841f48804855b0ab421f40e580f6156a040c07b17b200cc5f0861b15063b0c5d34047808e2df469f8b92808f00cc5f0807b0d5e039454186b517c60fa440289f3008e2d2c5c980330d6a2f8c1f486af01ca2f243498be1081e34ac05880f1010243145dc46b59726103c4358d548d5f1f244318b9280f701ec5c94681821a17da310c7a5214d0e0e04983828af721f456245698ebe2cba246c9d10eed0cfe0198be10e9a1d645ee9287174d069e0198be10eb61d3459787cd17b9063e01981a717c101ee0c7888b091a1f842bd8be30ad2194c03d833f0e1101ee0c7807b17ca1f4435a407b831e12342bd8be30ad2194c03d83e9111600cc5f0833f0d5d15ee3f087e311161e9c6e58d010d0206cc22b8709058606842ba839e8ad301ec1f4818f091a1f843f18785111600cc5f088271412365c40285f9067e1c342b4870b00ca40a43738456867f12340c7803317c206cc0d88db11dfe0cfa246c48d174e18b44bb448d80662f8424684ce89ab222c7c88ae0891b00cc5f087531f950ac616d8dce84bb0b7c88341b58b261fba0c7c2b1036a09740c78b2f006612345f0443f854a1dc212ecbdb00662f843ac875b174e26ac59741b58af62d2c0da8be304ba16449048b7d005227cc2c98ba700662f8458886211c3509761d781b517c60fa4445803317c215ec5a5843f0f0a019412e8bdb1b6206cc1e3870d16fa17e473a425d836a2f8c03d83e900662f8412e8b2f13562c445d3862111c910fe44587ee836b06d45ed87a11c2906d6158843f111613540da8e150de61fb422b41b589aa222c158803317c206d44218dcb0366115c16d8fa889ab34042c887a7089110fe445843f1a0219fc2c887a70e12111c3fa443f911610fc70a8dcb0fda3d7221fc88b036a210c7d28dca88233f6448242b180662f842bd8b4b034e0fbc2bd8b4b0da200cc5f0841117ca10fc5f191bb0562162c2c9908b08262e9c5b28b7d1dc200a449589f3142a388488388050c12060a158c88b05621fda21fc2b111061fdc0198be10b262e9c26a8e148827101479744118562104c208839f10ee162c3fb42b1856200cc5f082db0b26) (q (ReplayFast.packedGroup 6 0x3642c380711b9a479ca7d4071802e02fc4c78071012208741b7836b01b2161c19d820d09be0d2c0e8810f0e323bb206cc21d06d6005c05f8689012201c410688a7131e02341d9802107de10541cf80d9027e406c46b833b08fa0cfc0d3810f0e363bb206cc0bf0d12229c04683b3050a409c329866708fa0a62048c071002e263c05e870f01b202443898715021e1bac5748c1a8123005c04680bf0d12263c05e870f041a01c410e836b01b21c4c38a810f114e0ecc01083ef082a0cf43bd839f0196280c81385c301c6194c6d8882b0e6e0ebc1f24071843a487c1b7836b002e02fc4c78633063e01c46a081d30e2a1c3c255810f0b0e024420a828483a70d0400b80bf0d12023410e898f06d618cc18f807104923a0446b88a70b92194c2848a0b0ec6074c0e8871b037a00c413a820d076600841c283ad28a20d2c1d284df075e0a3c93c961b28d201ac3d8829b1d061a7434d88ad121e096c3b885e08683005c05f8689011a08744c7836b0c660c7c03882491d02235c45385c90ca614245018cdd243e0ecc1f79349067a3d7c2f8847d109d092610e836b131e18cc00b831f00e2350490f8021021e373420a833d00d6032c81385c3227d08764c78d89131e350c4c780171ae2083410e87150e1e1c4c345880f273e09242df8aaa8493005c4c787150e26043c10680bf0b9a19bc33991e728f650746d8873728860f9210ec017017e1a2423e88a7131e02341d98021043a1c6c38c810f04920fbc20a806b204e0cfe32982998eda1422124d3e10dd50876776820d802e02fc344808d0766263c010921b06e23cb410683ef0806203c6a180530bf218c419c821d24521dec50182490ca6479c5c882d71736093475881f105322eaa124c20d07de263c90d8371002e350c4078631011a0ecc0108f2d00a60874914877b136e34440e88403017e1a2419c85f90a9a168c813813f021e0e7438981a700624ef40ea82491de62f3414ccbf318de2fd2124cf6917562ebc0dd822398921cb210ec34109be0924a3c420d9e1a0dc400b898f0042371c1a286eb021e11d49a384de834f11c462985cc834327345c3412f9d0a04ba0cdc3b3181906566938804831f0b5c14c4187868e33bc532412f8b9a04bc2508735296d050634788a482571c5c38d87190282042c923834a823b2bdca8740819d0a1ccc9f6407b87be011e250811c8067003c47d401b94b2122200cc2e5112d005e5c9801717ba006c00c820d17c900660238be300323c141118b4b00662f841f4801717ba006c040880513e600a45be89f11872337403d825d16ca16c4367407b80f62f64019804717c62f841f4801717ba006c040880513e6352c1118b4b00323c147bf8a5317be03b41ab806312fa1a3c0148b7d13f626cc4f88cdd01ca021c34e8f7902fe2d9437185b10ad21602072c0a90d3622b2058c69d0896212a054c9f313e2352c66e86171095006e0548bdb0036067c0d08693006601ec0238be3002e2f741118b4b17b22f84529875b165e381c5b28b11203a27cc4f88d97005233745be8d3f17ca46ec42587170dfa2f7a00dc03300f6011c5f183e9002e2f741118b4b17b22f8405880e517ca1b2c264857501522f6c19f8759034e07f438b8ba716ca006c73c8b111772407464c84c113e1039600b8bdd0e1e005c5ee80b10d7e1f6c0198be117b61d6c5978219067d02c6019807b008e2f8c1f4801717ba2f841118b4b15061b1440289f3005234fc5be4047808e02a600b8fca808f005c5ee80a9008e2f24058803317c201ec5ed888101ca1b2c7d482db14210396440801717ba02a40238bc901622f94072803317c2088c5a5807b17b206840ca818f11620b6c814845916220f241b6861f16fa32bc5b240b1a1521afa023c0a9002e2f7403d85d10d8a21ac518801717ba01ec05485d10d8a011c1118b4b16ca00cc5f08bd90c0a0d4c40289f118722a4c71c40a9802e2f740198be104462d2c09580a906ba2cbc10d80b10e1e422c5ed91ef09e102a60958321030e2f2400b8bdd01522f9404080e500662f841118b4b00f62f6440289f119ba016c0cd87fd0ffe0b846d389e915b602b41c5419b8336354c5dc419b80662f8400b8bdd030e2f240548019106e47ca095c1871792005c5ee80a917ca02040198be104462d2c03d8bd916ca0d4c40289f119ba04ac1f78da70e2e36ba095c01717ba02a45f2808100f600cc5f0822316960d4c0728caf02562df20c3c01717ba02a45f2808101ca00cc5f0807b030e20144f88cdd03362d946578b7d00322f7c47483ef0257354c095419b80662f8400b8bdd0d9e005c0cc8bdc81cb03940c3c22310b905be1b6855081cb354c00b8bdd0d26020403d80a91efa2f645f2869b0d3a006441b88f1177200cc5f08223169620144f88c3919ba27cc0928a5301ca2d9416f910712a222b448c88b5002903960198be1002e2f743ad8199165d02a643590a91b4641ca040c07b17b200cc5f0861101022ee200cc4e3002f00cc5f08223169601ec5ec801717c603940548bb90c2205bc1f7840908062f945b28353100a27c466e8f6100322f7a0b7c01717c602a4072807b025722041e48c61245e44ca072c03317c22bb441180e5002e2f8c435803317c21d5459787a105b631c46e98d0081cb02a400b8be304462df439c807b183a1f9c5d387111102) (ReplayFast.packedGroup 6 0x4eba117c8050e9a2b8ca9240ef81de20143ce8614810b2aec0428a14803f007c11743b3803e106a1c1c01f07050ea600f8a8c873b007c5534381803e2a521bfc01f27390dee00f848486f3007c5384377803e242a159c01f05650dc600f8ef886df007c7b740c5803e03121b5c01f1ea10d7600f88648227007c089434f803e50ca1a0c01f2b350cfe00f9330867b007c99e433b803e2a8a196c01f153d0ca600f8380863f007c59c42dd803e2fb2163c01f14cd0aee00f8b9c8573007c31c429d803e301214cc01f06fd0a3e00f8b6e850f007c4464285803e302a133c01f1761092600f863c847f007c5e94237803e18ea0ffc01f0c7d075e00f8bc2838b007c5aa4115803e2c6a05fc01f17fd02f600f8bf6806f44342058036811b007c53d407181262b1475f85ca80df1d645af4069803e071201dc03b16d1019e574922c80bf007c90c8b9c80ab163427d40458a7e3d542ca4023804621e404692d28047005c0468023102a075a011c01f18161c5c60087111d3d00861e582610755007e0108ca1002e008468b8055017e1a240118021008a2c3404683b3003e27345a3802912562cac1ad805f176e4da484d862a80bf323c022c08d0766015405f868900462d1c0108c9f0042007c02289cc80ab008468b801f139a38b405e404586f20012010c20d003e27340108067183a02fc3448023171e015401080450e1e0b1a022c3b3003e02fc344846d0089015605f8689004201545a140458042019c00f89cd08fa2d0c0348f80804300840378045017e36a402f8688804301bc0108053008a019c67581ff0c6d01be02295f3004301145cc80170042229c0228067003e2734046806f076646d46c4834d06d618ac73d82e717361ecc8298ca48043011436181150c66353c0228115236a01c405f8689041a019c23e801f139a20640104071822a18cc8da8045003e273411b862b18da02fc03883b3155e39ec00b871d0e3e2b147d391e70b961e64ae18249142e39a411f8b988493007c4e68e3d1e261a4c3d8829d243908fe1738c59164d08de08a836b1b11045e3388016822b02fc08a8d43041a0114029811703ff2af402295e6822f1a24033847d008a007c4e688191b8a00861d9801f1cf631b40104115808a0ddcaf94021a06e008205ec20d1839011605f804480e348542f395f280d300a450a40678f06008c7168b8e8043007c4e6862b05ce3e347e9902b1721007e00f802100d2045c05f86890046019c5db8b2d127e2b02033c237022e008412480bf0d1211f405e802300d2019c315801f00e2229c0ff8b35166e2cac519893f16522c0408a8acf011a0ecc454826283ff08dc08b8021049202fc344847d004602f400f806700e2229c315834f047e2ff452f8bbf127e2eb458b8603009603ec00b808d0766098c47188a9025a3d247d080cf095e39a41a782df196a03dc1f681ff1509098e50b86fd1d1d08fe4c78117127e08fc3ab8b0a847f045c49f80670c56081c05e834f046e02fc344806905be007c03880fb0eae0cd47348a17022a02341d98f691d1d08de08b80bf0d12008c0348249003e2fa45dd8b31127e55fa08bc0bd003e01543c14069817a007c05f80690d1102f600b81170f06008c11b8b8f0c62199cae580bd08e222147448328846f045c3c18023046e35145a342378f06008c00f832d085e2efc66395a4822f02fc3448023003e045c68b8ca116a22d1c590893f1745045e01080bf0d1211f400f8071114e019c3158b9117322d0c00b808d022e0ecc5c690711612285c4548ace8397072c143410f9842096a063c20d0335027e5608b2c804300840638b97018e027ca5d80c7003e2e62063cc51131d027e04f898f0c4e345c6758b42813f263c6b58689003e01a668b80548043263c38987150c4e01a49cf85c9004201ae3398016804301a49cf809f00ee005c034939f10c2014c31385c90b96027c010801f00e2019c4078d47050a50744a495d108760ad4399824706f501a60108627003e01c40338c850be6032c2b8809301c613346568d89093e02fc3748069063e1b043d2815080d3425c351868d047e074c21140218c4e007c38a80c7278a2184714401f80ce08dc124898f00e2005c010871b00d6098c00f8d430d8e1c6408790f4803f0924033801f00d601a41bd4263813a1c6408791ae80d7263c0108eff0e36007c033893f110e01ac3fb8d150aca2682035c98f193e008400f806705a60b6421b84411c6601ac8f382dd09c108de69f8236849338b44c7406980d201160228688803f01c400b870f003d08de3e4920b10da5014826844f24a6464c3fb8571046e1d2a038c071131d087615c928507510836046801683a3411c00b40718e3e01c40e8801683a715244c241d184d6099c01094c123ce0e7c2b6897880e301c438f80170e3a043c1d6407180e2069e38f871d01b3043c00b407180e2005a04fc6271cd9024629c85cc80e3019c0468021012210ac03882bb0756441428891bc8123104c516866f23ce48241344071804202341f7806709e610ac4c680910c961c5c716871f0d0e008404680670d8e2b543138070812302341d9871f0d0e1a2440a80670ca6199c8f38fcf0e2e0ebc032882b04c6280c3208cdd109e11f431385ef15d601c604f8c9280cf263c00b80710e2e019a038c017131e02fc10e836b06de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24342d0846908ce159a006c1c50f121e2c2d182c70f0a27046a58a2b0c4e1e94548800b001a245a3d2c81b138a2864425869d1c7e3d844e089d1070a1e9408784690eed1e961c2881b058e27044e28d4b13a228644258f611c7e1a4c34e810f0eee38dc281896f0c92018c36586270389043e152810e8f3b1e1434a40b981720aea3c1c1f301021cda3bfc1a106f60b8475081c48d5f194435746e781b2032a367c0d9075905ce41d864d2409051e326884081731a8c05e878502e60a3c1bd82df038a02e40a386cb8cca01ac03b81f52862099473e931e828f1a8c05e817306f60a3c16f81c507860bac174811505ba0a7416387850dce3724142820d03360a6c0a3865d1522223c22e86cf074e005c325856d08250a6e34981a98c961c4c3674147853a1e2435182df05ce02f416e82c70e1e02fc00f8f3f1d06286c4cc89b303522b3205cc173051e0b7c0e2837b0d961a8c05e8de9063e0f0c0eb82dd05be07143c28dc9050a195c14e87890f1601a435182eb05d20b9c08a80bd058e08340cd870f017e007c103814701721a4c34e869b1ec2192c1fd829a8ef353cc05546cb82e60a3c35180bd06f60b7c0e28de9063e0f0c3c286cb1d1a0a12365c65300d2075c35182df038a0bac17482e7022a02f416e829d058e1e2c3c4820d03361c3c05f801f040e051c34e869b01723d841f783fb074e0a6e1bb80eb08ba02ac06c40b98ffe285c50a8e551386352c2dc85b71b36333c22f80b8828f1e2479f8e83143626644d9814682e71ffc3fe86a3017a0a740b9828505360d9c36586530dfa075c0348eb3041a1c3c0cd80bf114636e43b68a1507523cfa37ec3671ea6199455c46cb850a1b2c37383670ffa0b1c38780bf11460c7c028804703ae3acc3b686fd15720f5c0a69127224a1dfc54881a101c2261c176845d143d1db638784fd8e2613f237ec2b90eae099c378c58f0fd1011e1b380468d970d9c16e865703ae011e7a9804715710a6e0b982850ffa1a8c05e82dd053a071417081a1041a100c0cd829b0dce1b2c32b81d70db6005c1d6864b0e1e140c1278693017e007c8ed8f3e8dcf17e4034909706591b2e14d8173038a0b840d0820d0336100c14281150ffe1a8c05e82dd053a1b2c70e81d70db649a432583af0e1e1a4c00f8e828db7406c2e684990d9f1c5406c46cb85c206843fe82dd058e261c6768e5519ba31d44d78a0910ae333c30b83af10960e94349824f0eee140c324429b82e6071417081a1041a066c2018285022a1ffc3fe86a3017a0b7414e82c70f0a194c36581d700d22bec4c38ced1caa33744d78a090b6a215c6678ad3075e2a4493483a5113e05a414d86910396151439b46cb838a0b840d086c588061994035920928f601dc36283a48d8f1f2c3f741738d4602f43c286c703420b840e2836707b221040b9864d15711b1e1e48841140e05a420183a50d5e1b1613286c38e260362360c403074a47f491884531e9e1bc235fc0db02291aee34380be8d6f1a4c1bc46b5862e0c64359c0eb01311abe326807681330eac7e781ca807302640e580388043372438d86510c9a1c6403b80d90b2a00846da86ab88560de2353c75d063d1a9644094a08d471c8c1a786998f0a0aec34ac8810d1b20ec41c864d1a011a2e12c820911811a261ad81148d0f1d4418f46858e32042c1bc467786ea099a33ac74f04cd19ce324936b002d19c6724895727b2192a337c2dd053a08fcaf780bf0e361c6406c86218dd62ba432543758e9e02fa15fc3750c420afa336c7cf10c50f86178835f095e00a458e434385c2584a0cbc71b068e0d0c8f7819d0e1e1c646da839f2b8a0c6420a819707c21e9c97043e186d21c5c387819723a601dc3d783e1016919ae10c84e08cd318a453f919d073d000e1718002807b1a5c01e4079903a01e2327c6ad1c09005e32780168c93192400b464b8c96005a333d38f002d04f609e80168a27144c00b46658cde005a328c677002d04e609c8016827f04fc00b4145828a005a287c50f002d193633a80168c831aec00b463f8d56005a31ec6a7002d18ee35280168c7319b400b46378cd6005a319c669002d18c633380168a2b145400b462b8d6e005a286c50d002d145e28b80168a23144400b46279042008c7bf43539042008c4154003800627fa131c81704c509761a9825c8c3b0dcc34246158e221de2306d4df141d18166dd90748c030edc3eb451d902e14722f9c3731129016617080588bcf18646f945e1903a298a2ecc0231e81170e79380bc8b830a5caf241dba6ea0a1205bc62f016d01f603a8adc80733ccc03e4001800200e2015c02b03b500b60168a3c8b7f1c3c619459580ea50722c6c02d1451161e205918487bb21d41ee45278c4a149a2c0c367292515f63e58ec68ae31c3c511456980ca23122b2c8750d6515461b98c2c8a7f3f8c142453994760b1a280c68308f513c630680be89c7372c83644c58b820b72260c57d05750b2616481a0895f548c0d0448baa4a0712242d3e5017d11f6877828488eb3cc40cd4471953602f2236cf37063d064e0c98f96889f34dc18f444b9a0a0b1a20dceff083504de09b8b42887f193400b44378bee10ae89c80168847194400b441b8f9a1c3c23a8aee883315cc8a187dd05860d2a1f6c5f70aca360426643e9903a213a1f2c7f30fde0b4c14340ef81de) (ReplayFast.packedGroup 6 0x4cc2cb823f0c76222c0e084230c9618cc31c807703960b642fb85ef1aee1bdcada959921a907062cb823f0c760a3c0e080730c7219240e5930e838306841fa81c122c207142f8870f114618a4132c0bf063e08b63ab82668267075c2cb823f03420fd41428dbb075e08b40998395127639a40e081c50e1e20c408a80bf15ca0c7a116c63b03420fd414284230c9618cc1eb81cb038a00a4495822d0bed08c61a88114845b03c408a83510665072e23986d2838306840998cd9127624844f58114809700343c2887f005718dc41c40118576072c006802b002201cc03a8f62802300ac14e8785039608c40e0800d09fe0a143c480110e6e0a4c627900680230a3c08a8011047e172c5478e8521824a5a008c4ff0e1e099c14e860b002100ae3c281cb04621c3c0e08267051e003414e85f90c4608fc08a82651cbe0a143c48011802202fc25882850eae3c1c18f89951146481c0e240119cbe0a143ff859d0b3e083431885cd019a004474281c4802303ec445826706a200ac48e8925187236b462d812d00220fbc02581a51aae0c7a015cf7506120754015870f045a0c7a132c1150c4608fc445820d0d1a066c142826524120f5c0d081c507ea00a475b426591161c3c05f875705620c7a118c1cb038200343c282670e661c3c05f8757063e0834116c88b05b6448c02991310582091a0e5c00d0f0a072a0e0c00d0f0a07040e5ca5d069d070615f800c818f0e0c9ef400d818e1a8c05e870f0019063e16d94ca801b003415d40b9a2621fc416182bd0749029e40d804d0e2a029c349842b1e7e0b4450a89d10d8602e4328864d106a01dc0f88261031d02e64208017240a140c29b87770fe6093c16183ac814f1c54361807d8c96108c328864d0e26146cacc80770ac6003e16b8210801b1e1435180bd0172003400781cb053a02fc00f81d71036029c0e083c910821944326807703e20b2c03e842b049e099411683ef07423d842118a150a061232116c6c3074d070635180bd01720034007829d03ae02fc05381cb1bd20714114801f05ba0a140e0828f0443100c30141c190360b1c1108a151ec238fc7bc83fb10b6227c456896f15222b4c1de80dd1412282c490903112e21d8c1858919038238da110c6570f121e2c40d82c719da352c5158ad3152227d43478905130208847b08e3f1ef20fec456422184120b1c50b8a1b138626cc6cd876709ba136c26b85bd0dba1b9406d869d01e9072e15d81a10d4602f4006800f053a007c0eb881b05ba1e7414286571146071419e9057076a282c2cd85991d06204c3b1869d0d360fdc0dec85b06ee25bc9c8400f801e0aea0b9c7150d863f3c3be842b289a108c25f8aea809b05cc901400f845a068418f829d017e007c00681d7103602e435180bd05ba01341908403014e174408a8069039616640078f3f142e28544e189d104f6366c3ab8231011206f4110427b817a07f4634834a84630a7405f8f3f143626cc50a89d1142e270c00f82c70f0a366c118854f0dba194c32b86a5050908c640d84b712ba25844b5885b1c6e215c13d88fe801f075c2cc859b0642068416e82c70d3a1a6c102800f071622847b0895f142e270c6cd87570bad003e0eb859b058e0b7434d85990d3a08140538403001e06f612782a51e9a0e9414283af0cae204a007c6930b32166c40d82c70462366c4e089d10eee38dc281896f0846003c0de86c284631a4c254944c8397206c7ee89710d261a7434d89d3142e3d841c582a50eae1ddc2818c830c92194c80b40a7847e0ea4a00404d845a02fc18f875704ce174c14780b90b420fec1fe83ef040e00340eb829d10360b7416387850396071434a82850cae0f9402680dd077a055a026c7890f16206c54889f50e92227c459891b0d3638fc02680a71fba285c46388eb04610f9606d881b0f12195c0ab9019077a166c2cc8a910056227c7498cd51c7d072e0d08845001a1a8c05e878507861a2c055831d03ea44741d3853503963c0c1f2858f027e01da345c0eb1855174e14784b5063d168618f80bf051e081c00f829d10361682116c31f053a02fc00f800d03ae206c05c82dd058e1e142e9828f07ea081c15d8695050a195c97a8813185232941dc8a1d045a2a4434589048ba70a7405c800d03ae1a8c05e82bb108a30741b380bf10361a6450b8f3f0ba60ea234cc3410ba71c543b6400d81721a8c05e829d05761a6400681a10e1e007c05f82850ba6228c0e28029142a3cfc7b08c2907520fbc147860398d23b122e9c81b108a0c7c60e8047051e0fd410385a1994a12d61aa8114808f1bf402342018eae0c7a006c6a3017a1c3c34c828505761a8c05e80b905ba0a743c280bf003e003411f83a92bde285c73482011bd21b2c08a831f08ce011c1474467840e567a100d5ef142a352c50b89c311521e243c5881b058e07143138ee51fba2a444fa89131302080418f87670962180c6cd85e503fa0824078950d051d08062cf95ef143626cc50b89c3142a0b1c3ab802b0402071c6cd82550ba612d44dc8114801b02fc14287850ba2003418f875704ce127c853862510c2014489f87151d0a02ce2098a72801b02fc1c285a310360b1c45181c50e26003438a80b301b2159c50b8a1508ce25c22b3c81b10963d8434983ef0c960e9c332920888cf1e243c5881b1a9627443138a910f7e)) (q (ReplayFast.packedGroup 6 0x4615d800d8272075c00686310272075c03f800d00221e1402581750326102c8458433087a162c72f92d1069e15bc558814c8327003444587850d1a00340ba81b1111604e40eb807f21ba1e141a78f430326188c2f78703211a162c266419383261e14006817503623d0c09c81d71116012c0d08011047e068c1cf820d05a6066c229825f06ce07120d1c23f03261e14006834f02ea06c47a1813903ae01fc445804b0342004404e866d0336097c0e2836725862674892822503da2b641a441938f0a00340ba888b088e1fe43c2800d069e05d40d88f43111604e40eb807f21ba162c37f8293211a13342f741758272075c03f800d1116012c00887850e0e1354311834f0526222c384858b2116164422b82d3029904e603f800d111600442d1817504ca064c38485910b16422c22b82d905a601dc1cf8371021a04e40d1419382ea1e14006888b04ca210c1a780110362012c0d08f430326103c205843d2261064e2d1888b032607144ce839283270a7408a81b3034a222c421828500520ed447083a1063e22441338193047e165c1c1426582ea003444580110f0a09941678f43211606c41a8845684cb05d400680110f0a0994136826686a30b64158426d86a209b2158c63305610d4644585910b161bec845845705b20ac631c807684db02fc44587f905b60802132c00d11161e142c981b50ff20b4c132820d0fb909963c2863906a1064e44585930ff20b4c3168051036a159431485a882eb01fc006888b00221e14149819304da0d3c15881750b2618a43fc84470e1505d60ba826507430db4316827b072b014c16a807685630034136870f069d064e158870f001a222c00887850aca0e540c9836d05b60e66316805309ea44c21cac40b086244c20c9c01105260034445878503261fbc3f8858b05a61104144cc9d073d064e3c2800d00220c7c2b280bf11160a240c982d30ff2164c116419380fe00440068785073e012c0c94393911607141b3820b1cfe156c0e782248327222c2c58fa50e12064c2218447068a4b448b0856f087d0e0e06d835b06850ac603f800d11161e141a78d0109aa164415843519116249c16c863300ed0b3e006858b11161e1436342b783620dc2149c23f056e165c14942b780fe0034445801103ae0adc16783d904160f5c1a7867909421c240d885cd06974b1c32542cf83ae0adc0d0800d047e08340cd81c5059e19ec1a542cf838a075c15b81a10f0a003411f820d03360b3c570834b869e1c3c12f42cf94ba42b215ec1b11dfd0ade00692090cf2012a12fc0bf0022003414e834f050a0afc0148267138212c43ab8d9b063e07f41b6825e852701fc008800d0f0a0a4c0e2820b07ae18cc44587090563111c3fc4293801a0a4c0d092090c66012a149c23f075e01fc006829d0f0a0b84a818987123a0a4c1a7910f02290a4e2d183af111634042c8867f0e060ecc08a8967063d090631f863d073d01fe0088785001a222c03f8241017e18fc1cf82d30ff2164c3798267059e080203fc58b00fd090631f8f42829b222c0a6908b0b161c2421e8926829b053421f8241033f222c2c5856f1f4a511a0a6c88b029a06c409c90de829b222c1cf858b1f4a01dc8b08adf05b2435422987cb06da3422025c00d111600443c284030d4a0d3c02582cb24d20e9409f819f00ee0b6413087e5073e15d40a6419f8806012c1d282cb11161644099839f0c7a1434324404b8806222c904859100960eb40a2829309be18ec0cf8649039e14341cf42939116407c1a2427b91160ac20e7c2d305821fd20cfd2090b22100c44591fd0696110c87485e90e11012e9048591078a100c445813304e2012c0e785190696110c088819f0e1104ce16982bd0fe9012e1e2827114fe073c384844323f90046006878500960aec13d8011078604cc02ec6330c720172099c88b06663d0c0998593036a1fe415b839f0c7a05362b78648826737a41324011857600340258785002218cc31c920900bb01dc16c888b124e1fe4209943680230a3c0e2820d03360aec006804b04f62884142814d053a1e2c40d83850022075c1638785026604547208923138a1d8c1998f43017e01742cb823f0c76192c14986631baa366a199c1450c7e192a0dfc58b0c7a1c22099c20d03360a3c0df83fd07f60fbc0e282bb001a012c13d8a21050a0a741638785075e0ef4548889f0a9a04ca165c145074d04ce44582cb073e04cc0d8829908a90b2e10682d30e1e02e20dfc00d00960aec13d8a21050a0e0c14781c505be08340cd814d053a1e2c40d801103ae0b1c1658351077a3b446528a91142e39a48188333022a20fc07981bf111d0e0e0e28231051d0d4616f8a21050a1e2c1658e4102290b2e106819b10360e141638923123a1d8c66e8c3910a60cc4349894d0527166c2cc86490a061ddc66481c30d7109ee15d804b001a1e141a786370d490706a10839e82a70fec44f414d801a222c14e82c70f0a1ec400f8f430fe21fbc0bc82d90b22226403b814d152104ce44582db0362373c756404b841a066c025828505760dec0d08dbb051e003414e8785026607047a18179058e20044b8893d142e09ec1fa83990726054c2678a9084f725c450b876b1851070609981a1051e066c1fa829d00960a141bd92f5017d04ce006801103ae0a3c0cd804b050a0d3c15d837b0f0a) (ReplayFast.packedGroup 6 0x4dc5a182df0cfe25421fec53524de10aa0e1c34d0c6e04da003c00713c505664bf8158800f112c1fe869d0d361a5c349802b000a290c5c788db17362e5c3088671026e2d0c40289f313e2274466e8c390c9a3b440038b5d082e19b432188ed0b3224644b59390800f274409283fb05be1f1c42d88ad12a223744b78599123238dc0ec8015038620fc00383348c9b2e3c3088137100a27c461c89f3024a2d0c5cb8b9b14861a7434d869310921ee4456864d16ba105c336864305c219fe48c81d9209519363268e388ce300ac00280210a6a19c45ba467b942e365c9d7467196ba017c32888048cdb105c5ba465193e230e47e9864d81e20de231bc21b032d14d638d868480431c6c01083cf1b9604fc660444b80560ce21fec02b17290e4629c8a3685fb112c527404da40601343288390805700ac15d416d9b0a33b44a882fd0e5900ae43f816d0f4200aa0b6c9e30a6a21fc31b83fd02da50ba310cb4f0bdb1d6c590416d843618dc43f883902da164c3f087ed0e96132e38c84ca8a6b0aec2f685348c171ec40da8f688bdb21fc31b83fd8c760ff2041cc27010604ba2d0d1a1169d14d629a887f0c6e41aa0beccdd25f905b643f8637107a20e46e5816d037e1c2431f817c8a6b00146fa851b971e236c5c88b5d07362d0a1e8c629066f130c0b343038c7631a42f84009ab2a07cc6c8817110660e4400442b58a3610fa0b3c63b0bdd058e2cb884d15b60e6c181412f8986268c53f8c26822f165c0b140ff8d4203fc862407ba9e603ac66040058576083403d8167026e045c5a18ba1025e2dd417080050a6a2e3424f870f15920cdc6838a8306720ebc402879b056904be0b38b95174201ec5a181170f4204bc5cc8535171a429c3888b0907a22e6c80e8ee9172114d60978a408a030cb440243d190c214045648a250f5900661718018871b52945a8412f8e1e045e1068ba1057611cc1c6862507a2045c0e8812f103a1c5c0fd43d38e9a2e0a097c12f08e60e3403d816707a20f4c50b8d9716862e5480e8b088a672d3c3a6871716a10f4e2158693022e354424886250b9207444278e3d07de4dec38b871f0bda49dc063412f88e60e3408b86250b9201ec097438d80f6059c09b8a83100a0f444f88cdd00b60e340b3807b1b760ce4427884b0c0a38f41f787b116ea2e4460e87cd1d46381a1e8cba1057611cc03d81170b420f443128d510a6617221e8c16708e6168403d813715060f4440283d307de4aea1e9c5a1022e01ec29a920507a6126c2e6901b1d02188229ac1170a6a04fc1d346038116408a2d0c1170b410f4608b807b0d26192c09f853507a2481424d873e882f1c6c20b45e997ce1d645d4441782561c6420a8417021649342fb45d7a1b62eba2e9cb4f0b531d645a245a18f2a210490285658a22069c00b454f8a6e17121f1c217048d059e1f181670f4229721f1c87f0cf618bc2a741678aca41ec875867b00f6005c8668a5d02ce1ea41f145658cf6173433d90cd1bca29722b1c5cd20f6005a2a7c59318fe1c340b690cc8a67406c29b44cf8a6e1732121c64b0a6e1ba2097d01b0c9501ee1068df5025e3d6403d8501011a126c34183cf0576090c2e686730a22143c049871b17422e6c214cb9517222e64774880480f704bc03d847283a314cc2e4412f822e133c09741c9987a1dd2097c11703a210a409782bb107a210429a85c90b9a1f7c24884e5063a14dc09e81e503921d2c8fb4537802e39243254429822e10a229acdcb108114ce33986710b89074608b81d08a334f245f341d183a2133e3ca884083a308340e842b593e2337430242898a260a220e8cdf5057604bc196824310820ad46e587a720f6129438c961f03a220144f88cdd0096181215ac2b50b9901ee03d8f5887bf226c03b43178e3a3e9c18e412f87be04ba121c20d062e133c28082bb10d21a0c0978242899f0d3402f82bb10d237d418b8683099e191c27fcea113c5137658a84db8e9a2c5a267c4cf0492172218bc2bb069a3d6418c831701ce01dc0f78868899f0c642e6849b1eb1125610985188487045c02f834d00a6133c1e78f5904861734563907b092a042c3248347042e10aa121c94b0ce6090c26ac50f0125133e1a683190853210415ac0e71b95090e1098dc7068e090c0ce82b5085112360378b6888e70aec223cb9708871d645c64441831a2b5a10fc21f0a3110f604d8ad08863189484b849f10c22b2438886d50e2a194c00882851b621c4c8538151273e01dc2f8858f15ea1a4c11e95ff0fe61ec442a8ea90335081616388a1040a257c3a08757096d103e133874f01790ff641c883d052e19243258c7b2b150f96474884f16da1ff4acb43d98806087c54c43c984ce1d7405e43c18c660ac41eb82d90f3214cc22d43b38eea1dc43db850a875b484404943a18052462a1c9c51508250e0e32c865507821efc4a0434f909633dc36e430187f60ff43b0425f8cae2bfc50489bb1caa16f4180872c8463097c8cc823103890bfe21585ee859f45ac6c28d4b12a2259441494df0c4e167403182ff12b2122439642938a2a0a2631e864884db0f141e38f6284cb194c324425fa3320a3a112c0231a960f844138b568347104c1d341938966223a0bac89712f505369f0828882730afc31190a1086a42342f791a5099a162c382407f81b2192a025c6930c91))) (q (q (ReplayFast.packedGroup 6 0x8c4a689b7123a16cc39643718ca606fa19bc023100a27c402d8cdd15b61f4a115c63b0be104ae002847c8107083438b8005010604540eb80bd002204ac0e2822b050a0f4413380db04620a741ae863b066e194c7588dbd00490cde32587190e360362174c023216d0abe01182df1a96049451c8951030200542cc8a7c8257020c08a81d7038a08ac095835b05760dc418f412b838a036c002828506ba18ec20b4083845604ac11882af05d21c5c5de875b16560cdc041836a866f00145e28031177a1d6c5958e7516f210bc5c742e98e2e001401182af025608c41748a5b17f22fd45fd8b1516d200c430c88051cea23944f989f107760ef46a5812513a2337461c8181107e388412e87490c6a226448a880b0ee10ba6157812b04560ba42fc833706d50ba6011823105d200c41c8880511ca27cc1dd83bd1a96142432f863b0c6a309c25c857c85d3001431d8c270a550abe11582af07a22d12095c22b084a0dac174812b140a2ef2095c717000a1094326851b17f22c54018835f1cea2e5c5c0863b080604aa28dc4410a3615f63ac8b0a8a37008c018835f1c3623944f989fb07760ef46a58dad0bae060413e84b90c691106002852a85d308ac21285d2855f1d645a7422b845608c415781c503360a3c38b82e885d70f1c30242e980460b7c0eb823f0b2e045405e833f00220a74220895101a22124733427393e600a45bc842f04e50abe39c822b0e2e0014118833f05d20abc5de8bc1178a1e1c3ad8b2b1cea2de4217851a855f008c118833f05d615f45fd8e8b163e0abc5b9457d804600c411888e5072220141dd83bd13e6352c284865f0c6a15f45e68b690b2e1f0a2bec02309722c3c1cd8b04897320144f9812519da036c00a89050cb216ea175c00500462dc45fc8b1d26720abe16f82ae85d300140118231067e2d5c51b8b4f16a62d645a38b03169202bc59f803101f6279c2f388e5100a47cc2e389f305ce0bac17489d1077e1d6413c84b90ee908ae115857d057519b6330802c8afb2d0c2be8b8e8c9b260c798457d867e04dc40289f31a962e5c676841b09f22c245c8905d0b2e196220dc005173d08ae2be81c506e21c5c115437191160b6c1b6812d083508ae002829d03ae08fc2cb8115017a222c028831f06b61d74133859304561fdc3f782d905a61ebc3268547034230dc2018667073d08ae4458eff081a06c431f837104560ac2333c14506663734158457d8e2e15f4029816f06f915f632886211e620b3432881470afa4fa45fa457d800a008c32884d3067e15f43338a5b17f22ccc58a8bcd13ce3fdc2cb88e50bce39d44f989f1075e0eec5c08ced13a2016c056863508060e9482e898b190622643b94667800a008c19f875b167642cc40288e513e60eec0b68b010cb3008c15786558bce0b8c172802c8afb164c44587850afa4d9c3fc839f05b218fc0d882b106e1194644582db04360db44d5812d0e861382011c005004519360ee82e12a0624747498114855f186406d82ae88ab104c1cf81b108a918de5b68caf1709001631b80048883206c11f811501f60b7c0eb833f01b6165c4a8880101a201f44ca88ab08820fd43648015060e09e4087464385be036c67681251c820c2400a827f0e522414a938634883310645a9412d8362103422c40f381b60b7c4b98801203233f46d688ab0caa19642dd883f03be24bc01380f3025918de440868d0f52372c3578dd08c0b104c22b45f586da24da29ac1271d9d0e8e2da86dd0dbe0e8c03088bc89cb0d7c861414da1160532214c43b25b910661af8b18882b2c341af8b4687db1a4c2f743cf8e320362194d3bf21cd0c8e65786930ca10c3e324864b15d64d0a0a3c9df089d03fe5a7835f162902be5a385971691029e6da85c8800b0834002407dac561dc2026c3290d6900ae331939f0b2a5122003c645177d001600287110576278c38b8005857600ac0028069000e2e6a004c5970d2e369c07f885114021ff40578f7b0bea180a003cba1014e001c01583230e1e002409b880513e2337402686050d2601f409ecc1d237101f600387a100fa1c3c02687150e2631a4a2683ed027a199c20c87f305ae3b9c0a38076809b1c543898c6901b2013403f842b082a49ea026c04d106a05ca004c0070e1e00ac0028c69079e0024349842b0c0a285c6cb8805069a21a410b8346801331a438a87a10bee17c40ff800909ca1db439b830f03ea1abc42043cf879e05ca191c00700561c3c19181370851128e5ca8b912bde2e62191c007014e1c3c5cc8753171a002460a40a7974200ac251853506462e643d980a70cf6379a053c7b3000e1e840538c148647206c19c8b5d17222e6483a85970202285c50a89510646383229ac70f000d128e0028b8e800f001c15d44738eba099a1fec12519da3a4c06d8e26800f2e8400389e283871d3458a402197d63cfc5f44007805600145c78b95172e1844010800708e61d6c40281c3164d001e0108321172e2e6c46d802b172a00145c78a43000e27cc4f889fb19ba26cc474884b07de1edc22583fd1721112e66e89e900b633b4308859715b62bcc78789511f5a22b41c582ef05da1d6425189ef074604643714021972e00ac5ca8005171e184400393af16ba2e6c46d802b172a00145c78a4313e627c40928cdd109627a471e8f790f6e045c4568b910042) (ReplayFast.packedGroup 6 0x36c93488bd04ba2da2043c02d26be008c00e802d281a20144f98d4b010e17a432b80dc810f0014016852a809300140118c0f2566045c5ea402d805a0d341188049168e2ef44ea8057123d012601680ff005a0074024823113aa0d7c1a6805709b50196011865705ee0bcc193899e80af1c6457740498b4208345ac8137009208c40cc8146809300145a6861116ae195c51b81370462028c5a4860f11521d6c5798b2101e249aa016c01d00d200b45de8b8f000a2f145a38273100900b60028023003a01240168a5b17f24a9c5f383f11faa18445c089f313e227ec6768d4b18e633744d98b971056142441383af07761da4106879117f614c457b826f0b6a16f40d3871701b649a45f988bd011e2da2016c01d00d200b476e8023003a00b440289f31a96015c04192a080af00145cf802d803a01242698057005a1844578402d841a0014011880513e627c44fd8ced1a96049466e89b3097213e4569802d27561d345f4939b180639e4a6f826f0b6a43f40a080db01ea1b92016c023000a20144f98d4b15a613e467687ff05c60b94016874d273616da02bc01d00d208340118005003a012440289f31a96049403293ab00ae021c1fe84f912a204c438b81990a12509c60c954f0b5a0aba098c0050046352c8f993d301bb1c5c2844087800a008c0328057003a20144f98125275627ec4d989f1187233740248c0f17de021c0cc8b1d16e23fc44a8911904ba03dc0ec81df12320c8c45683830b69021e0028023100a27cc99c895080af007402b40658046007440289f31a9601243ff82e105be0b8c172805700ca13e4569802d02da020e38b803080cb00145c485b116e1015e00287171e6211f43ad80311cf22cc2024c005041a2d5c5a68b591cf200145ab8533006100760418049017a02fc33a80490576012405e80830d76222c00e8231069a015c2fc862d13560b6c19f8129025a31dc14a88471b8e37bc44e908a803b012405e80830cee020c02b8049017a02fc0eb81c5010e1d4418f82bb0c5a00743c285a70e52105a00ec0050092020c05f80bd0ea20c7c2c980570bf2075c0e28285111618b416d8785067e045406d813103aa04a406e85a50c761c0c3858065056206c414581eb076a06841d284390826101412289b5003a089a0f5c023060e36fc41640dd8ea2037418f412985b626ac445836d025a04a41224131861233a43964129842e450c53f919c810f012404180bf017a015c3a8831f038a0b7c14782e1034217e415d80619116100c31689ab05b60db46fb8569025a22748a14057809202f404180bf0cea08340418049017e075c0e280bd00ae0d341188061010e165c11f8629086a059c11584bb097e042c1cf902508160aea043c231069a075c0e280050046253448e82850ea20c7c35f82e90e520c2c15d83af076a222c16d845308060682030c0050336134c05f81d7050a0b1c3ff82e105c60b9417a82f705e61d44030878f19f211fc00c888f128e25b44578933009e0aec002827505620c7c0d08321069a0a14445840313560b6c199836308b2211c0d2829d0f620c8404388e3025203c481a408780461e3c4e98a1718f21dc489b852304a2021c1ff885280c3001405f8751063e0a1403087850c5a0aea030c02300c228244168661005a33e2030c9bb1caa1cb433685b880af00140118049017a075c0e2828500c2015c3c783bb03be0c14491891d124231744a68a090e5a16ac416405780c2012404180bd017e1d4418f819b03ae071402b82bb000a008c31d8285111618b44d5949b0f0a1ec408a86530562036c4c489630f3239845048a0b053a24843b18ea718f21dc400a818d0aae043a06ec005050a0aec011888b0c5a1e148b4863b0ca6526a02bc00500460a141fe819b09a602fc163823f0682165c4838a1712a2253447089951382261c56d80570d1e009c45687bd13d221341548741022a17748614061800a008c02480bd03ae071414280610776077c4b28a0912421afc1864061800a01240e28083017e02f40eb8751050a0b1c03081310575018601182e30ffe0184569866101ba07ac1f14131800a008c17182e5005a0b7c14782e103421ffc18f84d3111618b416d840306da1e143cf845902da045428f81a511c2036c013813087fb008c1de866101ba055a0f5c023077a19840f585b887c736f44f642d1877a198406e86d883d7264472a88ab14120c34395882c809301240418858835f0ebc0d3926880930834041935f009254441688083084a01245fd91f717e600140118bf903d627cc6a581cd0ca614240d78b9685a3020c212804917f647dc2698bf3179a17fc0f589f313e2016c002802317f200a45c08b15179a33b482e85ff06be165c06d8e110ca6279c1cd895116d20b8c172858d08ba117c64385e30d2603c403f82132a1a2e5a0e6c63b0c52164ca4d87050c96222ca4f404981064d7c212808307fa012411884b923ee1d3458b8c0314be2dac06d82df244e44645cc89f307760ef40d782af17f9012631491f70e9a2c5c30c922713f636b40b3822b086a12ec25f80f102160e7c27281cd05a201241f1451b8c52164ca4d870d2a0229fa1fec023067e12e43a68b17179e0d7c4e7859713e633b46a583fd20ba259432a44b9800a4e2a212c0830b4106be445862d05b626ac3c28e090f62211c0d786e0882f)) (q (ReplayFast.packedGroup 6 0x2da40508be7026209cc5d580830c36239440283bb077a27cc4f88d4b19ba30e44c48f7904ba196c38b868f01ca2fd2098c005004602845f3805716d22fe452d8739179a4aa454184a7100a020c4f989f113f6365c4728d4b19ba30e402d86a91366098c78583bb1312369c12e86030cb60c042ae8fe48143015c00e8631111609440028023003a18c408b8bab17f204c444586d100ae3fe45b482db14b6168c5e68609100a239473a89f313e20ebc1dd8b811a9630e44c48b1522f611dc07d83ef0a3e0cd4165845703fa3d0c0d98c13031d01be0d5808703b6028400e825f04e617a42808023003a09cc02b89f313e2352c0928cdd18722594a6f862700de0b7c7bc825d27561a3c07287590e2e2eba12fc02300ae02845418805072227cc4f889fb1a96337461c805b136625940418829077a097ca6f86350d1e09fc14a806e84ff008c541880513e6352c0418829077a015c1c8868f0c6a27ec4d98dad13e2016c61c8cdd0452134c013827f052b3de412e8761113e039434d884b0aba3f9438b8bd084ff008c0748b05109e27a47ed897484bf008c0508a83100a27cc6a58029010620a44c4896513e230e466e89d11b0a015c1c8801d0b462d9c5e584771c421494297805716ce0b7c5898c5b04be1c5c5f541db800a021c0d580a1003a076c29582739d86130c65b81090cd610aa0edc023000a015c54192b3100a27c466e8c3900b6212c3d8800517aa2dc458e81db1f123d2212fc02318f21cb43ba87b7035f076408740a1835e00743188057111604c405082518c76193c31187170e3208ac38186630b220ad2050c631022e168c3ac8ba516be02841b788048143008c16f8a4711160b6c36889f313e2352c4e88c3912ca26244148aad075e11dc2928b0b18b60fbc050845705962ebc0d98e091e8506be002801d0c62045c29541ab800a007404385a3035e2fe459981ab01060df43af825102da28249338d970b850946002802317ce2fe452d8bcd25522a0c253880511ca27cc4f889fb07760ef46a5812519ba016c4d9898913d2196c12886350f7e244c2cf88d51fb2037c4dc85530aba04642f242518046016c66e8adb015a32420d7c1af04a204ac12f875b1662187c580425f803a20144f98d4b02da0df2128c1af010e00742d1812b01061d640118a83100a27cc6a58829131205844b289fb136627c402d8d850eb628cc5968b3103d707aca6f86350e5a089e01181d905f2244c4a841eb82c214bc23b86f90d2e0a7c643801a83931c0c38384c70b2206cc25290c10b9d06be00e81ab8c6200b41be40a18046222c16d8c790eea1ec41278f6d22264824050416d80461c5c3128cb70a1236d432985c882631e1401887c1232d04be31785931f161c6c098812e814f32dc31280a68147222c01685930a0e4702043c621010e2d645a18005167e2d3c5ab8759168a2c0c051816d131228246cb8805139e122c1e88b4882db00140118b4516ae00743298117169a122c32d865d100a23944f989f11b0a274466e8f790e2e008c5a78a37003a168c5a9816d1132254c31a827f04f20724396416d804630a43b88279077d04c665b918f1dfd045e0c282bd135503d62c580dd83660baa051c00501062d5a043cb43169e015c2f6402d8c5e4e040288eff058a3ca4012c2d3073d0076043820d005a02f406e80bf0cea037401680bf003a066c012823106420b740eb81c5017a01a408b80050046174426980bd017e066c1188321069a0a1432b81c5022a0d6c18f82db01ea406409880a3000a008c2cc859b022a0a1432b82c7005201644d789c1142a07540ec88570b6a091448c837703fa25743de8141896e1d02098c005004602f40cd82850cae004414e8509003e097c5058ea712c61d8c34e869b0ee21ca415280590715045e0028023050a0b7432b82c7075208fc2cb89a5120e415c42789e90716157c56d40dd804a08c401681c500ae1a2418f4025804a021e01682ba804b00b40438267017a0dd400e802d010e0714002802304ce0a140eb82dd0cae02f408a80db004a395450480dc81ef1a9c05e40f384ce266c3534087805a00740eb8069041a021c05f84d3038a02f43a88117051e04540028023050a0b7c1fe819b017a0b7432b82c701b603cc0ab859b0b320eec321892b135e285407b85b512fe0cc41fd837711de33c400a4117817a071416e8087017e1d4418f80f5022a0014011828505ba195c06d8157075e0ed40d080ff880621c493440f5800a0a1432b81c50ffe0b840d080f515f6045207ac0231caa282428481af1055028e0d084030e3a2a2a043c20d000a008c39c84d3050a0b7432b81c5017a0b1c043831f00ae0a3c16f811501b61c5c008850922d228243b2859b0b3224844e38015111d015e1b68056810f02f40ee80050046066c269828505ba195c05e82c70e2e00442848a09140628344dd8e55124233744d9872d08fe121c0118657010e0c242d79168810f008c3ff80191c3a589447a897b0356150a016c087177a00b45024087805a021c09b823101462d3c5d589d513361d4c5f940a3810e04dc118802d0b5227544cd935e810f0014011801d005a50340438a5b17f24a9c5f38b4f175620141f889f313e227ec5cb8b8119da352c6398cdd187226cc284882b104e1da410683af07761e445fd848115ee09bc2da85bd034e) (q (ReplayFast.packedGroup 6 0x1f21a7c023089505660118158859f008c167422580460d3a0dec02303790016002822482c7008c0b143e1800a0f8229fc0050a7d0976011825c8153008c0544177804605da137c02304dd0e76002839c8703008c1c045cf80463a72284c0230a11118e01184628a77008c29d45c78046529a0b5c00502d516e6011910681a3008c06841838046060a2dac0231c7d16ce0118ada8b63001460c41238046048a2d7c02313ed16b6011917882ab008c0aa45ab800a17622d4c02313d1169e00293388b4b0014722459b80463b922bec0230f5515ce002879e8737008c1cd41578046055a2b2c0232bd5157e0118ca48abb0014aba434180460d022abc02322d5154e0118e368a9f008c5694533800a440a295c00522c514a600292b28a4700148df451b800a4f0a283c00526c11406002939a89f3001473744db80464f32268c00525c1131e002913a8973008c8b444b3804647ca056c0230159062e011818a82ff008c0bf44a580462592245c02311c91206002909c88fb008c81844778046241a238c0231b15117e011906e88af008c2da44438046253a21cc02312e11096011894c882f008c4a843ff804638f21fec0231e150fae0118f7887c7008c78443b38046369a1c9c02312110e0e0028a6a86ef008c4254375804621321b1c0230ee90cee0028c06864f008c4274287800a0a1a186c00516e10a160028284860f00145ab4301800a2c7217cc00517890bde0028c0085eb00145f742e9800a303a165c00517650ad60028bd4855f001434842ad800a0faa14fc0230eed0a5e00287ae852b00145fc42918046209a140c0230ee109fe011876e84bf008c414425b800a2cea098c005171102c60e881a7082618ac05840df8f1e24e2013c023076a0b8432e80d702ad000e1068003172e037c445800317f6009c5f9801d0c62083c5e691f7270a04c486e8b1517ea1a4c4e78cdf1e7d08be0d381d10726005a107c6311116188c0e3863b0e0e1c0c86e81b30b1637642668c530b9d037e0018b97000a008c0018be717f22fec0138b4f003a037c54192a9179a201425389f313e24af40148cdd1702213c0edc3ef03a3045c0d38fc481bf000c5fd802717e62f9c2388805169e27cc3aa85d101be00140118bfb17f22fcc4f88cdd1c7e27cc6a5862713a256ac5fa80311096213407683570d3a0ab464840df800a008c0018be717f2009c5f98b4f003a168c6a5812500522e0408b81a7035648245b48ff912a2170c140800500462fe431389f113f6337461c89b31c7e023c0c588ad0f8e324446888fd210a196c0f189891bae02ec06f861f15ee04640e883a68357045c0d3947a800708340138edd0e9a000a08bc6650ac9040e0d383a71f9e104c21580b18a2a108a001c1ab022e009c601825f004e045c0018a171b2e08ba001c023003a168c013811716a2000c0ed935f0c4a47dc0148b830ffe02c44f480e516d6441c61d822e81cb0db420183ed09762a2a058c023003a168c013811716a2000c2e88d4b12ca297c5f494df0c4e1efc0ed8125210a00a43ad863512d2243434789db12062744107825b020602c4072822e8207008c3c3877508d20eca072c02313f626cc4f88c391706297c347894511b21ffc07289d720022ff41f783ff034e0cd406081030c3e154c08c83a7075e359a0edc01d0b46009c08b8b5100062fa40ed825f93e608ba0edc02323ee297c6a5802929be189c4b28b830df2254452f82df00322dac22e836d08062a2a001c02314be2fa49588a83179e20144f989f113f6365c6c28d4b024a33744d98f0b29be25944f486f90c6a0a7c0ed87ff0b3a244c0ec8003060a1d644dc84890b6a209439641db8046016c66e8adb2889045e106811683a30fbc71c41958966006208bc74d022e009c5cc41178e9a074408b82db111606ac013801d16a206544f98029170618c419981a7108e192c00b86f50c7a14446914195804e00740ed819526bd0946002801d0c5e164c4d5862d09ee173c2b9909d18a613420e8c1d11116009c00e86310c7643749af41d18e9a045c16d81ab004e00742d18a5f16a2300c5fe81db03a227ca0edc02709e220120e8c02300621b446a589d112ca14247ad935f08ee3ca429287b118f1071e311816683570014013938a832b222c28d92130c5904c631789ab2702211a012c88b108e1fbc3f8858b0049045e01391f6814307f40c7402d8c5e164c01680a323820a5c14887f71dfe06c42944027841a009a037cc3919ba0fd452283e8804f01bc5fd80271e01021e0fe80c11969009e002802300de045c5f88a6f17f6303c043801d09a602841148717130609cc0ca803118122dcc5eb833b13e627c44fd8e7511ca0b7c6a58c391b5a0eec1de8ee512a23ac42cf865b004e18d458f912d1286223c1138fdb08020aa415281c6822f01bc5fd8f01000a008c00e863100de303c1e88bd701421c5c08b813100622c7c9e58dea81433cc4037c06f172e028403780870356074400e81db088507ae40289f300522dd20edc5a309a609cc38b8023150620144f98d4b12ca27ec4d989f100b63614018850911ca0ef45218b9103d62e520e8c1d1088604c6098801c83a30074221862f0c621c5c0e841ab80de106a098c7170c5e164c7c586310e3603642a740a180de2e5ca15806f800a008c043801d035601bc52d8bf900ae) (ReplayFast.packedGroup 6 0x1714389866503bd076e0c780010006054c16d871103b6128402981dd1b621c54ae78499094248240ee80d9074e01dc21d82d483e336c40eec13f03b9077e90482db0e2a573c06c83ab1f9e0e9ca8f842904e10776035853683b7063c000800302a61c4c38a861503a307540f880d903a202ee03580ba83a30cb42e681a9019a10ac6ed8e7083931ecc2b3418f8002000c11484d3025e2a0c29c880513e627c44fd8c3900b636b40c78c0317e22c7c5eb8b73225a03ec6bd82df066a105c2cd82090b3e0cba0c7c0010006054c0978a83100a27c461c8cdd093e1c4438a82db0e26185406c81f10e621cfc1f2837707de1ec41d387f30b1e48220a9c1532b0a061601489f3100a131430d8bb5175a112c5af417986ae18d20a9c711025e2a0c29c880513e6365c0148b7f17162d6c5c2826316f504be79a86d501eb36c40a880bb8cca01da001c00106da000c20187110e2a02863898f9301b21baa019c5cb151e430476240038006009e17083b5005227cc40285f9065a12ac84b80cd0ca6055a001c36d17062dfc5c58711160e2e14a48901d094e27c45bd8cdd1ec231a45304001841a009c001819b0576000400180bd003a222c04380a1034200cc05d40a18006015c147812f01ea08fa043c88b063e00b42394061a286021a013c0030576000c14281c5033602fc030828f08960684000801d017a1d3c1338751063e222c01380a080c3000400e8003017a02fc3a782670c5e1d4418f819b038a054c0d082bb0c5e01820a9c593050a00a450a82bb111626ac316836d0f620ddc1ba869307de15a438141438c4618c431d81670c920734575412f80060a140e280291256048e9b4811481eb000c14281c5005224ac00e80010c46015c097828f1fa63b3c07881fd0be2063c884871b18ed027604e87c50fc902ee0018001002a08fc00e8631038a0b6c02b828f017606841998eff1e863db43fb82970b160a2c2099113073d02ee16f828500520fd44958c5b0229028600a801d0c62061486e862d04a206cc31e849b00ee104c9194015802a0072043c2db06da422c122834908a604b408891e4810b100c1d240338f82222c16d91230fee03d470440278c6208ba00ac20f1116007431186310c760f440b381c90455000610680030576000c013823f0752066c16e81c5017a0a14163801d0b46000404281a10142021c14e8015142e28544dd89211152352c4e8839d094a537c31383af00c61efc31a895911aa089c3968033051e0b7c20b859b0612542c244860709ae3d22019c0bd003a168c02b8403063e0e943ae824f187a0d8a00ac003003a0a1416e819b004e0ea411f81c5000202140d080a1010e0a7405e82c70b4623a42d483770f6e00cc5048a0b137624843b180bb051e0b7c1f18439035e228442d808b0b3a167c467896f122a225c0ec80150e5a0c1489b83bb077a0d8ca858cc9028502ee1f7829d0342071405e801d0b460c8402b838b063e05e40ee875d07b21cb462483630e32093c367403383360ea400e8285010a06840508087053a23a41f780bd1d62194c3374001847e0ea40cd82dd017a0a1416385a3017e1d3c0008011053a007caf78ea7142e285432d865d1376352c4e8839d094a31e431a8063044e256450940018002068411f83a903360b7414282c70b46021c3c7878d0e4e00cc50b8a15124239a46a586270f7e235405d828f05be105c184950b2bb6074205dc1ab0341000611f83a903360b7414282c705c200a44ca8a150b6a0c9c2d483770c1a1cec08a808d141217942b289210002076464440a181060a12042c19b038a0a140428c1d00ae0a3a043c0871312194c117408794063374019c1db064d009e001819b038a02f4142801d004e02fc01980a10342021c18f81dd0eba099c38d871924ce32dc26180a7051e463c9e284e10ca60b7c10e83af0245021e001801d017a009c05f82dd033600cc05081a101620a740e28057051e09cc13382df050a0b1c05d8a09140628344dd89211cd210e466e818b010e077c0a983bb2215077e1428f750229054e0a986350d3606ba043c65b090615fc39688cb03aa07642348086835f226444f83fb06e9054e474837707de226438c871b0c6a036428f8fc481770b7c2e88285058e168c25294df1d62189c3298635042a039450b8a151376248421c872d061202ec231891681cb0fac30b837706ea1a6c0a940a18006071405e8285003a00a44958e23141224846448a7703aa0c7c02b828f1d9e09cc05040338e2e0042013c19b05ba071414285a30e721d3c3a88267063e18940138011053a007c019838501ca28245058a0313761d8c66e828118f216d479f8f6118921a7439681df035d03961c282670ba20a1416384a529be189c3a480630d1e24544b080e5142e28544e189d1050231e46648d9b0aaa119425b40e58b6a3cfc7b0869d01ca22b41fd828e804f04540e28027016200ce08a8751063e0b6c3a78267038a0a1416381a106ba0b8471180cf1412248421c8c8903aa0764225828f06da091410b85d10b4600cc215845d0745112e014892b07421cf476743a3a9da49e48454027850a0b1c01380b10341009e3c6878f0052009c50a80df0b6a3ddc46188ad0f7a0dd2043c5d10b4609cc0198087031d08560ea81dd063e09cc0c78219042a10ac38c807e8047008c1d1407d8046))))) (q (q (q (ReplayFast.packedGroup 6 0x2400c8069171e106c010c80500021c8c73c8b4313e6352c32b8353050627c466e89fb1366115c1378ced1ab627441c28c7305f62e640108b9b25fa1ecc059402193e633b43b487910a62410c2de4019972a01a440289f31a962d0c005841b0cae136a005c2f900522de2004c0030002002c1c2842f00424a9440289f313f227c46768d4b138a337402d82fd00122fa45a682f517963aac2a789e70b5e1c4411c8beb06ae28ac0b186f926060062004c00300424a9440289f119ba002c217838505b60004391808f001204ec01e80a916910026952880513e627ec4d989f100b630e466e8d4b0ed21e4c06082b5098e0c34004832b0af9030632b8353044a0ebc045c6930115023e001800b085e0084952880513e633b417e89fb136627c466e8d4b0002100c388813b0cae39e401e835305062d245e78bd1075e0ef4076941b00c61d4c0d288728043000c0108a17004f365c01340218016000c21780c1009e2fac11c8a5705ea2d345f480211ca60634034880513e627e44fd8d4b138a36b42a7818106ae1efc31a88f7035a03945b382df011e28ac2b08105920a08246cd40e5a06a2c4c63294ae8183174400087230c2220144f989f913e2271466e8c3901820e0c18382f70b6a1c4419d8f3f1ec21a74110830d05be16e40ac841710b6366c2cc89610ea612da060c9fb136627c466e89f9138a27cc6a58ced0c2217441c282db15fe195c6ad878504de0d4c22b8225075e0a0c349808b01fe02a45a98b3f16a23d84076808f02b20efc42d8d9b02ba25843a98ce70b7902a64f98d4b15fe195c1a982830c2227c466e89fb1366115c1378ced1ab6274463982fb02a602a43d98f61016728ac072812f071616644b482a50aa502a63088d5b0cae1e445b6853115ee023c2de80db1179022e0d384230a2a068a005c0030116002c9528805015202cc5a38307007a2d22059c2e101660ad425982f881532de4098803d16f5022e5a682f501662dfa005c00300021c8c027800b146e2d1c1838b5116822d4c7ea86570c2239e44f989f11b2e183c28e87891a96337434d908711863d82005c0a901660bdc19d82f90c2220144f989f113f6049466e8dad0b6a3ddc3098f6101161f1c45085070ea6240446e88b300160b2a054cb790a3604c41648a3f17062e147ea826f13e627e44f880a919da352c4e28cdd0d3604bc9e88f6112b6227c17d875305520c9420b404f8e220002005c22909a6013c17085d104520c84180911909ca3a4c1d881050016078a059c02913e6009e03488048007000c15d8003000207140138c1d03420c7c05f80b30459009e15d8229017e0b740cd82c7050a1c8c0138385018208fc388829d001a007caf78a17142a270c6a589d10c4e03b41ab812f05021a3c48689c91992366c25887668183009c1c280bf05ba0b1c14285a30ba20884147871105be0a74006801f021e285c50a8e690872352c4e8862701da0d5c097828104fe018c4868469199223ec0608334821f0b7c2da83eb1ec206bc1fd87c7025e2824505892108721d8c8428281021e09dc1dd8304825f189c076817881cb27cc4f88d4b19ba189c0724027817e0b7414281a100522854013823f018f57bc388829c804f06841428029142a3ddc05f85b5076a1dfc2d185d10e220a74006801f1ec2388c1d083ef07ee2824147811510b6248421c94ed08d6117447d4003800611140138001018e2a0c40289f119ba04ba063c00302b6000c60e80272372000406388050c3e2c043aa8b16818f27c466e8711030a106c4f88cdd13e6352c06381c907222e343a9815316a1072630d8b8c818f1c543898c69018e1b9a0c2c49f0c4a218454790c10be205463498e02804f000c2228003004e05440ad80010e222a0c40289f119f633743aa8b372bde2cb20a8c001000630748dc80b3893e1c54389861501b228940fb83c50755009e00180d3000611140018c1d004e02c617b80418eaa096a013c0012372009c26280012372009c0a880012372009c02080b1016614e44f88cdd13e6352c0a98001004e1c4c38a80d9039251aa0a9c62717fa2dac072c35701da039431a40418002100c38a86c50e2631a403f86db00823d1c2154151900a02ce30d8fb108d9009e24f862510c22a3c38a8421097e02cc30a400380062e840138a83100a27c466e8003000204be388812e82770bdc2948f3f067504be2518b9a804f000c1438001025e0e340008003050e04bc01380e382a60bda013c00100060a1c09793130002000c143812f004e0614071813b0e2207c409784a10e22573c16b81dd00ed04ee388832d275e27c466e8e030d2605446d8813f00d6192a071c3db03d5009e0018ba10002000c143812f004e2dd438881d1094212640f887152b9e042c16b807701c604ea0e8c711065a20144f88cdd02a21e146d8848b027e4bf41d7906082a31c5438981d10e6d04be24f86251e6a1b546d88151214e01dc57a823d2bfd000e000800316b20c1c5a6812f1692129c388919a825f000c5a894a5025e00020c7d4a50067127c31286d510c200cc21084bf2115000e000800305d20bdc0c78529150620144f88cdd1e7e1c4419d418f80060bdc000812f02a71d4c16540038002000c0a9818f03b6128424c871103e2077a0edc1db150620144f88003031e00040a9871126261dec1f782490e5e) (ReplayFast.packedGroup 6 0x33b44e88a2b20ba390c13f82e305ca14bc230858c8113022c116404f8016000c000804f1742300c38880251a3d013e00580030002013c5a18b510e220094437404f80160e140108089009e023c5cc841b171e290c5c884c11736165c4f385050f6611dc4f989f913e212cc6a589c519ba016c17182e50a9e0d5c0b186350326366a047c0891732022420d8089282200840448b8f011e489c584408f800618a400080210112013c5c7830313e2337470189f31a96153c61c89f9138a290c5ae8b9b25fa0b7c12e818106ae28ac2b081050c6902260058021000600043918711004a022452f82f717fa2cd45df808f179e165c4f385ff0a0a27cc4f88ced1a96274466e805b0b5e153c1ab85b30c6a1f4c44c8e53054a335c2698b1720ba320c14f408f8116335a044c0010006002c3888025013e002c00080030e22009402080010006002c38880250042023c19f84d3070a191439180b919da27440448755100a27c466e864502f6500c59690b3166e1a8434f8e53073616ec1c58c83054a0a7a047c00b000600040458711013e009613d80a9241218e46d8805c8017008400180010016300c5ac8b8b17422f1c0cd82e90ea62ed41da808b01663a2c604902f0685002e01080030002002c14282c7038a02fc0eb81a105c200a44ca89c1142a0aec0128267011e08fc2cb85fd09621754168804f053a003400f8d9b00fa10941518253130e1784561868e8013222c16d812d0011023e0eb85d1000207140d08025050a0ed417086d1014a0a3c08a80db06ba055c0068653011d02960148a1512560b841fa83a103163dec0c14025850a0ed404580b3047e0a742cb86bf0685002e010800b004a038c1c680a50161009600580210006009420d8b4316ea00a405c40258da200040128383060e0bdc17c85a702620b8405985230676540c2218987123a1d8c6af875504b618b43c2828104fe094c2ae852509b102ce44585930f2600242f581b10c7e0b640594025911600042c980b919da352c0128a37168e2d445a08b49015e14142ff85c713e2337402d85b30c261f4c13a851d05622d4c00481b10c7e1c22012c029004902e64f98148804b222c5bd8b790a0a0e6c4f88b5b19ba1c44a4880251ca609ec16d862d06da0fbc2b940b385621c22005c0b9071a0084005841b0172561401489f3016502e602780030c5218ec0e681670be218cc31c81cb22c2108a005c0030002022c1c680010006022c07180010006022c027863b0042002c01280b386d62012012c9f3005246e2005c0031116000416d800b0f0a36c431c81b30fd617e4012880480170b6c001888b224644c4160836b00a62014125824713e60db40ea8125001600a48b78e93160d022e445863b2936022c31c8db0811f18ec3248aeb0a2e4de42fb408b911618eca4d83510bd5008601082bb0006000415f93130042000c000808b057e023c5cc809f8eaa1d4c594408f8c620afc0a1836f100a27c466e8711011e36c409f81510c95023e318833303521c5438986930c7a03641bb839f04861ec48a6408b8042000c0478001057e0dbc4028b430116106a047c021000618c400082bf0c7604e431886230c760c3a010c00300020afc107809f011e068414281c5033602fc133823f005224ac100802102460a3a047c00100060afc04780e2813f18c411780a90165023e001820f00020afc04780b3071a0afc045809e8167222c318833301660e7c16980dd082636c405c871505321164229826d24121bfc37784a10a96143c03f40b9911602cc3188333073e0b4c06e8403111636c405c8591094204cca2a85cc8173482403b826101f102ce318858b0c7a3e943248db10a1a067a04fc805013e12143048ab48163022c402408f8006083c3188001057e0084388808f100a27cc05480b1171600a45ac40b193e233740459337168102a616d827b1116482405c8db1036606fc175408f857e0dba045c9f300525612012ce7529221b82010c2db04f618c415f836d003206cc1ca4019911606fc845845880131e4c012400380021c3c00080030012307400c81c503360aec0eb82dd050a195c18f80bf00d21c4414e800d003e2bfc4b18a091416280c72a89c30ec6337484082810b6a57bc79f82a50d3a0e2c10282df08f9006600c8ba10012056c00180090032001c60e80b10c2200845ba401980121114004815b001202c40018009183a001c3088805000239e409e80d313e6352c32b8353075e0a0c3088ced1ab627ec4d981250e46189c00c808b17fa2cd45488b1701b6104457d408b8e4602a44f98d4b0cae0d4c1d7861119da0214512905f0b7a022606d875516010026001800903360aec0eb82dd050a195c05f81c5000202241c28711053a003400f8aff12c628245058a030ec63374140827f0b6a3cfc15285030d261a741c588ad0846192416f896b027e14ac23e80770a3e142a044c2dd050a195c05f81c50002068419e82e1076a00a45048a0b02ae28543b180d51eee16d4388829d003e3d8423e83f70379002600180010e4600246018bc705d22fc453785a516b212b41f88fd5171627cc4f889fb174233b46a589d118e630e44d985ab06a60a0c1d782fb003230245488a2b128625a4482859901fe2dcc1048331196a062420080890f6a09542a940198ed21e44296808b0db900260048b950006)) (q (ReplayFast.packedGroup 6 0x47dc9af82db012e163c03a851f162e13c405b89cf17d24ac44f989f11b2e129c1fe8d4b19ba1ec4a6c80050b521fcc800879702ed019633083b906a5000e02b800300ca174405786d101822fec5c08b69177a034c05089f081a7544440240a187ea0b9c66e8c3901422aea060c14b015e1b4400180650ba21d340698805018227c2069cbbf0c322c5a060cb8316d60fd41738cdd18721134050c5b908e20282057c00300ca01a440289f119ba30e40578bf317f62f9c5c08a5b16d22ef41f585b505ce3b3c4bf8424815f052c032874d14be0302001c003172e3b74001c0af23ee4d7c2c380030cd1033e000820b11160d9c09687850062211c3fa40c7800218a421a94ad02cd02be02b91f713c601942c3935f05b601a4058961f100a27ec6d6827d13e6352c9af806501822f9c5de92a71cf2142421587850bee043405740c1900a27ec4d989f119ba27cc6a58ced13fa1d345c18be9177e536473c8657210e3ddc22b94df0d1e18d43928727115a18342db83750ffe241415382ab118102be4238746815314542bb40a591160004311867d086a0294845840b0d5a342c978841f0cf207a496240a58002082c1b386230cfa156c82d807503a6107c0e78a7e80db188c318806d0b9102860c589a8811f00040f781e523820f7a036c63b086a0d2a032d1f713c600049af8061812e0166332847a80af0bdc01ac74d052900a61788000804715a41f78962803b356c525401b96c600f45b0401581e21ada004c33305260e7a002c6a107f20fa2000c001000a04dc15d4005802a000400282310012113c34481c4802b00040028231028e00263878056800b08340008231069a006c00281c5022a0d6c18f82bb05b6222c00a800904f60e644458db10ae606cc845839708b5005600d8005002a02f433b801d038a000408a82bb11160d6c18f82db135618bc01186311139008e000834d111608c416d812d00c1001600d800104620d340118b5916a2051c09b82db111600d4004827b083200a40028f6107de1164229857303660ab4316920c800b00041a68231026e051c16d888b04f600a450a8753168a18b43c28db10ae600140d98371211500d62d08023803600041af8b17163e00041af89d5026e222c16d8231069a008c004827b083200a41f08a150ea63d8458583ef0ae618b2014c4030069008e000835f0385006e00a80010462008c0e2819b05ba08fc1d48115011a0aec00d80bf03360a1402c8d4b13a200a40d08711053a004400f825f05020ebca2d4059847e0b740cd8a15018d006e0e28001017e08c400e80bd0e9e02f42d182bb058e0a1400d81a103560a7400895ef142a352c16782f30739006e1708029076a15944d78a15064e0e4c476860d12aa282400d89bb124210e42cf889303b21cb418580d701bd008e0118b51294a00041a68231002a008c5a88b590e9a2d3c0a3813705b601b402c871100ca100c05040658002051c032806b01e90196000834d04620b6c036909520361c4c339864b273e15b48458ec480b32d245a69063060e28dc54180af0572105432b860f119222a48ca8e8e804700545418001026e0d7c0478b0f16262c7c58b80a90d2e00041a6823113aa0b6c036835f145e0c0438884192bde285c50a89211152352c1f0862706ae03b43df86f911aa008c02c8597082901663ff85a3093e18540ea950b06161c4c1d780d924d1008e7ee81950bbd00560118015057607140008231069a222c08a835b063e0b6c0968065041e007200ac023000208c409b8147014a2d4400a805929490296000834d004604dc4458231028e0b6c096808f00cb09ec02c805309ea0b5453f839f00ee162c31c8fa480b3164c314862d016204a439a84f68047008c0cd80bf00ca00041a68231038a04541ad831f05760b6c16e8285044212bc05281d70cae01640ea8245049a085c029842b01625132052c285005228547bb85b5076a0b8408a85d10b461c44218829d0022014c7b0825f08de0fbc1fb8a0903aa53b4450892108720c2c22e80cf11f1019601180bf003a02f40e28001022a0aec1ad831f046219d4019c0b10c4a17bc2c3842a804700041a68231014a051c09b82db00da008c5a8803300ca014c0ff84f5085617bc2f8810d25dd01960008231026e051c11080b118d20192036c21301f9019603684368067000409b8147031e08c2011c001046204dc052814704420d7c58f8b13162e00cc034841500020d7c180865700ca28bc0a382db046212bc1f08997142a282450587530b6a184c7bb8e550ec62c2c45088ad004642044b58693016217dc1f6810d01822c643c988471eaa1cdc38e81e7021503063d9847d0aa6096444b40b1897612fc84594ec806700041af8147026e08c401980a98ea62c2a011c029142a26bc7c7817f004502962d0808f80020d7c26e406d826e08c4886803713aa2d02000c20d0001013e6d88f9500ed00967078352800706c444585930d6218a4385400180021c3c001402184323eda006c4070ccd002e4458639078e06fc0e04003809e0aec010804f017e066c0e2800b00060004388801f004a0c7c11681d7063e022411f85970e220a7400682850e46134c2c9811500a2023c49589951382029414780a909f612a403640a9893a124c904947b010a04fc9fa80d880db100c19f806c814b0b7c233408f8b2e) (ReplayFast.packedGroup 6 0x6e0008da1012e143424d85830cca152a002c20d000202bc03380030e1e02cc01880c5100a27cc5cd8d4b26a200040338003015e031400d83d1000902ce38b8002815f000c056801a800b2e842458161100a27cc676808b13e233744e88b75076e2e445c780050b2e1f4c3dc8257050102b6318871b00e9027e000821b06d2065a033c0030e1e0004001801b11160094062880513e6352c38b83d1006214242458653075e009c028802d00b73bfc7a18f2909020b4c16c8077073e151c61b402d911602b2013c00113560af4a694025800200b404a862c80370834012801b00061c5c3879545004e2822012c01b004a016c5d08a83100a27c466e833907fd016e00080030e1e009400d8647195609cc1bf40258002009400d80030e2e031440289f31a961c3caa240258036000c269870f24ce2a0c40289f313e227ec6a58cdd1b5a26cc012827d0e2e4d44018825f173605845ba83b717422e5419c84f90cb616a43db89b88037000c03380c100d220144f889fb19ba30e402d8dad04fa035404f80a70e1e20144f980b300362dcc745880c803702bc00d8b6681ab019c00180c100d21c5c387880513e6352c00185090b62146c191942681830004062880513e6352c38780b980021c5c03c82b906ce1c6c018825f075e02d402882c514da160205ac0b5000101e600083670e3606643878a6d1c9618ac2c0406780061c3c033806f150620144f989f113f6352c4e88cdd1872016c6d6827d013e029c059807901f60b9c0578c5b0a422fc45fd83f3210e125c28480311812196c12f851d07121a3c14083630ab222b203cc0030e1e019c0378a83100a27ec6d6827d13e2337461c805b013e029c4d989f31a96134c5b98b6716d203a4a6c807929be421c2d489b90f6e1c5c31b40b3950620144f88c3919ba27cc6a58bd717962f345b18c8b29b23ddca6f908707ea16e434784711159029e58f8b13160a32e4587409f97162c1c9df8b5b16f60ddc70c8f490f6212a436b85da80df000438787170c4a191c053816d0062172c2a28a0908f24c2c4dd8d9703aa1cb42e1406780021c3c9338a8300820ebc1eb848b0b1e1e1401887c108910106000836702c900960019267150620144fd8dad04fa27c466e89f31a961c3c58f8b07162a2c4c587800529b2537c8438717094e18d444c8b188007083400180410835000e0208ba10082009473d8067000605f44f88041100a2e3c30c8b0880071c44001402580822e643aa806f00ce01040018b2700021c440f98d912b2a14cc39b833f075e03ac01286530a6d01be037804100061d4c5c68629060501be0208ba10082019c0018b99013e02cc3aa8b27008239ec5cc8287000601a440289f313e2352c66e853b1bce3d843c280010f621c444948b6d29221fbc389929b00dd02ce0208b9900ce000c3888755164e01b600081f31b225654299873709a205c407582af0a6d019e0018067057e4c4c000804100ce000c15f806d06de20144f88cdd01ae3a843888e7b1732379c7b095af29222db40578b1880cf01045d0804100062e640338e7b0166036c5418711100a27c466e916c81670104a7740678002000c750804100ce027e541880513e233747fd84f880cf000c06d809e8083000c033800105ee228c02040678002019c60180031146347a050c9290001022e17e8a4a80cf000400188a30116030406b84d300ce1b4444582bf0166164c05c8d4b00aa0cfc40289f113f6337461c80a11b5a03544f3827d00ca16bc071860b280636c43aa86391f4a1a4c226405580e60152033c0010006228c06b8a83100a27c466e8c3901ca037403c80670eaa1cf47678b2281cb0004451804700f2019c38887552805038e7298c29118614745b640738002222c1b38073036618e482d81bf2115015600088a300a21c44105888b1b622ae42f581b50c66127416980550a9615ac3ee40df8a9613542e640dd85720144378800106ce0f5c55c8713156d022e00080c100061c8c45180d70116034c06d8069100a27cc4f889fb19da352c66e8c391b5a26cc06a827d00ca0374388815b1eee39e432b835308ae037c0c08531023a2c6408c85bc81bf0edc31a87910c02226472940dd9fa658643aa8b6a81b70004742886081a7000445180d281af027c67d40d5977e041cab3406d8c4618ec0368631211a17242f7843d0999034e00083670e2a13f2023c04700010306001803d80022e0c3aa88a31649000e0018b971dba000e02b8003007a03045fd8b81179a2da40578b148183052c01e80030e9a2e0c5b58bcf162e02be4e78c3b26d102860508b6280eb0004317857a80cf4ac4226403d8002000c1b3807517e62fec5c08bcd14b6019c5de8505007a17fc2cb89f313e22f9c6a58cdd00ca184c19b8275076e1474158825f17ea082c3c280cf05a602bc82d8077211618f47d240af91160ac4288922d108e02b631f82b680cf00041b38f5300ea019c8fb935f0c5e17ca033c02914b6000c5e68b8117f62fcc5f38a832552129c40287b10f761ef495e89f11b2e382466e83fd0c1e0014329865b192209d403b851100ce192203ac00106ce000c1e9874d14be300c5e78075177e14144f3803d0bfe165c4f989f117d2352c66e80ad29b201944618337064e0dd43dc869317fa222c10583c10e123e940d8842680eb00041b38f53179e))) (q (q (ReplayFast.packedGroup 6 0x2d4620865726363c8454180310a1228245018a0d1caa22a466e89b301160ca40538359015e155c5b14071800201b404a80970002163c24d866501bd008601180031e8a000400e8003069a1c3c16d807111160f4402984eb004209343fb87f914fe1f0477f848109c6364a038c003003a0d34036809100a6346c010804503fe01c41cf81090d5501c626482fe808b000404a82db0e1e025c3a2800101361c643f9809300e2150402285cc81371f2c2c287f28123008c00e82730006130c1a680a501360424048409b80020b6c04d91ef238e0c6c99382350d9902960528378816b0c341ac8300814b130c315864101233bfc662406d9e4a0002011c01d0006008c03688690002027c9278d9f202606748d586bc80db008c00e800310d238040004023803a1c3c00e8003069a008c01b8079043e01441be804380021c5c02d809b081a160482d8043091e12f44f04037800202940cc814d0d5a1c3c38d80c080470074001802300f2343400e870f003a008c03c80db00da00740118079000600dc06982b900a20df4000807901720b145048581115203c43ad95e3165501e6000821b05b6368447387cd016a47bc77e84ca80db007405180358002086c6d091ef1335008e00e870f003a06641be8003003a01e4000834d24ce266c2b8401d8006007402f801d00da000401a801d00060d340118b990e9a1d4c5c68593172e364438881f32b2a134445b930502e201dc1a2821705ae084480987dc806b007401a806d90d2000a01ac01d0046278c388806c8047000427f801d8002000c00e82f706020d8412d88a30069006600080970cf217cc05282db111604b400c86ef004644341cf850d087e4b1c06a40238222137c8d4939f012210fa00ec02300063d1401180d70046007402a91f681a72ccc1b08b1480770004318862f00ea17142e4849b2591008e00080230075033e00083d729c2534c21682c30839012e000862f0c5a074c04b40238002007401188a32c3d008e0008003069a228c16d80cf01d24d7c44589ab0c5a1ec402586530045012e00089ab0f6218b444580730a7a012c4ce908b0c7a0372025c3af1eb6280c66e804b06ed01ce03980d281d30004001834d114602cc9af40e38c76222c3118631038e526c6858dd90b890376000807305b60064069850d087e03ac8b080d5a24a10cc69540d3aa0e0002019c00111160f04149401d803a034c000803b003b00cc00e80d5008e037406b40d5a3ee00ce00088a30e420004451961f0002228c9af8001003a228c001834d01aa0ae4071811f00661a5c07c8a091406283472a88a919ba26cc74789cb0cae13a2019c2db0f2e00cc38e80ec81c7000400e88a300060d3406a81fb05720b6c54183d701d203e45018a0d19ba26cc07a81cb07ce13dc2bc85892116038c22840f581aa0b6c07a86530a560abc0b4829708461a4c11240f98062142457f891f254d03d600080170c92137c34984e681d303a428b851501db00042c3849502be1602074c00107ae03a4339912481d305ac00040e3834a1b8c37286972749035600080970cca02cc1248495113502ce00080970cca0b6c24d85cd01aa0c5412282130166024a06ac001012e199424d85cd075a02ce2878672803b02cc00e80d39e8a000a059c001003a00ee00188a3007500f65b38359162500ee26e83590075007600e80d323ed00de598836116250076000803d1146000c01b801d26bd02a600087810b0100ce2c487c50fe5007600080b109a6228c2c3834d006610ac2fb810d073e15342c4806101661ec42b7801d14060994284401d8e4233740548a091caa587c00e800118ea26fc66e85d11eee394c1f783f711da2a2c2ad88a112d611740fe895f096e1d045fe8bbf0aa60e3c12c8919084902ce000806105b61fcc2bb84810a7a144c2a894f3273d02be3ff82ef05da267c7d685b7024e11fc0ba8542815300c4843850904be169432b93eb0cb60edc7bb8a4b015d01863e280a8807b000c01e8f4500d20cb4024c061000100f6001834d065a000403480591ea60f5c9628077051a21ec3159278806f00f40fd4003841a000a002c4c30c821a02001c0d5000a106c00280030037110414a4003800a006c098800305f200dc1e882b509660b9c1868651025500de17c82e900d220144f989f113f626cc01b830d0646012201bccdd05ea0a541748383064200dc15a8529076616bc1a7403780020d9c0cc80371b6a16fa00dc005052a006c22040af8c6a230c0594037806e10ac057401b8002000c00d809501c50396445802481c7001406dc2950eb6096a051c00106ce15c200dc0050262000c00d862d0145006e174801b061a14fc65786931d8614a200dc00106ce006c2b840d58e1e000a002c0030e1e083400240c194da02be0008367068e34ac2fb840d054100160578005088d02be00280af06f902ce44c8374815f000416d800306e602bc0598031000a17d41b58805091627cc1d78d4b0a1203049538759289d030644594d3133a014c0d8842d029d02be057800506f902be00280c106de383c059803104be0ebc05740c1800200140608a091b2e20141be82db00a602bc1968a810c624282060c0b30062001412f83af06fa02be000800500a6000c1b9809502de346c30e81fd11160cb440289f118723c7400284ed1d9e1232033c7790001) (ReplayFast.packedGroup 6 0x92009c023001e0df4003800301b603940208f4500de009432980130e36001a009c003003605642e6812f09220362007c0070e1e083401f8447004600c401f8007001e031404f805f004a122c32983af000e027c001871b079e004a01fc00f014a008c00180db02121acc076402b800e000c04e80238e2e001a007c00f000e000c04b80010056017c0118025150602b41b74023801e000c0038097005600c40008653088e003c02f8007000602b41438a8309160ebc00981451dfe006c2e480ed01e21734277823b0fed006e0a9800680273f3c1d38d8d0c95003e0a18007841a004c001800705ee1d5412d810b0835001e011800f0036001c06b88690026000c01f87110102013c02680cb067e20144f98ced00ad013e00181110c66013a040c003000e004c0ad80691faa27cc6768d4b06a60ebc02bc71300ae000c06680eb0b7a026423c8146807f000c00380d70026194c32b815b001200fc02780f101561b0c04c404f8b260144001811101d2013c3d18a51015e1c4c94686ed00fd00fe00180eb00b2034c027400f8026029c00d8003010200fc0078715011e18cc088811d2242051a047c0a70006023c07880eb00b1023e001871102221e8c050871301b214da007c0130036020401f80030e22029c0118593009e03c40a380eb1f9e0e9c29b84f305621f74007404f800603a406f804e8103000c098871301d6046201fc01b00d2004c0538023275e27cc6768d4b171e00fc1a983af01e203240a3403f8046006c94f40238036004c011800301b600340058db100ce1c4c02e80d900b1002e0d9800a8047004c00d80230006042c00380fd02b601a4402865713e633b4389800301b600fc02bc0ab01e2036405a9448807f000c06d80eb007e0264084403f8006033406085bd08f21852011c7110025008624f80ba8037004c04080028027278c9af91f70006004c1ee8020802747dc16d800301b6015c9af801b0062008c009888b1e5205843d883ef082615d42b7961f04ca258a011c00301b6043c2018161020e222c0db81912069004e02b801310b247dc01180690a123534077401b80ae004c42c91f700060e14047802300d2006c08f813f01de27cc6768d4b137a0d4c1488531007d006e00e80028027278c8fb812500064d7c052810d0276055c05b80210122163c0ac80930a4e2a0c00980ef13e2337406d94491326041c070961f07de006a08cc16b01be36c4388814a81fb0d3408c800301b6042c0768f45021e447c9cf816281c31994287864881971c543898c6901b2032c0708db102961db407e81728297052c0508c7d0a6d039e0538171155236c4073811c827f000c06d885f029d020604080bb827e02ec2e64009801203a40b6409d81b6029403687190212036404c408f9116023c06d80a5013905b60d382690011059e1f783b2827b036c318805902ae058406c828908250496001812502ae059c0ac409b801a016a02ccfcf0482192a015c09b020a04f433281108003000c015871b24ce32dc02c871902220002082c71b02a61c6406c84ce812f000c04b81048057054c38d871901b200aa0a1c00301b6029409e406f950601bc1964105822e069c08883ab1bc205b2042c0db010a37840a1409d820a0b6c22a81b31c120272047c40504d60542009c003014a043406180db080649a426f80130466114c22889930e02023a0bac993020d025e0018097024a045c0d38111012201dc1d380e700d606e205dc66500d6047405a8076805704bc05d8562800300ac000404d809a00020b8c783000105be1e0800082db0c5c000416b9b2200020b4c3ad000103be077800082cf34cc00041659f7a00020b1c18700010206040800082c32674000415f89d600020aec57b000105660fc8000805300a43074157954a00020a9c6470001054688e8000829f449400040ab815600020a5c867000100fe014803e8293228c00040c3818600020a3c8d30001050e9618000827f3a1400040e181c20002049c093000104f60b28000818b03140004095812a000209dcacb000104e62a88000826f29b400041338b820002098d595000104be2ca800082535474000412780520efa092d4c90001048ea698000823b4c7c00041199d660002088d1050001043e8938000821b3d4c000410b9bd20002084cd830001041e4668000820b269c000410386ce0002073c0e7000103fe615800081fb0c4400040f980520d9207ac02903c103c618e800081db0c6400040e98796000206fc3cd0001036e1e1800081ab0f5400040d3862a0002060c313000102d60fa8000815f07b400040a783e60002052c3730001026e1b4800080130ac400081a70011025e00094c9034e0ac4004c0170012144445f408b8c761922012c8051a9a1422011d2a70e9a1402010c00105b60f0c698840910ea4d4a00ec0010786040a001c20d0005006e34983268007000c011805f0046000c7a280010042008c00e82db0036222c012805309d61fdc3fc8eff019e02542a481b1046e43a2012c0011116009c31689ab004a0f5c2a4803d805a3bfa00dc01d0e1e000c1a6806d0042008c045801b263600f412480971882195c04d87170a11026e0018f211412280c4548cdd06521d64053835916bd025e00080910cca226a048c0970001022e00e870f0042000c1a684d300e21c5c0018023007a)) (q (ReplayFast.packedGroup 6 0x1408a80090016075c16e8657041a0a3c0cd84c30e2e0a7400885091412280c7348cdd001e0c7c38c83550026068406d80230e361ec406c821d0e95004e0058009157600547e9400f8006000410680050336002c0eb82dd0cae002438b85091406337414783eb053a01a450689b308ae06bc4e384d30e7208a43b24005800200240818005006e01e410f831f00a2010c1e44005800202f400480f30006000400581d705ba195c00480b91412283408a80691366001411f83a92305001608180090e36002c0cc814d000a47bc3158137248d002e004870f041a002c00487170e3604140a987190cca01ac06c812f00ed002e00082bb0002003c00580bd010e0022007c00100160aec00482db006a025444591970ff21644067400b80020aec000800b063e0b740d0819b022a003c14783550026434411f40138002045418f828f06aa06841fa837b017a002438b84730002000c14786251956057422f86531a961422007c00b01460022005c00105760024052806d00e2014c0228d1a8013083400082bb0002004c00e801b0012066c05f800f002e0a74008800101b6008c16e800100320a3c06d81d7047e0454006833f01f6002c0808db100ce1a4c389805d00fd003e0008009001e066a00ec0010036002405f80e7063e0084116401b80020aec0008003002608fc00e81d70b2e02fc00b829d0336007c00881a100360b74012828f06f643b2012c0010012052418f80bf00aa08b200ec0010336005c00f800902920c7c0d080bf008e0a3c1bd83f5040e157c00084b48027000415d8001002600240a4831f033602fc01580db003a0a74008801f004a008e000800303ae195c57f802312c500ae00080130012052418f819b017e068400b829d0022007c00d802581120b7200dc001000e000c0eb865715fe258c5058a030ec6337414085b504b20e3c47689190971005e38880088027000407182dd022a00040018009008e066c05f80130e220a74008801f002e258c4c483ef141605443b1801a802f000c00383850ca6197432d8017142a352c4e8825f050209e4093401785363cfa009c0010012052418f828f06aa02fc103819b03420dec1fa855f001f1c4400f400980020aec00080bf017a003c00980170d0e000400480db111602f405f80a505b6048c0b092310366104c120874f04ce18b46ba807b0c9218cc09c40198012036c44581030d81005e00080bf017a1a1c000819b0342005c14783f506f6004c0eb80bd0452006414e8011003e009411f83410b2e274c50b838100fa16b413f89b704a6096412b869f0bc223f44b580f5226e1cb2012c001002e003c05f80bd0cea18ec44589ab293618cc06740198002029400b837b051e004c0eb800f111602fc0b78019047e165c08a833f005a03ec4238155135612c41334019911602940b7863b011600cc3258517144d005e0008013001e02fc05e8687000202f400c874f04ce18b401280730a7a00ac88684df002d00ae445810305b604b412080dd073d0096316810302660ac200cc001017a031c33a40138002003c44580bd017e004c09e86868027000400780e3047e0454318888b033602fc0d08013051e0dec00c829d004a349450b8e690bf6119c133804b063d009600080bd0d26437433b40198002003c31880bf017a1c7c03a86748027000405e8103003200ec6d9400f800e000400180bd033602fc16e800f0026075c32b8025142a26946a5823f003a1422012c00101b600940d3801d01fe059c11f40258002000c05f829d0022007c2848f610047282c1f78763074a006e12782808027000405e80bf0d0e00040078013051e168c06d80bf017a066c05280c3012203b40ea811702d20a74008801f0072059407081070d260fbc2098327037615343158a17047e26ec2fd82228027036c201926902ea0212007c001017e066c0d0800f051e0dec009801b0002103a00dc0010006001c16e81d70cae02f4269811500d2008c50b8a151436395473484391a9626cc0328aff29be536400d80630e4a24144be85bd041214d42a140238002000c32b83f5017a3ddc2da83750f7a1cf442d889f12fa006c5048a0d1caa39a44d98ecf2312046c09085bd090e150a00dc001000602f4a6f80010006001c05e806529b218d2009c001017a02fc3438003000e0004007837b051e068416e80bd033602fc1148013047e02341d48cb90aca0acc50b8a150b3e39a46a594df29b2421c31a8749111e24d41048ecf231203ec07c4013800202fc05e80490ce9003e00080bf017a1a1c000800f034202f405f86750002001c00182dd03ae195c05f80bd033601a408a8013047e0ea42cb89a5005210e41f48135070e173a009c0010006134c08182dd017e02f40cd85d10162161c21580a90a9a1624030829d0022007c2848ea712c6282434e83ef07ee270c5458df710b611740fe89610281003e00080bd017e1a1c00080bd0cea040c059400780020b1a001c2850003000c000841a8007001c3878001005604aa000c0070e1e0834007800708ea008c0188001018a0b3400988691cf2122c0128519075e194c003871b000e000c1e780588027003c00082cd000e008c018847506fa014400180131e8a39e404d85188027000c00381031b6e1c6c09b40018046001c0018105000e008c000800f002621a432986311506) (q (ReplayFast.packedGroup 3 0x415d8001017a000c003800504ce014c353888b0016002405282db02be04a43fb82b10079001600081150016075c003823f0b2e000c002828f041a066c0048717001e0c7c028835500b600340d0837b07ea0342007c00300121c5c003800b004e26ac31680d51dfe37bc01640078002000c00483d104ce03dc00483d100a618ec44580a505b6057c09487f90fee0ac477f81b1005d000e000800704ce02f435380030002001c029800b02260b74106819b017a075c00480a505b6020c1268aff03aa307a003c0010006001c00581d705ba195c1068005051e066c08a8069001e08fc1d48203115200a2007c0030002) (ReplayFast.packedGroup 0 0x90e1e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458062 : (runProg 6 (evenMask 217) (s2458062,get4 s2458062 0) p2458062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h45 h52 h58 h59 h64 h76 h113 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458062 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z902,Z3868,Z902,Z902⟩,⟨(R Z1558 u32 32),Z4156,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2227⟩,⟨⟨(R u7 Z293 7),(R u120 Z3305 120),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1076 6),Z3947,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1704,Z2371⟩,⟨⟨Z495,Z3495,Z495,Z495⟩,⟨Z1283,(R Z4015 u76 76),Z1283,Z1283⟩,(R Z1851 u116 116),Z2480⟩,⟨⟨(R u7 Z695 7),Z3701,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1426 u76 76),Z4083,(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R Z2034 u56 56),(R u113 Z2745 113)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3158,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z3896,Z942,Z942⟩,Z1579,Z2243⟩,⟨⟨Z315,Z3328,Z315,Z315⟩,⟨(R u7 Z1120 7),Z3963,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1736,Z2401⟩,⟨⟨Z533,Z3566,Z533,Z533⟩,⟨Z1322,Z4032,Z1322,Z1322⟩,(R u6 Z1909 6),(R u113 Z2537 113)⟩,⟨⟨(R u71 Z732 71),Z3743,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1468,(R Z4101 u32 32),Z1468,Z1468⟩,(R Z2086 u45 45),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z994,Z3912,Z994,Z994⟩,Z1624,Z2304⟩,⟨⟨(R u1 Z383 1),Z3380,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1155 71),Z3981,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1778,Z2425⟩,⟨⟨Z618,Z3602,Z618,Z618⟩,⟨Z1365,Z4049,Z1365,Z1365⟩,(R u70 Z1946 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u1 Z798 1),Z3786,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1505 u32 32),Z4118,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2156,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R Z3260 u123 123) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1032,Z3928,Z1032,Z1032⟩,(R u1 Z1647 1),Z2348⟩,⟨⟨Z453,Z3433,Z453,Z453⟩,⟨(R u57 Z1223 57),(R Z3997 u45 45),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1821,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z653 6),Z3651,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4066,Z1395,Z1395⟩,Z1979,(R (R u52 Z2668 52) u56 56)⟩,⟨⟨Z866,Z3830,Z866,Z866⟩,⟨Z1526,(R Z4137 u45 45),Z1526,Z1526⟩,(R Z2193 u59 59),(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z3099 u116 116) u122 122) u123 123),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z913,Z3876,Z913,Z913⟩,⟨Z1564,Z4161,Z1564,Z1564⟩,Z2231⟩,⟨⟨(R u7 Z297 7),Z3309,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1091 70),Z3951,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1715,Z2377⟩,⟨⟨Z513,Z3510,Z513,Z513⟩,⟨(R Z1293 u58 58),(R (R Z4019 u32 32) u76 76),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1864,Z2485⟩,⟨⟨(R u7 Z703 7),Z3708,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1430,Z4088,Z1430,Z1430⟩,(R u120 Z2043 120),Z2761⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3180 u58 58) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z3900,Z951,Z951⟩,Z1584,Z2254⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3337,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1127 7),Z3967,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,Z2411⟩,⟨⟨Z549,Z3572,Z549,Z549⟩,⟨Z1333,Z4036,Z1333,Z1333⟩,(R u6 Z1918 6),(R u52 Z2557 52)⟩,⟨⟨Z752,Z3754,Z752,Z752⟩,⟨(R Z1478 u125 125),Z4105,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2121,(R u120 Z2794 120)⟩⟩,⟨⟨⟨Z141,Z3231,Z141,Z141⟩,⟨(R Z1001 u116 116),Z3916,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1628,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u65 Z405 65),Z3386,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R Z1187 u32 32) u56 56),Z3985,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1789,Z2431⟩,⟨⟨(R Z627 u69 69),Z3610,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1373 u123 123),Z4053,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1951 70),Z2639⟩,⟨⟨(R u65 Z821 65),Z3794,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1511,(R Z4123 u45 45),Z1511,Z1511⟩,(R (R Z2166 u105 105) u122 122),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z3292 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1041,Z3934,Z1041,Z1041⟩,(R u1 Z1658 1),Z2357⟩,⟨⟨(R Z468 u76 76),Z3441,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u57 Z1231 57),Z4001,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1830,Z2464⟩,⟨⟨(R u70 Z668 70),Z3661,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1403,Z4070,Z1403,Z1403⟩,(R u71 Z1994 71),Z2700⟩,⟨⟨Z876,Z3839,Z876,Z876⟩,⟨Z1531,Z4141,Z1531,Z1531⟩,Z2203,(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3103 u116 116) u123 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z3880,Z925,Z925⟩,Z1569,Z2235⟩,⟨⟨(R u71 Z303 71),Z3318,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),Z3955,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1721,Z2381⟩,⟨⟨(R Z522 u76 76),Z3521,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1307,(R (R Z4023 u45 45) u76 76),Z1307,Z1307⟩,Z1886,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨(R u71 Z717 71),Z3715,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1440,(R Z4092 u32 32),Z1440,Z1440⟩,(R u120 Z2051 120),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3198,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z972,(R Z3904 u76 76),Z972,Z972⟩,Z1615,Z2261⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3352,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1139 71),Z3973,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1754,Z2415⟩,⟨⟨Z553,Z3579,Z553,Z553⟩,⟨(R Z1344 u59 59),Z4040,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1924 6),(R u113 Z2574 113)⟩,⟨⟨Z775,Z3760,Z775,Z775⟩,⟨Z1486,Z4110,Z1486,Z1486⟩,Z2130,Z2806⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z3236 u59 59) u64 64),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1008,Z3920,Z1008,Z1008⟩,Z1634,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z425,Z3413,Z425,Z425⟩,⟨(R u120 Z1196 120),(R Z3989 u32 32),(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1798,Z2435⟩,⟨⟨(R u6 Z638 6),Z3629,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1378,Z4057,Z1378,Z1378⟩,(R u7 Z1967 7),(R u52 Z2651 52)⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z3803,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,⟨Z1516,Z4127,Z1516,Z1516⟩,Z2170,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3297,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1053 u69 69),Z3938,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u113 (R u65 Z1676 65) 113),Z2361⟩,⟨⟨Z474,Z3469,Z474,Z474⟩,⟨Z1269,Z4005,Z1269,Z1269⟩,Z1838,Z2469⟩,⟨⟨(R u70 Z676 70),Z3675,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1410,Z4075,Z1410,Z1410⟩,(R u71 Z2002 71),(R Z2722 u49 49)⟩,⟨⟨Z884,Z3858,Z884,Z884⟩,⟨Z1545,Z4146,Z1545,Z1545⟩,(R (R Z2219 u105 105) u123 123),(R u120 (R Z2907 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3112 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z3884,Z931,Z931⟩,Z1573,Z2239⟩,⟨⟨(R u71 Z311 71),Z3323,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z3959,Z1105,Z1105⟩,Z1727,Z2389⟩,⟨⟨Z528,Z3545,Z528,Z528⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4027 u76 76),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1900 u69 69),(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R u71 Z726 71),Z3721,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1454,(R Z4096 u32 32),Z1454,Z1454⟩,(R u57 Z2072 57),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3205 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z985,Z3908,Z985,Z985⟩,Z1619,(R Z2272 u76 76)⟩,⟨⟨(R u1 Z376 1),Z3373,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1148 71),Z3977,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1769,Z2420⟩,⟨⟨Z610,Z3591,Z610,Z610⟩,⟨(R Z1348 u59 59),Z4045,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1938 70),Z2594⟩,⟨⟨(R Z790 u76 76),Z3776,(R Z790 u76 76),(R Z790 u76 76)⟩,⟨Z1491,(R Z4114 u45 45),Z1491,Z1491⟩,(R Z2140 u58 58),Z2821⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3247,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1022,Z3924,Z1022,Z1022⟩,Z1638,Z2342⟩,⟨⟨Z434,Z3424,Z434,Z434⟩,⟨(R u120 Z1204 120),Z3993,(R u120 Z1204 120),(R u120 Z1204 120)⟩,Z1803,Z2444⟩,⟨⟨(R u6 Z647 6),Z3641,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1385,Z4062,Z1385,Z1385⟩,(R u7 Z1974 7),(R u52 Z2661 52)⟩,⟨⟨Z854,Z3817,Z854,Z854⟩,⟨Z1520,(R Z4132 u45 45),Z1520,Z1520⟩,Z2183,Z2849⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z3301 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1065 6),(R Z3943 u76 76),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,Z2366⟩,⟨⟨Z481,Z3479,Z481,Z481⟩,⟨Z1274,Z4011,Z1274,Z1274⟩,Z1847,Z2474⟩,⟨⟨Z686,Z3690,Z686,Z686⟩,⟨Z1419,Z4079,Z1419,Z1419⟩,Z2011,(R u113 Z2733 113)⟩,⟨⟨Z894,Z3862,Z894,Z894⟩,⟨Z1550,Z4151,Z1550,Z1550⟩,Z2223,(R u120 (R Z2911 u116 116) 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3052,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z903,Z3873,Z903,Z903⟩,⟨Z1561,Z4157,Z1561,Z1561⟩,Z2228⟩,⟨⟨(R u7 Z294 7),Z3306,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1077 6),Z3948,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1705,Z2372⟩,⟨⟨Z496,Z3500,Z496,Z496⟩,⟨Z1286,(R Z4016 u76 76),Z1286,Z1286⟩,Z1852,Z2482⟩,⟨⟨(R u7 Z697 7),Z3703,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1427 u76 76),Z4084,(R Z1427 u76 76),(R Z1427 u76 76)⟩,Z2038,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3168,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z3897,Z945,Z945⟩,Z1581,Z2250⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3331,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1122 7),Z3964,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1741,(R Z2404 u45 45)⟩,⟨⟨Z534,Z3568,Z534,Z534⟩,⟨Z1325,Z4033,Z1325,Z1325⟩,(R u6 Z1912 6),Z2541⟩,⟨⟨Z735,Z3746,Z735,Z735⟩,⟨(R Z1475 u89 89),Z4102,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2117,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3210 u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z998,(R Z3913 u32 32),Z998,Z998⟩,Z1625,Z2306⟩,⟨⟨(R u1 Z386 1),Z3382,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1156 71),Z3982,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1780,Z2427⟩,⟨⟨Z619,Z3606,Z619,Z619⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4050 u32 32),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1947 70),(R u113 Z2632 113)⟩,⟨⟨(R u1 Z804 1),Z3787,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1508,Z4120,Z1508,Z1508⟩,Z2161,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3262 u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1034,Z3929,Z1034,Z1034⟩,(R u1 Z1649 1),(R Z2351 u45 45)⟩,⟨⟨Z454,Z3434,Z454,Z454⟩,⟨(R u57 Z1225 57),(R Z3998 u45 45),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1826,(R Z2460 u64 64)⟩,⟨⟨(R u70 Z661 70),Z3653,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1400 u32 32),Z4067,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u71 Z1988 71),(R (R u52 Z2670 52) u56 56)⟩,⟨⟨Z868,Z3833,Z868,Z868⟩,⟨Z1528,(R Z4138 u45 45),Z1528,Z1528⟩,(R Z2194 u59 59),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3100 u116 116) u122 122) u123 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z3877,Z916,Z916⟩,⟨Z1565,Z4165,Z1565,Z1565⟩,Z2232⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u120 Z3310 120),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z3952,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1716,Z2378⟩,⟨⟨Z516,Z3512,Z516,Z516⟩,⟨(R Z1294 u58 58),(R Z4020 u76 76),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R (R Z1874 u5 5) u45 45),Z2486⟩,⟨⟨(R u7 Z704 7),Z3710,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1431,Z4089,Z1431,Z1431⟩,(R u120 Z2045 120),Z2762⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z3181 u58 58) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u52 Z955 52),Z3901,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1585,Z2255⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3339,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1129 7),Z3968,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1747,Z2412⟩,⟨⟨Z550,Z3574,Z550,Z550⟩,⟨Z1334,Z4037,Z1334,Z1334⟩,(R u6 Z1920 6),Z2560⟩,⟨⟨(R Z760 u32 32),Z3756,(R Z760 u32 32),(R Z760 u32 32)⟩,⟨(R (R Z1479 u89 89) u125 125),Z4106,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2122,Z2796⟩⟩,⟨⟨⟨Z161,(R (R Z3232 u59 59) u64 64),Z161,Z161⟩,⟨(R Z1002 u116 116),Z3917,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1629,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3388,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1191,Z3986,Z1191,Z1191⟩,Z1794,Z2432⟩,⟨⟨(R Z628 u69 69),Z3613,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4054 u45 45),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z1952,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u65 Z824 65),Z3795,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1512,Z4124,Z1512,Z1512⟩,(R (R Z2167 u105 105) u122 122),(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3294,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1045,Z3935,Z1045,Z1045⟩,(R Z1661 u49 49),Z2358⟩,⟨⟨(R Z469 u76 76),Z3443,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u57 Z1232 57),Z4002,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1832,Z2466⟩,⟨⟨(R u70 Z670 70),Z3663,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1405,Z4071,Z1405,Z1405⟩,(R u71 Z1997 71),Z2704⟩,⟨⟨Z878,Z3840,Z878,Z878⟩,⟨Z1532,Z4142,Z1532,Z1532⟩,Z2205,(R u120 Z2899 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3104 u116 116) u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z3881,Z926,Z926⟩,Z1570,Z2236⟩,⟨⟨(R u71 Z308 71),Z3319,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z3956,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1722,Z2382⟩,⟨⟨(R Z524 u76 76),Z3522,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1309,(R Z4024 u76 76),Z1309,Z1309⟩,Z1889,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨(R u71 Z720 71),Z3716,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1450,(R (R Z4093 u32 32) u45 45),Z1450,Z1450⟩,(R u120 Z2054 120),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3199,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z3905,Z978,Z978⟩,Z1616,Z2263⟩,⟨⟨Z368,Z3353,Z368,Z368⟩,⟨(R u71 Z1142 71),Z3974,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1760,Z2416⟩,⟨⟨Z580,Z3581,Z580,Z580⟩,⟨(R Z1345 u59 59),Z4041,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1925 6),(R u113 Z2577 113)⟩,⟨⟨Z781,Z3762,Z781,Z781⟩,⟨Z1487,Z4111,Z1487,Z1487⟩,Z2132,Z2817⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z3237 u59 59),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1013,(R Z3921 u45 45),Z1013,Z1013⟩,Z1635,Z2329⟩,⟨⟨Z427,Z3415,Z427,Z427⟩,⟨(R u120 Z1198 120),(R Z3990 u32 32),(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1799,Z2436⟩,⟨⟨(R u6 Z641 6),Z3632,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1379,Z4058,Z1379,Z1379⟩,(R u7 Z1968 7),(R u52 Z2655 52)⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z3805,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,⟨Z1517,Z4129,Z1517,Z1517⟩,Z2172,Z2843⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z3298 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1055 u69 69),Z3940,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1679 65),Z2362⟩,⟨⟨Z477,Z3470,Z477,Z477⟩,⟨Z1270,Z4006,Z1270,Z1270⟩,Z1840,Z2470⟩,⟨⟨(R u70 Z677 70),Z3677,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1412,Z4076,Z1412,Z1412⟩,(R u71 Z2003 71),(R Z2723 u49 49)⟩,⟨⟨Z886,Z3859,Z886,Z886⟩,⟨Z1546,Z4147,Z1546,Z1546⟩,(R (R Z2220 u105 105) u123 123),(R u120 (R Z2908 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3116 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z3885,Z933,Z933⟩,Z1575,Z2240⟩,⟨⟨(R u71 Z312 71),Z3324,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z3960,Z1110,Z1110⟩,Z1730,Z2390⟩,⟨⟨Z530,Z3550,Z530,Z530⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4029 u76 76),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1901 u69 69),(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨(R u71 Z727 71),Z3722,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1456,(R Z4097 u32 32),Z1456,Z1456⟩,(R u57 Z2074 57),Z2784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z988,Z3909,Z988,Z988⟩,Z1620,(R Z2273 u76 76)⟩,⟨⟨(R u1 Z377 1),Z3375,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1150 71),Z3978,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1774,Z2421⟩,⟨⟨Z612,Z3593,Z612,Z612⟩,⟨Z1353,Z4046,Z1353,Z1353⟩,(R u70 Z1940 70),(R u52 Z2600 52)⟩,⟨⟨(R Z791 u76 76),Z3778,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨Z1499,Z4115,Z1499,Z1499⟩,(R Z2141 u58 58),Z2823⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3257,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z1025 u5 5),Z3925,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1639,Z2343⟩,⟨⟨Z437,Z3425,Z437,Z437⟩,⟨(R u120 Z1207 120),Z3994,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u52 Z1805 52),Z2450⟩,⟨⟨(R u6 Z648 6),Z3642,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1389,Z4063,Z1389,Z1389⟩,(R u7 Z1976 7),(R u52 Z2662 52)⟩,⟨⟨Z856,Z3820,Z856,Z856⟩,⟨Z1522,(R Z4133 u45 45),Z1522,Z1522⟩,Z2185,Z2850⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3302,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1067 6),(R Z3944 u76 76),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1695,Z2367⟩,⟨⟨Z484,Z3486,Z484,Z484⟩,⟨Z1275,Z4012,Z1275,Z1275⟩,(R Z1848 u116 116),Z2476⟩,⟨⟨(R u7 Z688 7),Z3691,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1422 u76 76),Z4080,(R Z1422 u76 76),(R Z1422 u76 76)⟩,Z2013,Z2736⟩,⟨⟨Z896,Z3863,Z896,Z896⟩,⟨Z1552,Z4152,Z1552,Z1552⟩,Z2224,(R u57 Z2924 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z905,Z3874,Z905,Z905⟩,⟨Z1562,Z4159,Z1562,Z1562⟩,Z2229⟩,⟨⟨(R u7 Z295 7),(R u120 Z3307 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),Z3949,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1707,Z2374⟩,⟨⟨Z500,Z3505,Z500,Z500⟩,⟨(R Z1291 u58 58),(R Z4017 u76 76),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1855,Z2483⟩,⟨⟨(R u7 Z700 7),Z3706,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1428,Z4085,Z1428,Z1428⟩,(R u120 Z2040 120),Z2753⟩⟩,⟨⟨⟨Z35,Z3178,Z35,Z35⟩,⟨Z947,Z3898,Z947,Z947⟩,Z1582,Z2251⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3333,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1124 7),Z3965,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1742,Z2409⟩,⟨⟨Z537,Z3569,Z537,Z537⟩,⟨Z1328,Z4034,Z1328,Z1328⟩,(R u6 Z1914 6),(R u52 Z2553 52)⟩,⟨⟨Z739,Z3749,Z739,Z739⟩,⟨(R (R Z1476 u89 89) u125 125),Z4103,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2118,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3211,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z999 u116 116),(R Z3914 u32 32),(R Z999 u116 116),(R Z999 u116 116)⟩,Z1626,Z2311⟩,⟨⟨(R u65 Z396 65),Z3384,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1158,Z3983,Z1158,Z1158⟩,Z1783,Z2429⟩,⟨⟨Z622,Z3608,Z622,Z622⟩,⟨(R (R Z1371 u89 89) u123 123),Z4051,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1949 70),(R u113 Z2633 113)⟩,⟨⟨(R u1 Z809 1),Z3789,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1509,Z4121,Z1509,Z1509⟩,(R (R Z2164 u105 105) u122 122),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3263 u123 123) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1035,Z3930,Z1035,Z1035⟩,(R u1 Z1653 1),(R Z2353 u45 45)⟩,⟨⟨Z457,Z3437,Z457,Z457⟩,⟨(R u57 Z1226 57),Z3999,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1827,(R Z2461 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3654,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1401 u32 32),(R Z4068 u45 45),(R Z1401 u32 32),(R Z1401 u32 32)⟩,(R u71 Z1991 71),(R (R u52 Z2672 52) u56 56)⟩,⟨⟨Z873,Z3835,Z873,Z873⟩,⟨Z1529,(R Z4139 u45 45),Z1529,Z1529⟩,(R Z2195 u59 59),(R u120 Z2893 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3101 u122 122) u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,Z3878,Z919,Z919⟩,⟨Z1566,Z4166,Z1566,Z1566⟩,Z2233⟩,⟨⟨(R u71 Z301 71),Z3313,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),(R Z3953 u32 32),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1718,Z2379⟩,⟨⟨Z519,Z3517,Z519,Z519⟩,⟨(R Z1295 u58 58),(R Z4021 u76 76),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1880,Z2487⟩,⟨⟨(R u7 Z706 7),Z3712,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1433,(R Z4090 u32 32),Z1433,Z1433⟩,Z2048,Z2770⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3183 u58 58),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u52 Z966 52),Z3902,(R u52 Z966 52),(R u52 Z966 52)⟩,Z1586,Z2257⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3341,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1130 7),Z3969,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1748,Z2413⟩,⟨⟨Z551,Z3575,Z551,Z551⟩,⟨Z1336,Z4038,Z1336,Z1336⟩,(R u6 Z1921 6),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z763 u32 32),Z3758,(R Z763 u32 32),(R Z763 u32 32)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4107,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2124,Z2797⟩⟩,⟨⟨⟨Z163,(R (R Z3233 u59 59) u64 64),Z163,Z163⟩,⟨(R Z1003 u116 116),Z3918,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1630,(R Z2326 u125 125)⟩,⟨⟨Z421,Z3390,Z421,Z421⟩,⟨(R u120 Z1193 120),Z3987,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1795,Z2433⟩,⟨⟨Z633,Z3620,Z633,Z633⟩,⟨Z1375,Z4055,Z1375,Z1375⟩,Z1958,(R u52 Z2649 52)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z3799,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,⟨Z1513,Z4125,Z1513,Z1513⟩,(R (R Z2168 u105 105) u122 122),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z3295 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1048,Z3936,Z1048,Z1048⟩,(R u65 Z1670 65),Z2359⟩,⟨⟨(R Z471 u76 76),Z3445,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨(R u57 Z1234 57),Z4003,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1834,Z2467⟩,⟨⟨(R u70 Z673 70),Z3665,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1406,Z4072,Z1406,Z1406⟩,(R u71 Z1999 71),Z2710⟩,⟨⟨Z880,Z3841,Z880,Z880⟩,⟨Z1533,Z4144,Z1533,Z1533⟩,Z2214,(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z3106 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z3882,Z928,Z928⟩,Z1571,Z2237⟩,⟨⟨(R u71 Z309 71),Z3320,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),Z3957,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1724,Z2387⟩,⟨⟨(R Z525 u76 76),Z3524,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1312,(R Z4025 u76 76),Z1312,Z1312⟩,Z1892,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨(R u71 Z721 71),Z3718,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1451,(R Z4094 u32 32),Z1451,Z1451⟩,Z2059,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3200,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z980,Z3906,Z980,Z980⟩,Z1617,Z2266⟩,⟨⟨(R u1 Z370 1),Z3359,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1144 71),Z3975,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1763,Z2418⟩,⟨⟨(R Z601 u5 5),Z3586,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1346 u59 59),Z4042,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1926,Z2586⟩,⟨⟨(R Z786 u76 76),Z3763,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1488,Z4112,Z1488,Z1488⟩,Z2135,Z2819⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3245,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1017,(R Z3922 u45 45),Z1017,Z1017⟩,Z1636,Z2340⟩,⟨⟨Z431,Z3417,Z431,Z431⟩,⟨Z1200,Z3991,Z1200,Z1200⟩,Z1800,Z2437⟩,⟨⟨(R u6 Z642 6),Z3633,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1383,Z4060,Z1383,Z1383⟩,(R u7 Z1971 7),(R u52 Z2656 52)⟩,⟨⟨Z845,Z3806,Z845,Z845⟩,⟨Z1518,Z4130,Z1518,Z1518⟩,Z2177,Z2846⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3299 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1057,Z3941,Z1057,Z1057⟩,(R u113 (R u65 Z1682 65) 113),Z2363⟩,⟨⟨Z478,Z3471,Z478,Z478⟩,⟨Z1271,Z4009,Z1271,Z1271⟩,Z1843,Z2471⟩,⟨⟨(R u70 Z679 70),Z3684,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1414,(R Z4077 u32 32),Z1414,Z1414⟩,(R u71 Z2004 71),(R Z2725 u49 49)⟩,⟨⟨Z889,Z3860,Z889,Z889⟩,⟨Z1547,Z4148,Z1547,Z1547⟩,(R Z2221 u123 123),(R u120 Z2909 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3118 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3886,Z935,Z935⟩,Z1576,Z2241⟩,⟨⟨(R u71 Z313 71),Z3325,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),(R Z3961 u45 45),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1731,Z2392⟩,⟨⟨Z531,Z3563,Z531,Z531⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4030 u76 76),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R Z1903 u69 69),(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R u71 Z729 71),Z3724,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1457,(R Z4099 u32 32),Z1457,Z1457⟩,(R u57 Z2078 57),Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,Z3910,Z989,Z989⟩,Z1621,(R Z2274 u76 76)⟩,⟨⟨(R u1 Z379 1),Z3376,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1152 71),(R Z3979 u76 76),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1775,Z2422⟩,⟨⟨Z613,Z3596,Z613,Z613⟩,⟨Z1354,Z4047,Z1354,Z1354⟩,(R u70 Z1941 70),(R u52 Z2601 52)⟩,⟨⟨Z792,Z3780,Z792,Z792⟩,⟨Z1500,Z4116,Z1500,Z1500⟩,(R Z2143 u58 58),Z2824⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3258 u123 123) u125 125),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1027 u5 5),Z3926,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1640,Z2345⟩,⟨⟨Z440,Z3427,Z440,Z440⟩,⟨Z1210,Z3995,Z1210,Z1210⟩,(R u52 Z1807 52),(R Z2456 u64 64)⟩,⟨⟨(R u6 Z650 6),Z3644,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1390,(R Z4064 u32 32),Z1390,Z1390⟩,(R u7 Z1977 7),(R u52 Z2663 52)⟩,⟨⟨Z860,Z3823,Z860,Z860⟩,⟨Z1523,(R Z4134 u45 45),Z1523,Z1523⟩,Z2188,Z2858⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3303,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1073 6),Z3945,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1698,Z2368⟩,⟨⟨Z490,Z3489,Z490,Z490⟩,⟨Z1277,Z4013,Z1277,Z1277⟩,(R Z1849 u116 116),Z2478⟩,⟨⟨(R u7 Z691 7),Z3696,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1424 u76 76),(R Z4081 u45 45),(R Z1424 u76 76),(R Z1424 u76 76)⟩,Z2016,(R u113 Z2738 113)⟩,⟨⟨Z898,Z3864,Z898,Z898⟩,⟨Z1553,Z4153,Z1553,Z1553⟩,Z2225,(R u57 Z2925 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3097,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z907,Z3875,Z907,Z907⟩,⟨Z1563,Z4160,Z1563,Z1563⟩,Z2230⟩,⟨⟨(R u7 Z296 7),(R u120 Z3308 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1089 70),Z3950,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,Z2376⟩,⟨⟨Z512,Z3509,Z512,Z512⟩,⟨(R Z1292 u58 58),(R Z4018 u76 76),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1858,Z2484⟩,⟨⟨(R u7 Z701 7),Z3707,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1429,Z4087,Z1429,Z1429⟩,Z2042,Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3179 u58 58) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z950,Z3899,Z950,Z950⟩,Z1583,Z2252⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3335,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1126 7),Z3966,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1744,Z2410⟩,⟨⟨Z539,Z3570,Z539,Z539⟩,⟨Z1330,(R Z4035 u32 32),Z1330,Z1330⟩,(R u6 Z1915 6),(R u52 Z2554 52)⟩,⟨⟨Z746,Z3750,Z746,Z746⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4104 u45 45),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2119,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3226,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1000 u116 116),Z3915,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1627,Z2317⟩,⟨⟨(R u65 Z399 65),Z3385,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,Z3984,Z1163,Z1163⟩,Z1786,Z2430⟩,⟨⟨Z625,Z3609,Z625,Z625⟩,⟨(R (R Z1372 u89 89) u123 123),Z4052,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1950 70),(R u113 Z2636 113)⟩,⟨⟨(R Z814 u49 49),Z3793,(R Z814 u49 49),(R Z814 u49 49)⟩,⟨Z1510,Z4122,Z1510,Z1510⟩,(R Z2165 u105 105),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3291,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1039,Z3933,Z1039,Z1039⟩,(R u1 Z1655 1),Z2356⟩,⟨⟨Z466,Z3439,Z466,Z466⟩,⟨(R u57 Z1229 57),Z4000,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1829,Z2462⟩,⟨⟨(R u70 Z667 70),Z3656,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1402,Z4069,Z1402,Z1402⟩,(R u71 Z1993 71),(R (R u52 Z2673 52) u56 56)⟩,⟨⟨Z875,Z3837,Z875,Z875⟩,⟨Z1530,Z4140,Z1530,Z1530⟩,Z2201,(R u120 Z2894 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z3102 u116 116) u122 122) u123 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z3879,Z921,Z921⟩,⟨Z1567,Z4167,Z1567,Z1567⟩,Z2234⟩,⟨⟨(R u71 Z302 71),Z3317,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),(R Z3954 u32 32),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1720,Z2380⟩,⟨⟨(R Z521 u76 76),Z3519,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1306,(R Z4022 u76 76),Z1306,Z1306⟩,Z1883,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨(R u71 Z714 71),Z3713,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1439,(R Z4091 u32 32),Z1439,Z1439⟩,(R u120 Z2049 120),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3184 u58 58) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u52 Z967 52),(R Z3903 u76 76),(R u52 Z967 52),(R u52 Z967 52)⟩,Z1614,Z2260⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3351,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1132,Z3970,Z1132,Z1132⟩,Z1751,Z2414⟩,⟨⟨Z552,Z3578,Z552,Z552⟩,⟨Z1339,(R Z4039 u45 45),Z1339,Z1339⟩,(R u6 Z1923 6),(R u113 Z2573 113)⟩,⟨⟨Z768,Z3759,Z768,Z768⟩,⟨Z1481,Z4108,Z1481,Z1481⟩,Z2126,Z2804⟩⟩,⟨⟨⟨Z164,(R (R Z3234 u59 59) u64 64),Z164,Z164⟩,⟨Z1004,Z3919,Z1004,Z1004⟩,Z1631,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z424,Z3412,Z424,Z424⟩,⟨Z1194,Z3988,Z1194,Z1194⟩,Z1796,Z2434⟩,⟨⟨(R u6 Z635 6),Z3625,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1377,Z4056,Z1377,Z1377⟩,(R u7 Z1965 7),(R u52 Z2650 52)⟩,⟨⟨(R u65 Z830 65),Z3801,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1514,Z4126,Z1514,Z1514⟩,(R Z2169 u122 122),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3296,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1051 u69 69),Z3937,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1673 65),Z2360⟩,⟨⟨(R Z473 u76 76),Z3446,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u57 Z1235 57),Z4004,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1836,Z2468⟩,⟨⟨(R u70 Z674 70),Z3670,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1408,Z4074,Z1408,Z1408⟩,(R u71 Z2000 71),(R Z2721 u49 49)⟩,⟨⟨Z882,Z3854,Z882,Z882⟩,⟨Z1534,Z4145,Z1534,Z1534⟩,(R (R Z2217 u105 105) u123 123),(R u120 (R Z2906 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z3110 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z3883,Z929,Z929⟩,Z1572,Z2238⟩,⟨⟨(R u71 Z310 71),Z3321,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),Z3958,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1725,Z2388⟩,⟨⟨Z526,Z3536,Z526,Z526⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4026 u76 76),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1895,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R u71 Z723 71),Z3719,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1453,(R Z4095 u32 32),Z1453,Z1453⟩,(R u57 Z2067 57),(R u120 Z2782 120)⟩⟩,⟨⟨⟨Z88,Z3204,Z88,Z88⟩,⟨Z982,Z3907,Z982,Z982⟩,Z1618,(R Z2271 u76 76)⟩,⟨⟨(R u1 Z373 1),Z3372,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1146 71),Z3976,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1768,Z2419⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3589,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1347 u59 59),Z4043,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1935 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R Z787 u76 76),Z3775,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1490,Z4113,Z1490,Z1490⟩,(R Z2138 u58 58),Z2820⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3246,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1019,Z3923,Z1019,Z1019⟩,Z1637,Z2341⟩,⟨⟨Z433,Z3422,Z433,Z433⟩,⟨(R u120 Z1202 120),Z3992,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u52 Z1802 52),Z2439⟩,⟨⟨(R u6 Z644 6),Z3635,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1384,Z4061,Z1384,Z1384⟩,(R u7 Z1973 7),(R u52 Z2657 52)⟩,⟨⟨Z847,Z3816,Z847,Z847⟩,⟨Z1519,Z4131,Z1519,Z1519⟩,Z2181,Z2847⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3300,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1063 6),Z3942,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u113 (R u65 Z1685 65) 113),Z2365⟩,⟨⟨Z480,Z3472,Z480,Z480⟩,⟨Z1272,Z4010,Z1272,Z1272⟩,(R Z1846 u116 116),Z2472⟩,⟨⟨Z682,Z3689,Z682,Z682⟩,⟨Z1416,Z4078,Z1416,Z1416⟩,Z2005,(R Z2726 u49 49)⟩,⟨⟨Z892,Z3861,Z892,Z892⟩,⟨Z1549,Z4150,Z1549,Z1549⟩,(R (R Z2222 u105 105) u123 123),(R u120 (R Z2910 u116 116) 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z3123 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z3895,Z939,Z939⟩,Z1578,Z2242⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3327,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1118 7),(R Z3962 u45 45),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1733,Z2399⟩,⟨⟨Z532,Z3564,Z532,Z532⟩,⟨(R Z1321 u122 122),(R Z4031 u76 76),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1905,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R u71 Z730 71),Z3742,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1462,(R Z4100 u32 32),Z1462,Z1462⟩,(R u57 Z2080 57),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3208 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z991,Z3911,Z991,Z991⟩,Z1622,(R Z2275 u76 76)⟩,⟨⟨(R u1 Z382 1),Z3378,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u71 Z1153 71),(R Z3980 u76 76),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1777,Z2424⟩,⟨⟨Z616,Z3598,Z616,Z616⟩,⟨Z1356,Z4048,Z1356,Z1356⟩,(R u70 Z1944 70),Z2613⟩,⟨⟨(R u1 Z795 1),Z3784,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1502 u32 32),Z4117,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2154,(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3259 u123 123) u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1031,Z3927,Z1031,Z1031⟩,(R u1 Z1644 1),Z2346⟩,⟨⟨Z443,Z3432,Z443,Z443⟩,⟨(R u57 Z1220 57),Z3996,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1812,(R Z2458 u64 64)⟩,⟨⟨(R u6 Z651 6),Z3645,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1391,Z4065,Z1391,Z1391⟩,(R u7 Z1978 7),(R u52 Z2667 52)⟩,⟨⟨Z863,Z3824,Z863,Z863⟩,⟨Z1525,(R Z4135 u45 45),Z1525,Z1525⟩,(R Z2191 u59 59),(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u120 Z3304 120),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1074 6),Z3946,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1701,Z2369⟩,⟨⟨Z493,Z3491,Z493,Z493⟩,⟨Z1280,Z4014,Z1280,Z1280⟩,(R Z1850 u116 116),Z2479⟩,⟨⟨(R u7 Z694 7),Z3697,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1425 u76 76),Z4082,(R Z1425 u76 76),(R Z1425 u76 76)⟩,Z2022,Z2742⟩,⟨⟨Z900,Z3866,Z900,Z900⟩,⟨(R Z1555 u32 32),Z4155,(R Z1555 u32 32),(R Z1555 u32 32)⟩,Z2226,(R u57 Z2928 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458062 ok2458062)
