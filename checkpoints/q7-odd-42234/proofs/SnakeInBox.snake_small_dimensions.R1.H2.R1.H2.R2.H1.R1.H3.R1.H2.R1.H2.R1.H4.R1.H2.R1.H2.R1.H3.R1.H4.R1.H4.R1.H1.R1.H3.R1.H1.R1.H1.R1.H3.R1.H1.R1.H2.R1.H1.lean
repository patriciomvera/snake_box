import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140754602934462) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 15435874311) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1597507) (lf 69825364451359)) (node (node (lf 139273) (lf 3391773) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 102266661453876) (lf 3020251173) (lf 3020251173)) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 101715094462601) (lf 3211601) (lf 101715094462601) (lf 101715094462601)) (node (lf 33538661720085) (lf 125358956118106) (lf 33538661720085) (lf 33538661720085)) (lf 13893198023) (lf 61030076604459)) (node (node (lf 14966595743) (lf 3441023) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 119311307448473) (lf 132507192107217))) (node (node (node (lf 172037) (lf 141304224686305) (lf 172037) (lf 172037)) (node (lf 57727649128485) (lf 12215001142) (lf 57727649128485) (lf 57727649128485)) (lf 97926090784102505085681668) (lf 140202699612319)) (node (node (lf 10134659219) (lf 3162411) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 125356540198966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328513094859710530) (lf 13208364209366475784230)) (node (node (lf 50031738740763) (lf 3440987) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015777091751) (lf 136354743648356) (lf 105015777091751) (lf 105015777091751)) (lf 132506252353741) (lf 1639370194458083372)) (node (node (lf 123705863954585) (lf 12482723845) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021045) (lf 12765561280206010400794) (lf 9445818463007429755056))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160357) (lf 2064401) (lf 128105521160357) (lf 128105521160357)) (lf 56630687899719) (lf 12987084341976450695200)) (node (node (lf 47830433718291) (lf 3424567) (lf 47830433718291) (lf 47830433718291)) (node (lf 11745452199) (lf 136351925076026) (lf 11745452199) (lf 11745452199)) (lf 5436448837) (lf 57731273269289)) (node (node (lf 1286173) (lf 3359079) (lf 1286173) (lf 1286173)) (node (lf 8120639543) (lf 139654620758136) (lf 8120639543) (lf 8120639543)) (lf 51132995510293) (lf 69826438324327)) (node (node (lf 93469629776035) (lf 15704342533) (lf 93469629776035) (lf 93469629776035)) (lf 4228309023) (lf 51133398294557) (lf 2039929))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 98967321215016) (lf 102816082665643) (lf 102816082665643)) (lf 8486430125394151096454) (lf 9445746397716005126304)) (node (node (lf 118208171532435) (lf 3457347) (lf 118208171532435) (lf 118208171532435)) (node (lf 1080961229026328720) (lf 126458065109076) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8707854109071898132676) (lf 136905372803301)) (node (node (lf 14832607389) (lf 3309935) (lf 14832607389) (lf 14832607389)) (lf 136901614297257) (lf 122060287959238) (lf 140203907735727)) (node (node (lf 6641602578041397330052) (lf 12214255623) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196298398) (lf 9298154428528259072156) (lf 16980484285)))) (node (node (node (node (lf 1204357) (lf 2105473) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 1966215) (lf 100617059377319) (lf 100617059377319)) (lf 6644359235) (lf 123710025195727)) (node (node (lf 1187977) (lf 3424547) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 119858847760436) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443769540) (lf 13134568224772871192612)) (node (node (lf 101715631349897) (lf 3424597) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464594523139899412) (lf 16913219674) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040714439) (lf 13355938164155175485482)) (node (node (lf 12819095703) (lf 1105925) (lf 12819095703) (lf 12819095703)) (lf 103366643761306) (lf 136903761928345) (lf 141303419363505))) (node (node (node (lf 1220741) (lf 1157563659344281824) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678582280) (lf 14630469649) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111747289283) (lf 8265145767599913156766)) (node (node (lf 1220629) (lf 3309867) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 136351656640566) (lf 4228259887) (lf 4228259887)) (lf 129206375243971) (lf 130857454854342)) (node (node (lf 10404369013426501148690) (lf 3318163) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 104465954168998) (lf 16108011622) (lf 104465954168998) (lf 104465954168998)) (lf 5839167571) (lf 132507057873069)) (node (node (lf 1008894837821472912) (lf 14227767301) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 139100905971869) (lf 121510733373595) (lf 203416228479026))) (node (node (node (lf 7379382255801213173892) (lf 3211529) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560081976655523119240) (lf 92369177608216) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 98530627489893313900199942) (lf 123710025212113)) (node (node (lf 30238650327059) (lf 3359035) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040452263) (lf 119860189937736) (lf 16040452263) (lf 16040452263)) (lf 7315497029) (lf 66527500509225)) (node (node (lf 2214830101) (lf 3506535) (lf 2214830101) (lf 2214830101)) (lf 3825639449) (lf 12544200348022960848916) (lf 69826438324271)) (node (node (lf 55528894275619) (lf 16643981317) (lf 55528894275619) (lf 55528894275619)) (lf 69823216705591) (lf 123709890978005) (lf 8121024568))) (node (node (node (lf 385041) (lf 3211543) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 116559507521576) (lf 129205167038635) (lf 129205167038635)) (lf 44535120453701) (lf 7181475939)) (node (node (lf 7895918115861830975622) (lf 3227975) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557187603) (lf 16913170516) (lf 3557187603) (lf 3557187603)) (lf 6376005711) (lf 136905372803273)) (node (node (lf 2214846487) (lf 3424627) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 122060220711062) (lf 140203773485263)) (node (node (lf 8412526040113757855876) (lf 13422362631) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 8657559613) (lf 53332690034767) (lf 69826438225983)))) (node (node (node (node (lf 1335431) (lf 8658034785) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 2064519) (lf 127005338427555) (lf 127005338427555)) (lf 13624713411) (lf 140202833862871)) (node (node (lf 1204243) (lf 3162407) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 128654940913716) (lf 12684992683) (lf 12684992683)) (lf 8560262142083443769480) (lf 15906676933)) (node (node (lf 7969822190145161576596) (lf 3359063) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846777897163456660) (lf 128657893703776) (lf 846777897163456660) (lf 846777897163456660)) (lf 53331750412361) (lf 130857723322538)) (node (node (lf 1318945) (lf 10200743941) (lf 1318945) (lf 1318945)) (lf 4094124077) (lf 9150593986187843141784) (lf 141303419314385))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 101716705222823) (lf 15302008932) (lf 101716705222823) (lf 101716705222823)) (lf 8412634141899923931268) (lf 9371950412022486253726)) (node (node (lf 46732801187861) (lf 3375413) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 116560715481146) (lf 7449468971) (lf 7449468971)) (lf 129207314800843) (lf 1071984270166769830)) (node (node (lf 120407060603027) (lf 3490145) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465886920854) (lf 16108044394) (lf 104465886920854) (lf 104465886920854)) (lf 6107619411) (lf 132507057823917)) (node (node (lf 3422855203) (lf 14630469637) (lf 3422855203) (lf 3422855203)) (lf 1135011022429847708) (lf 122060556427418) (lf 2039989))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (lf 118211393167559) (lf 123710025113761)) (node (node (lf 84023517438318590189256710) (lf 3506491) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288719401) (lf 16107765832) (lf 3288719401) (lf 3288719401)) (lf 14832738507) (lf 128108608659657)) (node (node (lf 10537361557) (lf 3391851) (lf 10537361557) (lf 10537361557)) (lf 66524279119897) (lf 14295802005) (lf 132507192090855)) (node (node (lf 55528894341157) (lf 17046683653) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 121510733455565) (lf 17249018041))) (node (node (node (lf 9961593105864873607174) (lf 3408153) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 125355600674856) (lf 129205167022243) (lf 129205167022243)) (lf 12101532530700077023300) (lf 6913024067)) (node (node (lf 18143619768341) (lf 3457353) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840803) (lf 125358687682646) (lf 3959840803) (lf 3959840803)) (lf 6375989319) (lf 9150666052579048063176)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (lf 1116994424494424216) (lf 123709622509769) (lf 9372026984762366017742)) (node (node (lf 30239724216359) (lf 14362001415) (lf 30239724216359) (lf 30239724216359)) (lf 8657559585) (lf 69825498701911) (lf 14093889002892771967038)))) (node (node (node (node (lf 1597603) (lf 141304358969585) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 11274616849) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734412128323) (lf 122610245099727)) (node (node (lf 5570207763) (lf 3375401) (lf 5570207763) (lf 5570207763)) (node (lf 15906250925) (lf 139650057355316) (lf 15906250925) (lf 15906250925)) (lf 58829174300739) (lf 13208364209916567371846)) (node (node (lf 1269787) (lf 3490135) (lf 1269787) (lf 1269787)) (node (lf 11437260579666835947542) (lf 139653010145376) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 132505178595529) (lf 1941613)) (node (node (lf 6509830173) (lf 12080021509) (lf 6509830173) (lf 6509830173)) (lf 4094074925) (lf 50033349713947) (lf 9445818464107210014896))) (node (node (node (lf 1237127) (lf 3326211) (lf 1237127) (lf 1237127)) (node (lf 128104447402121) (lf 1966097) (lf 128104447402121) (lf 128104447402121)) (lf 1630279) (lf 70925010313297)) (node (node (lf 6641530511650192507012) (lf 3506485) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702699) (lf 125356808634426) (lf 11879702699) (lf 11879702699)) (lf 1679437) (lf 57731273498697)) (node (node (lf 120409073901723) (lf 3424613) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813337) (lf 16644964472) (lf 31339772813337) (lf 31339772813337)) (lf 6107586579) (lf 9298240007368016167084)) (node (node (lf 87650737709102135901454371) (lf 15301640197) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341807) (lf 53332555817045) (lf 1876181))) (node (node (node (lf 1286277) (lf 3211535) (lf 1286277) (lf 1286277)) (node (lf 58827831894059) (lf 16107372568) (lf 58827831894059) (lf 58827831894059)) (lf 127007486173379) (lf 141302345441441)) (node (node (lf 100615985504407) (lf 3408193) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030849709) (lf 117661971955796) (lf 132503030849709) (lf 132503030849709)) (lf 15906513101) (lf 132506789404841)) (node (node (lf 12684894365) (lf 3539307) (lf 12684894365) (lf 12684894365)) (lf 101717107974313) (lf 1540282755446358038) (lf 140203907735783)) (node (node (lf 99517145063587) (lf 11274616839) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833775) (lf 139103053766813) (lf 1153058409375531192))) (node (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (node (lf 1053944578930204834) (lf 136350717116456) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128106595147973) (lf 59930162520133)) (node (node (lf 101715094462613) (lf 3244363) (lf 101715094462613) (lf 101715094462613)) (node (lf 31339638579221) (lf 136353804124246) (lf 31339638579221) (lf 31339638579221)) (lf 14027448523) (lf 9150666052578913616040)) (node (node (lf 86441664369572614550798358) (lf 3416479) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834534455803985946) (lf 119311441666201) (lf 9372026984762097385646)) (node (node (lf 56628540137507) (lf 15033171975) (lf 56628540137507) (lf 56628540137507)) (lf 11806492702015303909408) (lf 52232909938767) (lf 141304358756543))))) (node (node (node (node (node (lf 548883) (lf 1153061708313116862) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 15436144742) (lf 96218610196643) (lf 96218610196643)) (lf 4765294659) (lf 69825364418639)) (node (node (lf 270353) (lf 3440925) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 109963242962996) (lf 7315234859) (lf 7315234859)) (lf 128107668906181) (lf 13134568226422340206660)) (node (node (lf 119309428007063) (lf 3342673) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172608782372) (lf 126458467762266) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972619) (lf 13355938164705535475786)) (node (node (lf 10671579287) (lf 3473791) (lf 10671579287) (lf 10671579287)) (lf 104466222637226) (lf 136904298930377) (lf 141303419363561))) (node (node (node (lf 303109) (lf 141303956250849) (lf 303109) (lf 303109)) (node (lf 89462576903014139050622984) (lf 12482723857) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 97926681079912863791333380) (lf 140202699579599)) (node (node (lf 10403094675) (lf 3195179) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 131407277777063)) (node (node (lf 50031738707987) (lf 3490139) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015777091735) (lf 16913301604) (lf 105015777091735) (lf 105015777091735)) (lf 132506252353737) (lf 132507057873125)) (node (node (lf 123705863938201) (lf 12483338298) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 12765570287405265141786) (lf 811091))) (node (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222793) (lf 2064529) (lf 101716705222793) (lf 101716705222793)) (lf 56630151012419) (lf 106390194929471084095471648)) (node (node (lf 30238650343447) (lf 3473719) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819226795) (lf 16912957498) (lf 12819226795) (lf 12819226795)) (lf 6241787981) (lf 66527500738633)) (node (node (lf 2214830107) (lf 3408231) (lf 2214830107) (lf 2214830107)) (node (lf 66524279136297) (lf 17047715966) (lf 66524279136297) (lf 66524279136297)) (lf 1531274456545771588) (lf 61030076833871)) (node (node (lf 1351717) (lf 15704563818) (lf 1351717) (lf 1351717)) (lf 8523341879) (lf 53332555767885) (lf 8590925928))) (node (node (node (lf 1679533) (lf 3227925) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 100066832859176) (lf 129204361732267) (lf 129204361732267)) (lf 8486466157489772093574) (lf 9445746397715736690848)) (node (node (lf 118209782145171) (lf 3178821) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 128657088397396) (lf 3691421747) (lf 3691421747)) (lf 1695823) (lf 132506789388489)) (node (node (lf 8117414157133615939732) (lf 3482023) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297241) (lf 122060287959190) (lf 140203773485287)) (node (node (lf 8412490009117514285188) (lf 12214919222) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019321196232862) (lf 9298167940976408625308) (lf 16980353213)))) (node (node (node (node (lf 1335429) (lf 70927023808609) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 16643981319) (lf 127005338443943) (lf 127005338443943)) (lf 6644392003) (lf 140202833862875)) (node (node (lf 1319057) (lf 3457315) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 123157382692916) (lf 7315234853) (lf 7315234853)) (lf 7969930299079227113608) (lf 13134568226422339960868)) (node (node (lf 119309428072601) (lf 3473749) (lf 119309428072601) (lf 119309428072601)) (node (lf 11363464596172608667668) (lf 139652607492186) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040845519) (lf 131407546245323)) (node (node (lf 14966579351) (lf 1106053) (lf 14966579351) (lf 14966579351)) (lf 104466155389082) (lf 9150593986187843240136) (lf 141303419347177))) (node (node (node (lf 1351813) (lf 3162371) (lf 1351813) (lf 1351813)) (node (lf 97318121824421) (lf 15033171985) (lf 97318121824421) (lf 97318121824421)) (lf 117111747322053) (lf 9371954918371161194654)) (node (node (lf 46730922074131) (lf 3178801) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 16912924726) (lf 7449485359) (lf 7449485359)) (lf 129207314784459) (lf 130857454854310)) (node (node (lf 102815008792731) (lf 3375457) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954168982) (lf 136354877866086) (lf 104465954168982) (lf 104465954168982)) (lf 6107603027) (lf 139104127639781)) (node (node (lf 1335331) (lf 14228168788) (lf 1335331) (lf 1335331)) (lf 851282596235411612) (lf 122610245001371) (lf 2072825))) (node (node (node (lf 7379454313395251101828) (lf 3178765) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118005452542083208) (lf 98966247473176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98531217785703672605851654) (lf 141302345490653)) (node (node (lf 47832446984211) (lf 3391803) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040583343) (lf 125357748158536) (lf 16040583343) (lf 16040583343)) (lf 7315628109) (lf 13282196222757367775272)) (node (node (lf 6241361941) (lf 3539303) (lf 6241361941) (lf 6241361941)) (lf 8120639541) (lf 1531274456545656852) (lf 69826438291535)) (node (node (lf 29140078370853) (lf 16644087928) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 123709890977997) (lf 70376865202232))) (node (node (node (lf 647185) (lf 3227927) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 117659019165736) (lf 102816082649251) (lf 102816082649251)) (lf 57729796874309) (lf 6778806339)) (node (node (lf 7896026205551489900678) (lf 3342663) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959873587) (lf 139652204838996) (lf 3959873587) (lf 3959873587)) (lf 7449747535) (lf 136905372803241)) (node (node (lf 4228128799) (lf 3473779) (lf 4228128799) (lf 4228128799)) (lf 833265998702641304) (lf 123709622509781) (lf 140203773485231)) (node (node (lf 1368103) (lf 13422878792) (lf 1368103) (lf 1368103)) (lf 4228325409) (lf 69825498701915) (lf 1720445434923434078)))) (node (node (node (node (lf 1597575) (lf 141304359002361) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 17046683655) (lf 127005875298467) (lf 127005875298467)) (lf 13624729795) (lf 123710025162911)) (node (node (lf 1543675923) (lf 3211559) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 16107601972) (lf 15906218155) (lf 15906218155)) (lf 8560262142083443753096) (lf 15369543845)) (node (node (lf 7969822186296669536392) (lf 3408215) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1499191) (lf 16107962464) (lf 1499191) (lf 1499191)) (lf 53331750395977) (lf 1071986469458493610)) (node (node (lf 2214846489) (lf 10201636888) (lf 2214846489) (lf 2214846489)) (lf 4094124061) (lf 9150593986187708924056) (lf 141303419314353))) (node (node (node (lf 319495) (lf 3227907) (lf 319495) (lf 319495)) (node (lf 97318121824393) (lf 15435874321) (lf 97318121824393) (lf 97318121824393)) (lf 8412670170696942895236) (lf 1843297)) (node (node (lf 83417800140907063963435012) (lf 3391797) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 117660227125306) (lf 4228243495) (lf 4228243495)) (lf 129207314768067) (lf 130857387475110)) (node (node (lf 120409073885339) (lf 3514795) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 136355146301546) (lf 1515577) (lf 1515577)) (lf 5839151171) (lf 139104396091597)) (node (node (lf 2886000675) (lf 14630821978) (lf 2886000675) (lf 2886000675)) (lf 1135011022027194524) (lf 120960977551514) (lf 2072805))) (node (node (node (lf 630813) (lf 3293453) (lf 630813) (lf 630813)) (node (lf 58827026571307) (lf 125354526933016) (lf 58827026571307) (lf 58827026571307)) (lf 127007486189767) (lf 141302345490593)) (node (node (lf 84023517546408279781031942) (lf 3522875) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3288703017) (lf 136352864600136) (lf 3288703017) (lf 3288703017)) (lf 15906480331) (lf 128108608659625)) (node (node (lf 12684861595) (lf 3441003) (lf 12684861595) (lf 12684861595)) (lf 3825541145) (lf 990910679573102740) (lf 140203907735787)) (node (node (lf 88253503491431971867082756) (lf 17046741118) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866551) (lf 139103053766869) (lf 16712016057))) (node (node (node (lf 1302663) (lf 3424537) (lf 1302663) (lf 1302663)) (node (lf 837765199746654370) (lf 126455112319016) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101532526851584983048) (lf 6913024035)) (node (node (lf 10330428900450345598996) (lf 3490121) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959840787) (lf 126458199326806) (lf 3959840787) (lf 3959840787)) (lf 7449731143) (lf 9150666052579048063144)) (node (node (lf 4228112407) (lf 3449251) (lf 4228112407) (lf 4228112407)) (lf 1531963) (lf 136904298930391) (lf 9372026984762366017710)) (node (node (lf 56628003282983) (lf 14362402902) (lf 56628003282983) (lf 56628003282983)) (lf 8657543201) (lf 53332690001951) (lf 1720444884026638398)))) (node (node (node (node (lf 873787397950718084) (lf 141304358969569) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707362447494) (lf 12080021521) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55531042021443) (lf 140202699612375)) (node (node (lf 1812127763) (lf 3408169) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 102266795671606) (lf 12684992677) (lf 12684992677)) (lf 58829979639883) (lf 13208364209916567371814)) (node (node (lf 32437673631771) (lf 3539287) (lf 32437673631771) (lf 32437673631771)) (node (lf 11437233557518980268054) (lf 126459138850916) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 132506252353743) (lf 59930565189709)) (node (node (lf 6509830169) (lf 12080685108) (lf 6509830169) (lf 6509830169)) (lf 4094074909) (lf 12765570287955625001034) (lf 8892402629997261095088))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 1966225) (lf 101716705222821) (lf 101716705222821)) (lf 47833655337027) (lf 53332555735073)) (node (node (lf 7822230220957683957892) (lf 3522869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 126456320278586) (lf 11879702695) (lf 11879702695)) (lf 5436448843) (lf 57731273498665)) (node (node (lf 120409073868947) (lf 3457381) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 2064624) (lf 66524279136309) (lf 66524279136309)) (lf 1744981) (lf 9298226494919463764140)) (node (node (lf 11208532131) (lf 15301910628) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 53332555817037) (lf 1876149))) (node (node (node (lf 1417349) (lf 3244303) (lf 1417349) (lf 1417349)) (node (lf 58827831861283) (lf 136349643374616) (lf 58827831861283) (lf 58827831861283)) (lf 127008023044291) (lf 9445746397716005191888)) (node (node (lf 118208171548823) (lf 3440961) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849705) (lf 119860995244116) (lf 132503030849705) (lf 132503030849705)) (lf 14832738501) (lf 136904835915977)) (node (node (lf 14832378013) (lf 3178861) (lf 14832378013) (lf 14832378013)) (lf 101717107974297) (lf 1540278906820018198) (lf 132507192058063)) (node (node (lf 125905424130211) (lf 11275395112) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833759) (lf 139103322218709) (lf 17249050845))) (node (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 16912810024) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 119311039013063) (lf 59930430971973)) (node (node (lf 119307280507029) (lf 3342667) (lf 119307280507029) (lf 119307280507029)) (node (lf 33538661834789) (lf 16913186902) (lf 33538661834789) (lf 33538661834789)) (lf 14027448519) (lf 1925227)) (node (node (lf 10805829787) (lf 3359103) (lf 10805829787) (lf 10805829787)) (lf 11584834533905444192282) (lf 136903762043033) (lf 9372022478413690945710)) (node (node (lf 56628540203047) (lf 15033491552) (lf 56628540203047) (lf 56628540203047)) (lf 11806492702015303843872) (lf 69825364451415) (lf 140203773386943))))) (node (node (node (node (node (lf 548899) (lf 1153061708313116862) (lf 548899) (lf 548899)) (node (lf 100616656707747) (lf 15704342535) (lf 100616656707747) (lf 100616656707747)) (lf 5033730115) (lf 69825364418591)) (node (node (lf 401425) (lf 3522847) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 116560312827956) (lf 3288703013) (lf 3288703013)) (lf 128106595131529) (lf 13134568226422340206628)) (node (node (lf 101715094446217) (lf 3375445) (lf 101715094446217) (lf 101715094446217)) (node (lf 11363464596172608782356) (lf 16107913306) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714443) (lf 13355938164705535475754)) (node (node (lf 12819095707) (lf 3506559) (lf 12819095707) (lf 12819095707)) (lf 104466222637210) (lf 123709622395033) (lf 132507192074449))) (node (node (node (lf 565253) (lf 1157564759124410592) (lf 565253) (lf 565253)) (node (lf 89464347826477860678582308) (lf 13422362641) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 112713432342723) (lf 140202699579551)) (node (node (lf 10403111059) (lf 3244331) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 128655075131446) (lf 3288719403) (lf 3288719403)) (lf 129206509478091) (lf 128108608413863)) (node (node (lf 10404224882845128286226) (lf 3539291) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101717107859607) (lf 139653278580836) (lf 101717107859607) (lf 101717107859607)) (lf 8265082710607389065360) (lf 139104396091627)) (node (node (lf 725166411895472272) (lf 13422362629) (lf 725166411895472272) (lf 725166411895472272)) (lf 139100906021021) (lf 122610379350219) (lf 811059))) (node (node (node (lf 110512261243017) (lf 3383707) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521225897) (lf 17046683665) (lf 128105521225897) (lf 128105521225897)) (lf 56630687883331) (lf 12987084341976450596896)) (node (node (lf 47830836387863) (lf 3506487) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040452267) (lf 139650460008506) (lf 16040452267) (lf 16040452267)) (lf 7315529805) (lf 66527500738601)) (node (node (lf 1946378261) (lf 3424615) (lf 1946378261) (lf 1946378261)) (lf 66524279136281) (lf 1531274456545771540) (lf 61030076833839)) (node (node (lf 29139809902627) (lf 1966085) (lf 29139809902627) (lf 29139809902627)) (lf 8523341871) (lf 53332555767837) (lf 70376865202232))) (node (node (node (lf 918828892453732484) (lf 3277077) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 102265856147496) (lf 102815948431523) (lf 102815948431523)) (lf 8486466157489704943750) (lf 9445746396616225063072)) (node (node (lf 118209782210711) (lf 3162439) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959857203) (lf 16107864148) (lf 3959857203) (lf 3959857203)) (lf 5436465227) (lf 132506789388457)) (node (node (lf 1302559) (lf 3359091) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 118761685827734) (lf 131407411994831)) (node (node (lf 8412526037914533249156) (lf 12482723847) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019320927797406) (lf 1826911) (lf 1153060608667254972)))) (node (node (node (node (lf 1597573) (lf 8658083961) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 16644104312) (lf 127005875314855) (lf 127005875314855)) (lf 97322144410151951708749891) (lf 123710025195679)) (node (node (lf 1450129) (lf 3522851) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 125356405981236) (lf 11879686315) (lf 11879686315)) (lf 8560226109437932765320) (lf 15638241477)) (node (node (lf 6789122479188201341064) (lf 3490133) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685090997) (lf 125359358771296) (lf 12685090997) (lf 12685090997)) (lf 8781650092566125297862) (lf 131407411765419)) (node (node (lf 14966841503) (lf 1187845) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 9150593986187843240088) (lf 132507057856721))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 92919941079177) (lf 15033573472) (lf 92919941079177) (lf 92919941079177)) (lf 125907840344261) (lf 9371954918371161129118)) (node (node (lf 46732801122323) (lf 3211569) (lf 46732801122323) (lf 46732801122323)) (node (lf 3154468903) (lf 139650191573046) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 120407194837147) (lf 3408225) (lf 120407194837147) (lf 120407194837147)) (node (lf 101167352037526) (lf 16913317990) (lf 101167352037526) (lf 101167352037526)) (lf 5704933443) (lf 139104396091621)) (node (node (lf 2617548835) (lf 14362001413) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913260) (lf 122060556427466) (lf 2040037))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 8560118009301034123400) (lf 100065759117336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118210990497987) (lf 123710025179345)) (node (node (lf 47832447049751) (lf 3440955) (lf 47832447049751) (lf 47832447049751)) (node (lf 8781505959783715651750) (lf 126457259802696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027432139) (lf 132506789404901)) (node (node (lf 85837127663781805736280084) (lf 3342697) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339638497305) (lf 14832836821) (lf 69826438291503)) (node (node (lf 55528357437477) (lf 2064389) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 139103322218715) (lf 17249018089))) (node (node (node (lf 385055) (lf 3277079) (lf 385055) (lf 385055)) (node (lf 129204361715875) (lf 119858042454056) (lf 129204361715875) (lf 129204361715875)) (lf 44535120437257) (lf 6778806307)) (node (node (lf 7896026205551422750854) (lf 3375433) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405347) (lf 119861129461846) (lf 3691405347) (lf 3691405347)) (lf 5302214727) (lf 132506789159081)) (node (node (lf 2080595991) (lf 3506547) (lf 2080595991) (lf 2080595991)) (lf 1116994424628740264) (lf 119311441764553) (lf 140203773452495)) (node (node (lf 30239321546787) (lf 14227767303) (lf 30239321546787) (lf 30239321546787)) (lf 8657559609) (lf 53332690034719) (lf 1720445434923434046)))) (node (node (node (node (lf 1335443) (lf 141304359002353) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 17046757502) (lf 127005875364007) (lf 127005875364007)) (lf 111063963566275) (lf 140202833862863)) (node (node (lf 1812111379) (lf 3227943) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 136351522422836) (lf 11879686309) (lf 11879686309)) (lf 1663051) (lf 1062977070777794724)) (node (node (lf 7969822190145161576584) (lf 3424599) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339772796951) (lf 136354475212896) (lf 31339772796951) (lf 31339772796951)) (lf 12396576851988690042896) (lf 129758144315562)) (node (node (lf 53328528793625) (lf 11274616837) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504365) (lf 1794139) (lf 141303419117745))) (node (node (node (lf 581639) (lf 3260675) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 15436226662) (lf 128104984289447) (lf 128104984289447)) (lf 8412670172895966150788) (lf 70925010329693)) (node (node (lf 86321931657363) (lf 3424565) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (lf 981897982156300482) (lf 1908841)) (node (node (lf 102815008776339) (lf 3375461) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825655861) (lf 16913350762) (lf 3825655861) (lf 3825655861)) (lf 5839151123) (lf 139104396091565)) (node (node (lf 3422871587) (lf 15033171973) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 122060489179290) (lf 2072789))) (node (node (node (lf 630829) (lf 3326221) (lf 630829) (lf 630829)) (node (lf 58827831877675) (lf 126454038577176) (lf 58827831877675) (lf 58827831877675)) (lf 127008023060679) (lf 123709890961617)) (node (node (lf 100615582834835) (lf 3350935) (lf 100615582834835) (lf 100615582834835)) (node (lf 11215841098488869093392) (lf 16913072200) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14027432133) (lf 136905372803303)) (node (node (lf 14832345243) (lf 3457387) (lf 14832345243) (lf 14832345243)) (lf 8120639529) (lf 1761367) (lf 132507192090831)) (node (node (lf 88255274378863047984037892) (lf 10200743943) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866543) (lf 121510733455517) (lf 16711884985))) (node (node (node (lf 1433735) (lf 3473689) (lf 1433735) (lf 1433735)) (node (lf 1053937981860438178) (lf 128654135607336) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101532530700077023240) (lf 7181459523)) (node (node (lf 10330428896601853558792) (lf 3162443) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1482805) (lf 128657222615126) (lf 1482805) (lf 1482805)) (lf 7449862223) (lf 8855486620552901755048)) (node (node (lf 6375596055) (lf 3187075) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051498) (lf 123709622509721) (lf 8855513644349823500462)) (node (node (lf 56628540153895) (lf 14630469639) (lf 56628540153895) (lf 56628540153895)) (lf 11806195463340117327904) (lf 69825498701903) (lf 141304358887647)))) (node (node (node (node (lf 1089541) (lf 141304358904033) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 12080783412) (lf 1384489) (lf 1384489)) (lf 55531042054213) (lf 122610245099679)) (node (node (lf 3422740499) (lf 3457321) (lf 3422740499) (lf 3422740499)) (node (lf 15906218149) (lf 119858981978166) (lf 15906218149) (lf 15906218149)) (lf 58829979607107) (lf 13208337187768711561254)) (node (node (lf 32437539397651) (lf 3359067) (lf 32437539397651) (lf 32437539397651)) (node (lf 11437260579666835849238) (lf 128658162139236) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 123709085556937) (lf 59930565189677)) (node (node (lf 87046200935750735069642768) (lf 12214255621) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 103916399665325) (lf 12765570287955625000986) (lf 9445818464107209818288))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 97318121808009) (lf 16643981329) (lf 97318121808009) (lf 97318121808009)) (lf 56629748359235) (lf 12987084341976450695248)) (node (node (lf 7822230220957885309060) (lf 3359031) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 128655343566906) (lf 12819243183) (lf 12819243183)) (lf 5167996997) (lf 66527500755017)) (node (node (lf 837756402579759250) (lf 3506533) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825655849) (lf 17047617662) (lf 3825655849) (lf 3825655849)) (lf 51132995624981) (lf 9298240007367613317292)) (node (node (lf 11476967587) (lf 15435874309) (lf 11476967587) (lf 11476967587)) (lf 8523341883) (lf 53332555816989) (lf 1745077))) (node (node (node (lf 1679493) (lf 3260687) (lf 1679493) (lf 1679493)) (node (lf 10994520702001000833058) (lf 16912678936) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 118209782161559) (lf 3522881) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833321) (lf 123159530176596) (lf 132503030833321) (lf 132503030833321)) (lf 15906480325) (lf 136904835915945)) (node (node (lf 12684861589) (lf 3342701) (lf 12684861589) (lf 12684861589)) (lf 136901614297269) (lf 122610110881943) (lf 132507192058031)) (node (node (lf 99517413499043) (lf 12080021511) (lf 99517413499043) (lf 99517413499043)) (lf 860289795624386718) (lf 139103322218701) (lf 17249050813))) (node (node (node (lf 1695919) (lf 3244315) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 139649252048936) (lf 1417261) (lf 1417261)) (lf 114912455614601) (lf 59930430971941)) (node (node (lf 101715631349911) (lf 3408207) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538661834773) (lf 139652339056726) (lf 33538661834773) (lf 33538661834773)) (lf 14966989007) (lf 61030211084363)) (node (node (lf 10805829783) (lf 3383707) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 123709622493385) (lf 132507192107241)) (node (node (lf 88858040197222780681601030) (lf 15301640199) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 11806492702015035408416) (lf 52232909938719) (lf 140754603065566))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203706269886) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 1966087) (lf 127004935774371) (lf 127004935774371)) (lf 5033746499) (lf 123710025195735)) (node (node (lf 663569) (lf 3211553) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 117659824472116) (lf 4094042157) (lf 4094042157)) (lf 128107668971721) (lf 13134550210374361710628)) (node (node (lf 119309428007061) (lf 3391829) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363446580124630417428) (lf 136354072559706) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966972615) (lf 13355929156955920744490)) (node (node (lf 14966579355) (lf 3539327) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 136904298930329) (lf 132507192074417))) (node (node (node (lf 1122437) (lf 1157564758855909600) (lf 1122437) (lf 1122437)) (node (lf 89464347826474012186542088) (lf 14227767313) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117111478853827) (lf 9371954918371161194702)) (node (node (lf 84672462880915) (lf 3260715) (lf 84672462880915) (lf 84672462880915)) (node (lf 3288719399) (lf 16107618358) (lf 3288719399) (lf 3288719399)) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 10404368998033204142098) (lf 3342685) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015642742935) (lf 128658296356966) (lf 105015642742935) (lf 105015642742935)) (lf 8855378520966094717072) (lf 132507057873101)) (node (node (lf 1008894837821505680) (lf 13422862408) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 139100905971885) (lf 122610379350171) (lf 679987))) (node (node (node (lf 6198790635083801870468) (lf 3178761) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034123428) (lf 17046839422) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687948871) (lf 12987084341976316379168)) (node (node (lf 47832447000599) (lf 3522871) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 117661166649416) (lf 12819226791) (lf 12819226791)) (lf 6241755205) (lf 57731139051561)) (node (node (lf 4093878299) (lf 3457383) (lf 4093878299) (lf 4093878299)) (lf 3825639465) (lf 1531270608053633044) (lf 69826438324303)) (node (node (lf 55528088969251) (lf 1966213) (lf 55528088969251) (lf 55528088969251)) (lf 8523341855) (lf 12839366271999406604316) (lf 8590925880))) (node (node (node (lf 253969) (lf 3162391) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 109962437656616) (lf 129204227498147) (lf 129204227498147)) (lf 1646665) (lf 6913040483)) (node (node (lf 6715326495144419672198) (lf 3211591) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187619) (lf 136353669906516) (lf 3557187619) (lf 3557187619)) (lf 5436465223) (lf 128108474212521)) (node (node (lf 2214846491) (lf 3391859) (lf 2214846491) (lf 2214846491)) (lf 136901614280857) (lf 999917878962077846) (lf 131407411994799)) (node (node (lf 8412526040113556504708) (lf 12483354682) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228358193) (lf 53332690034775) (lf 2089087)))) (node (node (node (node (lf 1204359) (lf 8658083937) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 2064391) (lf 100617059360931) (lf 100617059360931)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 1712273) (lf 3178789) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 126455917625396) (lf 11611234469) (lf 11611234469)) (lf 8560262138234951729288) (lf 128108474179749)) (node (node (lf 7969714099905612644488) (lf 3539285) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 126458870415456) (lf 103915996881045) (lf 103915996881045)) (lf 1712209) (lf 130857723322570)) (node (node (lf 8191210140627843104918) (lf 1187973) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124085) (lf 9150562459341049888920) (lf 141303419347121))) (node (node (node (lf 73735) (lf 3195139) (lf 73735) (lf 73735)) (node (lf 128104447402149) (lf 15301640209) (lf 128104447402149) (lf 128104447402149)) (lf 7822338331541218279556) (lf 9371954918370892693662)) (node (node (lf 46732801155093) (lf 3309873) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 109963645616186) (lf 4228243499) (lf 4228243499)) (lf 129206509461699) (lf 127558852591782)) (node (node (lf 102814874558611) (lf 3440993) (lf 102814874558611) (lf 102814874558611)) (node (lf 855785096552431766) (lf 139653412798566) (lf 855785096552431766) (lf 855785096552431766)) (lf 5704933395) (lf 132507057823949)) (node (node (lf 2885984291) (lf 14362386518) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913244) (lf 999920078253801626) (lf 2040021))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 8560118009301034107016) (lf 102264782405656) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127007083520195) (lf 141302345490649)) (node (node (lf 84022336846697872777953286) (lf 3473723) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 128656283091016) (lf 1450033) (lf 1450033)) (lf 13758980293) (lf 136904835916005)) (node (node (lf 10805813403) (lf 3359083) (lf 10805813403) (lf 10805813403)) (lf 66524279119913) (lf 14832804037) (lf 13503516619794991923246)) (node (node (lf 55528894308389) (lf 2064517) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 123709890977949) (lf 17249018073))) (node (node (node (lf 647199) (lf 3375385) (lf 647199) (lf 647199)) (node (lf 129205167055019) (lf 123156577386536) (lf 129205167055019) (lf 129205167055019)) (lf 57729796874249) (lf 7181492323)) (node (node (lf 1253401) (lf 3408201) (lf 1253401) (lf 1253401)) (node (lf 3691405331) (lf 123159664394326) (lf 3691405331) (lf 3691405331)) (lf 7449731147) (lf 136904835670185)) (node (node (lf 4228112411) (lf 3539315) (lf 4228112411) (lf 4228112411)) (lf 1116994424628740248) (lf 119311441764505) (lf 140203773452463)) (node (node (lf 56627600613411) (lf 14228185172) (lf 56627600613411) (lf 56627600613411)) (lf 4228259873) (lf 53332690001999) (lf 1720445434923302974)))) (node (node (node (node (lf 1597587) (lf 141304359002337) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 10201735192) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1613893) (lf 140202833862815)) (node (node (lf 3422724115) (lf 3309863) (lf 3422724115) (lf 3422724115)) (node (lf 12685025453) (lf 16912908340) (lf 12685025453) (lf 12685025453)) (lf 58829979623499) (lf 1892455)) (node (node (lf 7969822190145161560200) (lf 3473751) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11437260579666835947558) (lf 16913268832) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 123709085573321) (lf 130857655943338)) (node (node (lf 6509830175) (lf 11275378728) (lf 6509830175) (lf 6509830175)) (lf 33539064504349) (lf 52232909905947) (lf 9445818464107210014928))) (node (node (node (lf 1122439) (lf 3293443) (lf 1122439) (lf 1122439)) (node (lf 128105521160359) (lf 15704342545) (lf 128105521160359) (lf 128105521160359)) (lf 8412670172896167501956) (lf 53332690051105)) (node (node (lf 99516071190675) (lf 3473717) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 123157785346106) (lf 7449600047) (lf 7449600047)) (lf 1053955576194228418) (lf 66527500755045)) (node (node (lf 120407194820755) (lf 3391845) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772813353) (lf 139653681234026) (lf 31339772813353) (lf 31339772813353)) (lf 6107586627) (lf 9298240007368016167116)) (node (node (lf 3422904355) (lf 15033475168) (lf 3422904355) (lf 3422904355)) (lf 4228341815) (lf 1810525) (lf 2072757))) (node (node (node (lf 9887797121271134814212) (lf 3162383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827026554915) (lf 128653061865496) (lf 58827026554915) (lf 58827026554915)) (lf 118211393151171) (lf 141302345474209)) (node (node (lf 118207768879251) (lf 3375425) (lf 118207768879251) (lf 118207768879251)) (node (lf 97318524526761) (lf 139651399532616) (lf 97318524526761) (lf 97318524526761)) (lf 14832771277) (lf 132506789404873)) (node (node (lf 10805813397) (lf 3506539) (lf 10805813397) (lf 10805813397)) (lf 8120639513) (lf 1540282755446358086) (lf 132507192090799)) (node (node (lf 95119098552483) (lf 10201653272) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 139103053766861) (lf 141303956185273))) (node (node (node (lf 1695879) (lf 3490073) (lf 1695879) (lf 1695879)) (node (lf 1053944579064430763) (lf 16107503656) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101532530700077006856) (lf 1876069)) (node (node (lf 10330428900450345582600) (lf 3195211) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339638579237) (lf 16107880534) (lf 31339638579237) (lf 31339638579237)) (lf 100949364644900102929465414) (lf 9150634525732254580904)) (node (node (lf 6375858207) (lf 3219847) (lf 6375858207) (lf 6375858207)) (lf 11584834534455804051482) (lf 136903762043081) (lf 9372026984762365821102)) (node (node (lf 30239724199971) (lf 14630838362) (lf 30239724199971) (lf 30239724199971)) (lf 11806492702015303909424) (lf 69825498701855) (lf 141304358887615)))) (node (node (node (node (lf 73733) (lf 141304224751857) (lf 73733) (lf 73733)) (node (lf 57727112241189) (lf 12214255633) (lf 57727112241189) (lf 57727112241189)) (lf 55531042086981) (lf 140202699612367)) (node (node (lf 3422773267) (lf 3522857) (lf 3422773267) (lf 3422773267)) (node (lf 15906349229) (lf 123157516910646) (lf 15906349229) (lf 15906349229)) (lf 12175256455500821782594) (lf 13208364209916567142438)) (node (node (lf 50031738724379) (lf 3391835) (lf 50031738724379) (lf 50031738724379)) (node (lf 11437260579116744491030) (lf 16107995236) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 132505178579145) (lf 1639370194860736556)) (node (node (lf 123705863954589) (lf 12214902838) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665309) (lf 12765570287955624935450) (lf 9445818464106941382832))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 16644186232) (lf 128104984289445) (lf 128104984289445)) (lf 56630151028807) (lf 12986944728738600452128)) (node (node (lf 1237015) (lf 3408183) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 16107651130) (lf 16040468655) (lf 16040468655)) (lf 7315497035) (lf 66527500754985)) (node (node (lf 981871590655615122) (lf 3539301) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825655833) (lf 16913465464) (lf 3825655833) (lf 3825655833)) (lf 46734814781461) (lf 1957999)) (node (node (lf 11476983971) (lf 15436128358) (lf 11476983971) (lf 11476983971)) (lf 4228309039) (lf 51133398294605) (lf 1135043460841767092))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 139648178307096) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7896134315035445444742) (lf 9445746397716005191840)) (node (node (lf 100615985488019) (lf 3547567) (lf 100615985488019) (lf 100615985488019)) (node (lf 797232803100295312) (lf 125358553464916) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906611405) (lf 128108608430249)) (node (node (lf 14832345237) (lf 3285391) (lf 14832345237) (lf 14832345237)) (lf 101717107875993) (lf 122609976533143) (lf 140203907735759)) (node (node (lf 99517413531813) (lf 12080701492) (lf 99517413531813) (lf 99517413531813)) (lf 1144019321196298414) (lf 139103322218653) (lf 141304224653533))) (node (node (node (lf 927837191354318982) (lf 3277083) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 100067638165556) (lf 3288703019) (lf 3288703019)) (lf 128107668906183) (lf 57731139018789)) (node (node (lf 119307817394327) (lf 3178833) (lf 119307817394327) (lf 119307817394327)) (node (lf 29140480991253) (lf 123159932829786) (lf 29140480991253) (lf 29140480991253)) (lf 16040730831) (lf 61030211084331)) (node (node (lf 12819112095) (lf 3408255) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 123709622493337) (lf 141303419363565)) (node (node (lf 88859811084653856798556166) (lf 15301927012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806492700915523780640) (lf 69825364451407) (lf 140754603065534))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f1c1aa8bf111de204440689b513a227144e687c90a461ad436286bf137226f439687590f2d23be1aa87c6907b1b5c355401d978e241c00e43f38db21e8200ecbc711de266400e89a5107a26b44c4899d07e620344e889c50f921ad435e89bd041a31a21f9c3f313220d7c5e3801d134a02fc6014989804600844c448ef803a26945e388ef0f9120f65e3883d120f30f463648ef979e2f1a41ec3f3132220f45e38575131a26d241ecbc7107a26641a58c77178e02fc5e98c62907b02fc63b8c25136200744d28bc7004a007c3de89a9176a241c41e88ef179e2f7c239498d9022318a00ecbc707e6264461e8999003a16144da856d8696319200ecc3d133215b44d6898d178e0fcc4c88045017e007408a811302ae308c4d480bb181a028c48688411172008c010834b0f8e0c2c1838bc3101a0e3417189a113a231044ce4c77987a26644da8bc710222f1c613c34b0f8d26361f9899100460084199835f133a26261718307117221044868c0d184626a2328c33b0f9115b64c68989017e0fcc4c88579008a15b408a811302ae30f42b284510ac6060403f8bc713322fc41a581a70ca218444e88c4f0d6a271416d879f059209322b6c3f313222f1c61e899900460084199835f133a0b8c18388b9108224342b689a918ca26d405f83f3132215e46134c6590221f1a4a0c7a1057e1e5a2b6c333178e02fc2b689bd12821f14408880d136a2fdc4e8494192822f1a5f8cbc718ca2fc41aa899498e708141964bf1978e2fc44cc834b18c92fc65e38c6510121f0c6398bc7017e2fc45f24c7590121f0a5e7c6c3179d31ce1a0899c91e3258c4784c03980631c635e87c298df183c228856698db0d2c4cc49418d6e2502635c75b0d5131a63ac86aa98cf07ac18b4c659012318e3e38bc7978e2722630c7531735317e2f88c5d87861fba62dcc3f17772eec2ab491592e6245262ccb7f0aad24464be891098af2eb449a43f3978e27241ab83f292831ee44dc43f392822f1c4e480230042007c3e389cd0f6e26643da89a9181a241c486883d108221c445c80f707e60c2a614c4410d312fbe1a887c692832f1c4e48357135a02fc010801f1852315c4e8894101ee06440cd89b50c2231645f789bc98b31f2435e89c517f2269262bcbc713920d5c5e44c2990122f1c4e484eb86ae1f1a274c4e909d52506438883d120e1f1c3e48811136a25045f78571137a1af44d24861868a1f1a41dc071107621824a0cbf7185123b64a0897d11d9315648389791259314e3a587ea98a304ec1c5472f8e5e019244fc843113d313e40687c4989b2f4449a4c4b88aa1592624c7330f4130863998c2097e308345f889bc988f199c34c4c458cce1a72621c20d0d5531061e98384987f17c43f74c3d8f6e273261dc62318731db43fe4c3788aa1aa261ac7eb18672f444954c31916621c25bac2c700fd25ee5ba897a985f22cc46c44eb89d61faa459c979116530b62b8856298571af43e44c299352309e5da89b1184b181c2b1493792f224da611c7b51399308639a806490ef24cc43b4c1f858a0e2a60ec4550acd306e3a086a0983322f44be88d690f325d443c4c17831a0f9260ac5730ac5304e3f784f50fd93046308880090b301c4093885910f725dc43d4c0f8aae13cc3f543a187420e12606c025004222762948546907f20fc44e4c0b8f5222c44be89649813186425885b4980f1d643ff4c0597a222c2601c9bd180308341964bb5804a00845da4bff96c622c25fec5eb0fdd2fee2f2856297f315c4291866297ef15ac308856297eb1afc3e44bf38d6e1f225f8c6b7179d2fbe30887c710122f9c4e24bd3901a2f4a5f6c36106592fae25985b497d317242d848bb908622ea5f3c7590ff92f961ac832c97c7151c5f0c84112192f7e21c856497bb151c49dc93b12c6242a5edc90d17b324cc45c4bd792f2241a5eacb87116d2f4e2b1861113a12f464be897a979f1eec4dc4bcd8c3615a25e5c43f0d312f2640687c6912b25c444a4bc78f562732464c375108b21144644bc58dae1d643584bc385ca2f060118021060d15b622a856c91e721044794bbf888e155c27a8698977b1fcc5ddc91512e626025dcc4550d5d23a64b888e8976f19bc3d445f98a6217e42238556976b14ac2a3456d8ada15925d9c7590f3d2ec643f88a792be229a5d7c8b1175b25f44a04bab883a1a1a5d4c6670d092e9e29587a8974b0a9412e4b9d8a122e725d1c76f0a1201fa5d0c2710e2d2e7e3a88716929f25f44a74b9d859601fa5cdc8190ff92e663348708972f14142d64b9584c20e1a5c9c75f172320543fe4b8f819a032c5c6494792c6251a5c6c1f903f62d5e5ab800697170f5c3128806971304ec2d84b87907e24ea5c2c0c706312e0e20e8542970307d418b4b7f96ea24425bec4df0e1d2dee41e88b306092de640a8b778ea61ffa5bac84512092d9600381d116c92dce2eb806496e30f541c54b6f8e221c5c14f84d300c92db62bc8564909b2164418c05710622132415c82b000d2dae259871496d302c45b3c00716cb015c415897510952d8e4be88bc96c312c45afc61f0b592d761e487ec96b711542b04b59895a10525abc071105e25dc42c4b5590b201c25a9c4110e1d2d461af8114969f03742b24b4d841a1aba5a5c3410f8d2d261aa8a62968f0d041a58a7e968b2ce458f86b71651) (ReplayFast.packedGroup 6 0x34a2674c01319d1306e3378c1a9a3b0da46a64cbd807a349a5d1c3691a8526d635d8cbc889700f45d140d18062034216ac08505a90676041819c83a7008c0e941d580460752069c03101a5033e01880ce83ff00cc0ff41fd806607f2100c0330401112601a8448884700d42254421804a108a020c0250841007e00f80408a2b021c28a4043803e010a059c021016526c61478d48811f023c68e4527805a26d2292c02d1361119601e846488bf00f422f4463807a118a230c03d08c110ce0168432809700dc02542df811e14920d2c08f0a4d02e601480b8817700a405d408d811a0b7a045c08b034906a604581a8808f00dc0234049806e01225d2c27f17492e7601e8b9c81cf00e407340e9807203a2075c03901d5086e01d821a842f00ec10b40ed807203b2217c02d085d02f601480bc85c3023417041e9805607a20d3c08b034d086601d8218886b00b421a4431805a10c221bc02d086d079e01581e683c700ac0f141e5805607920f0c02b03c1352e0148d4a99ff133c67f43af805a0eba6bdc5730ac135e60ec81df04e935de0cd834907f135d60b085e31ae7018c1d94bb788ba1aca4b3c97912ce2eda6b8c7ab15d135be3cc84ff0f4135b625887650e1d35ae19c8b8492ab258c4aa4d6988aa15a26b3c045022d22d64b988b492a325e44a84d6584c20b326b1c18707093586393872900c9357e134838290af215c0384d5d852609d26adc60b100135662f28800998311046604d57856e0ad418b485380ae24a44294d558bf6354e29885569aa31e8c34144d98f3213643cf482f905e001a6a7c26f0705353637785890fb1352e0518151017535260de81e69a8f01140864d45837e0e0a6a1c0450b1204526a0c045092534fe0fc86730d3534f621686949a771bbc2bb87d89a731d043f54d3784e20e0a69ac61b100d34ce0a783849a6314c456d4b6f93021faa39cc38b0706054c5b7472f8e621cba39bc73700c61ce2472c97511c934be10683289a5b0bac1e4837687c3084c19843df87c201e41ef4d2b8c0a1fba694c45f09f614243cd4d2787a22e72692c2c504e9348e2ee85df00c9348603080630755347e35b87c49a3b13642924c038cce300a68dc33d1a330bac68bc3b7062d34564b387a896eb00ec5ba4d138ec234461ea87fe9a1f0b6c3b0879e9a1b2ac45578ab5170714ac5c14d0b839e342620e893a9a0f0f6c4004d0585ca0b8c54d4ba7883a2e9c3418b8712d5340e1ed8625100134060e78d011979328e506807e964f199c3348b2697672ecc6518ca090af25d442b4d0197aa0c0a67fc411096d33f634c8c570d0533ee3d48ca30aad33e641487fc99ef01c4067885d12be21b267ac2e5060524ee2a1893b0d0d33ce1e9833099e3204c3fe490992e62422677c7630ff924e64b9893890e725cc4394ced99da260a65dc6670d7632ea658c66f0e8232c2463c8df118d33b64a3869899d7005c0528c9099d3005c22d80e70ad1339e39f871099cb20545f34ce390161f0a670c44119bf155c34c8cdd928e245a66dccad0fd5336640487c499af081c3554bd99042198a486c90d17b20c1266ac3bd0fd9334e36187c899a3031c19f8ca10786329418c4ccf8cd21a12666c319171e0c5a42dc85b00e1332e6198640926324cc4984cc9802e04ec6484cc787a61ffa662c6b50f85330e35a87c8998319bc34c4cbf85c60c0a65ec1cf175132ee0e786869973150c65bcbad120932d60cd8640996702bc1834cb183ea1a6a657c317130223064b988c0995b26044a2c973128932ae0e7830317aa2eaa654c98517c2150a653c0dd0229329648c89331189328e489897912cd2dfe2948441083a155c5bf854298b3316464c4841908224642ac4ca1818e156264ecc9d0609327e2948542993b24444584c5f901e317a64dc5d30b5932662948544832b06543224c9784261aca64ac2130d5d324e25b85ac992312dc2da4bfd877a2ff246ec98707f2210e42188dc991f12dc2d94c8d8e821a62645c6b70f8532263a0869a990f031c642c3b70631320e2e28c818a5a14bc5b34c238cd21c6c20f8682917b22f44be886e97670bac3d4482f92ee20ba521c199109b21340384a3f85c60c6225fc7090e0a12fc24f4a3b832e0f041fe489d815e227251ac38f07f128c652187ab0f6e1ecc51f8a1d14620d2c51d8bf31469291e1a582e5071e0c0a51dc7b7143a1eac51f834b18461ad451d8bb31792291a5d9c08f011a20545d94c238f6e28743d58c23147d212e425805698ff0cec3e34c7d8a5231ee057854498f31b0c20e868298ef1b0c3e14c6d9012309a635c2e9105531a65ee8682905b0d443e4482b905a20aa631c4410aad30f619987c698470d2c3e44c0d815e0c12601c41d0d06258649d85428e9f01c43a7885f125225825f8c25504b616742cd811f0246127424b8b6697bf2f5434248f592ea23d21d7c411099e10d21d6c3af00be0eb25e9c6670cd22cac3a88b32979f08341264bc38eba08443554b7388ba31aa4dec4df00ca177c39d49b589b610ba4d8c4db086926b63ae879e934b269458f49a9869a00fc07b49a595a21b1c53b499d933a2b343638a72933b1ae435d8a6688f7158c23d8568932b17645b949918a0a13e43cf48058ec220124c6c5850cc5241e22986a8803b00744ca8bc706aa241c4d289898d921f22483c01d132a)) (q (ReplayFast.packedGroup 6 0x2b6e56d86730cde365a56dcb1b19ca2c7a472c40909ce15142a180ad08d2130447249a1934229a456d8ad9150a2ba429882e519e2369c333866915c21d8c57149a19b3e36746d28dbb0f8236446d849999a9a26844cc8d930fde26044bf8985121224544988d0d1b1636d46db85310aae15645da8d2994d234a45734bb591c22ed42dc85450b36150c31e86410292024c20384bd083a021c6d04db795f234a45354db5964234a45384da1806a36e46db8a611b1f0b9447e4d8b94da2c1c694cd8b0f8d34365378b151b1634a24d0cd4d156e2ac456289a113ca2ae45408ab5156616e43f78dbd0a5626045eb88e1122a343464f8c990b3a166c233841b016202b46e049999ae235346cf8d9d0a5226644dc89fd161a2a3459285b905ca1fbc4c0897f130a242448a888511c224c42a18c990aae10242cd863d097a11a40568db4933314a46c78a9914c22a2c4cc89dd14361fbc2dc898112fe2614484891511c224c42a18c990aae15642cd8641083a107c20d8149012636e26c7c7c11b1e1fbc58c8d9114f9363e1728529130225fc4848915110a23845da85571b4a16e42cd84ed1b4105ae6c7880102d5370e3ac8b3a9b57237c4a78bf10e0905ae6a68dab156e2ac456289a113ca288c55c8a81156a2acc2dc852b1b7a2f5c4708d0d0a8632642ce859b08ce106c05880ad1b82222c488898512561fbc3f5864102d613bc15b8d8d024937062ab85591b6e05b447e812505ce36fe419887c9b7b2ac455b8ab50a5616e451189e5122624b44bf85570ab218f432087ef0fd6139c0b482b710762144481887f1b7a167449089091a1a150c233841f0a2936f60b4809b028604926d5cdab1b771eac54b4db9926e13b46db88fd05e220cc6d188f9109e1aec250871d12e936de333866d1b4536ae6b88dab0f562c8a6dac4ed11cb108447188e5105619cc2114db390d6216a6d5cd9d1b5636c63d58a7a9b5f277c6d6c8fd12fd36ae6a687c11b3e36446d2c7ab162d364629585b91b4a244c49685570c7a2f1c1a3808709ce00d40e7852b1b5619ac3368da1120a243c46f88bb0b3a166c67a811f024612ec6c84da18cda19ac33380350a86326420e80ad1b4136ae2958da985ca369e3d488bb12f1369645989789b4700d42768da18846001c4754d9f8f562bea6cec7ab1611366e2e18d99883e150a6cbc4a1106623e26c7c8011b1d36565458a890bce2a1a6c7cd931a9a363a6c9cb41142a1f0a6c8c39516cd363e6c28a7916422b0454a8c05877a25e460287ee9b1b21ec5aa4d8b869e2a346c4c6c50f85361e29885589b0b1f1c6c1c355069629826c0c7c71aff35fc1a1834f14fd35fe530833b14c535f61a787c692f30e3c4bc4d4d9a9a35f457f85fb15dd35f62f585f115d9353658c8afd0bce2c2a6a4c2eb062d345631186250025340627e8507092132261388738942b2c943628a7c94230b1416481c0941b08443594a0995522b044ef8b409407358438749ff80fa140c38b897704e527ee36b86a893ef00f401c856481d7062c07549f38cde32224f3c9e713df0ef43f749eb830e04f24f3cc5d1535278e334868293bf0f243f7462b80f218ba313c62b00f6189a4edc07700e618ba4ebc7830f161c3a4e7c18b01d102260c580ec80970224025435386a6298c19f8a4886a70d4c19e8a4c92fb28c42e8897c9367038c19549b1851a1c424d7c0610279268e01e803b0d65262e38789770e7907860de81e092fb16942ea897700c925e61728347039e0c0a4bbc70f05261c5a0f0c28f03c125d60e68ba892e71aec680401b938e006a4b8c9af12e125be4d5896e92db267c4b6496b939e25aa4b4c9b712d125964e5896492c7274c4b1495f934e257a499c99b126524a64c98928924726fc491491f9376247a48ec997123924664d1891891ab26cc46a407f931e01fa01bc027006d020601589b08097009c0254047804e011a024c0270091007e040801e80870204021401f805e007a021c02f008501fe4c5807e8027004c03f4011802201fa007c00f00fd006e504801a92e327cc00d496f93de006a4b6c9e3003525ae508801a92d327ec00d4965941a006a4b1ca150035257e4f5801a9267277c00d492993ae006a491ca030035247e4ff801a923b276c00d491993ce006a46ac9f7003501d603a801a80e701cc00d403d807a006a01dc03b003500de01b801a80ef01dc00d40398072006a02bc8d500ad001e46a800680e324a40384837925220da428c95f10a120e64af8838906b257c41a483392e220ca435c97110d5218e4b8886291ef25dc47b48a392ee228a450c975114122464ba889090cf25d4433488592e6221242fc97310bd23f64bc8d14829b25e40a648e192f2247a465c9791195220e4be888291bf25f448e485d91be21720bcc8df02f1234e46f88d2911b24cc491488b92662462206c963081906e64b181b88f5325bc3d4488992da1ea2442c9690f51220e4b287a8910325ac3d444f791fa13da206c8e1081906e644581b890bf22240dc485d911a06e20bcc88502f10536440814c90ab220c0a6407190be01c2428c85d00e1015e42a8056909f213c02b483990a2015a003c839000d20de41b8006906b20d400348339066001a6a1c669174d32ae3638caa99fb199c67e4c038d72300a5c7c031171d2e360198b8c9a531f1c58a4d27807a) (ReplayFast.packedGroup 6 0x3742d885b50ad21f7c2eb84130a021c4425b4e0f91b623342fa85f70b2a0b941c7834707ee0ddc1688d7d14162d5443d81271bf22f6c6d24e0d879a0f2c5aa4e0b899a0b7a50eca1d001e004c00889329c131eb44fe4e0782da026c0934e058cce1aec3434e0380222472700c01112c937fe3a08b2a8a23144432245358a6a026c2ac4dfd90fe049a464c8c911610c2605883089bf715ec5da4df985ca374418280ad024d369629780ad0a89303e4a388808c07180c60744f389e6155a5ddc6031776314a5e0c5f51781106642b841916a9050e0a18da49b630bcc4154bfb883a11ca537c6d7186d10664258419105d19ae336866b105d26a62f88dd68287050c58b8a6f0f561ecc5868d931629050e1728db1028629ec5a18bfb14ba0d341de8df490ef36e463d863b8a5a14bc4174477917221dc5f088b711e22e1c057803f083a379c4d4863b08ed37de0df827297f729ec1a38a7b05ca1f1c59f83bd08d625e46d0446b916222cc5e88c3f0fde2bec2f2857b0ac605ac06e8aaa82d722fc4bf83190fde02fc5fd41439b6205ac0a1846a9beb0e3c6174df38a522bf2235c46b14f937be1db8aac9bdb243464c4deb910624d43424a49824e0dda0a1c2e50f56050c6f58a791afe0d443d98a4914e237b46f787ef130225fc48a87c319161ad43618a7314ce29dc6f88a6b0a52155c47e84390cd21aa43a88a749be303746254def94e20d4452485e50be229ac06e85630af231dc5334ded8f6629c41a88a4906660b941da832b065202fc06e80d514d617c429485591226222c47e89850cce1f0c3f58a730d6a1b0c39f82130d52299c227891c9bd70d1c0a14c4b8af2312a6f4c21308ba37326f3c41d0d8e150c3d18baa856b0aac15a82249bc71ecc4fe4ddf8f662c82648c7e50b6211ee1c6811906ed106629684190a85050e3d58ddf1bc617c42fa85f70bca165411082e5077a0e3c3f68c2f02861c646f38d9112f225cc52d8af91bca2aa44588b2b01ba21142b483771672116c22e81190e4a1ccc648414385ca0ef41c78c2f0b2a1eac6ef82210fda1cfc6f185f10bea17dc2f28de919ea22c4459884511b20ddc1ba83f907ee04640a182b101060b3c16987c7167227245058a5b15f237943ce88571552212c2da80dd097213e423d82de9bd31eac6ef81cf1bcf1ecc3e38b209bcb0b945058a3d1bca22c45b18845063236cc04d83769bcb0b946e88305015a282c51e8db31bca22fa6d9c3191aae36cc0684de591960ddc42c83749bc7165411089ee978313a431e4221930222d41ca8dd105ca2f044c3884312fe232c1de838f1baa0fdc1bb837519ea0c141688221035e02b43e181271416378643e887f1066229c33a825e9bbf1f1c53c4bb1824e2ec412f4ddd883a152a6edc1eb13e519d62968675110930be0578d77185e0c126ecc2670e21375e29485589bab0e3c0cb83f89ba714a44424dd185ca0e5c6e4c0b1060936364c3884312fe232c4c088b505ca0ef41c7837706ea0c141fb8095024e0a946c64db19b9236c45748dcf94f62cfc1a787b91b222c8a6e6c013001e00ea6e5c03f08ed36c63da8a6915ce0d3c6d8468b839e1a2a6e4c7ab0f5e2ba242cc2b110b1371e2818cfe82d705ac6d2ca61152e1eac54a8d890f662a3247fc8ff0a2905ae0b58b171b4a371658a8a6f1b261ecc5864d998b7e36626e0c4550dae36de3a886a89b4b05ac6d24d9f91a6261a0b5c16b14fa2d0c235c7ab08d335f45a0416b88d205ac2358db71b3d36f63d98b009b7317142e18830872b0b941ca4db79afa11aa6dac7b3161114fe18387a30a7e1a1a6d8c7c50d8a1ecc56f4d9f9b3e2c2459f85eb1b4f30146d0c7ad16452ffe5ff89789b3f1ecc3d58b21160e17ac6024d978a5a14bc41545138b86144a6cac6c7175511ae53d8a6914da14ac2dc85eb0f5629e45fe8981130a242449885450a861f0c3e38bef0c7a1904054846b066635fc524819114ce15e406e81109b270d3c6c8c6c50f89362e38f805712b935361a787c49a1b1b245654bb581ba158a570c1f303de2d5a56dc50f0c7916ee2dd851293430d2c3e245138a2618f24ccc72d0f2d239606e832a90cf1f0c59c4395872a072e0e583028a7314e429b812116ad05ae0b587b3152e29ec3d68d7d167d189e466892117e20dd2260c843130d12f6337874111fa12ee4bf87ea8943142422f416b8c4e0dcc0b584698f5e1ed4210ca97167e100e6be8a7a83e30f341e5884c8373048c5b34087810e020c322416b82d60ed44cc81b914ca2a0456187ab1afa2b020dcc1b90806365420481f10bce2be46be8a6a8807367c6d285e71b3906e60dc8db5080629a4542840b9afa2b9a201c40315f229ac6be8a86880707c42018a611b122a52201c403081329b46be8b068807100c2b68a78880735f46c841f194de2c546be8a8a8373268456f8b23137229c44fe8b0d151a2bc458085b905ca14a40dc8bd711c223f42a285430b36102c05684bd03e2155c488892b0c7a139456d41f18b72150c25e8545015a102c4fe89b909da2b6a0dcc52905ca16e451789fd1372244c49685570ab218f432084e702d2102444188891102241444685450a86166c05780ad080611a4260842111c6219c47a88571056033c25081f1038a095c0dc44098b7218f427389fd13721024472890511be16742cd81230976))) (q (q (ReplayFast.packedGroup 6 0x161445589d3121a1f224d5c2e3066a0f040668318934f0e6c6e4490d934e003435a86bd137e271c3ac86a908be235630a881d0ff922ae006800b001225944cf833517910eae19a83b71469087e45582d4805b00340058009005a26ec0bbc7b312d500b617a8059132615540bb836d001a002c0048965133e0cd43e4800d0016002436189c712be00b401386ed1cc905de01480270012044c08b817d01d901664cf833505c6003400580091b4e259474889b7043e16dc02c8bee80bb106c419405b905e05da02cc2f500b60164006800b0012202440689c713a625ac02e83ab1cc6344c03f83d71ce90176006800b001201743f288d50f6a1ecc39289ab1376270c057852b1d0d087e006800b0012369c4b2899f05ea03bc1b782e3066a009c0158e95135602bc48688d50a5620b43e385450d6a24144878b6311760c1418383e9062e07ac10f824b132d2436004800b001a267c19a82e31b4e259474a89ab12d63a444db82f500b601642e68e97101220344e389d30c1601741c683ab121a25c4608837d0b61017630585cd001a01743f287fd0e4a1d7c6494e978012002c0068da709d6259274ac009001a002c3da896a9d2713fc03f4e91801a002c0048da712ca20445f74e8f8ea6006a486c0af121a31f26d3c009001600347414477815e11da07ac0f5117a0c6a471c1cf0d8e369a423c2170d6501063a38856803f238c423801f015e0102746c5010d653a2e04a81249d130e0c16082749d0f19a433fc8890f522f8445d8547060e19fc3e44e858bd61fbc2ce83b502320e12741c7ab12d53a063338cfa9cff031c0578e349cfb22143134e7b819a156273bc1391cee16d273cc6210b5939de386838a9ceb185c4004e738d8a1f22738c8170ff939be2bc85629cdb072431d4e6b83a20e641814e6984de1c42733c3c3062d399629184929cc718545c94e618052009c0d081890219397e3b0875f0c2e01fa72ec7610ebe01fa72dcd97111e074a72cc6a90d5e1d7410b4477839e11dc1834da7883a2eac18387a31b4d327629480af193a328272bc19b18fa395662a86409ca7107c20d8b669ca31ba400d4e4f8a0616ca726c0d90219392e0868e498302069a667c1d1199d391e030805f0e7533762ad8cdd0d3923b647684749c8b1ba42494e43888a111c5ab43a9874e0ea40324e419c6e0c6271fc90d0a8d38f629184909c77103c2324e398a46199271bc8fd117d38d618c8b7b96f622fa719c38505220e2a718c2ad03660972717c3191c3a0f0442b4e2d8d0a38ae3d283029c5306040454e2787a60e0a516cd8d0d0525a65168011001e25a2712c5b10b6a058426880648cdb19b4173888496cb07245b24e238cda0b9c47e4bdb860a2f6c2a24e218c461db44034e1f8306039a0bbc4f102ee2d5270ec31905660c6a373c6e7008a123a70dc011002600e270cc7510d55385e5ea8e049c2714ac2ce4df98f6a2b9a6fac1af0502097a6f2c5471bc32f844444c0d869230326eac479081e10c26e7c6691955207e6c8881e9b4f2f6c2a34d918f562cea40fc81f14ed36365c38880903f2ce440f8b3a99db015c481430985ca0e5c184481f869e36443d98b1e81e324544848dd701e23262234cc3d0655050e2348143152e33b440f8a9299db11a454a8d8308d21f1c54a4b5d8ce607bc34d4a098822133c2184469838a050c5a18469103e2cf2234c1c508d229f2235c43b08d508860cc814b0c8107160a18221038a2c5c40f8b1290b31d2c21f8ced18a511ae2998556872b0d246fa41c5838a050c1108a7b103e29da0e2c22105ca050c6e781c5141e290457483bd071e0d1c6fa8a5d1b4e17ac2fb85f50be22bec2358a090af637445558d8d16ba05ac465885885a314a42ab41c5903e07141728ae5160a281c4e28a391bca17ac29585b9077a0e3c4bf8c051196238458f837517e2166c1288b31092a1cac38a41c58b2a384c70b898112fe261c4658843116a0b945728a07138a0ef41c783471baa0fdc1828cf506ee0dd41ca82d1012a07146f08df89c2f16541728ae5140e28e452c83bd071e0d1c3f78c3f0fda304c2f28af71bf615ec553816b1166232c6e888589c270d347094e158e1e1f7c2d64b5b8aee2d6a709ce1315c937965fe8b049b9f1ebc1104a098bca17c46fd8afa8813140425b44039bca16b2110ca091b0a29e41a38d85167e29e41108409180a377a110c4031b9e36145738a790b2a0882707c5bd1c1d384659986691641373e3da8dce9c1f047c2ce4473807e11ca6f2c1870b65130e32284c30c81371610a86b29b031254387440b841e0ca205cc151014602e2201c40b080635f63da8b3e986f1afc3e2440388161ed4201440b881628266e28b1693bf1b4461b485985ca0c141bb8375015a05c442c440b881627bc204c5eb0811102e20589ef1c2218dc2f285b705ca16c408c83bd071e0ddc42288d7068e0fe2205c3731c1e102c4ef8a091afa298a205c40b1b0229e2205c40b1c2e0d345f78aa9079237d2205c40b0be217d42fb85951afa2aa41e4833716ba0e3c6f24e0f9c1e38545f78a789c2b385470bcbef15cd38561a68e13877a37d61728df49c1f383c708cd8514f1383e4f7840b02860ef43f68e0f1afa28f2707ce0f1afa2cfc45a89791bbd383e39f85f10bca0b944668e0f072e35f41ba8377167e296c57c82510232) (ReplayFast.packedGroup 6 0x2bec2948b2d0f5a2c8c333832906620d843ea87d306c629ec02389cf0d76338400b8ad508ca3cb6247849109aa10d2793c81b1e4e3042795c6230f621eac54b87af15d23cac2b08bb50a1229743fe880907293cae31187ab0f9e1ff4794c75f16753c9e51885730c22158c3fe85611e4b06245ce40598c46200440387cf00b13c8e022824c9e430b245014edb81ca158a501ca311405333e51886251a2a00440078a21007600e41984027869a009a0e2c2f50389327619f8eda91c70b8c64e47738e3a333a3b8c77100fa1dca23bc6c711c5009e36384768047008c0134e43806a390a0e2c7e703892b860198ae09e3f1af46704c9d867232720e5c347039525d635d89749b47101c6d149ff8a1627fa646c66f1919386e3ae8e1a9dcf1d8c3594df7858237da0e3c5011dcd06f60de81c69c3f029470f49239462004400780131245241e4838f189e3b28c43b6844b16ea1aba75bc0a51d6d3c6e3ac8b389e3328c400780130022268a78bc18b06613c5655587ab15513c4e53c820d16552dd65188b74940700445014f1195d22d0c4d48afa9e1f0f246a44cbf866a32fa521c19714853c361e983289e1703741ad832c9e13005c09e4f07815e0ce41824c538bea314a782c3c31a453c0e0de81e29e0309c43884d5197ae24dc6a84e2d926e22cc7164eff8b560e12154c3f907fe0aa416a4d519aa2150a18dc2e3063520f63ac883c9ad70b8c6b54efd81d23b1271dce451c76124277dc4cb098a191a143c28705a914462fa85109df3203c77bc5f71deb0f1c3f74ef38cce1a6a778c1e903813bbe1e186670d7607d4766869a9ddb260448a8dd69dd7203c5a54ee9901e17ac62e4ee78826118262fc91518bd3b9617183049dc714c42fd8c6282e71fbc0b985589dc30d0418e4edf837e0e2a76ec0c50c0a1562279c4f509e5180e4888bd10c053b6e1e18b849db312cc2d64b4d8da62d3276bc331046e0caa6bbc3b51aed3b5609d838899db33b428a4ed392021452768c52919c13b3e09d85b29d9b32b43f64ecb866e25ca764c8fd117e2e12050c117022a02840764ec7892238ec2494bdf8d8e073c5ef89789d8b0cb4732832a9d8709c438a439f873a0e7c0324e8187aa1dac4034e5f911a2612727c4df02c20192335c8e10b36384c3f784ef02de02540a282b710a2216c5aa887f106619ac09282f111f938ae49c88b51c561a1a712c5230afa196a70dc6d91bd3082c3554a2194420044007801312d937364068b429a2f2b0c68b8aaa9b4f393c2d84c558162322462a8c98942f285c0088013001e24a26b0c2e31d01348e1718335062d32260cc85c50c8131a620e8c688013002471243a980120ea2610c0091c352d960048de8940700246e649f78012322203ac00900e9276e00489da93a70024501497d801225f2039c00900e500e6004803880ef002403b403b801200ea4e3c00913ed00f6004803c934700244d1472f80121cba4dec0091a451ce60048738936f00246b04995801226f243bc00918412126004899480cb00240324043815e066c0058eb301ee21dc4248042921b1cfc38145818bf61faa15ac581021d0a2626784b4839b054c09e41c7851e09ca013c41f08362d92006c667004e00340e381cc801b2ea44ba800c839b2b845aa8225051220c20e3c1f3056a1a6a014c1910cc1009e0e6800d838e2d9a005c1c905ce0c1a004c027121a003400580091b4e25944e388091d8626dc40689d31cc600a44dd8e5f0ffd3b0e40880269d8314a475fc0af17b939a63b38e689d7b1d8c3ff4ebb902a1ffa75cc7510e1d3ade0c180e88f031e043304eb58db2310a5eec6c7083a2f744714eb3873207441854eb18c3a158a757c4610ad105e609083bb02f13ab616981cd04493aae160838a9d530394198499384320b244c94ea78a9a16c2751c5311d45238e0e788e30f4a2eaa03fc7410fd900a603f80289d4b07ac1254ea38bf61562750c19b01e5009e00680090016369c0134e9f934e212a245c5850915362605f89be93970f1c4264027804e25924dfc3b5065526ee40a8800932f14c42f38558804f009c3e3417788823372013c027139500ae25887550e1d009e1998177137600a4013802b191626fc6c48997041a33141254d8982ee36244dd4e9d81ba15d42b24e9b8a52156a74cc5ad1d2f142c3874e958ed2187c40342e1857a0b82749c8070f0620020bbc00d001600240bb4e9181ba15d46124e8787a6201a03fc3d907b601fa732c2c70431398610c833085670acc73041b5836a06b41814e61854e0fda4cdc2ef0a5e23f2014c00d00160024014899b1cbb1edc4b54c5f9302317a0e5c39903950a161cc8303050a0fda358c20b0d6139063da88289397369c4e54c7f8ea620a24cfc6d90d5500a6004800d001600a474189ca805300a44db881118fe267a6e4c2e3066a2dc61db8e40946b09bc1c540298012002c006896b133e00a44e98009001a002c19a87ab179225924c9c2c10e21263e44a81fe80b314242b0402d85960f92014c05913260024006800b005a25c42ba8611102e1ff440082cb146a00a407e80db1d26198a014c575131e00a4013810f0ace06845ce4a3580b2264c004800d0016398472e801a938709bc5b8490d801a002c004896a805b369c01648ab84ea0e22016c99f0aaa01644c98335001a002c0048965005a)) (q (ReplayFast.packedGroup 6 0x36ec54a8f490f861f1c7c08f85151e0c545458a97059636ec54a87b3151a1b0c5498a830eb6148c50e818d02fe2f641ab858514950c5639f86b51b762a542d08a99076a3d242f887f11302245454b87b50f662a14546852913521b142ab8a9314c210e43a886af152208343348a7f062a22127c3c18d030a16c27c2cdbb152a3d247c24c5b8a52316a7c0cdbb152a3d243e187c70d6a3e045478f8599162a347c1c7b3152d3e066dd8a951eff3dfc6218d829eff36ec7bdca951ef30d0453f4f75946236ec54a8f490b421f1c19987c30d6a1e5c3cd83411b060d5c53f82dd1496310c5478c8b0d7a2a3454187b3008a20942c28493085a1a4c032824b03460c9c08a45a19e9236ec54a8f750ff61fe47bd84fd0b421f0c35a8797152516867bf8a7f1b762a547ba8f7b09fa141c3fd8f490f861f1c35a8f790b42360c1ab8a8d151e292c34886bd150601142464f7f9b762a547a48b4a9efb2d143e14f7b9ee629fc7ba8dbb152a0d043fd8f49152e1ecc5468f790f893dd66dd8a951ef63dcc53f83411b762a547ba8a8f152e1ecc54686b71e921f12448c891111d3dee54b8b9315253dd654b8ce515253dce1ed83d914393a2e71888a11095168635a8dbb152a1aa4621845314c21b2454141718b42166c0b88e8a9e933d2454b4f6d8ebe1ff27a4cf6d153220246dd8a950f662a347a48f730ffa0b2c549875917262a3c50e86b71ee93dce7a487b3151a3db454c87fb1ee63de66dd8a950d6a1adc7a88a8e9ee736ec54a8f6d15323d247b9818d07b22874408861515153d266dd8a951e9220445454f778dda1e827a4cf4915253dd61ed8f7394fe3dc61a087c89edf0b643ce4f499eda2a6440488011e921ffa7b6cdbb101a2a527b5cd7f0f913da63078613143936ee3d88dba9ecf03840394f658312029a7b1c7190a1e1e5a71dce3b1462090c0234e0b89f2382a7b0c28d01193d7e36a8f509ebb15dc0e34f5b81c204dc0534cfd883a33f27acc2150d553d5e1e48f5591fa3d4e4bf87f29ea3063435586a91e9f141c5ba4f4d87660e0a7a5c29b07051d3e3a08eee89df2f4446f87ef0fd6166c15b84ef0e9d3d2628586170ec228727a3c4b11e8b12cc22f4f43883a110467ec6b919f93d062948c029e7f1ba42c184889e7b2a041758a7e9e77134425b4c85866a321279bcab9039e2992531c335068e298a79ac18907b93cae2da85ad02aa04f2793c05f0bc53a86052813c9cfb28c44008f250ff93086518800f184101663d5805910322cea5b4c52d03922da272ac3af0b6a16b40aa84db0bc5333620d8ccc996f066c72a8c7a98c308241944baf815e0d2475047d3834e06a40ab804502251ce6518826f0e7103360ae83b280b31eac0668b17165a1eb459186671482283c3d88a970f5e2ba46c88baf0ffe200439f850b0ec2179402c8f2f15f6062c0c08621030e14a458485b916fe2b5463087d30f52222445d8be118f6326464f8da514ba02a405880230b120c0c19981108fa71eac797818703161ec454b82e305ca2aac56187d306560d841c581bf043131861c683851e6d2ebe3d58b170f5a2c8c33387b1152e1ebc57487c11e563c545d78f3905c60ed43338a41141e273419a838f15860f54797875f0ffa17943118ecb15f52ebe3d887ab152e1f043d68b230cce2c5c7958f1505c60ed43d78ae918c22cd465b87fd0e7e0b2c3af8f2f02ca06240c283351cfa2bec2b185690af615dc21c8a5d15aa02bc35c8305175e1a6273ec33505c6199c5208a0f139a14a476587a91112179c2f788bb118e2f845848cbf134e0c1418b85b10392074405681fb0b6e106265bc2e3076a199c2f2818d1cfa3cbc27186230c3e2bec58485290b721ea46b08b7f118e111465b8ad49cfb179417183b51482283c4e68d1315860cd47658afb0c362c242dc852b1cf93b2e2948cfb0f52111c22288c7199931863e087ad0f562c8c3338b171e563c543d88a970f5e2ba46308753031a3c9c7978d131d953c9e2f287b10f562a5c3d78ae90f5a2c8c79a861f0a062bec584870f0b721c645bf8f269d9731840c685e50ea60b8c333833507ba01f416187110e3225cc53d86eb1a1e023c7658d1d15f6297430d80af16120c142958c0a9e570ed43d58a41141e27343d88a970f5e2ba41ed83d907a63cbc561875f071e3cac17287fd15f6179430f85030a522c242dc87a9110a234c3138375166a094438b4f3187b23cc279cc3d71e6f0e3c5614f358c463cce3b487fc80b31eac40080590c4a3cba798c76b0ffd32de1718a41141e27346668d6b066e32dc53d4f2795aa3b2e17188e314ba34747658a7a9cff0b2c3ba4b8588a2158245ec33505c6031c057819b170a22f40794cb79a3a2972066c7ab165a206c79880cd0ffa0b2c65b8dc99e523cba65bc81b019a1ff439f83b50f563c9c57d87b1152e1ebc57487ad16461f041ed817f07ae3c545618d05066a0e3c65b8e7f14b92dee5bd8b84996f199c2c3865f0cc616dc6e48ad508821ae420e8699196e327a6e4c523167503363d787ab15d23c9c57d85290f5a2c8c3338a41139a1ec454b87c10bca18540c68f2f05460f641ea8f151586341419a8dc9071e1ea447e80cd019622ec4898cf50392390c2ab4f318f56206c3ff88010c2a185c797876116753cbe51880110026003c4b547d3946217943d787ab15d2) (q (ReplayFast.packedGroup 6 0x2c6a2bec68d0af9413657c85f1162915f62be904b8f6a2cea2bec57d075e16b42d9860906fa2cec41387e4a08f1edc59d457d8032187c823857d0f5a006430f90470afa1ebc30f9049875e16b2823c5ad0946410a2bec68d0afa0df46d3457d8afa187c2d685050ff9411645f87c31552296c6b58af88afb187c1e9807b0032005441485ad0946140427c83af0862369c2be85610f7a154424283810266197407680650116044c1b6824504820a82821c7b520831a3421a503f874a019281ec33306760cb4510503b826605741c4503980ca12ac4e95037873e2f6281ac2c707c940ce0c180a501d911c6220852908e223cc4444227839e0d1c113503183e61d1434d4ffd80223ff2817c0dd0ad12da65d58da50a962da42a1502d9b4e33fc2d9502b8eaa1d5c61050278f3a1e5c15c828d0dca02324c6c5231319400e3b188068da71b4c35541b9823e06e27eec4551fb934563088ce4999f03541b846a7830e0e2c6b1829104e9196632c86230d4e1fe43fa8ccf176f085419890030abe2832353c6590c46189435380e3001e0f6467646a78cb2188c31286a70ffe0f6478c46a78cb218943b787591a2a2edc00d46598d4e196481346a7802a3fe435383d907b63fba353cff9100e1a9c7bc46598cb2201c80683e1201e15a232cc3d907b61fdc5db8fef1e3201dc32c9029864e1aca813cc3b10021ff480f83d907b61d645db9025801e006a811c0dd0aea159c60887fd07b62e7275dc7611d7540861048330a03f0f641ed8012a03b0824197501586be405280dc6df1f51406630a8e70a0133fe431290088cb3004c22b86589f531db47d44bb9841a2ee280bc55f066140561ed901381b20cba4cfc759133d4046259870ea01f116c01e500d81ca3f62805c013003540267fc8623001d400e80483311ef23f648018038a0130f6c7544fff88ba32f41e783d11e313fee7fd8ffea00f3c8435750058d661d6c3ae8010a007116c3595001857a1e727ffc18d0a160b2c7fec00f0026258a7fdc50b031a0b2c0084ff981c615a27fbc75b0eba30827fac79f0f2e0a640464ff38c4a039435385689fe30d646974fef88b61174007803c976f084c008876d176d3fb60ac808a9fd7004c007801112e13fa61ac8c009fcf003c7f2c01100353f8e4088aee9fc30d646304fdf8d5608544834fdd8dbe1ab27edc21507b20ca27ecc76d0ede30827ebc04b0b16044a32ccd150ad10a06089810d029e069c32c87fc83ab06b4156828103a930d661a86429fab1adc32840418e9201027e9c7930f160a82448c5b10b5a04cc255806483ab07fc44881d49fa30d8c1b080469abf0e8c6af4fcf902e30427e6c35706822932714c6651c52196a66dc74119b627ca7e5c9790cce302a250c6ab09421aba136c26d00213f263b787fe9f8f1b444834fc5874a0e8c0324fc3892e21324e7c3d31e1a201c198835f139d07b619e82ed03da399a7e0c7ff10020b14285800e9f7f0e047c64fbd8eaa1d5c0074fbb8e1e1c5416287551c053ee67dc8a710d7e2c6a7dcc6b70d8a29ca7dbcb230d8a29ea727cb150b722c1a518ca311c9d00265188008875328c41d44b6594622d924fbca3113ed274e51889d2802328c4008400f9462003a009ca31002534565188d148e5f28c43974cbd946232f24deca31137926de51889b6932b28c44ca4877946221da424ca311091112e518844a808f28c40234049946201225ceca311739019651880649f6b3ec47d9cb230f562c827d8c7b30f5a2cfa7d7cdbb152a1eec5904b8d8a5a14bc5c64fad94620e0c1c28269026601927d5c6d70eb63ea622986ac9f4f28c4501800f0026004401e86ac9f4b1d6441e86a908a62dd2653c35f194d3e8e51885d50ba201927d0c32901fa0cc27cfc84f0236216a7cec35f11c93e6e40e8c109c0328c40098e00994728c430f8621194533b63ff8f210661069632f866309ae06921cfca31073d0ec60b083b0844318f41108cec8f0328c40328849094e16b23bfc77f0f01380e51880131c053c96518832d0d5e3c943554f998a0a3e5e2da8bcd0b5a3e560aa8ea09ac706346b143e7866e07d435d8667039e1a1c49a893f16c6227c45d8317044a0f9c1814f938fe232b47794f918ba216ca7c7c7150e1e0b14139491994620044007801312313e3616182729f1720345994dcd9b9a2cfa7c4c80d15813e16280841309693e0600c84af04e93dfe36e86aa97731b7c5dc4f7981c60cc27bac01701d13da63b788069d43060c7504f238d9a1aaa5ecc13307112a1635b8a8e8d23183c5c243458dda3c8a18aca9314620d141658315150e36ec54a8f490f861ad43e38691173a28742858b730ac22a3c35e8a830af21682348c3331b762a540c681890ac615a41ab8a4b0af22a0c35e8a8f0d4e0cb47bc4345868a0c545438dbb152a3d243e187c70d222a3c35e86bf150629842d083330af201141a08a7f176a03740c687d302291a466dd8a951e921f0c35a8f7f0f8d0d1618a8a871b762a547a487c30d6a1f1c1a286911efe2a3a348cdbb152a3d243e187c7062a2a1c1a28a930d6a322c35e86bf151a2a0c53085230ae23dd43488493008a16861ab8a4a868b28c45498dbb152a0b2c7b48345151e1af454185710ac23c942b1434585963da41998dbb152a1d6c50e81890ac615a42ba86a714960cb41a28a7e862b) (ReplayFast.packedGroup 6 0x2cac03f8441195a3232650d05b15663284527505985ca0e3c1bb502d821e0c8c08b46f582862b120a8c07d07b9007600e8151043640b409d90a30b5a0df43da813307023e1c20b86b520b241bc1f2802d206a0af403a840f084e10a403282a120e61acc85386f503be420a853c6eb214d42a63a087f2a14f1ef40f2506f87aa41ba82cc3cf07a64164852c6091e5d41663d79058a14733fc208807682a300743da81509e6f3cdc540508f8c32004c00789c6a093115c01e49db88f2276a0a8c01d0f5e00740a886b51b9a2cfc84587bd06960c524edc40f08bd197605280e88afb2cd43a08b2c82a340b40c281510c3e1fec3fc860b04f63cbc140c2bd0af909ee24084d505bd054600e902d030a086c2d68cff099e141420884f900fa1404218807704f6120c24280a5026201943de87af0ffa05441ee8185014633e432e808b05020c8484741518f261bb40f283ad054100761d78151209241d43e68151075e412400e821b13b616b483a87f920da209c304909a93b705441d790490b5a41d43fc88090bca1edc00e906d04361e0c3c9882107ca276c00985b30c320e041be81331a96069c18a90a3084a1bb403281e50541428e21786b50b16428c5939057a14a1f0c82b8ae716662b4c57c87411da142965a08b2f18e22b5a851c6b50db21acc0258327021e41745738b2115a629e457c8a5b21430d1c76049db875e10cc24185b30276271c4ed5075a0ea1f92824d0491675427e36e8846a093086c00e9049075e41b484386e90dd610cc21b801300c616b428587cd212b02343ce5049a12a0ebc83686b5209216b40f1909b80264092824cdcd0d6a41240f18013001e380421986ed21160d547015095875e41b4837cb5f1e5d00760a883af20da10bc1da86b500fa0b2c16383d5057a0f3c2d985ad06fa42543db87e50f560c5440486b3213a219c40485e5085e1ad4410862f213602fc018801d0aca120c21b84b90f8a28f45738b2116822ccc5548b2b05c601fc8378cdb097a26043b981f91b2e22d474f509d86960cd4554509ba0aa42644c087eea13323043e28a3f15514256843842f082e1ad484a90970d661ec484150979b9a219a84ac6b50f3a20243e69060a1171f1459f4151875e41b40a8908b07c5424e433880b967a2ce44058b12a1170ebc8368b5f135f16cc009800f135e10d20f1c60920b105460a887ab00f20ebc10d85b302a23c2440485ad21160f7c8448483057a0b2c03e9087085e1ad443380a30d6a1e743768809104218bc2b283231d42017c0a981e3062242460a187c31581422e03c87f91e131f943db8d2102a63c2421a4151875e16cc2d6908b1675028e0518150a11f0d7c35986f2a11b234c3d4508b80f242242428483057a0b1c16590870f3a1ba435a87f910122cfc1ef88250c0e194c3e28333065a02940748151022d42262198437002e26ba843c48109aa10da842c4d50f3910be23c840f0865086e21787af0435420e828868f8dd62cea10dc68f085e1ed410d8f8700220f3c1ea86b51b9a2cfc555908186821f1283ccb4b15591a3e10d8f8700220b0c5ba90790d1e070283cd071085e01e416382c320f2070400a902d027a017c3da87bd03d21bb459d507980f2006400a843100c204f4816457d8f3a2cea217c21b003215f483c868f20fa42040088139031a16bc67f84ab04e210bc38886d10dc61de2840c2c720ff09ac0e0507d87aa0f5c00850798afa086c00c8435075e10cc030806309aa120c24285ad031a00445ba826b20f21bbc3748b3b0f6e3bc283cc18d00220f3c1ea826b16ea179400a86b520e61edc05d81c103d2090437690790c5e03b40898e2910122b945498b3d20f62be45548a5b0a520b8c668507b9f9a1f1283cc6070b66209c83bc37d0fc941d61be85b2a0e71ad46e690608afb1a342be47cb8f962ce2838c2cb05861c422bec019086a0ebc030857ca0df24d45e887ef0f8a2d022bec57d20db06340c285ae8afb00542be4f9387b60f64008421b84363e4c03d807d07c505460a8813ca0d7050c561505fa0be2d0a7c9cf930c3e16b428287b50f5e1ff440490698d6a41827c9c68d1f25419e089811502ae02ea832cabf15262c4c1ca8a58a0c72b942948af6a0b72acc2948ab09f27086c03d83af002a006421a80610afb04f42d9421b8d1a3e4c3d78f930f6a416c2be821b0c121ed435a9058a0c31f0c59f505f967e202c58b505b8afa3e4c3da821b00321ad42d684a308621bb43da87bd1b9a37fe82e8b3e9aff35fc3e24da7964e416c3e182b59bfe2cca10dcda7026601f403d80190d6a0f4c30f875f16be2d84251850109f210c424184850dae1bb42b08b2704360ad4822c81d0cb50ad600a83d301da00642188381076a105c0d387bd0aa22a5c0e087fd056a070c404904520ae24dc3438b2114e235fc61b4f938afa00647c986e90dc210ca7c9c68d1f2541766c187ca9f2715f400c86b5086a0ebc219806309aa1b5c3768f92a0b71fb44c089390d0e1f0c5904f939d8601f42d985ad07021794304861f0a163e4c0e081e90f6e41665a18b3f19c62c5a7c9c3b503d602343ce880920aa415c7c98cdb16393e4e7c987410f862cca82bc7c3165541563e18b40a0a70234412879ca0a32c8c5968a7b15562a5c1f3c2e307cd413e5a18afb0be22c5a2becd910af92c9e5938b1d0cde))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc10586b28ca7201c32985ac9017427454946538a0a33fa0f1c6ed21e503ae075852503c61ed421a83af00c216b42d984030e1e3ef44f5455187862a6a0d4cd9f06e9058e136871081d740b40f180eb21a21bb40308063099e437c2d989eb002a3e3a075c0eb03c6007435a81a909021b5c0b18403075e1ef42a883ad0f06194c306880a8ca7373435a90e321210eb620184ab00f206442d8818b0c1a029c7d09052832304b409b8fa100c9058e6e681630e7e1d5c7de87551e4240ac7fe80111c06248c48f83311dde28820b1cdcd0e1e1c4425884ab075e09b43de8551075a064403a82b904c61e740328825026216c43298162999f0cc41948ccf00710eae2d690f90b6506a65048eb90ded03ae81680ea8323003c7018e01143a364c48f40eb9cc200740f18f6b090611e4862848121b21bb424287530d6a43243878e93075e18842d587bd0aa20eb41b681910142058c0759039014e3764875893283230db40c881a9022602fc6bf8ac114f22aa454a83b7067a0eac84c88da9f4337640394e61803a078c7308f6b0906120486c86ed16c21d4c74987ff0c42275c38883af0b561ef42a883ad1f4240e46ec8263132643527d0c05f02c637dc7d081a8a1d7247448f8d9312c93dae0f1875314121c3a79ecafb165a318c56a4d059a0a3cf2730c6d71d7a28244eb41e3a1da149487887b5075e16cc0c381e310423c220f1d0ed0a4a43c487a84830f6a10d41d785b300c21b5c0f18b270dda11e42f2801d0d6a398487590fb0f6e3dac54a89c9141628f45608a7915522cac57c8ae71a0a0cdc1e48ecaa1f73a842b24e618a4a1ed41d785b3086a01844f58015030e3a842b2862f00fa398287cc187014543de3db8142a1eb43b4879c7b5086543c62d687b5075d43be19987c4a1db078c8394cad995a1fca875cb4114fa2ab4874c3430f91439e10a8330a1cb0d0484e8a7ea1c7120c240865a9e6f2ae455e8f370cd21a1a870c56b1849437e504843109b616b2869c3bd158539e61de8abc935f073c54b41e3803a078c29287b51d263aec1d786210c3e26ba292c5d30a49078e73c84830902436486986ed003a078a86ec61f0c423cba86dc00f02794366305881d0cb630de2e4852483c7078c8648b3f14f62aac1a18c36a1a7007474986210c3e434c75d90d7940643566108330a1a70074749860b1f2343248344e79803a078c504843108661bdc030806309aa136c7c88b5f1cf216b4051813d1d42182c00a800f04f21d8416d82cd0f3a08dc11c820910122054724810d16462cb459f8fcd1a3d078e35a87590ffe202440a9060803b1a3400e854f03c6007426d84370dd23642867c6090a1940b626d854f0869078e34681e291570b0c15e82a084370f3c45541e3803a086c0f186b5205a173484983d30f6e0c54861d09d0f922ce2816c21b16753bf61ea861f0025086e10d854f0039086e861841103c6007486a884904361d3e1348714843743540f1801d0bb2173426d84370dda1b5c2428483210e430c20784110436434c35a874f219e0f9400c801707a2069c3db80bb205a0dc477e474f879e400440487c316422d045998a7916561d3c55450d583c6430c208840f210e41cc869c3d507ae004c30f875f0a19430e00e854f2185434637286ed0861086e0c6821aa19f433c1f28189031a159a867c3d10ac21864866c011211d432e30d90c5173a1ff2864cb1710222cfa863cafb152e2aac6b58a5ca18b186c2b050c3803a43063468524a17f0e042da50bd831230820f1c68d03c5109e00b84b3084d42ee59e880f162542d685a8b3ca173173c03250b795d214a457d50b395ce2b045998af916562a542948c9f0cde0b946f050b185961ff240fc7c3103d39460e0807483c7078c00e8e510b4a42c40c6854f0a4a00644ff80129ca300742a78e50a15f06240c280a700e530de5968b3f186e29ea0f1c01d0a9e078a800c2cb200141964078b169017417c848421b80f6061467f85b483c7007426d8417075e10bc8438525086e005c24184850436078c2da87ab0d6a42bc0c683e30bb2173416582c7057a1acc85986f31016419285ac80d167141961ef8ae5031a01f431783b5034e329c3db9064a1671f6c3ce50af831a21242db87fb0c36187c009901f16ea0b0c15e86b3164e1f8c3db82a103860c543d5909d0f922b9c5908af9207b14a449d4c75927a2f84140c7c315ce327c57c41e3803a136c21b8525210e0ebc35a8281207a063463a801320da078a63acc7520db1ba459d4c75857a0b2c35a8b3f167631d43ce503d803a39461d78525002e109e10d85b48503005c10d85b5031a1fe43fd861f0502004a10dc155030a04f200ec68d216a1ed485c90b51f0e40f485b90b3215a007410d86b520da109c72890aea0db282483650b9a16a3e1c85b90b30c3e1ed479750b7a16a3e1c81e801d04363b645c487b500ea01dc79750b5a07a00741d7906d8e2a0e042d9503d8d1a42cc7c383e32166086c00e906d1f0e2d845ba800f18421ef43d783151c0240f466150b3a0e20072836c3af20da42c485989ff0b5942ce1d789aea1630b2c387401d8d1a0072857c965214a1f0a851cb89214616b2856c00f0a063b3a855c5690ac215ec70f50a5a14a417a853c7771e31207e40f8a94a1072b0454a82e506ed41be1ca8a5ca0b72d045998ad315f2) (ReplayFast.packedGroup 6 0x8fc34683ad8ca60ebc3da82419b9a182c864423f901234dc3f2823f171225aa11fcd371dfe3b3c4b541d9806e03ac00e824103b211e40ec801d01d600dc12083ad208e00740758eff0481076607580370ee2076486884cf0ca507663b8801d01d600dc12083ad0d1a13540ec86b50dee120411f43ad9d8616ac829423f8ca6133c7e283ad086608fa1d6c6530b560e2c134826f0e1a01940ae823f075a42b23b8c03701d6076400e86b51a6e1dc486884cf1d9e259449989db0f891dc601b80eb03b2007435a8771099e3eb223cc653099e194c2d59053071609a4137806502ba006c23c90ac8ee33b3c2018fbb12ca353449946538b660dfc38a44798316029a219c6210276270c8564241806e1354075801d0b5a16c444884cf096209a412090d1070609a409c8b890536394409c8e811fc909060ec803701d6224413485b1027216b4258801d0d6a0e0c5c4829b047e27dc5088010847f41744b241e38ea6201a01bc0eb03b21a3401b823f03c620241208dc7080611e43f283a30f6a10cc84386ed03d2440c03e850b212911e60f186531b9909060f188090ca61a3486f85ad21c6133c821905e83c708fc346906903c641a407582411b8e100c2f2823f09aa194c01b868d03b2007420b86b50ee2410c3f283831a8a12e482a882103c241fc82e84e30c3227245058a3d152a2ccc53c8b21165611e466d81cf03e60e6c1cc89cb1b4d1dc62f28417071a415482e8a95166629e45908b6f165511e682e9104848308fc07580370d1a076400e86b521be441c376826507060e8c6ff423f8ca603ac01b868d09aa007437986f10ee21204120880916761f941d187b5220e42ec1d790f10c1216cc008837f04060b3411f81c084831354346865301d600dc0ec801d1016371c2018b3b04821f941c18d45010241fc3048826885714a425e424181d600740ec84d50d1a00dc329880b1b8e16cc09980150de21ad42018b3b0746019421580bb06fe0e342f28479090a120c3b886f312c6069c4b889290c3215940088e1f0406359c120907e92e3081419482410381258e00a80bb0bca1ad43048607002239841019033059a0914833808b1251202e883826516721bcc35a8fa1040a202c3e24653806e1a34075801d19fe04e44b186530dda28245af80110ec209ac10182db0599194e4b180eb19fe04e401b868d09aa076400e86530c3e25c475d801092e333fc099841721ba1d84135838307660b64166820f20a1194e00e865292c703ac67f8133027200dc00a868d09aa076400e86b50de61bc4241848508f2431432985e50c3e182c008826b07060e3459d83a300ca069c21580bb1cc224a48618f48925340cc549880b021e1f145738aa921d62be2471c333211500de07581d9003a1ad48518dc71d9e259449989db006e313c4b1403781d61a3400e90a31b8e3b3c0ec8933214a16cc099807700ea00dc01c84030bca186c305897121ba20543f287b519da0e34219896f017625b447181a7090624a2883c5ad0b62133c0998064a14b428c6e390479d9e006a4edc03900760ccc19d832f12d9247609c838a8a4b16b4267904289ab1a3488386d708661ed434680eb220e1b5c86f8a0908061ad40ec86d908663b3c00e8525123a10c403181e9221218243ad807d09aa411a48ec965126601d448e834f0f8a1ed485245258dae28247678c0716be1d6430d881513b6149486e5107a096441a885c5070a161aca883c68d01d6076435a843508660ebc21780630dbe3b3c20185ad03d2441c00d91090c12424a884d07f04220042883c61f003641fc3518eb8a20b415453c8b21152a2cac59990f316df073c1a387411c562dba117c22f059926be4d78a7aa18301d403b8073214d24a60878928a0a709c41c541d98f7a0762823d0530df1076686081d909061a3421941d98f621a3421981d90dae411a881c01120fe284415d879ca19f0044107907e83b31ad43db81d920c3432483041d98f6e1a340ec9087208a41ca836c3c315510766075906d220e1a3421790871d9e1bcc881801b1d8607643b890cf2209441e09c860d0b5d441683f82031fcd440e30585aca0ff41fc008505b95520f0c82d50458c1641123bcc70f21ae1de2836c68d075d18ae03e862a81d703ac83651018f5e10ca075c7ab01d541b607587af20d943fe58d8a7312f22a3a70bc1cf1c2e25e2836c0eb0d1a41b42194d5b9036356a075c68d01d5346e0fa8d1aa1eb036461040f9865203e41984e798fde43d473c50fd869e262287dca0318420cba87ac74121e943e605280389bdf37bc56250f5877a2aea879d04d168137ce6f98aeaa1e3183487885aea04f409c38850f182f6198274cc4b11d3109b613681c09d2f12c474b50ed86962a62728c7111e4239443bc4cff8b6216cc30f8cfe84c7003c0988262a0f7083c1984f0985d62aa275ccf190a4b28344d140eb9d721494075807b080633fc255904299a341ec5608b4115f22b9c5548a5b0a520bac6684ca199422a6a075ceb90a4a03ac35a87b5075e16cc3da8f08a1d7238c52d4f099e1243664048866a1af1c3c1628714a1ab0b04359435186760d44526426384c6019284cd0e50f893ef657d8ae9152e227452e4fa183ae0702131c76b04c61c427b5c13700e53ae60758b3a9cc3197486b4d7f8d6a219a32ec20906520cc41af865c904b)) (q (ReplayFast.packedGroup 6 0x9446734cffa0da2d02674cfa30b61334625b8ece997743243e14c75a15a2e22631c61f1ed931361e883cf00212e56838818d15491a3609d868d17112dbe226841496a716c42d68133094e019257ac13b171238cc1c285b51f46276c0b084d10bc52b8e09c8acf9c6600241c244878cc2121c32f4a5794ae2cfa552c00f1c01295e3dd86e30dca33147a48a7b21fa2b52508c9db112127ae8388d4e93b7172c85c49cba0e21ce24b1c1c70ad11ce63ab87389267004c6108eae90cf12b400947dd80c63c9a346c5b509a20e7c2a7c38507120b0c13a44d58d6a415213dc29b076503ae2da813b04ca098401e8457103d00de5958c8d1665007601b84db04f600742a787dc803b0074075868d10023a4c26a481f802604e42da468d806e207c2e985cd04f6136c35a868d086e1b5c849481f806e153c346803709b609ec35a84370dae425a241c5610aea33a213dc27b0f5603ac00e86b509063a4c86c8800890700dc13d85cd0d6a424c499868d006e136c075827b0b9a10dc2418dd50b6e105c35a86ed0f6e158440f43e7965629e41f38b20903f1c3463a905d100b2cac53c8b2119762a5213dc933006e136c402827b16752016499868d006e136c21a8017086e120c84383af01d61ad472a85b50b9e41cc402813d02f6198c404881d10cd201600e803709b624cc346843501d639546ea9073075e16d409c8b3b103e20744028012904f0ef46f748258cce30a240fc75f10061e44286480b807a00e42b347dd8d9e1b6c21b427b8dc21ba421b40eb81d61eac59d80eb006e136c37086e9104d09060e78e2a81d703ac01b82410b9a09ec242cb3905032044589427b9afe03ae01b82410b9a09ec386828104f6007401b85a7048221240758485104a1de42e689330bca136c20b86b50d1a10dc36b86ed0f862d043db87dc8ef30e8c5ca448584f600dc12085cd109224cc14085a709b616dc00e870d090909ee01b82410b9a2124075861f0c42205413d80130ec23dba242c4170d6a1a3421b86d71c661f0c3db90b287cf0f9c554428181d6006400b80370b4a179426d801d082e1ad45a98b6b1d2e435c39f880b104a004c310818b030224cc1408f8f00be178c24287790d1a10dc36f870d0f6e207a242cf8f00be1ad43a887b30f6e10dc05d870d09061214376810f04320cc466842818c4217942db82691092417c5a187eb1302242414049338a9e00da075c037003a03ac26d9041047f169c7198fa283c709941c54037806e10440f187ab047e16b2494c027152d209e3d78436904b186430e80129017182430680128feb1f347e4402795aa2ba453d8b23162e009c52e423f847e2cea3b8cacf14ea2bd45488ae31d82295a11fc037082208fc0f186e90dc2005c3fa87708fbb08bc0a1898112723cda3b8c43700c227ac2d9423f83c61eac11f4481a0ca2d0a11fc1e30dc21ba43fa843700c600dc20884030fba16cc0998771003a120430c80130f9a1ec411f8f4c89031bac317807d0f9a12023fac7af03c51f7630f81d900251dc60f187ab006e078c3b884110c1a1ba437087af211216ca3b8c0370c1a182400981e3104610442d98133047e007437086e90f5e10dc03187b11e990eb63f587410759078e01b841103c616b2214c9471bb5078e01b8411002e078c12085b3080607343f287b50d1a1edc20185b3211210a426ac8091afd10a640486b5102a20843769090884b2b9c2948af885af0edc55c422f9cf21faa0f1c037081e104400e85b3080604cc0f182410d1a1ed484382d710121f941d18065084a10a430f87ff00261dbc1174429a16a1c3421486d909a910a638686b5164e10a437b470d8cba2d044078b148cbb20344088b18885320242f286090c0e004c16d879d0e7e10a45958ad315ce3b4457c4429901a209a16bc037082216cc09982410f6e005c3da80bb0d1a100c2f2840f0032007435a84290c3e186c30580131d7608bc3b788250d66392437c81e505820aec10a8483090a1094494870d00c908be75d86f10de6109403283a305ae1f943fa822e885300dc120868d0f6e007432e842508522ce437c86f10d6a42648778d2e885300dc32e80630822090434687b5210e078c201840f0032007421486d90ee2202c3ae86b305761f743ce480b8fba120226ac82109a91dc63f287831d121aca32ec2410f6a1a3435a843710ce1b5c214c037082216cc120868d0f6e078c20185e50802007435a8b270ee212e421284290dee08744058013054619743e189c9141628f45998b4116562c845698ae7152a2c543a08cdb0fd626044bf8985127224c45d587731912072442788951066266c0fe465d8c0e197484c905b1681209e56b8b2f15fa37cc78f480b964e179430c90568ee300dc20882410d1a1edc0f185e5082e1ad43da84370dda415482e8b3316562c8453c8a950e82073c3f58c4d1c09090612090688e1b0e34150465384120b32292c52918c508be130822f05411356240875d0f3a0aec35944cf86822d22240c013011a10ca11fc2b9047d11e61308382886713f4285879c875b3174552423f84c20b14842806483c7100c74c90d70025076640c8d12806f00dc3d58b3b0dc21ba4880403781d600dc0ec81e3047e0eb42928b3a875b2cec3d983ac847f20243f28b3a83c7076401b801d047e14940f18dcc847f0074075803703b2) (ReplayFast.packedGroup 6 0x10745998b2b0e8228f450589c9164e0dcc12f8b1503ae34e466d898112fe24e4484895118462eac4f181ad0e3a1edc54a85ad190212542e28e8b0e11075e5738ad3162a0524590841d16662cac3a08a3d14162724593821d21e617d42fb85ad092a071c3db8a95060201fc6d3898112fe07444a2895103ae27cc3848db9055a2d52180c3b519fe3e74635425fa0d22e24662800100b61bb435a882103e621dc2d887e502720dfc1be83a31f8a2d4c29089650cc2196c4b8808b0aea416a0a4cae716662b4c5908b2b147a282c4e4821d0b6e21242e6827d03ae0ed412f83bd158205242d386190c3a1de4552425fa09a2dfc57c41d7883a2c9c03f8da7130225fc49c8909128a308c2a189f316d206b472d41498bae3f1442485cd076a33fc7ce8e330706164c2d480eb0ac1051e17281c916d2320c47e409998ee2b32038ce31097d0006834805b0dda295c35a86fb000233145958b2115a6199c04c80711582051c4c0898512621edc54a8df9127210745d586830516282c4e482e5039222146cb852912b62be438f86070a262c520a3ce8900e31c9400e8071028e12ac7288ecf0f221e1483a8f1e828f1c947e28fad00562e5204cc05b0dda33145698a571642000483486b50f6a2b9c04c8ac1028e3a244bf88cb0b6204643db8a95077a41620a3c41d147a272437d85b71092173413e8b1513de26044bf898512123544498854b0a2619040a48d8a8133075c7404071909216943a740539f8a1f92000d0690e4a295c2f287b5198a2b9c5958b210cce00048268af90b9a20843db85291db21f9454a838d1a6e2b0417283bd110a339a000ca57198a2c8459590690bca1c9402d86ed00023b642d885ad0956071c0298783032230144b280a50ad1014e2d88ed90e4a1f940a985691a6e3a82000c6ed15a617943da8ae7083a28f450589c9043a1ad42ca85b71092173413e8b150bea17dc0eb8ac100020ef433387ed130225fc49c8909128a232c343854b0a863bcc04c87a70a5a051c0d68835060202c443f8a488003179442487b515ce1bb456985cd162a17dc2fa827d0b6e199c20e8a3d1416272437d821d0d6a1fa43a68851107601c45aa887f10ca257445488af05aa000446688d11272242449886870d06152c2a1871f013218ec0298efb0392066c059400183ae2b0413e86ed15a61ed4573841d1416272437d86b50b2a1edc54a82e5071e122c1ba88d904be00041c7905907f60664093448b926e23f4736868683af0b74392848b0746075a761c11920b13a665658c7116353a264f78ac09bfb0bfc2a34dd98a423a225b4c41d126e2f5c5b44c818a96150c0588c8083af09a476a81d712c9357e03b84b6835f19840a785b0828f1e9c2978e5b035a06bc77987e90e9a0dec1ba8851028e37f2602c02b180a0042635c5930ac130163ab816283af075c13382a096df12cc4bb480582b219823b9caf51eca003a245c4b30056272c40f4221826616d20f7d03700c9016e52b8cc516562c8453c805b0e3241a43928b330e8207bc3f58981127226d41f341efa0d2016c39a884910ee1c946628a570bca07bc0f9c1330b61016e6628a5720d2088402d81ef958229e45908b2b16661d0466a8981116a25e41f3405ba0d21ed46628b2b04422ccc3a09069003a29e452b86f70d6a016c66d87eb03e607d40f78981130a2aa449c88b5128a24c401b8ae71642308c53c8b2b147a282c4e4846709162c543db8a95100a073c1a38773083624066448901109615046354901991218f441884e70c872404321448b8a461edc481860d0c123b0c245405b8bca295c6628ae716560884599874120d22c843338a79147a282c4e486f70d6a3bbc55487b7152a073c1a38903162a43cc23f80bf01ba296c0578baf10e221d443789371166251c5e888051966002c01b903100fe106c174805a9207173441085230cc21f9432d81590b0a16c409c808a844341a43da8cc514ae1bdc8348b6f14f22c841108ac1180a0f9e3db8a948443295c37b8cc520d22dbc00e8e9908ce1edc54a83e712062c541108d5f031a0f3c0158aa492071834304890287cf33148348a570dee007474c87b7152a2dbc2338e79162a08847818d5e844329e41a38b21039e2b9c5958a3d13922aa467f83e703ea0b8c7778d23083e1d2c45f88c5116624c418381cb0a8208825b7c5e51cf243cc00e8b6f1a6e43dc5604d379d020e8c1348ed512ca34dc6ec8f03071204e40164f27827238cc6744f1f93ee40444b24f0387a20f3c55284b10eaa42fc389490393962a9228ac13b15ea30241c5861d04de003a0cac0571062240c5aa851503293bfe1e88ec3879e2a92321cb550a2a065c3214ec19f4622425b7c4b316dd3abe041808507f9380e0078e029d331c94255851f0bae13826afcfad1abe40fa744c727003a3a2274bc1f30e9a3bca744c7270956172c270469d806a00cc34e4e819092224273cc7250b9a208429187e5090e196c0ac85850b6205ec0454e5189561382147c28f1e0531ae63583069c930e6c1fc4e058b0a38060bd814f0115376e29185710cb52a462e48e2494eb2a446c98a74891727cc64681eb08720ca419883710202122a6eac0e3089a00f26e3c60d0b61353e4aa898294af1ecc52b40d581aa00e223fc56908fe158a6a6c1550b69295e52b8b3a99cf23344c083750fda))) (q (q (ReplayFast.packedGroup 6 0x158a378c7b1000118e62f88b7e88ff15cc61282a58ac2071c760417b95860bac555400180023a2c40482a508fe2e54140817b0de10a065ca8b39172a0a0223fcb3b054a3a2c404880500010a9623f877d054a11fc00088d10dc618e2481c811156d234623f877d0f661bda3bec47f1d1600043be86ed16721bcc140477d88fe1df4378c7b30de11df623f80010dca18e631c8b210efa3a4a3c2cb93154918e60008e8b101211fc493863919822e4c4dd881107b6407c4b4463988fe1ad43db90e50f9111fe0008e8b167e2cec31c847f0d6a2aac8748a7a8c732024468447f88fe2cec0008e8b101243242e489030ffa1d843c28c9088ff2cd45618b3b0dca2c9c37680011d16202423f86b50b2a2c8c57d8b2d139a29044688ae91556353456a841d0a520bac49a890508e21a1c2a18547145a308c145863902960522760c5ad1f2a16d2745ccc512ea2ce271ac0cb015a38d2744c8cd06ed374e6e98af89cf3141425b4bb1816e01ca379ce710b9a205c2d685051cfe20020a8c07b02a1121e1ec8806854b1ecc379417b8b9a121c73887690ed605ec2d8416787ee0fe41528167176139b61c78a929cb70d6c0744e518a12141420a80769c1b276c2d64ceb8cde0a42131c5091f3102960528ceb0b6a13442d8416382c6098c03a4977896225da6fcc801059622824c5c4b11315376680f83db1fcd36c60bf8189022925c68318971154d2df62558b7c9b4f1dd44034d5180263f9a6a6cac315d22bec555852905d6220a69bc0a30aa5339e26f85ac98fb2ba457d8c7d152d336e3d98b3e999b27dc3ff497592ea1ecc8344a4994922caa660c3d91d2532c61eb8af500e532462d8866102f705ec0a790da990713442da4bbf8f762a5a4bac001198a2efc8348975194631ae1ea8eba8b4f169c7194975902a20041ea83d712e90e762588b691a9a2d821bfc4b106fd06b61ce81ac977f33140009069177e3a4c75d8ca2977f33140009069102a11fc57c87b515ce2b045958b210cce28f450589c9076a27dc55482eb0efa1794765833507cd2ea639290708efb000440a89f715520ed423f87b50d6a2e543be85b70f6e2a5484e8b2b0cce2be4573852915820bac47e8943122622fc51e8a0b139242cc5df8ccc972b20544024b69936e00aa52bc7610ffd292668d8aa893ef0f6c1ec897598c62a924b8c2eb11f921960088013123d11fe30d847f10c9259638e897492b7005c25b49278b9a1df223fc7e908fe318c74987612179240e03d807d0ebe0f74401477d98c61ff4749877d0ec21f943db8d210b5a3e1c43384b690cb186c3f48c631d261d84432893291a3318c46848f58ec223761ec87fe91a31ff4749876111430f6c79748658c3606240c288650b69223e5388d1b1541219623f896290b30f544fb8074900b1d4c3fe47e98c361ff22e3c0d7007106763fc8fbf0b6905a60b4819c8003171c00090b48f1b237403f47838f4e269a3c0c6671752008c34147798a5212ea0ebc1d7152512ee6c784ba8e3f04ec03b45c7800235fa26ac34b151d0dfe4bb8ec083af2fbc52c414980ae249c2e3400180022d0435a81490f6e06be87687c8835b09940ee8fd28293373400084d4806f09a41c4400194ae00040eb8b2b164200dc0d781490bca0e3433388090d6a1c343db86070c12183454a8af9154a06b456083bd05ca074c7c587410fe6260445a894512f2330453c86ed15a5074e39287570f6a1c4457382510a5242341ba41ad8b9a3f143f08521003a400427085ab07160b1415c879c829306bc01b81d7165600044048a570e1a17341bf8ac1077a074c3da81491f161d040d641d38f1a201443b41ad8f6e2a5456082e50b9a2cac35a85b10b5a32440a981d31d42071c4668ad30ad225146608af8829306b40a4437f96421edc54a85cd071a2cac33386b507463f141d28b890f6a1f843c080090b5a2b9c481896506fe0df409c84a30dee2b4c008820312e2070420e8aa9038616963438bd5197d06be01b8a5703ae2c845958667035e000229fc2e30cce073c19b8cb10917016c4a141af90121ed4573870d0b9a1edc3f28a950f1a1c9443b8f8b0e8206bc2f286070c12183457c8aa50a520fec56083bd05ca3d521fdcbd902660c061618384835f17340d7429185ca220a12fc1531d4215a20ebc80d000105266ec872500ca05243f241d38a46121c32d817b0b0a022a0d6c7350fca0e8c02f85b11d420a4476c8e7900561c4423087850eae15a4330865b21b606842c7414982a616c20a3c01312d1016e49b88b30a7e23f201bcdcd000341a43da8001198a2ccc595874100b61bb45698a57164228f450589c9164e41a410e86b50b2a2b9c20e81490bca34e466d8859130225fc49c8909128a25446118bab13c600dc61481ad0e3a10f457c8607162a074c0a38ac083a728f450589c906e61edc54a8c810b8a212c45088f500e1052635a8a5700b61bb48348001198a05245698b2115ce10745998b2b147a282c4e48b27043a075c5608301162a097c4c0897f127225146118bab13c600dc4f981ad0e3a10f40a3c14703a6396c4478db111f9097e12f8ac086032b4c573841d16662cac51e8a0b139220843db8a9505ca097c4c0897f12722514465848b13c600dc38c843f1c1a324212fc74119a9075e35a8a5700b61bb48348001198a05245698b2115ce) (ReplayFast.packedGroup 6 0x2be42948b2b0bca074c3338cdb1641074e5a083bd071e0b946c7897f13de1fcc6e687411672074c59946738c722cac666866f1666199c5908ac101960bd42ca867319462cfc395907116f22ce2666c63915ce2be456080cb1656165417a8673167e2ce465182e5141628f44e485e50ec220546668aa9213a0edc7654ba997523aea31ccda10c721eac59646399eba1eac31c4ac78b0638e231cc0cb158e182c2f28ae915f614a431c880916763e045a18b23077a363c489897f0a4a1fcc56a873f0afa148c79b4f81901214a41728f811b1e220c48988b10a4a25e456a8d1d14f53e0629482e514ba0e3c7b7cc0b18193d966068a5e9283208c37485231281377e16d8dde958f2b1c6d0c7ab1b422cb2652cca51ad536863d586671b41023e3cf808f0f3125be007801312dd295e40c8a568ddf162402286ef1a0218bc0c581811745257e00780130022257a4b7c01112dd2b1e5638f5d8f562b0a563cac700b21eac2404d718e4641c2563c0cb1ae2179402c87ab0c732bec31c8b4291a32b1c1c788d09bbf1bac3cc45338a66111467d40cb88fe2cac7ae8f6508fe377c0658f6508fe2b0457c8ae7165600047b78b389ee716140d0865e9edf17341c782e50a522084238888315a622c42918c0d0cb6161452d4f6588fe2cfa7b1c3bb20b13d763338fb49893147c6244f4d816217142a24f3f81621512065c47f05ea2cfc59c859508fe2b043398b1515ce2e5406541958a56065279bc723204d0ce61718338998300546604f1f8c3a423a5dbc3d9176d1a9e0c686a6904b1ae4412466b8ec61fa475e8c3b0ffa18945ba86b31e320b0c38b907109a63e12006c6bb0019010e1a48042832b00843354087810e06523b9c13b0ee530be1a48c2e9777111c5dd448388b6120a5dbc76f176d1a9e03c86a698ab171462a439d8c3e0e7274bc6bb1d2d07ce2ec81f29e0719bc8184efd8c363e5a77dc6d71f4921663b58858884f109c76c4ec3831a3bf26dfc611204532162918f3e96cb08545b2482786e6209a518c60b1ce11fee03e8f8088231fec7fd428988220a224fbc29f146126ae0cb86408e5b0f143a687f08ce71c344e48a0b16562b9c58a8af9152a2d04879852905ca0e3c1de89ef130225fc4c28915110a232c49889a90ce219cc8418c891c0e14d46df46378f662ae231ac5f11a7117be1ed891885532e4c7b989ba819711fc54a8b2b166619bc1728af90a52221446688fd117e0a444588905071e28f450589c90002170c84e8aa9134e0aa41db89ab1a46321476580cb06ea07ec0fc85ef0c6a095420c45c3902a27dc4dd42a996562ccc3378a9505ca2be429488fd12260a4445888d7071e28f450589c9060a33d44d380ad0e5a42cc6ef85c305ca0e3c18280ad134e33d4294897903a207246dc884b115a20ac15484450c6e155a396c1c3147a282c20b802316421cb434a4d9f877a33546cf90589d7f158c7ae85689bab15dc2b18dd50ac111fe3d5847e9d4b0c1414888b096f721e4093447f8f5a11fa263cfbd098e052219cc0af06722dea749c5871d150d9e2c383670fb13a2e1b487d89c770cd419f8a4a9bbb0544403448f82b6063a23fc48f1bba15cc2b18001167611fc6a6c8230a4635343ec4ddd95d22b0c247800100b22cec57d8b23165a208c61b8ad508e20b9468dc7b1152d11c6294866708e130de41185830fb230dc68d4c8785d60cfc6434d678872143c2444d4d986e198c32d815b02fa022a61bc8230a46263432d81091c8a12442078c369a37208c29186630cb6056c4ed808b00f601e471d87a10f3e1ca43bd4c0f869a3afa238cc0f08e132760e18ea48f2b0bac71b8d1a891f01642478b3a8ef32d0c57d904f0ef1123e2478b168deb0bac47e88bf1939123e37a87b10902123c5618ae91686434c54b82e5072a29746fd857b15560cd40b585b111963b0a37acb2d0f6212045618ae916462d0c57d904f152e199c31cc52913de363c4bf44718a52199c4408b87083a1ae441284710d061cfc7b1448f965a2c5c31c8809091e1ec43e787d11b760a942b18ec109a2178c0af815b1586050c6b38ae916860ef4837448f8c721f742db800115d21f3c3d887d11caa2b0c6a6880902861bd40228e45091e14643ca8465049e00640f34d4d98fa2a5a31cc7b10c7200043ec8b1715862ba4240814306d237745a14639965a36ec31c857b162e2b0c2408ae91686434c83746399b7616dc31c8b1715d21bd468e8c7d89022bec8278e5714b91bd65918ae915f6413c5bf8ad48c7312046dd87b10b6e31f40a186f50c722acc5588ab70b1235326eec481077a29741ca8a969a9b293c2f88e568d83199c20e8c908a7f1aec29f40278d8229c2000c0010f56009a660c0e31d8925ee4bd8ddc992337842a14c7d95722a345928b0d101e071231cc6f502862acc5588aaf0c722ada614cc21001e419a4b4cc0f1851059e0e48166804f009c59d49278b6216b40e390aa91db2b0c5748b43162e297454b8865a1a60e523becc7d14b91cf626f873c8de323b434c46e1801e2192013cb2d00021ebc00086e11646199c3748ad515861bac35a8ae9124e2ba400086e116461ba456a8ac30dd61ad43788a970efa0b94294802715f615ec152492788fe2bec29487b10efb2a5c4d782e50ef923465358a87068e0b94655477d910624d45d542a5854a)) (q (ReplayFast.packedGroup 6 0x143c5a18b2d162e2cd47c08a5c8a2b3cb44e3855f20f50fee3d687b10f5615dc6ea8b8519b6313486780811e9607a21d6c16b1e7a0fea180c3010711072e5748b2d139a2a5c53d8a411556414459182e303ea107c73388bf126e22cc4da89a70396362a070c02b0f561ec43d680bb005612246bb87b10f5a1eac070416b879e1ce208bc7a10f2e0afc04640e195d229744948a97164629ec56a87a7181d02ee5748b2315aa1074828402b8056021e3d58b42805712246c8816b08ce08743e0802b0f5636ec043848101c2179430c861d01762c5c5748b2d139a3ed452e8a41141e3e3c1d640bb8aee1ec41b4804518520b6c6d083451746045c16080d7207602ea070c7ab0aee1ec46d78b850ac2158c1b48cdb089a035c61089c705b6080c1a2402b891236440b585770f62119c3d6821d0f5636ec240808701c22c5c1fd861d15d22974555802b07860b8c1388c05185e26dc1c68bd887f70fec5c2856319b63082070c7ab0aee1ec41b4804501c20fec5c28cdb1851038602286190c3a30a439c82db16ea0d12043c57706c221d475f8c61170a0394610402b95d22cb44e68a5d152e2c8c5558a41141e0b8c1e18b69185e24bc4c0838d07320e6c01585e50e5a1fc43a580868057158c79b880b01c2145401582c31da905ae3d58b430f6205aa2d2d0ab0b6910a635c8baa82d710a43d68d910f56120424487c10b4a249c2bd8dbb15d22cb4593805b939a3ed45558ad51482283c2be8b350d720f0c1718335195e05ac02d88fd03f224dc45981d11b2e308c74f4927965a2ba402484811b221bac24489330b6e2cd4493874114ba2a5c2f286190c3a1fac1a48f949267297454b8b2315562b542be80af078625ec3f645a58dd61eac24487c11b7624cc2f286190c3a2ba459685a506d231ca2d2cfb515562b5479786670d72107439c826f05b6272c5ba89b7048e2f640e1838d0b4924ce1fd893298e7012452e8a9715560d247ca8c5c88531eac59687ab15d2122475f80bf1b220d8463087ab0f6221d44998c730f5a2c5c214898110e635e275fc87506c22fb42b48ebf065608142da83d116ea04ec824487586c2318443a8f3c9267088466d893298af2c8c56a8b350d722eac62b89f29af329745d78a9690eb0d846308f40885312042be8a5d152e2c8c56a8b350fda2ebc35c83b510ea10a41944c7386c231cc6bc4f9593022aac1e18ae9118222d452e8a971e5e0b8c69182db196607ac0e182489e3f15842b181c71e3d3cee2da8f3b0b613e3e5b489809b5f158c5c280a51b5d3e2e1b08d3a9f03066c6194f418c3218742ae8a0317d93cf630c861d219931861e78c60867b0cd419e8a60947f0cd451f4c338c8a30cc69c40f5815e03d205ec13b1aee038c1e780a7070a057405e4c3198622eba79bc5610ac6104c78fce1f0b693bb614d81e89cc30a740f44e398ac2071c2d64daf8ac62e1466d80e687670e0c14fc29f076531ce06e8c729af315ec6fd88e5079e3c7a6bbcdfb01ba0d8c4728619189a3b12679cb750659337e01c803b065932be65787ec85df378463d428f9af20a3a176ceed1a71017648488850a860bbc176805c89131ec42444c75968615f463a4c598a52316263acb2d16462d0c53d8eef155500ae09d83e5001e31d41c289f7005533765be80648a9f0e7c03281330a9d33366318f2e9443280c6108cf3144106760ce8716996338cc13a4c7d8c420f5c40044898f5a1222043c19b0986021a244c7ab09112da64848873116a010a4e1c035006200cc66e496587ae259242cc8590276270a4b2c13920a601e43108cb1120312cc40f48598ed609bc42c84b30e2d1cf630f8e9509621da45af85b50fba1cf41c087128913122459d46ef8fba1cf2315cd631c66033405344898f562bec3d58dbb00b2240431584fd0a0e2d0c28185e509c61f043398595199a2da401581330e3216cc2db8b17165a2ba47da8c7d1e82199c56a86e90b121bbc2448a7b135e105c4b24ccd89022c9c58b8b2d15d227345078a411f6a15f459a8c550a521fac25e898112fe0b9c1748909122a25446cd8557088a20cc47c884f093e1c7438149658d7640f2480c7ab15f61eac6dd80590c561f043398e5504422d0c4808481162e2cb457489cd141e29047da904f166a14a469c84bd18aa26044c382e705d2242448a88431b363cf478885570dd2146405f8439088a123424488331fa21624427832b14ba0e646bb4221896208845b449018c5601f403d87ab00b236ec3e0867307ca2b3c0998b69164e38e45a1462b80b21eac3e08673120218bc3158d63030e062c0c68d75071638cc2d983b300c205740538ccc92031eac02c84811b761f043398cdb1b5e2d0c79782a3079e0fec5678b271cc22bec58b8b2d15d227345078a411f6a15f48278b3514f626bc29487eb097a0d1c35d8981130a0b9c7688cdf127222d449884451846259448086869b5f1f0433987ab19b601646dd8daf1e5e0fec5938e3995f62cb45748aab139a283c520904f07860cd41718eca87f7272c39489b7112235d41fd4daf8f5601645a14da1834e05641fd4cdb80f204e42d885b509a235d43ee85e30712057c3b98ccd999a12dc00c8274999b12cc13880728e570bac6d746738ce6032c54a87b7167d19ce0658dba83a70f647f040cb8c72032c339860b0c1a18245528ac115ce) (q (ReplayFast.packedGroup 6 0x1b7401c820f0032009c3d881e5221207a403187dd1925083e01385a90d9e1b7401c87ab004e1ec40f280112212398473441e58f62336a01cc7ab004e16a436d86cf00721cdc12185150dba1ec40f28211027204ec1be90a716ea430445586b316a6403c2db820e8423009c3d882430b5200e428a87ab0b6a16c426887dd1aea12dc10d841308fe084201cc0270db61b3c3d58243044204e409d838100723b643778b6a8443009c36d86cf0f56090c2da85b109a212cc37785e320e2057c3b98073007300e411045a98f56090c01384898b4e1ec424445a781d62dd45ce86aa8a2b0b2c3bb44d98e06353c3f6447f858e1aca121c0271b221b5423f8b73048511fe6c887ab15ea009c36a824300f601f43ad803f120e1aa422c8077040e06fc6a2838b02661b544998d270f620a7a1c3d04f162e2bec5558c5f0aad090e01386d504862f0c571801084871eac57a80270daa090c01d8465070e104c40f85b50eba04cc35585e30576137c26b879a807700ec01e86ae88cb16b42d8813901d6104c01e424395ea090c3a889b7134604cc5f543878f561f7401386d50d5e1aa43ae8f2104ea04e43d88d75070d118e01390c11caa102e22c8b58875f004c008803886d701f403d88670b59090e57a872d1cd2004c008803d048509ee35786a905921dda121d0071d71088622f8eb90ece3f92108c777213d083e5728a93134a2bdc53b8b1f16622b440e78669081505de3558211037e24747d3416b86a61dc2075c6af1e421aa205dc5050a021aa201fc6ab0a121aba013c059004d00ae1ea907d2135009e01587c11b76009c31c860708fd009e01580bb0c0e15cc2b187ad004e36443748d4c804f02ec01586070ae61eb43d887ab004e3c7c5d18b3a804f00ac05d86071af6071c2da81390ae638e44ed80eb0b9e10e42b187ad0f5637ec0458d911046285c3318b270a1e146c107802715aa2cb45a1857d14f6297401f86f081771eb43d887ab0056364441181770c1218340b580bb0b061ba429187d91d8e23b4110836b02122b1c2d389da84431ba447689c1048502ee0b587ad0f621eac05d816b005605dc30686091b22208c3d687b10f5618cc3758b8500923cbc16d822104f623b481a802d0a4209246ef829d0e7509ee16d86eb0f5a1ec43d5827b08c6391c6ef42218b2a298c39c416b805605dc3048d91104605ac2c186e90a461f647e88ec682d700ac0bb86090c1a083c2f28d910f5a1eac4b7802702d62c9c4dc420f946e0eba0bbcd910f5a1ec43d5802b041e05dc05d817700561eb46c8820f0f56208c6dd87c10dd60882231c2db04f61e6426c89270e7508867da8f1515aa2bec5968ae905c611c20bbc02b1b221eb410781770b961f043d587b104422c9c013851b104621d42db8fb515aa2bec57489af0817107481e420f8dd230da0bbc7ab0f5a00ac28a8f2f079e2bd45678d911046118c0bb84651c023adc3ea86630cbe0cc429085a9041e10dc20a803a82ef172c3d680270f56088401585151e5e0f3c593836308163b1419480bf03d61d3c5978afd1be605dc56b474f8f5a1eac3d887c1164e3ed45968ae9135e315a2e5c02b0a2a364441187ad0dd628dc5c28c37075e146c3a7813b1c023adc3308bed0b96276c102843705ba39443cf474f8b6216d44ed82dd132111965678eb706550ebe610884c844336443d687b10f5600ac110889112be284413487290e9e2dac4e583af08ca321458e8ba381762e1641186eb1d252c761108f2f0c6616543968a63876a131a4afc7ad0f6200ac0b58515002630845018465086a21341968c8506c6257a51bc36118c1224603185cb1121285e81589b70e25090e37482431e5e1e7c3d082c5138f391c1d948ed805a23b41f249c18dd2090c79787570f3d24063378704898f2bec4e68b4314822aac54b8a5d120235ac1cd8399117e2f5c263877c933b0b8c6d6490187862402013c99d004e2b2a3b8c771163926e657d8ae9165a2d0c56a857d1da1009e0138b1a90eb21d42c3865a92f714a44b4496f8c121834797495f942e380c3708feb12be25bc8508a1c926702341468297070524a64ed8b52924f0a7c23c427b80f201f41628f2107160e0c124813304f5240657d8ae9152e0ce452e48ed857a1e7a43ac6611c0216c2426c36117da2dd4195480b916232fa3f8c2e31e0d1cb6396813915ea414c039472d80f201ec480451582720f4471989db1b8d00ae02c802a891301ec66d43fb85921c5a19ac9c1140a28dc426405b937227f4517884c807300f401c8568805700ac3d587b1090241ac244802b08fe17943d887ab07f602f42bd8d0509021eb46dd861d0c3236443e083690a2a2c9c5968ae91686434c2be8aab1e5e016c19a8caf05b61cb228acd050902165437d851516591cb60f583448a2b2ba45a18fb521a62b0c55589e70cce0e3c19a872b130225fc4c3852f116a232c4218dd119ea0a14214d05902ce0dd21fdc7ab09021ec401583fb20d5072e06e836303950fee3d584810f621224015847f0c3a18641b083fb04120cb406e88ec87f70f8c87d43ad85b6082412641cb99e62392070cb2d1646199c21440bd890223b2015c02b0f5636ec3d887ad090202f45a18c750df6298c0e540bd8f5612043d687b11b22038437484890aee00ac6bb8047075a0fec2f28f3d079e02f428a844d0922) (ReplayFast.packedGroup 6 0x370c40347378b5a02ec2d881850b4d08fe35a83ab20961d6436c87fd101208fa367c07b030a0f6c79d85b50032104c423423f8f5e1ed411f45918f5e1dbc72087fc87571ee482587b50eb21ebc30586210c3e1cdc7d385ab21920eac7d185d105b20b7c830808f0f361fe414982cd042a16445698b210d8e29e22c8c96f0f8e29c41a18aa08757412c310861f0eb21cdc7d387af0c1616ac00e835d8d9e012c00b835d0d521aac1d585b3081e08542a9813d20661ef41b68591029e043239bc7af0c161ed47c845ab8ede37a20f2d0591585007600e876310b205dc1bf900307ae3c620bbc61f0c423c6200ec1e50eb200740bb87fd0f5e3394404840b8db21ad411fc7bd1bfd084e2058012803b187c310801d0ba63cbc1ea823e803b188430f877703ca1d6400e8f190f6a01d409d8ecf060212dc3de84d0803b07940bb87591d861f4460387930f161e4400e85ab082643541c5401d803a10542d984e10d4a04cc6b2806483cb1ee4424817703ca00745048c9b0e6d07960bb87af0df2212437881e50b922fa42d68b890272219c00d8777040e1db474641e58f5e212410989910ba633e43b681e51e7604e44c549918f5e21242d88b8902721ed467c876d13171ddc00d421390921bc4205821300252126310861f0eee21243d7860b07aa39047e4429f8ba620a20bbc7af053e24a40bb875919ca1ff440388090f7a0c5484e891d8f8e2cfa0bbc29f02ee2472494c6f106263a1c1e9876d1e4e28820bbc6f10b9205dc5f4491d853e1bc448e85d30b6205de2d68b890272219c05d81770035247614f87af19f21db4378882918fa3cba14fc61f0c42182c4948759123a3e9c40a87f90f7a07bc232838b070604cc14f84d105be1e6a4b7c6c30d8a299a4afc20b0da524a63da87af0c3e18843058829123a1dbc79749279d8212dc79d80611d411b3e30f86210d9d24766888fa69157201c0c28f3b0b6a104c35448918eda377243ac7591735213601d801a90931f44812481f87b23f2210dc21b1e551fd66ec88008437219c10d8d5e8faf3adc19847d18c3e188400947cfa1fe2aea3e6c61f187100ee36a803a8ee718ac05d85b48ecf1d9c6f447658eca262a367c45f01d518e61068361098f3c94697435d8176104c07542218ece1c5a015c03900561884109c3d715c507661eb8436805700e4013802b0daa20640ec8c6300771d647d3402b8072009c01584c706260f4c109803b002e04ec1108c51070a187c7e08a2110263f6c42c835d0ddd084e1e983e104263f6478686ab0fae1ffa01dc039098e0f4c189802700761b3c30f8a211fb61f5c7e4403b898e0c4c01c80270076187c510876f1eb1131e01c8027098e186c30f86390db61ddc3b9800f07aa1fd23bbc0190022117c3b78a0c8c7300e4263861f004e05dc3b9800f07aa18e20bbc01120fa1dbc0bb47738072131c30f80271676204c805877187aa3f223a7c76f00ea113c35444c7805600e401386f10442131c36780110f9a30e2367c0270d9e00ac110802700721bc48058039004e1db403b840b19e23952110c02700721bc400a813b1712003c2da876d0962128c67882208de30f547b444c78f5a1ec401d8011004e00e43b686a908ba03b401f8207120e30e402587cf0fa2419c263403b8072009c01d86f10b4e3da400946f18eda1164354402b8072009c40d860b1ab630e401546ef89a235d466845cb909235d221bc0790b51100e5e18010807b136c21b40398072009c6c886d50f5618ac01e8019178600443068139031a358c82987b11aea1344647403d804e00e46c886d50c561eac3d885cb0ea236dc2319039026600f430684028b9f0f0c555403d8b4e00f47d345cb804e00e46c885cf00f2172a2e7c6d50f6218ac3d585a70b9e00ec007863983de31422e7c6d50c56169c00b80130b9e1d740f7846510461eb44e387988c57141c28586a88b9f18bc80780ea880706342e7803b0966100c6ba83848b9f062c0c6862a8b9704e40c685a999620e2a01ec76704de1c5c62884b30079119615f82bb0d5507be16082c50d5500e601c802708ca364436a88230eb6146c05d879f0f2e0a6470641dd83ba07ba28acaf1154235ac52944c795262b948318b1f14b229dc6078ad088ff11746bd44658072009c6c886d508fe119400c8bc3002204e479d44658072009c6c886d508fe079401d892908ca145440f8413098d145636a807904c2169c1c144c788ca009c6c886d5007211fc0f282430f561ec42ca86a901d61abc3ae81390c66131c1c24465804e364436a803908fe0794232803b1252090c3d587b1104618cc2ca829713ee1e643ae8013103e04e42098acf0d5e131e1da83d1042e2e14263447f8ea22844231c2690e521c42121d00f1af5079609d81e5171100e601380390daa090c23f8bc308c601ec01f821307c913460308d7289132a7c6918a8a88ff009c01c86d508c61d6c05d86a90b6a116438f446380721eac12180270daa1222110c7dd0bc609d40b08ed4841f12c423140398f56083c01c807d00f6090c01383e50426086c01f86dd0d9e0882231c765174108863d885ad0b6a1f741c08ef0843714142808c96842309941c4420f804e090c01c87ab0f6201f403d83e50f5a083c231813b17121f746ba821a841f35b425886ef0b5907966418cc880731eac01385a90d9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28479780a10c3e188465181470f6e1752101c7591e3103b60188cf681430284076801d004e077c75e881314ae2cea0f3c6dd0ecd077e00e80270ed6188430f861b058e0b0c2d38ee70e2e1b6c7a241d38f762a4a076c0ed03a62cec4ba801d0c36028442c8673165a1f0c3e384eb0d7a1afc1a081e715a9074e0508ba901da074c3d98b4483a7028442c861b003a03b43e18672829f0ccc80e8d8281db02840768ba9167e028470d876b0f861f1c35a83410d5608545a440ed8142188430f80ed10523af483485a681db2ce405087c30d6a1d9c3db8d84814300740e987610142009c7af8a568143028430d801d01da19cc16681d312ea053c3e387c303be1afc3e384eb0682079e53d8a5d111e2aaa0efc4eb06820d5452a8aa3111e29ca0a7c0a10c360074076867303a61d8440a87b711ba058a076c1d318d62cfc0e983d5059a186c05089750ec218840a781e70f761f1c3e183331f720b6c14e83ab01da01141a281df049e0b04101854f070601841878e4a859b0b343db8b3f059a02843dd809885bf102c56686c316350b3630d80a1003a0b342c88672859b074c6358b3f029f074c30f814f03a6186c3b08d850f8e2d1c14ec209139d028605087bb0c3e18840e980a10d9a169c75d8e1b0841028605087b7167e19c413cc7c706822aaa0f3c76107aa04ec628838505720e7c28f879b13ee134c76740a183a6188430f861b0bca0074050897d17861d3c00b814f03ce09e410a83d9199d09e669487611a0a05ac13c8b231df63aea13cc29d04f229d459942798cd209e214ecaf9150e364c53542798a520cf46c28aa883cf2f0c3b082db04161ac40f3899104920b7c1b7847d07b2194c13c879a83cf1d8404081e7059a0a743fc879882d72b0455b81578ada2a020a7c017003a0f5409d8ebb0dde0c02050c01d03a616ac4b880a107b23aec21040a1803a34a4506861b0bca0db4044816b01422c844dc8a8c81430d4c334814f0f8e0284554414f91a22a1a050c5290f8e2ecc52d40898096186c00e858b0c42187c05081a7029e055c030815b1fae16cc4ad8088941b2b0455c8c77155d25c61ea8ebb0f7d16ae36c85aa83a736440e9433d876e0cf467d87a90872231c63386ac84cf082c7bf41d3967225c413387c316521afc53b81d314132d2c55349719672099c504861b0f862bdc506861b0bca00745988abf12e21eec58f49718ede1b0c33486c515a229dc358843905a2244c4b883d91fe1283600e8ae494131dbc1ea87ff0f6e20a24edc56d1525275e33482908f1f2a4c2b68b128d631b7c358429395a231e458f4279852609e2133ca93184e2ce200ec01d2096099c305881d15211b3e3c786ce84cf1ef43da87af04ce2cfa4e0c7c709aa27046458a8c938f08347d447378e6e16d24e0cc8b13732fbc52949a584ea389a4d1c3d7100d2646105898b808a09224bec6d712e924a67dc87c4911f0d7c02283ac8ca70b6c3294867911e2ae2424c0451d8d211e03d84b11e551fa61b782468f2742747bd477787b2408239bc50108263cea370c061094e01cc09e467187b2085461e83288a2b2cd43348b2285af2a8416b851486bb011c24642df8dbe091a00ec7af003a0b7c1ae8671172a2cfa338c01d0f5e2ce20c8c965154900761ae82df003a2024402904a825b3b642d685b1095604b44db81908a6719c429946cf85721c422eac56d143917261ad832a85bf0d7436785c90b5a2fa416f88090f6a175459d46cf8f5e0b7c3da90c88bab1754290851b096e1ff43b08867030a20022eac81d17d2172482286610afe38022e9c7af1af9077e16e81df049d17461ab8a588b231f0c3e384d50d7a0d2c541456f984e2a4a0f2c1e5152d15363e1840b8d6e1af4565437f87aa20021aec7b50c161ebc86482df8f6a1ebc59f801d8f720072133cb170ada2a5a00ec01d04cd0a7e4918c8b0dc1099e3de82668133026474c426781322c6c5658a8d0d7a268204ccc8b013108fe5968c8b1645058e5a387c6803b007411f866b053e0e7440e861b172a099c40487630f5e058c2ea8fa30ba226dc16f8711051a41a43cd4163873a400c21387630b5a16c439b84ab030a1e2c0b18f18853f1ee411f801d0c36400c133842721be0a7c2e490e117d215ac0c48d3684cf1d8c30d86f106fe2e2c78c423f803a186c82587591a6a08fc03c88470db21b3a11fc01d04ce412c3ac835d0ba208fc10dc61b00fa11744488ff9043508fe69a8b750c3608fc359435da0961ed400e87590fd2202469a861b0f5e102c39b4267a09600743ac861b0de224a45c58f1908ba15a42b0856f1c3e3a9a09bc1371e7508fe22d89270a9a158a00ec23f003a17243058be916c23b64801818508be2dd4773401d847e1d8c00e835d20061ff4213829f073a117c77386a916ea0b1c36c878b030a0f6c3888ce904ce085a14fc5910ec61ff43d7829e8b23400c3b18b610b6216440c28f1886bb08fc3b1801d0f5e187c310817712fa412c70d835d0ec6174c259845f1dce2dd41608ebd0f161c422e9c22113ae0b0c75e43ab9f9a1f1a11fc7770ba6370c3bb85d30f5e0eac3fe8809047e1ef42104791900e22442d3423f875608fc423801d0f221e4a423c07b11551e46403879107b208347d385010d591e4e1d58807047e00742da818518861e462d583dc8eef08fc1d587b50e6e) (ReplayFast.packedGroup 6 0x3cac00786e1096d04c63d5800882072bbc54f8b1114a22c341758c870cd238da07dc88b0ab5035e3a98b388013002459f800901420a7c00480a101ae2e4c59c40d7801202840c8824f154a0ebc4dd8b388013064412780a1041e035c00482631a6a03ec67c819d0206000409e8131179a3bf480480dd064e128c27c84ad1abe0a940d381c104ee0a34398879a834f1a4c0ed835c82630284131819d0206000403d824f003a1144280845709f63cac2d685b51d821f7429381310e5e1e6c34a808d047608ac196413d801202840c8820f04c634d407d80d719f206740818001003a01ec1278e55034e2f3477e900901ba0c8c25184f9054a1234023813d0b621f741d885e30e76057c0dd413d808e028c0e6813d1c8e06ee3cd823d062227020d6c8cb03c9069e1318d3519f20674081807b003a114428082a51e5616b42da8ec1002a1f741d880a302621efc0d38f0b06b60c44086822d1cc9040e03d845d0436128c77e40fb81420644107836b0013083c0c880a100120f4c7438e210ebe14245e680dd1efa1eec0eb400988420022073c6cd0d51002606b820f0322007400487690962302474a873d174204cc09d838100ee26dc5b54009832202840048561179a007406b8e55041e01ec12787bf16b20dbc00a80e7020603ec0d684a30b5a135c794850c835b0e7c188828f03b9002600480d7041e0644228854d1659002600e819101ae028472a820f00f6093c710845d0eda1f341098bcd0ac233e41b78015200a06ec07386a90f7e040c07d81ad06220df4004436f849e028400e807717121f7413a868d0b963b5206bc7b301ad0dae13181511a69035e050820f17263df410781911c4211743b68bcd20520644050820f08ba2f343e6807b049e224406b80e70fb62e2206bc45d0ac22f343b68b9300f6035c2bc836b0df21aa2107c191049e0284154836f041e109c1ed85c2854b00742c982a4884f1bbc1b780a1049e0644154820f12ca170c2138189179a11842c583aa8ddf0dbc050824f03220aa4107801d20061d8c0c4817f030a33e45378bcd0ac616d42d885930956178c0af8f5b201e1bbc0258c3d02191bbe103899e88d307ac4cf420f8f6602841b78469041d162e06d8e6e88d30284127819106de0aa4801866b0fb63e1a1b7c1910142093c154836f01ca0ebc234436f8142064412782a9075e0dbc377858a8cb30c4c32c46ef8142064412782a9075e0dbc37743af8312061439b8bcc86df02841278191055234d44dd87750e9e40347f98bcd07c23de480742a9801e0eba0c8c2a90142064459f829f972a2ce20cec4b10ed2211c2da813113a5064605082a9032206743b48e95096225dc38b8f8d002a211a0cec0a1049e0aa414f819d1142170a14fc4210142093c154836f073a06742e183db053d170e4038c7f10010dbe0ce836f033a0644154824f0142400c3b18f190ffa109c79a817f1052170c6db86ab08be058c3e383ab0666133c1038bb11a8d170e3b186d70db21e2c22f87111dce06fc10b419d855206743b480a1096238543fe419d8f660aa40508b95049e06747be839da0061d8c1ed8f18841f2e547be419d855202845ca8a0883230aa412780a1003a0674107839d0321083e1078aa507ae39dc4d1439d8ed212c45af85b50fba04cc66e419d833a0aa405085c30ed20e7467c45c38b86067412783d71e5d170e0ce80a115ea0aa4396824f1d2a201c00980111d1d083e3b4820f0ff906763d982a901422e54127819d1ef9083e2588b5f1d021f7c1348712833b400c3b183d70ffa3c64258820f12ee0672154c2a90b862cfa377c80710021d6441446b387b6407c0078cde8b87170c1548b17165a322c2b68bbf1645170e15485c3049e028466286b30eb21bbc33887bb1b091bbe3ac80a1100e0f6c3e387c318863bec4b7835514e11ace4148c390fe9170e154858b0552093c05085c311222cec3ac880707ba1f0c35a88aa8b87170c15487c30842093c3ac80a1100e0f5c35a8fa70d6a028400e8aab16463edc43086c314ba2b5402284530a32395424645c3855220a40508c39049e31f46a842a981421d9c15485c316710aa63b380a10dde0aa45c986b316250aa6050824f0f0a0aa46ec8da68f0b2c4c0a383db13750aa63db856d05511d9e377824f014200743a786731672205463e87848e9f1f1c3db8b468ddf02846728b1316721ace3db89da88972d341068671202a112a338c20d0da5172606c85c88ca700d40188e9b13e117ce106901a8b572c542d58ae68bab081c01f45ab95f22aa454a88bd14b50dae3fe836b00ee081c35985010fb616b21b5c01d06d600f4109459196722c7c3618ad0861f2b4c20e8b20849f0074127802701421dbc6788b9b1675093e187824f167d162e210836e8a9f2c7c63b8ad086a730f4786430f81420c3c1a98761090e10863e387bb168d0d4e1278b3a861f0c3c050824f06a61d84243836e87231adc840436f965a322c3e3834115410d4e1878f7c83a73df461381d2868b17cc73d430f849e01e40508f690de21dbc1ec8b3f0f861ad43c8424f81420c3c127433d867a0294198433d8652396c198424f96721ecc1278f7c861f1d845c842cd872220c2127c0a119ca093a14ec66919f5093e7b4807900fa35fc2d340a1803a187c31080a10fa2003c008824f109a009a127c6210c3e)) (q (ReplayFast.packedGroup 6 0x8345f28ff103123fdc59d445388a627ea2adcabb1546321c52a45518db2085a2a6c6230c4a1154358800e8a2f262c3f4450d86b6239227fc75914dd117e2c2804508bd13ee1ec83db138e003a26bc045176a037465381810fa512b6312862302d5128e018803306362782246c7eb056e1fba243c00f0c2a3cca232c52b0bf63382230c2d507e9080e1ed800e83bf2304442866710cd006e0a887ff0a162002009c07d07c9004630881de801f00440078013003611847fe816b0406248a211c7a505ce0ba44198ae110b61d3434d416b82d6380c2118aa50d7e1f240b58e0308460d54552416b88c23ff42118aa500260044501800f12d611946a88a1d06961ecc48f899f02d511960098011001e3972230c423154a20345a58423154a203461080130022280c007896d065a108c61e8aa488bf148c376849088af0b947e5443f8a5632a477444278daa36da211c0110026003c74144218b061ba471e432389022c5c116832287f715c460e416182c217820bdc17b1a2d0ec62af818b01d50ebe2bb84550db6158431580eb031615920cac1950fd50e766258a6f01b63fda1c0c321119622cc1da8a47071e0b940e18375060a09441bfc0a9038242ba1b7c9810fe5056e32d866302b6022a1b6c49b0e861c0a1b5ca2900022912166c39305990d765a185eb16110cf67d58c20864f103c72c432394ba2aac5a18b09033617ac6658ee8862317c462d429f9be600040bb402d87120e0c0c2802c82ef0a7c0bb8ad8857b37bc413855085532b5420e8b22854b148408b429f82ee34c2147c8271a910a0623289ac84c7184c60a40cd9c6603341c241af96820bd436181ae849f10f421f8b56847b393c573422d96122c5c2dc8ae8841f0cec66941f3916623f4711830b05d20796415839b109507766fb83fa83a7062c0c84003907623ac2948dd70aae33dc0018422832318a4000862e82ef14ac2948aec828f13fc285866281af008c2a3403b9042389200ec1eb0d5900261878ae680030024000860b003a009c3d581dc800300ec0a380090c16000406b87fc828f00ec0f94089867e296a01dc0010012182c01d8f33000200ec004860b0112201459d41318e5226c43cc40898012182c5ca81e5100235440bb8008807700040048809103a205c01d807b00fa022474a83dd03a60024305807d0ed204c433888ef14ed032e28b8d40811312c43b480090c162e8450885b516de1c7a01dc009103a2024000860b028e00ec6ec8d510f8e0d2c1ab8a930b92296201dc76b090d000610780010112318c59c4001811200ec004860b154a083c00083af1821000611e808900762a941078c7d1582064455482eb003a2b9c57c8529166608b45958967117e032c004860b0002321c52d81a1131a2b4c2388fae847b022459c422d8112083c004860b1e361ff2107c08903e7002440e8b38839b0f4c400413d86822a9a044c03b0012182c044813d18221ff41d782a9173a14148658263179a16d42ba83d31c3d04f6044813d041e022409e81f3158600ec00e81cd0012182c59a8b2d0cde2ba457d85291e5e064455582eb11fa22fc59d8341190e1f2452e86bd0342263456a420f98c62cea0f9c03b011204f459d8c7d19990736004860b039904f6107803b0012182c11e81f30de6398c0098011027907ce10780090c1620042e68a31045a1dd400981f310ee41dc79d423d841e002430587cd19ca3542116c0090c1617345cb8a308427161432d420f8012182c40081778b9a3e1a038c8a511f201c201dc0090c1600ec0bb8b390ec21ff20f2c0090c1628c4165880082ef0024305803b03b605dc00081e5041e084c3b08a3110062aac15e83410f3e148c10dcc2b15a9084e004860b0de62cea107c009165a2ca43b08a3083cb0f6440041dfa16230420edc76f0ff905de01d80090c160dfa01dc009103a2ce40a3803b00123a4440e880909d6296201dc01d00122074404803b02ee076c0ef856f01962a520efc0090c16121c16483d900f201f419e41db8012182c0bb8487059220744048f0d0666075e3e38b3882ef002440e8b39028f002440e880914110226004881d102e2cea01dc009102e2074404860b0ede121c5048b3e801300740048809007602240138ebd0ec61ff40ef81768113022401d80091012051c59d90dd1009051e01d80090502187c310814681130024864803b00122ea4242403b8012202400e803b0c361ff440082cb075e0aa41318c630056121201dc0091012007404481d7004e1f340ed803b0c42077643a8b3a83b720247e4876f16763d7c5cd41d78112432400440898012202400e80890322075c01387cd103e00ea0ebc089001220240c8848518c623d40a341918c42341a044c7ab011105ae5f98922811300740048191090a1edc0448ce502d5022600487b7003a0644044816b8ce61ecc5a3810390222c3c5f98b0c81130024242861f0c42051c3b088091f920b1c79183b5003a3bec4cf836d02d602242d588111fc62b742948102832300740158009101212140eb8c7d18c6064440041d78012007401584850c3e1884635814683230f540a3caa51022051a098c39d096235b46738764814322d465f4009803a002405081910262009c0e6cdc30ff906ee6a58110834f104c22f419d8dba18e20c8c009103204c459d403b8076354209ec00f1e76) (ReplayFast.packedGroup 6 0x14ac67287fd15761d4c55e866f0cfe18da32bcf5d15821b3c5628f8915362afc3e3833306960d545408a650f762ae432b8ff1041a1b647924737878e34aa367cabf02ae2a6c47a81af10021ff41ed875f123118b63d78363037615ec06e88e5004e15945da8507031a18b20abcac3156e1eac56087b702ad195e6458aba8c430d7c2bc84d68bab0ba405683068b9f099c79885a7835e20022d2cce50db2301c00d81ac8abf22d460644898ae21882243c575176908ae010822a847706ec11d43878fce0e1a147c313051d0c9e00c832688ff0b8c71a436d8cde0db221bc80f17f9053e0a78b46880b1d8c48342bf857e1b3a09fc135086d00ee2ed803a825f1d8c3874073825e01ca09ac13500e5038e0718072816b02d403940b7816e01ca09dc13b00e502460488072802f005c09f4015802a04fa074c01501d1100e2dc89aa876301145a8431196122c5c2f38afa84f705dc5848aab218e297457d88c5018e17ec42042778b9e2d0a089c0a9017e044a133cf3107b6121a121c57118dd08ee06e8363009633043d89066845716742cd8145080a2d9a0e5c2e3039e220c40541c185c6073c6f541bb86c615ec5da8b4f038226cc0dd41c18af62d3c22e8bb5031a072a0ddd00f0abe0f820d6c18d0b4d02f634b87af004d029671d8a4d069229fa051c7af0073009c36e80bd04ce310c0008039004e1b7405281bb001e028c6c887b10f5600045b98773023206b2051c6dd06d2161c749860901761dcc2d68ec10146195c08841bb814a0da401386dd000201ec0e08587170a068430687b104f61cdc0c181ba8383000401380a5026e02f436e80390f561ec4000848116860af435586a903d610e457481c113022304244831115f5070624081c1168506b62408b43057a06b44bf81c1a09e279a05ec0a5004e000401c87ab0e7e36445c287b10b1e02f409bc57b01b63ac205ec4810ed502966c880270b4a0ec40528b5b1fba18742c740a5804e1ec42d2819d1b221b7405282db026e0294024822b0476364416d800100720b7413b83b10381029602483b10f62009c2d28d910dba093405280190baa100c30e800100721f544938562814b009c05e85730c0e3094121847f014902f600080390f5602f21d8c0270f6216940ce8d910dba081c10581368457009c3d885a5033a364436e82db0456092c1038137804e000401c87ab026e2dcc807876f076108ae6c880010072009c3d885a50dba1eac1158f7f0f121f643b7c573017916963d5876f004e000401c819d0b4a29723b7c001010d169628a8ac3216e2bec37a8aaa826f005409b800f1fde18ac2d241378c3a04da2d2c0bb0b4904de00b807b026d1dae28a8ae915861de454b476988b61aa20edc8011872076c3b3c3d7001d1d9630887fc8eaf2974574875715a906960bf81a48eaf2a5c53d8c0f16451d563118f6c8e87297463d8ae88e7b17ac69c473b89363f0a398cebd0ec633bc0c68191003627fc2838c968e5b0b9444447219cc6080c2cc432f81fe0cba359cf930d651c7e1db84d28e272a645928ac514fa115c597443f8b7210fa385cb8717551be603d80790ef51bbe731859911ea080a053c0a700e5166675d81af1375165e3ff818d0ff915de1e490a883bf341445a81df0f9d14e63af8e868a6f161433241e580163acc0f2830a89ef22344ab44a19a06003a208ce5f0b390e060c6819086ff257439041af8c2a06ba0f1c50b032106be30b800e81f7141c0c5800e81bf1b642d5820d035e1be454c84c706660d841bf8331017e2d0435786ab0872163c36d80e50306062c06f84a100e603ec562856d0f8e2c644048dcd0a4619840f189bc81f72bf45928b370cd20b941c086ef01f622221c0cb411b9a1f1a1bfc1af0df2131c1b08b4106be0ccc5928a990b562cdc334820d0db20ed435786ab007e169c39f8cbd0822061456282e5071e0e041bf84f71eca2bac3da857689ef10e459b8669148a284c4e888b711622554422837706ea096c12a825909ee1cdc58544f78a7214dc2cb859909ee06e4262870286ff0e3c17283b5110a220c46688b106ea291c182825103860dfa1c0c3330701131e10686d9098d1be610686d90df106be10686d9035e1be61ac8f251fe106be36c820d0d5e113c56b8b25153206740d746f386be404a377c7b5053d1b863aa8757001d1326759830700160c2c174839b1ca507ce1a381cf0d76199c49b88b3136a1a1c75983070992106c3d381f28db705fc0be8330802701ec00945178dda145a269c2eb1c6e352225ac7110e2e134c25a46b1933a3172349c7fd0ffe344c0c6800e8d1b0f3c51a467386c226fa1f2c389070606141f2465d8a5632da31cc3d707aa003a317c625001d18a622d86218ac2183c1d8c5650762158210bc00f042e442a30fc62b01d501de2698f850c3d01d62b4856308aa164a039c07300ee01d4007461f8e161aa230dc7510e4e1e6c266870e8b972d042e585ab20f1182e39385210f2d172e6e6880916822cf43a886d90e4a1c4438787970262133432e89bd0fca3f146fb8e188b57083436c8e1888ef02bc0e7833705c632cc5ea84768b1f1d743ad800e8b17198432f85230b1d15de2c58d2f06be29742bb8a97033a370c2d545c38bf62c222d5cb3f1b9a2fba2c5c577152e067459f858b07b63734613458b8596003c3ad8b3a8aef))) (q (q (ReplayFast.packedGroup 6 0x284a080c6b71bc5036e4fe87bb016b0d2c4ee40858f7627f2041c6d7050101ae1388269026a04ac254806480cf01e403d806107c9016e198832b06be264a028c5c315f501363d586dd009a36dc59d404d8f5601343d7819d0f6236ec043805100b6019c3e9806984ee09ea033cf5d057a2aac52e8ae90ee22bea02dc05108b611746c881e7001e06743d787ab009a1b743a88e19040e3d9c131805b005618740968f6b07be2df424785e280b71eac7b382630f5e0c8a028c439033a01340f386dd06d2016c35582071b222e1402887691fde15ec09b80db0ac6061c0c080a7022a02d411989d30c363e12028c7ab0f5e0144043405b8f561d4459d4051a16e0e1a026c6dd0ec601346c8404f845a2bec1888ae905522102026c819104d00ee520842d0ad62904027805100ce01a4035804d0afe016c04286c3144a28e4291803b089a286435b8a33040e082c35a85cb10420dac3cb87250e6635740a38083104e0402041c04f00a2019c034806b009a15fc02d8085147220842268a190d6e28cc01d81eb0b96287c26d8a230b4a346452288c1101a236c0414147807607ac2e58a1f09b60e347e2814686d7013c028806700d201ac026857f00b6021451c86b714661cfc3ac8a45101a0daa0a3ca23028e100a01dc03b144a13c42bf8a2e810b136c3e440838b96287c26d808501060f0c1fe436b8b96287c26d83c31d5e13043f6403b8076147219ac1a10cc900ee01d8a33101a291441e8a38807714744088a2b147220341b58a451012172c50f84db089a2864035806900ce0144026804f0dda148c3158d0f144606bc2128a1b14820e3c01d876f0806289c19a88d70a5633aa315c81d0fb6344c3af881a80e701cc03245cb89b6172c3e341e9865207a419845cb8ad620244068a4514821bbc51c456b8ad628aa2bfc7b3148115ae408851d89b61f1a278c4db19a5137e106899e89bb188c0f144db884a0d2c50d444d9482109450d844d147a0d3c027806b00a201a402680670f6639cc02d444d8f56290221ac759104d10b63d58a3c884b1edc520442183d63862201c08501060edc1fa436f8b962cf2088c57f0aea1092086c10d0222161402543678dc21c42193c6110ad6136a163ca0b13922d5a136c7530e2106b631581ac83d30d7c75b41df8bda100a0eec44909da13c42cd417781ba0cc410a800f0aea18ba0b0ce970e9a0f1476641558a3a10b4249414798323462084cc9f082e18f46b382d0820b1b5470c4101870600b41f282c70d5501861c183d1079e003a023c6e91046148c082804700c6137408b4047820a1ebc02385830dd2208c3ec852300c22b1c32d81090342068c6808421001e103c4a0872f0869018608287af0b061ba441187d9008e0d8c1b385230f561fe43d6902d064e103c013842102c2040408485650cc6018403e81471fe904163d780470b061ba441187d90a461eac6428e450212199433185070f5a077c08282811fea003c3a8860d0bc2017c7238116820b1ba441185230b061f640238e45021219940ef87ad190a198c2838101020a1ebc1b183670f561fe40138f8502c2178402f8155022e07a47238061089a184c053800f11da414c0ee826c80c317940bb863100f2358c7fa87130e7e01820efc06309be045a030c2bd03be0dba023c52310461ba42c180470842124c20780610f5a1ebc21a484d9b46166a378c07d00f20644378484789f63fc2420c2d112262f5c64f48278ffe1e967a887fc82f302bc63440c5818a05e2096c6dd03ce1d445b987a5025a003a3e0c7510e21172e33b87c1142a1adc2e58b2e819b1b7c5e740b98172033240fc7fd0ffe0f5431141db902e076a40dc1af0ecd069603d81a48ff31fe402c87591b21204e16590bc901714c476447f98ff20162402c7fd11ba06ba401d0190b2e237400747f98ff2206c3fe8f510daa36423fcc81b0ffd1fd6333841d17c61cb23b8c38f067107d60fa871e8b4f3f242d341db83b61dc40d747678ece200226dc4db17ed18be3098eda89b739f42b0406180c2148426d8e288c47188c31747e98a463dda3efc2e318161fc23eec6810a911f6e40e8d130fab06bc3fe47d38f5e00aa3e8c60f0c26003a356c6d9041a1ab23e7c75b08a51f36662879a8f4b187430c800e8f231e646b7877a8c0b0d7c302461f8aca158406d861e8c0b037460041738c0a05ca3c4c22d16fd1e160d788028a331b5c28c87968ef31de40c180148ef343e40c180168ed70b747bb44c58c7a19042628a428e973c9419446cf83921a1a335c74b179504c63a88e19026237da32bc6011de9122622a848882af055c7ae8ac11586195c4818f890b322b1232bcf5d16962b020abcac302ae1dac32b46378cd61cc230bc503070108ee2bd823a8b33205c3db87b30f562a0455c8ac10696185c2cc8e7314ca2afc29185ee8c2f1ecc55c87ab15821ed455887b7102e185c18986ce8c2f205c0d7880115020d2c54d83dd1a0a083c0bf8aaf157e263431b45ef8dda343a2ccc81715020d2c3bc85ef00362afc2cc8ce50b4a1d6430b8a6516ea39cc7918ab88bdf207c0d78c390bde20023bccaaf18562aea3b9c93d17c2327a3b7c6ef0ea61c945bc90710b2e0f723b5c821157d13d61068330855713d415588568c6f293c057853b0dde2a6c2cc83b50c6e17943088ab3194a328231bc001156a) (ReplayFast.packedGroup 6 0x1b543a8879889833bdc2608a3a8213242448a81088c2f1ffc30b870e8c7701f403c819083fb0c4444a81fc8c4f1ccc3f2461f84b2095427745f3857a23fa2f3c3d30fae31021ecc2cd06ed0c9619280a684070f6410145e396e6163c7ac800e8b97003c1e885a889ff0cb419581eb09fd170e01888828aff2c5457c90f30bce0004583456b9c1e13ba2b3c199032e2dec09b4109926204222adc55b15e514761a8887e89ff0ed416344f1863a04da262c2bd026d0b1e6568ef2807700ec163402f805e00ec26244ef807600bc39d42ab807600bc155422b805e00ec11542cd80760b320f2c03b005e07920f9c02f007607ca127c02f0076093a264c03b005e13220cac02f00760652211c03b005e108a001c02f0076000a26dc02f0076394a06bc03b005e035a076c03b01d9135e01d8d8a895300bc01d8b6880bb00bc02e414980760522251c03b005e1e02021c02f0076010a247c02f0076190a23ec03b005e32020dcc02f007606e2020c02f0076010223ac03b005e3e7a226c03b005e3b2a225c03b171910b6017803b09dd1096017803b1b55008e017803b0045003601d802f0019106601d802f1c5d100e01d8e4287bf00bc31d43b1805e365a1c3c03b1b7107c601d802f03e10dae017803b08310da6017803b1b650d960178836800f00bc0034351805e20d21a7c02f105d0d0e01d802f0c4d0cee0178832863b00bc415431b805e00ec5aa4311805e00ec42d42bd807600bc42b4267805e00ec41d4229805e00ec428420b807620e20f3c03b10a5015e01d8056829f00ec4274147807620c209bc03b109504b601d8ae0825700bc01d8bf0820300ec5c740f5970a011a075c96f1a1a29c206dcb2315d214541548686817b1e74800808c806b00d459540b58ea63cc41338784810b1edc8644035958229e43ca8aa880633c24560402f805e1ed4507402f828e282c0178a13041600bc5098147141620345038147141600c44f487c70f861b0c06d4031806227640a38a0b0f8e021450086d9028e282c1a5834113ba27841068fe9111e3eac87a40318062051c50586c5025500ce2c78fde8063051c50587c9069e0af2017c147141600bc4ec803313c20d0c0184033805e276401a89f1028e282c0428a01016a00cc4f480bd1ce627f205ec45513be1b443b686af1fe603aa019c02f13b200cc05ac14706aa282a019c02f13b2051c4c48a0a806300d44f880851402262405a89e8805f00d44f889ed028e282c0428a01006600bc01881e713ba04044f48bb9017a27844ea835101e90406080803513e2021450081471416281c3ac86c313fa257c3118b91141d04060a38a0b03ce277401a89f1010a280441689d50c0a19444f040bd8dbe11542bc861e816b13fc503403593da051c505803513c20d042aa81471416194c48d88c7010a280401980310f8e0c7440483b5180e281a01ac147141600d43e38809016a27e450786ef140d02d60a38c65141500d64f68333028e282c0428a0106aa0d5c1a589d913aa277401a8ff113d23f6c2f986b2806b15540a38a0b0ca6245c4788085140200bc01a80b5089627f43618bfa816b051c505835513b1029636e8e8a810b02d404280bd13e21a5c09b87af13da009c4fa852b025a04044fe86b90d7627a44ec8f8b1a3a34ec1b28dbb13c2029425182e31c6d03d617180f4826f02d409b814e844f1ffc3fe90710c45053e019802f0d3a252c44f810113fa053c114822713b108a60a7869d020227f44a588c7129223cc05a8085017a27c4017803504521ebc69d89ed17f627a2114c33306c2128a0a7cdbb016904063d680b5829e27545058a07016a284c05e89f102020ccc1a0834b06aa27844ee89d901ba14343bb86b30c4608a2080ca0b020231944fc4101829e27545058a07017a27c405a8a13010a00cc01880350c2236fc31589e113ca0edc77088c3141e251c080414f94160d5c63289f9017a27c450580b51426281c7cd8a0b016a284c50380bd13e20ed40a789e107b60f64311800f04532e4c507414f941603bc189814f13f220441d5414f8062282c04280b51426281c1ab8033063a230c4a380bd13e200d4308862b141e0406738876f0e7e281433786a0816b281c05a89e102023bac4fc4101816a27840a781010452230c1a0803100660c6c15eca0f0f6e2772114c085006600bc01a883f128e306c622869f140a27f439f87230f3a1e5c16786e513b20d0c114414f816a143c29189e90d7a053c4f088c32102283c3db8f490676128a0a7c6bd005e00d44788474816b02d405e89f1041609c40a789f884e3183c243414f829e27a435e8ce2816b053c4f486bd016a338c4fc40b5829e27a435e80bd13e2082c2ba862f016a313a0a7c0bd13e2082c06e8579057a090c0a78bf513b20ec40d0800f101a09c43e242bd841602f44f88579057a27641af84d6857b0d545fa42718d6a1afc503888f13b1053e19980bd13e203740428243016a068430981150cc611f42b340b5817a27c406e800f016a14340a740b596ea3c2c05a420b93aa079c4ee880d17dd079e3db8a0e810b051c50588091916079c04289dc83cf051c6368a0a817b02f40a381011415051e3d58a0e826f199c70440bd817a27d429889c3025b199c095c9fd0f66283a05ec0bd141604ac080c101141d04ae05e8a0b0f8602f45058001101a)) (q (ReplayFast.packedGroup 6 0x1645a190651676009c3d88a97009e1eb46e081bb020b145408440db88ce038406d8581091a05cc62e84f3000503c602c8b4320ca2c5c3d787b1152e2ba421a8d9d045a0d7432e402781e22cec02788231b761ec42c186e90fb203d452e85230f5e2ba402c80271b3a14ac3d68b23165a199c5a1804706c22aac13b82e30fbe09ec47e838f117e2b0c51f80bf0486158c13185e5001e23b47aa87390af903c668d87af15d2041457d802700b22c5c1ae822d1b3a14ac3d68b23165a199c0278b3b0dd22d0c17a811314f626bc35d893b0836065483286b101c203c45558f11187e0d8c6c4419595d2273452e8743015e0bbc4828c59175a24442238edd0845044e02c84810f5e2ba40828afb004e016458b835d045a367429587ad16462cb4333804f16761ba45a180e101e23c4461f80bf0ce604263588aaa820b1ebc0138059162e0d741168ae91b3a14ac3d68b23165a199c5a18dbb021232dc358810514b9042602c8480820b18b455540398f5e00e401340f1930a24c44c0804f0f5e2ba406d86410b1203c452e40e1922624545eb8981193e151420d819481b726040848984814b04d41c240a3883e16fc64f409b92fe23844c089090b8215140a2859c80a314ac64f890517a2244446f8657091a3a8c2ce809b01d9013e3d8804f01b60d8c3d68b230226012c4d78b3b00a215ec06e88e5169e2ed41968db11e9d014605280a30f5a1ebc57482a915aa2c8c02c8b4315f60144070822d16fe21045968439084d038656a87af15d2013c06d836300b2028c6ce87ad05522d0c2c38823020a1f6436a80e0820b14ac49a81051279044e027819d165a2cec06d80a3009e2b543d78ae90f5a2c8c02c8b85162e08b41ae8b7f0c5a2bea06dc7af15d201640518d9d0a56013c3d682a915aa2c8c5a189cd14ba01243d88a970eae303c0578547120a242c4878bad170e210c0ce8b2d0e66038433386b905ce0ba40e181d105f60bdc06d81eb188a1a6c21e874d069e093c4568193078e118206dc3610d1e092a052c7af15d2028c6ce852b0f5a029406d87b10ead036e3d78ae90f5a145402c80a31b3a2c8c56a80a514f61b1c06d8b2d168615f42328afb0476013a06dc0a50f5e2ba40518d9d0a56013c3d687b10eae036c0dd8afa81b72b543d78ae9009e0d8c3d68b23014a29ec363804b0a2a01640518d9d0a560aa45a18a97135e342c06d822d126a24f42c3810592222f8475181130a8d0296027819d009e0d843d6851500b2028c6ce8ad50f5e2ba45918b43165a15f435c846515f602942bd80dd176a179427f40a595aa1eb45918b2d0d7201645a1857d0f622a5c02783610f5e2ba40518d9d0a560aa452e8049015e151c59d890512161bac5d68b871de6327407040a3809e2b543d78ae90f5a2c8c013802b1eba1ec454b82e5014629ec4d786c7014a036c49f88bb020a06ec52e834d1965041685b82ce814b1eb45918ad500b21ebc02780a314f61b1c3d889af00563d7454b82e5004e2ba41548b4321a60d1c1c789791c5622dc4668b8706ea1a2c1288b3b0e321f02051c19d004d013e3d88aab0f5e013c0158f5d05d6009c052833f0af642dc2c387ad16462b540518a7b0d8e01644d78143059e202459d87510daa04c46db8f470e2d013e052833f0b0e01642bd904f0f5e42dc57d87ad16462b540518a7b0d8e2aac574822d009e2dfc21c8b2d16761ec436a8a97135e36dc17182ce81471ebc02c80a3044a0c8c359810480731eb401c4225820a028c05287ad0f5e2ba41548573044a00e4584422594ba2aac57d80c70f5e01645a18ea312262f5c3d88fbc820b028c52e8aab0f5a1ebc57482a90841028e0528ad50f5e2ba43d68b2300b2161c2bd8afb209e028c59680270f11028e05285870af61ebc3d68ae905521ebc85b8aab0f622a5c171804d0f5e2ba43d680a30a2a08b464840a580b22d0c55587ad0f5e2ba4154833f08ee041453d80a5009a028c6ce8b3b104610fc58b410588ee01645a18aab0f5a1ebc57482a915aa2c8c3638d1b05c6073c36e81050056367421f8b17059e2cec41186d51c3207ac11242cf8a2a363406d42258f5a2c8c0e7833705c601645a18e67117e230c49b88fd107e1a2c28a82250e320b3c32141059a3611dc5558f5d0f5a2c8c19b82e315aa01645a187af15d20e3c4bc8cab116214545b18f0f167607ac08246dd8f5a2c8c0e787af15d21e8c2958687161224fc01588bb12f23d7223bc33f155611dc53d8d1b0f5e2ba40138d9d0a561eb45918b2d15aa0b8c360822d170a2cea23bc7af15d21eb4154821d0f62414219fc7ad0f5e2ba41548aab14ba0cfc210cd1b0f5e2ba405782e30e650cfe68d8aab14ba2b543d78ae90f5a2c8c23b8a7b067e00e60268038867f1eb45918ad50f5e2ba45558a5d08ee29ec36e82e3015e0cfc02c8b43055236742958547120a2d8c4418e670a2a108459d47338f5e2ba43d68b23165a009c3338d9d0a563792389c041026d13a627485f28dcb06345ba443580b22d0c574802b10ca3d7202ccb3b00b2206436a8434899f133c3e346c591460c6a35ec1530ef102b605680b109e11ace3d6804d01451a864068ad68a3f1bb428f84928d3f21ac188424d84960a54126469d9a02074c0c881810229198e4048b07101a2c243778b0a8ca71b5c3ac80831fe919460a9868c8c87) (q (ReplayFast.packedGroup 6 0xcac40483331a3d01ce03987108497009c195833104323b5c118879b1051086e01387ff0496201a0b5c027167e29741ab816b21921f1a0b5c027167e0c4c52e8357103a137c596821b0a460f6c21e85ef0ebe05aa1edc81d07b639d221ec805155510d601389c915822ccc091811f06b9109e01390c908421f1c211c34b0b4110860138b3e87ff0bac5b843f1815e1fd2037c06f024d0f9e000818487af1c1430f870287ab04841bc43c18d8a09721ddc2ad09dd0ee61378e6900ee08821d7c5a90ef2017c0a989a4860f06fc1838d4487430b9409088851d110dae0cb83c707f10d8e24a841709c10d867ae8ac0810f021c5a0435d893a125c278434d93d61c5438883e50a0a01821a2c34b1cd50d0e16e82a0864b130c320813702960e6c18241d7871a3f141ff84b9033204da09ac1471da500be31e855709ce00ba083c0dd176a15a422d8fff11ca0cc41f08107064a04d45b24185830a075a0cec19d093d09ee40a827a867f0ba419d41859b3a2c1c0c2856d15fd0bde7138e8704de188a177c15300290aa640a8c06830b2c2417b818482b7148c2b8815a830b061454e8b051b3a198c1544185830a075e1778a88830b36745838b0503ae20345848b0b030a33945818d9d160e3f546de433986be131a17dc523103a194a0c2cd9d160e2c240c28d9d160e0ce46ce8b0705f62a741a0833f15921f243618db516010cfe6ce8b07035e2c1440e852301062c0c2f78a6d0d7e0bec7b88a9c85f72c1440e81af05f6237219ccbc916150c8e03083078d7a0e2a17dc2fb161606bc3b08b0485f72c2417b8d9d17922c1a17bcd9d160e06161a5818480e71c3c035c26f04d201ac00784a50ff601ca177c7b716110b3e3e8848685531f1c58342a587820c6a125c1af1051081e35e838283c7207419341d79b3a309c58341858f6e2a220afc9bb1726080a054c3d30ebe078c0e981870495029e3dd87b90da206b40538f1d031235a41eb8759076a02a457b8a59154e2a4c55f8e6d06722b92054c6d1014e3c740bf81890fee1d640d680010f5a01143c980a9090a075a054c7b90da23dcc2c28155021e057c3d985e0814f1eec36986d10d52257c7e381890f661eb43c98185089e07ac05380a907ae341418a8f39060a22c45b1817a814f081c05342778bca1ff2127c885068508f686487b5010903c65ff8a48810b1c3400084852192202458a823d010a03d42bf80f1076a0f4c1eb83d5001e09ec3db8001160e2ccc5548ae70a56202454a879305c6093c67284fd0a0e09dc70888fd192222fc004831703d62f1213dc0f50551093e5958af915ce14ac4e4866f047611346e98cfb125a0fc41df83c112421104223863f057a069c47f40f1810a1214404870d180e03d42bf8373000208f486487ff13761d4c3af81e303a605940c383a101e2092e3538edf066103c654a8b2b10121ffc3a98b330cde00045838af915ce14ac554879305c609ec6e98cfb07d20efc49084471bda0c6c709887b00b10216386848521922024560824f054a021454a838f059e03c459982ef049619bc59540f18e4a03c2125c70d049e02145608a95071e2aa41db803100022c1c573852b047a2c544e48b330b861ea4442890511a6092a177cb3315822aa41db803100022c1c573852b047a272467285e50c4a3ed41a18efb12122e0c56942cf859e00045838ac115ce14ac01888850afe2be455483b7047a27243c98a95071e113459583430e622cca167c2a91f623842154c7250ea6185c3fe42a59582093c55483b700621c3424290c910121edc3c9827b980e2cac6ac8aa915ce27244dd87ff1d7612b43a98af9166619bc226424f8e1a121440488f5049e1d54250424f849e3ed213bc7590d9a2662127c70d00022c1c573852b047a121486488090cee093c31b8ce5180e098c708820314f213f43298ad300d20f9a131cce50eb2301c35685070405093e56082630e1a0004583823d15ce2be4298857f090a432458a8b2b16fe199c13d89210b3612541278b330e4a1d4c387424f9242166c4978277034e0eec24d824e84f71c340008b070a62432444282e507cd09de33389c91242254c1a181a71c26166c09582f305e2048424d849d037200ec38e87450e09098e864838f07cd093e1f883b90be618fa125c52b06ee0dd41a1811f0242048c12a825904b617a41b5423b95ce14ac4b3422583f60efc18b41c58ae2115436b8c950c52038c2b241bb85c638720d3c4970b7e166a0cec33b11f102ee05d81a6832b018c15241158e223d843ce41138342036408a4109860e22c445c888317c219e42a44105883a1b1c4f140f59a261d54311876681e31d4c113400d866e0b8c29986671ac2073c47e88810f52220c64884471136244c4a18b871176241420f83450baa3d3400640db976e188a034c6c71a15016604a81450249013e5e888df1d0901364a788830e061c141788047893a125c12a84f0807314ac0bc40278f56009a015c33b1149009e02c8b430f5e013c59d80270f6200ac07a8047075e067401c80688057016401387b1152e1eb45a1906501b603c4015819d009a0412078c027009e01642f28b5b209d036e013804f0f5e0ebc85b402b809e03c452e858900b22d0c8328b1716761ebc01387b1152e1a5c3748ae90f5a2c8c0848afb038a2b0c0158d9d045a036a084c0f114ba) (ReplayFast.packedGroup 6 0x1bda05ac0271689029677b848d057901de24680ec80b71f1c645834b151900d66c38531013a14d4444888d0b390006013805b006a02e400081870379000603b87530002036c7808e69014a2e2c3118fef01f23a1c2a88ee6814b009c05c8b3f004e1d4c03b812f014a02ec35a80b901690296013807701b639a43a98f01025e02e401a800108a620f436b89fb080a113c31c82891f0a0294403861b09a2133413a80fb030208cc11887bd0a3e163405b8d46817702ec35440db804e01dc09787530e2202e401a90c90002036c6fb80631f0a36dc35a87c30841036e01380b9006a3e4470c4077806a000439480db039a18dc3c580771c3237dc5cf4187a19208fa06dc027030e03d43c58753136e036c5c581bd017200d4864805b00022c8c555839101f22cb20c3c187039b009c05c8035219206f402d823e830f009c0de80350e4e02e486487530de207340e986391f4e201c0c381e1188216ac1cf8d8483c3009c864827883a7009c3a98035037a02e4864805b08a62b5463b8b22839b1d4c36c878b198e1ff434987ff031a140c5d08216837b009c05c8b3e81f30ee45b9800e81b73a1c17b86510c4502e63928815006a1d4c5c882270c2d02d665d80358ea6207405a80350ffd02d640e862b0edd00d63158753103a02d40a8806b006a2cb2035c00119de06340d78b7505863b9c1108413096900d60138753103a1d9405a805b0002061434b806b0c721dbc05c852301f22aa40188af915822c84298866711fa00d445f8c8701b6296a07cc81d00d618e43b78ac30ea6207403586390ede1d9457d875300b602d440e83b500d618e43b780b90eca00040c2853101f22aaa0c4c6ed109103e617585230d2e0d04591866703ea3b2453d8a5d01b71bb402285851d8d035608f81368173009c05c8b3f08161f2205ccaab06821082044c0271f9a0224554406b8ea6235202dc05b103a1d4c0358d710fa901ae02d881d16ed016e01387530e461c3c05c80011f62035406d827b1e0201ac86480f90f76062440383850a06074c2688f8501ce016c0b14189804e43241e9816281f31d4c39180db04f603547d8870f092a00040c287e70f721eec14f822d01f217942cd892112121df207cc02721923a1c1d540db81b63ec43a987bb100e1ff4636831481b7009c06a8fb10ea61c8c38780b90002140c31d8289037a1a543d986b5197503567d887530e461c3c05c8227101203e406d8e0b01aa0afc3e640d58ea61c8c05c870f01aa036c0008623037a201c0e68289001e1a540c486cd12c507363a988070e4602e438780d50a0240bc0a840d597163c04137800f0c46035207cc7530e46089c40a87bb084d036e37180010af2036c26684f91f0a0a2437386950f76078206dc5790f360ae4146808d008a124424984510511035625785010b8e15a205cc72304d902d640e80b48033081400c8809198e0734125821a803302e400083d3040a0064103830706a502e601380db1671006610283d3000201f419182c11e1a086400c835b061a179a00cc0270496000410283d300fa0c8c1628e87043218ec327864b058209ac00c87bf0172154c07c80d5081e371417740f9804e00643df824b000208141e9807d06460b1474382190c76193c32582c10172154c78680791eea179c1b884d108620bbc36f81ee817303e405c42ef804e0064000820507a601f419182c11e1a0ccc06d83e08433009c000820507a601f419182c51d0e092c06d86111051036e013820500320f4c00080db04320bbc03e832305823c341d98b3e85df0f4c0008207060e3c341ad830d1882179c0c186230a72003a10cc0270032081406d8b3f16462a5c59686b71341036e31583d300021d64743818b01b618ec0c88207060e442a102c3d306560ccc10282190f8e108210cc3d31012301c59d420587a60cc400c8001040a06fc1c582ef00f6061c1d78e86840b0f6c1e983310432081459d43e1968a009c3e543db80320f4c195833304961ddc404892908410ece19983591251092e03c807d07a600046638ced058a0c8a10dc18b035e1372103c5a90436081a102c3d300320cac1ac8331040a0ecc1188ed70c560f6c35386230152092c0c843b39c8e35741d943db87a60cc410680191d0e1d7c1d7cb2307b62cb213ac9330f35092e27e879a843716a413a805f0ef103a60138b388033009c1e98001167e00641f08e87198e202410d82ef04d606fc31183311e1a03a41ad835f1b09086e1e983af0662086c75585a884370ebc1f08cc71012086c0138b3f0eee29ec1e98331042a2cb435f802707a6238c195421b87a60ebc1f08cc71d0e006400781af0a0e13f421e838302a6086c073872f049510f61f08e87035e006400784fd0a0e0f4c1d78cc71aba092c0738b3a875f0f4c00083af07c2331c00083d300fa0c8c1608f0d0666009c404891c87c300641e983e1087a10fc60f85a8887f00043bc805f02a63494713443d87a60cc47948f2087c300641e9800107c20bbe1c182ef07150f8600c82c51b9100661e9800100f601e400c818301b2172c1838f0d1676009c0b587bb06e100661e9833100323a1c35381871dbd006601383d306560ccc198807b167e006409f820507c206fc53d8b2d07161afc0c38cd91bf100666e1807b00320f4c195833100f21dd410c835f02d50f6e0138b3f1bf2))))) (q (q (q (ReplayFast.packedGroup 6 0x74c5e38f550fe60ec44c08137121222d42e283090d0211f2050c697010e1c7438d8669178e3c541e487b701b6028411782590dfe3d543f9852f0a520f7c1d8898112fe21a44498137116a230446583971ba234b43f88337023607fc068831e845f036c29d81a99e2a0f241b980850352279a050c0db1e2a0dcc29d81c9010a279c1c780a1130107760e68421001a08ac1ec80870172009c11787b71e2a19a42bb89810cea22d41e48f55130e1c7438d8bc701b60f341d88021026e0e5c0ee43cd8cd2096c0e481f910b908be21081cd0cd21c74006822b0e360f643db80db178e07340e98087004e0f2c1b9853b010a08bc0a184bb077a0e3c6cf898112fe2614297852d072a159c11f88cb126202ec3108375030e096412d8511067611d21e5c52b0b7222147aa892107960f342b5859a87b30b941eac7b701b50f4e469837a84ef00c47ab422b805e10820eec0db1e2a0b0c77241d9904a1ae40c08ef303d60ad20dcc199032e13120d5c0db04420d1c75a81e082030dd41bd82cd020104b63a387490dfa167c090811f09890406090831a812f1bfc1ea8040801b1084006802f8f6a03e2006c1d307ce16e429581cd084203a440a871d0e3619a45e3800d0e7e1d843ac875f012e02e400781810c4a0bdc07a89bb1e2a0d8401883b511fa32443d488850d82250c33d841b11a624846238d3f03ba06e41ec88e6801b205413b81d307ce16e4295853b102a1c7438d8669178e1c64006818105ee207c3ff8597010a0d841ee8481200224b456d400d83a60f9c2dc852b102a1c7438d8669178e1c642aa87ff0ffa165c31d800f09fa1e5c35a87b701b6121405c8b7f030e1bb40f0800d005e3c5424083d306c1025e0e983e70b720734074871d0e3619a42aa82bf178e1cfc3b087590ebe02e40078165012e244c4a181011aa600d42fc81e1088a1aec096869a812f0f9c29881cd178e2f5c47088fd090232642a18e1306c2025c115811903560762080c0e90ec21d7c00781d307ce16e429d8531039a108438e86690aaa0afc5e38913125a00d4080867b193e324448288df0b36384c08c843503b202140d58c8906b910d61b082f1086904063ac80b907ce074c2aa82bf1226354c22285310ab217e44a187610ebe003c39f85b90a7619a45e387b70d36036c0f581011e2a40540428cb7017500be1f381d30b72250c38e8f03125a244c1f385310aaa0afc0e98bc7047a00ba242c1d307ce16e440a8ce505521d6431d818d001e0ebc27e81870f2e01a436c81e089032384240849d0b35120647088fd1c260bc40dc40ab81560eb223bc81d0f09119e40b85a688c32a4c02dcf4900b6036c23084df02c511862308a8b00b63d2406d8a6105f62a0c364905d01b501ae3b18817203201ac75e446181b618cc1878c6501b50bde40a82f702bd016e06d8a9708c20b0c02d8371152511867c18a8d01b62fcc547445b83023c541b0827b0a62134a1f1c2e51d490ee636b874a86fb103c007851b0cc2068c43b87e508a20cac1be83e281c317ec070419386e20ee2062c193018901ce780807284c7205413144558b2a18c2229c5950bc100562ca8014802f165400b41858b660612228c5b1030904ee09d8184889b17640c241338266061209cc1390309111e25381848883175c0c2443f8c3a061221ec60d030910c63048184884f181c0c2440f8b9a0612205c4b10309101630c818487c312cc0c243db89560612028c5fb00a1038629880e0877320742d24025804a132204dc52b01350dae40784c0818b17f40624293852603a20d3c80f06d502b629581a68043008405641a5831a06921d6c02509b5032e2c280ca814f0eb405343b38dbe211a1d7c75b0a310eb636f84fa875716e45c1439f8ae21a4209ec13d01d10e4635081868717205c401436f86de021a1b8c8150ddd0d6e876808686af3edc2104353942a021a19ec17f1fd90c8e6c181e0862b163c75a430f8696016a066c0450dbe0332186cf9d0dca0ad217bc8f50c450bbe2d6818485c316bc0c2405b9b060b0c1998a8b06ae292c17782e105ee2a0c022805b0dbe300406683ad06790bde54588111b060b0c1708c71151e31dc5468a930b1e19c2177ca8b1022360c161820d09aa0bdc6c182c3041a0bba170c2e109aa20441a582f706960bbe1ab8a4b00b7016c54942e185860d2c1ab8a4b01b2360c1998c00849b16d40c2405b86660b0c6c182ef09aa093417090ed101a016a170c6ed111e011439086210d3a057a126c5851516204402dc7b300b5033610680cd049a0b846974307890e1f4410482b485ef31c454142ef952e0d2c21042b581ba0d7c19641a9871e06a2013c027056902160138084847b009c11e40f1804e03c211dc02704750b0e0138792857f009c2bf42b9804e170a018c027006101d601380748077009c01d4111804e0442144c027216909ee0138e1084f3009c2c54275804e1642137c0270a2d0026013800884db009c187426b804e3df2125c0271dfd08fe0138dd2845b009c67f4227804e1c32110c0272139086e01390828433009c6674217804e4322103c0271e2508160138dcc83eb009c5e941ef804e0dc20f0c02714f1074e0138b14839b009c59941bd804e1efa0c3c02715a506060138af8825f009c2c940f9804e2b9a06dc027152902ee0138a5a8173009c59540b7804e) (ReplayFast.packedGroup 6 0x174c09480db0f6605160f080f90a560d841c78f151f6609ec0e541298f6e108208fc37706ea048408f86ff04b204dc3f985ff0579047608c845081e711ec22840c383a608f465a40a9858a0e0a042c181057e10aa03bc2af078101c61ec8360800b00147da404183021e9c497892b122a2f443018173008101be40a815f0152331a02bc05706fd01063d38181057e01dc2ac400d8f4e17ac20887ea800b00143d3806f06c208ac29d81cd001a021c07484210e3a1c6c33481d3178e021403880c305c60b9c1748f1501e626044bf8987121224544a289511086047417e82ff05f202c40578021034e0fdc1fc820b03ce04dc1d680bb008221b44548e2b019e2e9435a89a90e12060424e8499080e07740dc80b90566306a08ec1d30a8a17141d6854681e70bd45e3807f0fda3be460987ef03fe025405c8749037217ac09b887b070e0884058839b0252053446c40c387aa108204ac7ed0e923be4609831a80e3021c0e683d50a7602143d381d3178e0b9c17483c7078a01c40dc82bd04520c6c09b887f070e3d34058839b17ae242442a892d025217ac64440718e8e17d43f5898112fe24244a88f4d03ce04dc454831d04ba12645cc4005884208ac29d81cd001a021c38e871b0cd2074c5e380950172009c002852f0a52060403883b5010a08b41e183c5078e030c05d83d503360dac1a480af10e225fc0798c530d3e034a061c0dd1f3a1434472833103c2036c19981eb0d76073c2458ef280e301c478a822b000a14b429781cd0cd20034043806f012a02e401381450a761c745e3808500fe26044bf8909116a25144a880c303c21aec5ae8ef3188e0cec45288f91c622e6427684be818708ac0028529030200340438095004e02e4061862103b2061a061c22b0842073438e871b178e02ec0f883d480e308ac002800d010e025401380b900de0734210871d0e36074c18980710bea1fcc4c0897f1182254406183170f6e0b0a061c08703a617d4296852f004e02e429d81cd178e07e41d8833b026e22942e28e31173213940428199186901c629481810a5a14bc33481450e3a074c5e3811d0bee1fcc4bf8951018607e419d80708187074c2fb87f31302251446082c7063e306c35c80bf018610e40c38b6d017504760a28bc7089605bc4a38983023905be294852d0e3619a460d89f30d7219f422488e711d623dc1ef8267093e095c5cc885d12b100160068087012a02e4037822b039a1c7433488851302001408ec23d00fd001604381d3039a02e4013811d0bea17dc2f8866911fa250c4428953028a0f0c1e2831b0622228c474816f04ba06cc0028c1b13e61ae4224416f863623dc3348b99097e00142038c8d18361aec0fe414583a617ac295811d847a12f204ac06f04560734006811d03a614ac3348de10b7214ac04385eb0e3a1c6c3348bc70a8a22144908e13028a082c43f8094824b37c405d80af07a902562958885124226042cd8e130dfa0254092816f0fe50476115853b039a0034043871d0e3619a40e98bc7023a060415f8529110a24bc4c080850e6e322438987ea823b108403783610456003407481cd0e3a1c6c3db811d076a0dec1168397820e037487380a086f71edc06d8bc701760dec116411d81d208ac29d800d010e073438e871b03a6036c08e88db13020214110437b8612028408d887106d72f5c45981f08613386c1e7821503de0ca2110c0db178e1fb460981ff0e7e1d240dc8137035639220ffcef900821fb208ec71d0e362f1c48488b5023a02ec0f8c0af0692269c659800b026e1a041d88546823b24e4043866903a62f1c1ce8187023a171409b81270c0a07840e78d9483bb041c050875d1eb1049e45a8221110a14f400583b0823b19dc29d8009030e03bc4608909127215540e98bc71b4a11f42a581c90162379c10581e703c221b445786051e2a047416a8221147e0dac068411d8cd2095c0e481f710bd046e29d81d3017601d405f8bae80df08ac0e6800d010e03a4210871d0e3619a40e98bc707b201bc2f285eb0bee17d43db80db02360ef408e88b503ba07c418d8259110a19a4297852d03fe015c10588fb10fe12fc09383d312b107fe296852f0cd20e5c18483750392233c003895511f612fa0f8c8b5070e051c0ff830903920f7a0eec8b50cd21d2444286750a5e077208ec0db039a2f1c4668953023a0dd40f883970e25047606d837303a607345e3825904b60c6c1ef8387028e02c41cb821b02320474228824d007611042008e7903562f6a08dc0db03a6021c2fa85f7039a19a4013811a83e30dec3848119092a0932097c12f0ac107765e3831b0076051c0e48308823714ec0428cd5077a0e3c4c0897f110a19d4465852f06ea096412d803a80df0734210800d04560f640ee806f07a9028621f8405001d01be05080870e3a1c6c33481d3178e0f2403787470e92046c0c08529110a1cb44668be111163d346eb814703e20c6c0b6837a82370ef419b88b117a208f43f7406f8792021c38e871b0cd22f1c1de83cb079a14bc296811b0fe607244c0897f116a232c4a8830906f6015c10588fb10fe01bc25f43cd810e19a47aa43cb8cd2074c5e383ca8793021c1de825b0dfe021c38e871b0cd2046a19bc53b03a602141ca8979017618140f0422f8c0a37c40f08069030d07fe0588909116a152434083088237)) (q (ReplayFast.packedGroup 6 0x163c35186db0cc2063478b40978e320014410803d0fca018c014809705b6003c059818d031613d2059c66102fa05fc27a40978e320014410803d0fca018c0148371039a078408b808d0d9a1b5c3c38079200208547d9827b030e1c6c38e8077012e405c6e240978c662f1c22a87b701b606ac0348bdd0296052203bc6610cb63fb4085832e80c701f428d875b0f3a1e5c14b86d9011900f601480050e3216dc031851b084220842ed840f137a03e4295803d0eb603541d7879d1f6609ec0c382dd03c201a41ea403d8e3200140148063084202e40e6866f01ce02cc043840f0b6e26f42ee85db01f2009c03b85fb0302208404b803d06c214ac7da818701f21edc13880db07e202ea01ec187081e176c07c852b0bba26f4410851b0b6e1ecc7e287b71f6a00f413880db0d7202ec6078d0903c2070c16e83430f3a099428285090ad2105407140778cde14ac13e84e3178e066408483611f8a1edc7da80db05d20b9c09687f3076a0f141e38385007601dc08c849d173213dc709412d8a5609f45e3897f11c2166c04d835c821314ac1de87f312fe2384056848081cf073405c866f0166021c01380050842103c2ed80f9137a09f441080630b6e1c642f28433051a0a5c3d98fb30e36039c4bf87f3076a0ef41c1836081cf14ac5e388e10902384c1b081190711035603e807b0eb61b347e380e70ce21e6c22c808d052a1a543dc8526818b17ec292409780f6090c06e815a80c700140848005012e192432585e50b6e07345e3871901f2018c21386110fa2184c2958087084226f413e82d90f3a1cfc2c780b90cde06643d98fb30e360312031c029000a018c0e68005012e179409680d501f2060429486490c9616dc5e38719010e11540b28421137a1ecc13e8fb304f61c6c0cc813f06c20ef417982f10902244c4bf87f30e7e1d243a3879700761b5c235818681ab001404b86490c9616dc06a812d881e108206ac1cd017219bc07c81810a5217945e387190166021c22a802700f21be43ce87970d6a11940c386e30dda10847d9808d03321c6c38e80c5827e0d841de84811ea502ce014800500c70dc4210405f80c6017c22940979f62053407c8171030214a42db8029000a07345e384211f6609ec1b8840f137a1c6c38e80870bf6066409f8361077a120417282f305e225fc3f986ff0e921d1c0968921124a242446980b306f2025c06a40b38a520e4c166814f075a0c6c4318549018a02ca09fc1cd0e3a1c6c0148bc704960e8c3db8e330706036c08c826504c20ba41738e13001e248409f8183121222d4200832b00420ccc3ee81e483332214490859d0b36046437e8f55076a0ef4719836082e3053401480050e323ec42108371010e05a401389bd104209ec0b8862f0df219542b887970f3a0b7405b4171890e02e407c840f0a5620847d985b7001e056c0c386b90d8234240e181b102e2002465c417181723ecc0c386b9137a0b641518371010e1774207882106261a64779866b0872158432a90010f3a1e8416280b7054208747f0838d1f8a07f406d8361078e0e820b4c0f9081e14ac4de88211f6616dc0e281870012121c0b480bb001e163c2a182d912161e743cc88f10a1e1ad436c8dcb03c105a607281c5030e03e42db84870c5e15a405d86550872150c48588f102d2078416e83f282d31b1c239414d82120012094c4910a123b1a084c5db0841020628d850b0f2d00b609c843d08a100a60e6802d07ce05342e980f91e2a001438c822d0252036c16182e31f6210847d9827b01d2103c38d871d10421f941c68fc50a4200a44d388b116c6220c18c8529017e0604213856308a219840888e0080530b8c3198bc7026e051c44388ad00520ec444288fd1106236c45f88b1062e020418c402985c60f9c04381c9197e22c44598b631106236418b81ed0a5207dc0c082d5084e00a41fa402d81d2053421085d301f214ac0e68f15000a18cc5e387b30c561edc7d9827b010e08b406d82c30e361c7417188fd110622fc46c88b11e0a28fc4d38147110e22b4016838d01031fc40b48198805b18ac78a87b701b603e429582e311fa22fc444888d110622c449a82c3010e1ecc7d9882106e62f1c38c87e50b6e26f40d3810903c205c43f481c30102061c5d5802d0d6a1e620b8cbc71e2a03e47d980db058614ac17188fd117e220c4588889111a04240f08f0503d6241413780090a85042638d871d05c6269c09b88790a56073c0f681090baa05c20d3c28d05b20f920ccc1cb07ea0a9c16a417186ba05c20b7c4130811057e21382ef08a2054c7508c2d0ad2104c0e3845d096d047e4668981023d0536074842106c204a406d838f05863c541db80310ba603e400281cd029a103c3d98fb504f61c6c38e811d02be072412d88c9197d047606d836101f20c141f188b10a5221140c0821b084e04720afc36101b60e3c1db8bc70162008409b86750a5a21e446683ff1c0e086a0a6c3610252036c1c782c31e2a0edc01885d301f207345e3852b029a02e4337823b05720e841f1888509a6250c45880b1119a07ec0fc8cbf06ea0a2c37f8fb50e3619f401081370d32110c15e414d829a08742e980f90a560d8409480db071e0b0c78a83b7006200140e68bc70d2e064c043815f1b1e0a4444284d312fe22c44668cbf06ea0a2c0ea871b023d057e3d9827a829b) (ReplayFast.packedGroup 6 0x2ec05783491c7d05a62958d9882bb05740744077884e01da0aec2890f6e15ba0adcedd0175056645f82d717e6156a0a9c73f08721ab20a7c2e7067d05360908f6282970004074414584c603a2047c81519ca1d640a286d91876188c2a682db011d052655f89d71661051640a8c0719ca006c1c041098372191c32285bd028e042209fc605017504e6237846d13c503361ed8073030900561af80cc802701947e28265002a0e0c2138013096e0bba033cb1f157e2cc452c8aa715ee0bac334880a802b09941088067002904b61608d5c823f0d5453e41098bda0c6a073c3bf0549011e37d8029178e1c0c023870481233c5413b83608103005c41081110aee01a62f28dda80570ef43f9810912fe09544a88900802f1bec01485b7081e176c07c852b005602e43d98fb3002e1b6436b81e1030e00244b08104802f1bec3d9827b00d2005c1b0802b0172103c2ed80f90a5626f439a85b7104200a45e380810c92148c28d8091001207840b482dd03021e642fd873f084a24142a140818df61ecc13d8069002e0d8401580b9137a1cd413e85db01f2103c2db88210f421e5c39f875b01020b643e8816881032f1c0408180812326f439a85db0b6e1924291851b021e05a40c040698f66005c01580b9081e176c4de83d501f214ac01886fb04f6220c458888512a63ecc78a836100522f1c17a807105863744034873f0b1e05941eb40698e6a20843cc82dd0289005e01580b9081e176c07c852b137a1cd42ef85dd0b6e20843f386fb00523f143d987b71f6609ec06d806905863c54171888511fa24844a988bf002e1cfc03881a70f3101c635a86d90382078200bc7e70df600a4381870509361274128806707120e0c08c8017002a0ed42ce8091062e18040d982ad007501a63db80db137a1cd441087b30bba3f1405c840f0bb603e429585b700e201a40f0820705ba1b6407387a1049619240b481e9070901a60c3827b1f6601a407c411784e2092c0bb40718dae148c1d787a1051a0182015c9bd0e6a09f441081170a461dac0f0811f00e21ecc7d986bb0e8219bc37d8029178e0dcc3db80db05ce0ba44da8935175a253c74b8c8d0e06240412e84070055047e08b89bd0e6a2084291876b03c219bc20785db01f214ac37d8029110624d43d987b71f6626d406d411d8d72350a08bc187081e176c07c852b0b6e1bec01487b318063eca089c2e506c104460c38fb30d721bec014866f145a1ed4004410f805207340c38fb301f200243b98104821b07d4388410b8e0e1c143a3849e81ff0f8438740fd887a0bba073c6d91add038e387846307b60192039c1390dc201ca06ac6670171025e1ed82ee811b04cc0c24029805203a2040c5fb021101f67e2838480ef103c17740299f6200a2024c13b08a100f640088050ebe080a017c4870c5e3fb432f4029839a00bc05c866f007a00a4002871908423ecc1b888210fca021c013804900fa1ed407c80770862142c307808100f2060435a8465030d01de28d807d00f60dc404388210cc2196c7f680ff021609c42c2837d0302061c35c8464809310843db802f0e3200142108821007a1f94024802906e21dec03c87b500ed01e6291879d0f2e0a5c376808c80ef00bc014800508420dc4024877b001e021c0138719007a20840e68fb30e3a1c6c3f280b9030e002435c80d500ee01e42908d210f2e0f441228235065101e614b838d0cde3f1403280e301ce067c0ae80bb046208cc72640778e3200140178421007a20843f2800901aa3ecc05c81870d72036c014837100921dec0078087004e07341c6871d0e3619bc3c8879d0a423f141b080e301ce0b9405d823704720b3c0898181022225a2024c02f005200142108371010e009c38c803d10421f947d980b9039a174c059800901aa1edc16d82090e3202cc0c38821012e03e403c8371010e1f941c6871d0e3619bc06d804901ce3f141d2824b0a423b5c03b83290bca0d7c7688e290aba0602073c0db01f219bc1b082e501c602ec15a897b0301038e06d836105ca0ef407c8bc7181a02bc1a488b5023e0472024c209030e208404b838d0f421e6429082cb1f8a0d84172847103023e7405d8049181a092445b81c30e1503564108fb30172078405b81951f8a0ea41b08e1701b502ce4108523200203543f4879d059202ca06ac8210a46400416d82bb0167148c41087b706620ca40f780fd0a6d025e35d86b903c2061c16d87e880971ae40c3402f8842012c0174057801e163c6e2404b807a1c6400288210fca00a4025852b0a5206042138451090e380433085211f8a057a025c03d0e32001441087e500521a5c02583a305360e9c14b83610f66036c7d9827b1b52078410387e90db2091c124835f0091012e38c803d000a20843f28063039a00a41b88087071a025c2918521030e01947e283a90282054c0ac815d06c2036c1de82e50096015c0f0834701a9015e06d80571a5e204c75a405785ca061c5e3833300ad012e06d82e506e2021c1de852100ca05042918187178e012c059832d0666038c02bc35f017602bc6068bdb116222e4265884517c20dd42a38283083a015a071c33301b6061c0f080d59b9e3ed2059c0db0d2e081c1068321021a1ecc05d8c0f1f65012e198832b042a08340f7800f0096043c326818e812f1c6401e8005104200a404b879d0f42))) (q (q (ReplayFast.packedGroup 6 0xfe07c852b0f6e036c3d9827b1f6a073400b8029178e20840c085fb1e86061c291803f0fca0e347e280531226250c4bf8d551d4617e42c087f3088a02fc1da83c7078a0fb41958331062207ac0a789f312e61ad40f082311891014e4a880ad06c61c0a01fc1810bf61edc06d87b304f63ed443b87e1028200fc489897f1d461fcc05f83b506620e0c0df812c807f00a407c81811e86061c2fd852b039a2f1c49b89510476388c05689b512020db4174841708360eb40f0825104a60d3c376806107060c6c06583b5177a056a016c0b91f6a1ecc3da80f9104203640408053005a061c3f28521016e3d0c0c0842703163fb43304025811605743db80db0f6609ec7da8087039a005c01487b501f2004c189882100ae00fc0c080a9004a17ec0f087e5068e073c1c68fc5032a1ad4716889b122635540368ea2807f14ac34b81c5030e045c05d8c0f0072078410386b500c600fc12540ad926e2f5c47e8dfd0d1100963f087350f66015c3db80db04f63ed40e6801700521ed407c83131042060405485fb03c20d1c012889b12263554751843900da1ad464a86a91a4a1d6c030406d8872073c2958697178e1a1449a894f11be220c05682e905ce01b40c38da3121a27ea036c43b181e2f741a88365004221b444b8ead019e01b41004025839e24dc45981050d0a1a240c386b5004a148c3e780af0502003c05d8d631ee500be2078427005e1f9206fc9bd0fc609a41a6408b8f66022c59280df165e1edc1ad8bf281bf022c009815d01be0d4c08f87c881171ecc04540b38ae218bc4108523073e003c1e780fb0cca02cc43b87e11a6503ee4de87e308f1031629585c11e7d014e20788210102014a045c7b70116031205bc0b703290366207882101021f947e28521005a063c21880b3001d03164068bc9069606843e1408b82ba022c00940bd881e1b641068eb50d5e163c0b780fc81533ad405483d10b1d022e3db808a8153208436c8eb5041a386c2c786af06621bcc0f486db01f638cc4de827881172f2419984231b06300406c831480c71b641068ea90bc5015e3db88210f6a103c016858f1d6a02043f283a31f8a018c7768521032a433c02b80bd0d4a10bc10c844709c10206016840f10ee1f84099830102ee1142009c15d0116021c11680130f663c543db80db05c60b0c39286fb0f6a03e44108fb3006202e4333808106c20e3c07881e1015214ac39688850f521c7c1ff87df0742222c4668981117607ec10d837500d233d409180d11bea229c43640a986c23c543db80db05c61c940c2823f119a0dd40798251012310f41b340819f66199c3db80db05c61c945e388210332272c29588850f5223f444189811176231c4898935120a2e0418c81e1017e01a40c087d1185a158c0c3826d0aea1ae45d3868702d202ec14581f080d317ec06287f3030e1cfc29186ed0f2d00c67d987b701b61c943da80f910421d4408a871106c20944098838f06ea1ad436b86d9119a09b412081e080271ecc04581cd1e2a1ed407c808702ba09ec00980b9004e01a41b08031012206040c2852b047625fc040409180620d8400b8f15104214a437a8091022202ec2f28523042501a604580b9010e057400b8f15045a1ed407c88210f6e036c17180a903020614295811100d23d52054c08b1e2a021c7d987b501f21edc06d853f03c20b8c116852902223d542fd80a88027022c7d9827b010e07340148f15045a1ed407c8bc702ba1a5c0098361006204040c0813b0a5623f444187a9110a22fc45888d312a61edc06d82c3071e374482c814d181a0f5c091874706d1040601883611e2a14a447e88830f52222445f88b111a6223408087b701b60b0c1c78a3f1e0a37444bc905906ea06d47038259131e21f2080c52900620d845e385fb012202b43a3874902020954380812b0b46170409087128027022c7d9827b010e07340148f15045a1ed407c8bc702ba1edc06d82c305c6067c0c080130a5601c447e8883110a122445f89351162254c1368e67134e1a240f581d10d561cfc2c787030e0a05941dd419f8f6e036c1718fb304f600a4294807111fa22fc73381eb0d561cfc2c78f550bf600b209dc8210f6e103c213807708a206340b7813b0ac10636690862681171ecc3db819f164a2ab454c808b1faa2cba045c19f02ba1ecc59287b715322ab40c6820f01162b5a0d0ca8515190616410840f084e01dc2288ddb038e061409dc5690aea387a045c6d70911004e0ae8821081e109c0168451090604cc09d80130a42196c3308575011506363d9818d0f6e0b0c0cf8b2506de1f220cfc80d0e9d03ce3928821081e1f94079815683331c94410840f019a014a08ac7510e4a20847348463137a1f947e285210c161b6408a418d8f661d3c0c6880d164a2ab4597834117e506360c6815d0dae1d3c29188210f6a1edc7a482c30f9e0a04007880d15d62c9414f8aad166e19a4171867f1ce602bc53e8a5f0b0a011422f81a10926113c81686648153057437685231042103c01688ed031e10c400782db18921e7c7e280a8831f196c3308e0508a100b6207802c831b1edc16187c705860e444068cd31649062e7ce83cf059d0616213856083070ff414383f882b703e40c0852902b503060c085fb1302245445a890901f202ec751809b015e22740608eb3075905de218800e82e3) (ReplayFast.packedGroup 6 0x3c543f7872b130225fc4c2890900ba2384498854510fa384c0ef80588007005c0438003004e02e47d981cd00261ed400280f903a6089c00387a70a5a14a4297808500120c4c3db80db001602ec01c85e51a7226044c28939126226d464481e109461884025400b978e066c1a480af003e002c69c8c33130225fc49c890910e622d40f980f70272010a005c5f50bee002a00fc34903360f140b0807f0f1a26041cd893909521ae4251400b815e0d24114803b10da002c0698c3080131ed407c852f0a521e9c043801303a62f1c113822d1e2a00947778981130e2304421800901de1edc06d82c3147e348c11281f907be21a445680d1032e060a004cf150f4e2f1c05d8089033632bc112818303f20f7c4564007802e021c001802701723ecc13d81cd00261ed400280f903a6089c00385550f6e036c00f8313001202ec01c85e5080a34e44c08939061a26d40f0403981ba2ed42b48579087233f40c34009978e02bc01f80091a7226044bf890910e622d405681f3007100fe05788fd110621c449a8905116226d42a38039883a010a004c5f70bea17941a4819b05ce00e41e2807f09b21e344c084950736242400482ee80730b9c1748311007621ac20d80d3015a21c45d7401f810e3c544ce8024801316dc22684410a861514032827d0155001e0e98bc703020afc04282ed0c6a2eec04e898112fe242448a89511b360b444808703088a06dc0ce4003802e09ec0e6815d00261ed400280f9044e000c29481810f6e001c00f836100721014050824b0011007e06d808703a60ef40a18395027d001e06d80f90a5206043d380871f66074c5e38227045a0b0c00387ef130226144c38939121222d44988843005a0a1400f80bb073a061c13685130d1204dc0e483b0803f22d40e98bc7044e066c06181270649001e78a822d01f214a40c0852f0f4e3ecc04381d3044e17942fa85f7000e03bc1ce826d003e0724344893517a22d8c1b48024803f14bc294852d178e0f7c01d8869012a03444c088c10375001e07c811b00ea21bc05f8b63147d000e03080171f6609ec0e6815d00261ed400280f9010e074c11380030f6e036c02b800712fe27bc3f78361076a00fa004c3970611001e7d980f9126e2f5c45988fd1c4602b40298f4d05d200241d680bb024a0d2475940038d2e021c7d987b501f2004c0e9815d044e06043db80db00ae1ac4003891312fe05cc4d482d10fd61fbc24684390e7e1d1c1da822903561ab4026886d03c203bc067800301262f72003c18103a631543588bc7126e2f5c459895111fa388c0568d9b05d2106c20e8023075a053c0038365063a0d3c34288f9129a225c365810b068e0b4c12981e504021504057801f0082088c24786031131018600b8013057e17947d9827b039a1ed407c808703a6057411387b701b6015c01c8361077a0a44458833680af036c043822d1e2a0b0c17188fd110623644bf890511620a146cd822080a70e743028187020a0782028c8e10a8a0164709404d93520b4405f843906561ab40f7403f80720e5c18480a08073041c03a830901ca163c0078a6f08ba04ba018c441012d00be0e980f90b7206042948cb701c2000c20e8050805b1e0c7a64025845a1fb200bc0130f6e089c18787c680271ed40ae88210026022c04380f9002e1c943d987b71f66036c01280b90cce00b41b082e5071e00c4017852b08ae1ea40f088bb060e303405d402f881e00bc03b84270fca15c40e3825f08a100c63db80db06c20e3c17283bd0172199c3928821030208fc29488cd1302363c22b8375122607841288069012203ca016c15d0116021c00b80250f661c9400989cb006200b441087e51f8a148405987d1090e02dc3308fed067a1b6c0be8ed7065608c43d0403182ba005c39280de805b060439289cb0332009405c87b701b61ecc7d986fb0f6a03e441087e5071a3f1425c8521005a01e439f86e102ca00c42c28334806303e4295866701763dbc07c80bb015e0d240c085fb0a562f1c17482e701821fcc1e284031aaa316448985c117ae22cc06b830a805b17ec2958fb30cce2f1c0c3826d1dc62dfc35c89130b8224dc05686870057074426b40258f6e036c3d98751022a06ac1b083bd05ca00c200bc08b010e07340ae801700521ed407c8bc7002620840128361005a02e40138039005617942fd81811bb6061c7da852b0cde1ae408e841d18061a0c17985c1009a24d2015c52b039a19bc1de8029178e00ac7aa87f30b820bc4179897f12a2011a01cc1cd017219bc013801700521edc06d82e5071e00e403b8427092a121c38180bb0abe254a01cc2e5017219bc1de8181047e14a446689531eaa416438185e502321254170402d811600941b0815d039a1ed407c8013007214ac01f80531f6a07140c3838f05ca00b420e81e10c0a05c2029c08b0f6a03e4295808702ba004c0c085fb1f6a0b9404383bd0cd200b414e8f5502a6078201fc08b07a900e60458361010e05740e680170052004c41087b701b606343d9827b1f6600e40e28427030e11442438bdf02be38040f087e50efe3ad201cc08b02ba1ecc7d9827b0f6e036c3da80f90026060405e85291b520782016c6691b510096045808702ba073400b80290f6a03e400987b30f6e3ed413d80db004a02e4013802d007e02cc0c386b9007233f405d84391d39)) (q (ReplayFast.packedGroup 6 0x14ac6018667178e3c54171822511021ea40098c9112aa22ec20f836d001e04d4084401b801a000c00b8001039a002c05c80070f6e11841f387b500360bdc03781130475006e05c8f1505c608ea00bc00d01d1002e001800d0f6e118400582c3068e0514191400b80060f9c003800d03a61ed407c85b9047a3ecc074881500020aa43ac8ce50b2e179400b88bf125a18f4287800b0cb2098c0c081e10ca6043a005c00307ce003400081cd05520ed413d8759102a165c00387b5000a339407c852b1f661edc2308f1505c6006c005862306c2023c041838f03c2373c0c3401b9e2a0b8c0c88507062e01c400e401787ce074c5eb83ab1df6061a009c0b107362f6a006c7b7000e003418781030f8d003600187b7000e0c3c3c782a919ca330c0d640078006001c006837101d10046172852b178e08fc44188cd12a624140a680c507ad003600180070296000c1f38007039a09ec01487b708c23c5417182c30f6a03e42958fb3178e003405c823b1106222444088bf120a22c44468955044a03140b4836d001e04dc0a38419057a039c0b680c902ea0c5c2d181f906b9003e0e88399197d0036003827b00521edc161800307ce1ed407c852b1f66205c230846703b6006c1da8361071e003430887650022345440983dd07f6061c13a81a502f215d405d400d86c2073413d8f1505c614ac7d98bc70302116c23f88fd110622041d083e3117e244c48288b112aa02c40b48cf5036a011c0e88d5709e61312003c0030f6e11841a5800d06e2001c007400d801a1edc00184610696004c000800e802700343db800308c20d2c40b80130c223f3c3b28011002e006c1ee8e7f02fe1f245fc82de802f000c009800d0f6e11841a5800b001d004e0068b270f6e000c230834b102e1f9c3da829f002618ac68288fd02b21f2435a8fb905be01142c285231a1e04a40c4847700f60f72009c34b001f02d43e4400d8006076c3db846702a211841a58817001a18443b28d1510260fec13a87c8801b000c006806b03b616643db8467076a11841a587b5001e064c17d80eb0f91003e230834b163e11841f3852b001e052445887c90cfa291a007cd05071e14ac4e28b31154e019c0a48af70cd239cc49a8905116211fc33f84d311020a4c53b80c50146291c1a281b50042161436f804500460d74200840d08723cb2006c7b515be000c0ed87b708c20d2c5728e73032629a2005c81501e9002630a81af04063f82003c38b08ce1db410140038f6a004c113815d0006002c00687b7002e03e47da852b010e036c0e98bc70df6003c0038361028610dc17285ab12fe035447e40078b7217ac1b9801f12fe26140048006803f0dcc2dc852b0bd6195c24687ef000e23644968bc10c8218f405283ef09d201540b48905009e0fac0eb400797ae3694003400f8b7214ac2f583ab120a242c5eb8bd1170e24b432b848d178219042dd842d0372199c35c81d11755001e5eb852b0a86106c711851d000d00363d9800b02ba000c39280130f6a1edc113800d03a6021c07c8fb31e2a036c77485eb0b7214ac4bf86b111c207d46c0859a801b089c0b1400b8f66000c37d815d0026089c3da8017178e074c04380f91f66002c0078361077a1edc06d82e5072a02ec00f800d068e07842d580b90fde199c4c08985047e24e44988621030e09b428986b919121a1c0158682801b003c1b0838f05ca021c1de81d30df6003405c87ef0cce26044bf8987121222d444288cb108600b414283030a5e10a200fc0170026074c043815d0006002c0078361077a089c3da80f90f6e036c1ca80bb05ca3ecc2f282bf0bea17dc06e8bb50ad215e40c3826d003e0d1c0f085ab0172071c33386b905de09342db81190d82367c82c852d0a5e1d34466803b12721b3a00fc187001e0d841c782e5010e0ef400680b9038e1ae4177824d0b6e04643608d9f20b214b4297874d119a00ec0e48e2a801b003c01283608017005c7d987b501f2021c0ae80030e4a1bec0098227045a3c543db80db05860b8c005800d06c20e3c3f781a9130225fc4c38251116a232c421810d197e269c1428d2d1336059a006c15d00061c9400f800302ba1c94039800d00fa41c460b400b802e3c543db80db05c60b0c1168fb30f6a03e4043801303a62f1c001815d044e179415f85f50bee00bc00580b90cce00341b080f1071e009c46688db13020dd41fb8cd5056209fc155821e801b1c940398fc5006e0032005c15d00061c9400982270ea2002c6e087110e1e0d8470581430db2386c66b879b05ba09ca017c5e50061009e460888508960a3a012c5ab21ed003e3928073001e007e22080cc801f1a347e2838507120f44134800f00ca102c226808c801b00c4228844d00c9002e001815d0e4a1d4438783db01fe01cc7348f0101c63f141c28c17089a0122004c93103bd001e2958bd700a1000e3d98013002e074c3da80f90006021c0e68fb304f6001411380070b7214ac2f581cd178e02e4013873d097a300c006898112fe261404d809f121225444988d9b0a860db448081df0c7a106c09a81b704a600ea003c7b50026089c0e980f91f66001c18985b90a56021c2f58bc70d2e1edc06d8cb7017608bc0c080e105a200d4004898112fe242433688e107562132004c1d30bd63be43f5848d0e8e00ba003c5b90a56021c2f58bc7045a) (q (ReplayFast.packedGroup 5 0xb400440038052001c00180eb001d000e003802b099e000c00287c30d6a3ee401983d10b91001e00b802b000e002600d87c6800f00ac19c800c800b000c3dd80070026001c00d800b000600140048010800b00b4002854f000a00b400884df013100160018011076600b4002400d99160032008c007002200541aa8a76802b001c00a80110ba100560088007027a004400e801500520044144854e803b000c3dd8011051209aa008c01d000e0ccc00884c700250076003801b8682009a009c35500250046001802b001a1f0c35b87bb002d003e01587c2800f002c00780390036008c3e3880902ae1d64003801d005a007c01b400780020f9c298802d00220bec0038031006a008401780268073002c3e38809001e008c3ac8765005900de6698016806b000c10683590771002640e80090079008e0148022805f031c1ff40298f76000a011c00d17e6005a002c00d1916005a001c00b004a008c1a58025007e000c01c881d0eb2001400fc6cd0f4a169a008c759103a0bec29180a701061e12001c003007200fc40e805b00020f9c002801b0052004400685310cde259c6158883117e007445885230f72007c5fa87c7002617bc0d78037004200d460683e9005d00de3dc86e30a461614022898d0cb605540d18036800700e401f881d0c222f9c01c805b007e207407a8157071e004400080290c220f9c002800d0cde010c00f852b05220f8c61588b1015e007418180210dc6376c4c681c30006068c02040438072078c01f40418e5e34f4032403f805a1f1a01dc4eb004100e60078024800b001401240038006017a01bc00308a500660018018806b000c0b5403180061452017c003218d00b600182168057000c102402980062cd2013c0031555009600184208047000c54b40218006297200fc00315d100760018ad48037000c57d401780062c8a009c00314f5001600180051645004600182e505c62b0c55585cf003100160028bf3001b000c5964005800600143e382050006000459d400580061f1c10b8003001e14540088b3b00060f9c002862b09be0034682853111fa22fc234817a8023000c1ab87c8801f000c10287c6801b000c40e832715f5002e0018b3a800f20743ac80010dae161429180830f3e1e5c0d78299132a196a002c1bd00071ecc003800d03a608f47d987b501f2000c3db846107ce002c00b8001000a073400d88bf125a0044161800e8023001c00681d30f6a03e411e800307ce006c49681df1226005c00081cd000a3ecc00580b90cce16e42958bc70f6e118418982f703020afc0378e570bf200d44cb836101da0b941c78011056e093a007c0b90b72) (ReplayFast.packedGroup 1 0x2500160014001862b000200b401d40038002008401584ea8003002c00180050c56001400180010032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h56 h58 h59 h61 h62 h96 h122 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3260 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z3967,Z924,Z924⟩,Z1640,Z2398⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3452,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4049,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1837,Z2560⟩,⟨⟨Z561,Z3690,Z561,Z561⟩,⟨Z1286,Z4133,Z1286,Z1286⟩,(R u71 Z1997 71),Z2716⟩,⟨⟨(R u71 Z721 71),Z3883,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,Z2264,Z2888⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3304,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z964,Z3986,Z964,Z964⟩,Z1715,Z2424⟩,⟨⟨(R u65 Z396 65),Z3517,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1105,Z4070,Z1105,Z1105⟩,(R Z1875 u5 5),(R Z2620 u59 59)⟩,⟨⟨Z596,Z3737,Z596,Z596⟩,⟨Z1353,Z4150,Z1353,Z1353⟩,Z2051,(R (R Z2779 u56 56) u62 62)⟩,⟨⟨Z772,Z3911,Z772,Z772⟩,Z1514,(R Z2301 u61 61),Z2911⟩⟩,⟨⟨⟨Z163,Z3337,Z163,Z163⟩,⟨Z992,(R Z4011 u62 62),Z992,Z992⟩,Z1754,(R Z2458 u44 44)⟩,⟨⟨Z478,Z3575,Z478,Z478⟩,⟨(R u71 Z1148 71),Z4087,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1918 6),Z2657⟩,⟨⟨Z633,Z3784,Z633,Z633⟩,⟨(R u32 Z1382 32),Z4166,(R u32 Z1382 32),(R u32 Z1382 32)⟩,Z2135,Z2817⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3929,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u32 Z1540 32),Z2336,Z3052⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z4032,Z1032,Z1032⟩,Z1795,Z2485⟩,⟨⟨Z513,Z3627,Z513,Z513⟩,⟨(R Z1213 u96 96),Z4117,(R Z1213 u96 96),(R Z1213 u96 96)⟩,Z1952,Z2684⟩,⟨⟨(R u70 Z679 70),Z3824,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1410,(R (R Z2217 u105 105) u123 123),Z2841⟩,⟨⟨Z892,Z3949,Z892,Z892⟩,(R Z1583 u96 96),Z2380,(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3264,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,(R Z3972 u56 56),Z929,Z929⟩,(R u1 Z1656 1),Z2410⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3481,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z4054,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1846,(R Z2566 u58 58)⟩,⟨⟨Z570,Z3710,Z570,Z570⟩,⟨(R Z1294 u58 58),(R Z4138 u62 62),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2003 71),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3896,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1479 u89 89) u125 125),Z2269,Z2894⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3316 u96 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z976,Z3997,Z976,Z976⟩,Z1724,Z2430⟩,⟨⟨Z421,Z3524,Z421,Z421⟩,⟨(R u7 Z1118 7),Z4074,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1884,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z606 u5 5),Z3756,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4154 u56 56),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u57 Z2067 57),Z2783⟩,⟨⟨(R Z790 u96 96),Z3917,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1526,Z2311,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z189,Z3352,Z189,Z189⟩,⟨Z1000,Z4015,Z1000,Z1000⟩,Z1768,Z2463⟩,⟨⟨Z486,Z3589,Z486,Z486⟩,⟨(R u71 Z1155 71),Z4104,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1924 6),Z2667⟩,⟨⟨(R u6 Z644 6),Z3791,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1387 32),(R Z2142 u58 58),Z2821⟩,⟨⟨Z854,Z3933,Z854,Z854⟩,Z1547,Z2356,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3424,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z4037,Z1039,Z1039⟩,Z1800,(R u57 Z2493 57)⟩,⟨⟨Z522,Z3645,Z522,Z522⟩,⟨(R u57 Z1226 57),(R Z4121 u62 62),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1967 7),Z2690⟩,⟨⟨(R u7 Z691 7),Z3837,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,(R (R Z2222 u105 105) u123 123),Z2846⟩,⟨⟨Z897,Z3955,Z897,Z897⟩,(R u32 Z1591 32),Z2384,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z3283 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,(R Z3976 u62 62),Z937,Z937⟩,(R u65 Z1673 65),Z2414⟩,⟨⟨Z368,Z3498,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4058,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1850,(R u122 Z2584 122)⟩,⟨⟨Z576,Z3716,Z576,Z576⟩,⟨(R Z1316 u89 89),Z4142,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z2016,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z739,Z3903,Z739,Z739⟩,(R u32 Z1483 32),Z2274,Z2902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3320,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z982,Z4002,Z982,Z982⟩,Z1742,Z2434⟩,⟨⟨Z440,Z3563,Z440,Z440⟩,⟨(R u7 Z1126 7),Z4079,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1892,(R Z2645 u123 123)⟩,⟨⟨Z613,Z3762,Z613,Z613⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4158 u56 56),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u57 Z2076 57),Z2792⟩,⟨⟨(R u1 Z800 1),Z3921,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1531 u96 96),(R (R Z2325 u105 105) u125 125),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1004,Z4024,Z1004,Z1004⟩,Z1777,Z2470⟩,⟨⟨Z496,Z3595,Z496,Z496⟩,⟨(R u32 Z1168 32),(R Z4109 u56 56),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u70 Z1940 70),Z2676⟩,⟨⟨(R u70 Z664 70),Z3803,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1391,(R u122 Z2163 122),Z2833⟩,⟨⟨Z863,Z3937,Z863,Z863⟩,Z1572,Z2360,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3433,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,Z4041,Z1048,Z1048⟩,(R Z1820 u44 44),(R u57 Z2502 57)⟩,⟨⟨Z528,Z3656,Z528,Z528⟩,⟨(R u57 Z1234 57),Z4125,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1976 7),Z2694⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1427 u96 96),Z2254,Z2853⟩,⟨⟨Z903,Z3959,Z903,Z903⟩,(R u32 Z1597 32),Z2388,(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3295,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z3981,Z947,Z947⟩,Z1698,Z2419⟩,⟨⟨(R u1 Z377 1),Z3508,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1099 70),Z4062,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1864,(R Z2615 u59 59)⟩,⟨⟨Z580,Z3722,Z580,Z580⟩,⟨(R Z1345 u59 59),Z4146,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2043,Z2753⟩,⟨⟨(R u32 Z755 32),Z3907,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1492 32),Z2294,Z2907⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3327,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z987,(R Z4007 u56 56),Z987,Z987⟩,Z1746,Z2449⟩,⟨⟨Z468,Z3569,Z468,Z468⟩,⟨(R u71 Z1139 71),Z4083,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1905,Z2650⟩,⟨⟨Z622,Z3778,Z622,Z622⟩,⟨Z1378,(R Z4162 u56 56),Z1378,Z1378⟩,(R u57 Z2083 57),Z2801⟩,⟨⟨Z814,Z3925,Z814,Z814⟩,(R u32 Z1536 32),Z2330,(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3384,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1019,(R Z4028 u56 56),Z1019,Z1019⟩,Z1784,Z2480⟩,⟨⟨Z506,Z3615,Z506,Z506⟩,⟨Z1193,Z4113,Z1193,Z1193⟩,(R u70 Z1947 70),Z2680⟩,⟨⟨(R u70 Z673 70),Z3809,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1403,(R (R Z2193 u44 44) u59 59),Z2837⟩,⟨⟨Z873,Z3945,Z873,Z873⟩,Z1578,Z2365,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1055 u69 69),Z4045,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1828,Z2547⟩,⟨⟨Z556,Z3665,Z556,Z556⟩,⟨Z1272,Z4129,Z1272,Z1272⟩,(R u71 Z1988 71),Z2699⟩,⟨⟨Z709,Z3875,Z709,Z709⟩,(R Z1452 u61 61),Z2258,Z2857⟩,⟨⟨Z913,Z3963,Z913,Z913⟩,(R u32 Z1610 32),Z2393,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3261 u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z3968,Z925,Z925⟩,(R u1 Z1644 1),Z2399⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3454,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z4051,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1839,(R Z2562 u58 58)⟩,⟨⟨Z563,Z3696,Z563,Z563⟩,⟨(R Z1291 u58 58),Z4134,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1999 71),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z723 71),Z3884,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1476 u89 89) u125 125),Z2266,Z2890⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3307,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z972,Z3987,Z972,Z972⟩,Z1716,Z2425⟩,⟨⟨(R u65 Z399 65),Z3519,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1110,Z4071,Z1110,Z1110⟩,Z1880,Z2627⟩,⟨⟨Z599,Z3739,Z599,Z599⟩,⟨Z1354,(R Z4151 u62 62),Z1354,Z1354⟩,Z2054,Z2780⟩,⟨⟨Z778,Z3912,Z778,Z778⟩,Z1516,(R Z2302 u61 61),(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z164,Z3339,Z164,Z164⟩,⟨Z994,(R Z4012 u62 62),Z994,Z994⟩,Z1758,Z2459⟩,⟨⟨Z480,Z3577,Z480,Z480⟩,⟨(R u71 Z1150 71),(R Z4088 u62 62),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1920 6),Z2661⟩,⟨⟨(R u6 Z635 6),Z3786,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1384,(R Z4167 u62 62),Z1384,Z1384⟩,(R (R Z2138 u44 44) u58 58),Z2818⟩,⟨⟨Z845,Z3930,Z845,Z845⟩,(R u32 Z1541 32),Z2340,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3415,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4033,Z1034,Z1034⟩,Z1797,Z2486⟩,⟨⟨Z516,Z3632,Z516,Z516⟩,⟨(R u57 Z1220 57),Z4118,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1958,Z2685⟩,⟨⟨Z682,Z3830,Z682,Z682⟩,Z1411,(R (R Z2219 u105 105) u123 123),Z2843⟩,⟨⟨Z894,Z3950,Z894,Z894⟩,(R Z1584 u96 96),Z2381,(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3270,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z3973,Z931,Z931⟩,(R u1 Z1659 1),Z2411⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3483,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z4055,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1847,(R Z2567 u58 58)⟩,⟨⟨Z572,Z3712,Z572,Z572⟩,⟨(R Z1295 u58 58),Z4139,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2004 71),Z2729⟩,⟨⟨(R u71 Z730 71),Z3898,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1480 u89 89) u125 125),Z2270,Z2896⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3317,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z978,Z3999,Z978,Z978⟩,Z1730,Z2431⟩,⟨⟨Z425,Z3545,Z425,Z425⟩,⟨(R u7 Z1120 7),(R Z4075 u62 62),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1886,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z609,Z3758,Z609,Z609⟩,⟨(R (R Z1371 u89 89) u123 123),Z4155,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u57 Z2070 57),Z2784⟩,⟨⟨Z792,Z3918,Z792,Z792⟩,(R Z1528 u96 96),Z2317,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨Z190,Z3372,Z190,Z190⟩,⟨Z1001,Z4016,Z1001,Z1001⟩,Z1769,Z2464⟩,⟨⟨Z490,Z3591,Z490,Z490⟩,⟨(R u71 Z1156 71),Z4106,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1925 6),(R Z2672 u56 56)⟩,⟨⟨(R u6 Z651 6),Z3792,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1388 32),(R (R Z2143 u44 44) u58 58),Z2823⟩,⟨⟨Z856,Z3934,Z856,Z856⟩,Z1549,Z2357,(R (R (R Z3078 u44 44) u58 58) u188 188)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3425,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z4038,Z1041,Z1041⟩,Z1811,(R u57 Z2496 57)⟩,⟨⟨Z525,Z3651,Z525,Z525⟩,⟨(R u57 Z1229 57),Z4122,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u7 Z1968 7),Z2691⟩,⟨⟨(R u7 Z694 7),Z3839,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1422 u96 96),Z2250,Z2847⟩,⟨⟨Z898,Z3956,Z898,Z898⟩,(R u32 Z1593 32),Z2385,(R (R Z3232 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3291,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z3977,Z939,Z939⟩,(R u65 Z1679 65),Z2415⟩,⟨⟨(R u1 Z370 1),Z3500,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),(R Z4059 u56 56),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1851,(R u122 Z2587 122)⟩,⟨⟨Z577,Z3718,Z577,Z577⟩,⟨Z1322,(R Z4143 u56 56),Z1322,Z1322⟩,Z2022,(R Z2750 u125 125)⟩,⟨⟨(R u32 Z745 32),Z3904,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1484 32),Z2275,Z2903⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z983,Z4003,Z983,Z983⟩,Z1743,Z2435⟩,⟨⟨Z442,Z3564,Z442,Z442⟩,⟨(R u7 Z1127 7),Z4080,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1895,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z616,Z3763,Z616,Z616⟩,⟨Z1375,Z4159,Z1375,Z1375⟩,(R u57 Z2078 57),Z2793⟩,⟨⟨(R u1 Z804 1),Z3922,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1533 u96 96),(R (R Z2327 u105 105) u125 125),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3378,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1008,Z4025,Z1008,Z1008⟩,Z1778,Z2471⟩,⟨⟨Z500,Z3596,Z500,Z500⟩,⟨(R u32 Z1174 32),Z4110,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u70 Z1941 70),Z2677⟩,⟨⟨(R u70 Z667 70),Z3805,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1392 32),(R Z2165 u105 105),Z2834⟩,⟨⟨Z866,Z3938,Z866,Z866⟩,Z1573,Z2361,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3434,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1051 u69 69),Z4042,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1823 u44 44),(R u57 Z2503 57)⟩,⟨⟨(R Z550 u44 44),Z3658,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1235 57),Z4126,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1977 7),Z2695⟩,⟨⟨(R u7 Z703 7),Z3861,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1428,Z2255,Z2854⟩,⟨⟨Z905,Z3960,Z905,Z905⟩,(R u32 Z1603 32),Z2389,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3296,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z949,Z3983,Z949,Z949⟩,Z1701,Z2420⟩,⟨⟨(R u1 Z379 1),Z3509,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z4063,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1866,(R Z2616 u59 59)⟩,⟨⟨Z583,Z3724,Z583,Z583⟩,⟨(R Z1346 u59 59),Z4147,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2045,Z2759⟩,⟨⟨(R u32 Z758 32),Z3908,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1493 32),(R Z2297 u61 61),Z2908⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3328,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,(R Z4008 u56 56),Z988,Z988⟩,Z1748,Z2450⟩,⟨⟨Z472,Z3570,Z472,Z472⟩,⟨(R u71 Z1142 71),Z4084,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1909 6),Z2651⟩,⟨⟨Z625,Z3780,Z625,Z625⟩,⟨Z1379,(R (R Z4163 u56 56) u62 62),Z1379,Z1379⟩,Z2117,Z2804⟩,⟨⟨(R u65 Z821 65),Z3926,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1537 32),Z2331,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3385,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1022,Z4029,Z1022,Z1022⟩,Z1786,Z2482⟩,⟨⟨Z507,Z3616,Z507,Z507⟩,⟨Z1196,Z4114,Z1196,Z1196⟩,(R u70 Z1949 70),Z2681⟩,⟨⟨(R u70 Z674 70),Z3810,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1404,(R (R Z2194 u44 44) u59 59),Z2838⟩,⟨⟨Z875,Z3946,Z875,Z875⟩,Z1579,Z2367,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),(R Z4046 u62 62),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1830,Z2553⟩,⟨⟨Z557,Z3670,Z557,Z557⟩,⟨Z1274,(R Z4130 u62 62),Z1274,Z1274⟩,(R u71 Z1991 71),Z2700⟩,⟨⟨(R u71 Z714 71),Z3880,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1454 u61 61),Z2259,Z2858⟩,⟨⟨Z916,Z3964,Z916,Z916⟩,(R u32 Z1611 32),Z2394,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3262 u123 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z3969,Z926,Z926⟩,(R u1 Z1647 1),Z2401⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3467,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z4052,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1841,(R Z2563 u58 58)⟩,⟨⟨Z567,Z3707,Z567,Z567⟩,⟨(R Z1292 u58 58),(R Z4136 u56 56),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2000 71),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z726 71),Z3885,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1477 u89 89) u125 125),Z2267,Z2891⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3313 u96 96),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z973,Z3991,Z973,Z973⟩,Z1720,Z2427⟩,⟨⟨(R u65 Z405 65),Z3521,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1113 7),Z4072,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1881,Z2630⟩,⟨⟨(R Z601 u5 5),Z3741,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1356,Z4152,Z1356,Z1356⟩,Z2059,Z2781⟩,⟨⟨(R Z786 u96 96),Z3915,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1517,Z2304,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z187,Z3341,Z187,Z187⟩,⟨Z995,Z4013,Z995,Z995⟩,Z1760,(R Z2460 u44 44)⟩,⟨⟨Z481,Z3578,Z481,Z481⟩,⟨(R u71 Z1152 71),Z4089,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1921 6),Z2662⟩,⟨⟨(R u6 Z638 6),Z3787,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1385,(R (R Z2140 u44 44) u58 58),Z2819⟩,⟨⟨Z847,(R Z3931 u56 56),Z847,Z847⟩,(R u32 Z1543 32),Z2342,(R (R (R Z3074 u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3417,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z4034,Z1035,Z1035⟩,Z1798,Z2487⟩,⟨⟨Z519,Z3642,Z519,Z519⟩,⟨(R u57 Z1223 57),(R Z4119 u56 56),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1962 7),Z2686⟩,⟨⟨Z686,Z3833,Z686,Z686⟩,Z1416,(R (R Z2220 u105 105) u123 123),Z2844⟩,⟨⟨Z895,Z3951,Z895,Z895⟩,(R Z1585 u96 96),Z2382,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u32 Z3271 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z3974,Z933,Z933⟩,Z1661,Z2412⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3486,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4056,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1848,(R u122 Z2581 122)⟩,⟨⟨Z574,Z3713,Z574,Z574⟩,⟨(R u122 Z1308 122),Z4140,(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z2005,Z2742⟩,⟨⟨(R u71 Z732 71),Z3900,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2272,Z2897⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3318,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z980,Z4000,Z980,Z980⟩,Z1731,Z2432⟩,⟨⟨Z431,Z3546,Z431,Z431⟩,⟨(R u7 Z1122 7),Z4076,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,(R Z2643 u113 113)⟩,⟨⟨Z610,Z3759,Z610,Z610⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4156 u62 62),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u57 Z2072 57),Z2790⟩,⟨⟨(R u1 Z795 1),Z3919,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1529 u96 96),(R (R Z2323 u105 105) u125 125),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1002,Z4017,Z1002,Z1002⟩,Z1774,Z2466⟩,⟨⟨Z493,Z3593,Z493,Z493⟩,⟨Z1158,Z4107,Z1158,Z1158⟩,(R u70 Z1935 70),Z2674⟩,⟨⟨Z656,Z3800,Z656,Z656⟩,Z1389,(R u122 Z2155 122),Z2824⟩,⟨⟨Z858,(R Z3935 u62 62),Z858,Z858⟩,Z1550,Z2358,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3427,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1043,Z4039,Z1043,Z1043⟩,Z1812,(R u57 Z2497 57)⟩,⟨⟨Z526,Z3652,Z526,Z526⟩,⟨(R u57 Z1231 57),Z4123,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u7 Z1971 7),Z2692⟩,⟨⟨(R u7 Z697 7),Z3840,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1423 u96 96),Z2251,Z2849⟩,⟨⟨Z900,Z3957,Z900,Z900⟩,(R u32 Z1594 32),Z2386,(R (R Z3233 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3292,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3978,Z942,Z942⟩,(R (R Z1687 u105 105) u113 113),Z2416⟩,⟨⟨(R u1 Z373 1),Z3501,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4060,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1852,(R Z2590 u113 113)⟩,⟨⟨Z578,Z3719,Z578,Z578⟩,⟨Z1325,Z4144,Z1325,Z1325⟩,(R Z2034 u56 56),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z746,Z3905,Z746,Z746⟩,Z1486,Z2276,Z2905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3323,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z984,Z4004,Z984,Z984⟩,Z1744,Z2438⟩,⟨⟨Z448,Z3566,Z448,Z448⟩,⟨(R u7 Z1129 7),Z4081,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1900 u69 69),Z2647⟩,⟨⟨Z618,Z3775,Z618,Z618⟩,⟨(R u32 Z1376 32),(R Z4160 u62 62),(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u57 Z2080 57),Z2794⟩,⟨⟨(R u1 Z806 1),Z3923,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,(R (R Z2328 u105 105) u125 125),(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3380,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1013,Z4026,Z1013,Z1013⟩,Z1780,Z2472⟩,⟨⟨Z503,Z3613,Z503,Z503⟩,⟨(R Z1186 u56 56),(R Z4111 u62 62),(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u70 Z1944 70),Z2678⟩,⟨⟨(R u70 Z668 70),Z3806,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1393 32),Z2170,Z2835⟩,⟨⟨Z868,Z3943,Z868,Z868⟩,Z1575,Z2362,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3436,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1053 u69 69),Z4043,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1824 u44 44),(R u57 Z2505 57)⟩,⟨⟨(R Z551 u44 44),Z3661,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1269,Z4127,Z1269,Z1269⟩,(R u7 Z1978 7),Z2696⟩,⟨⟨(R u7 Z704 7),Z3866,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u61 61),Z2256,Z2855⟩,⟨⟨Z907,Z3961,Z907,Z907⟩,(R u32 Z1608 32),Z2390,Z3245⟩⟩⟩,⟨⟨⟨⟨Z35,Z3298,Z35,Z35⟩,⟨Z951,Z3984,Z951,Z951⟩,Z1707,Z2421⟩,⟨⟨(R u1 Z382 1),Z3512,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1102 70),Z4068,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1869,(R Z2618 u59 59)⟩,⟨⟨Z586,Z3733,Z586,Z586⟩,⟨(R Z1347 u59 59),Z4148,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2048,Z2760⟩,⟨⟨Z761,Z3909,Z761,Z761⟩,Z1512,(R Z2299 u61 61),Z2909⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3331,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z4009,Z989,Z989⟩,Z1749,(R Z2456 u44 44)⟩,⟨⟨Z473,Z3572,Z473,Z473⟩,⟨(R u71 Z1144 71),Z4085,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1912 6),Z2655⟩,⟨⟨(R Z627 u69 69),Z3782,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u32 Z1380 32),(R Z4164 u56 56),(R u32 Z1380 32),(R u32 Z1380 32)⟩,Z2124,Z2805⟩,⟨⟨(R u65 Z824 65),Z3927,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1538 32),Z2333,(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3386,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1025 u5 5),(R Z4030 u62 62),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1789,Z2483⟩,⟨⟨Z510,Z3619,Z510,Z510⟩,⟨Z1202,Z4115,Z1202,Z1202⟩,(R u70 Z1950 70),Z2682⟩,⟨⟨(R u70 Z676 70),Z3817,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1405,Z2203,Z2839⟩,⟨⟨Z876,Z3947,Z876,Z876⟩,(R Z1581 u96 96),Z2369,(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3445,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4047,Z1057,Z1057⟩,Z1832,Z2554⟩,⟨⟨Z559,Z3682,Z559,Z559⟩,⟨Z1275,Z4131,Z1275,Z1275⟩,(R u71 Z1993 71),Z2703⟩,⟨⟨(R u71 Z717 71),Z3881,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2260,Z2886⟩,⟨⟨Z919,Z3965,Z919,Z919⟩,(R u32 Z1612 32),Z2395,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3263 u123 123) u125 125),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,(R Z3971 u56 56),Z928,Z928⟩,(R u1 Z1653 1),Z2409⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3470,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z4053,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1842,(R Z2565 u58 58)⟩,⟨⟨Z569,Z3708,Z569,Z569⟩,⟨(R Z1293 u58 58),Z4137,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2002 71),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z727 71),Z3886,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),Z2268,Z2892⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3315 u96 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z975,Z3993,Z975,Z975⟩,Z1721,Z2429⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3522,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1116 7),(R Z4073 u56 56),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1883,Z2639⟩,⟨⟨(R Z602 u5 5),Z3749,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1365,Z4153,Z1365,Z1365⟩,Z2060,Z2782⟩,⟨⟨(R Z789 u96 96),Z3916,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1525,Z2306,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z188,Z3351,Z188,Z188⟩,⟨Z999,Z4014,Z999,Z999⟩,Z1763,(R Z2461 u44 44)⟩,⟨⟨Z484,Z3579,Z484,Z484⟩,⟨(R u71 Z1153 71),Z4103,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1923 6),Z2663⟩,⟨⟨(R u6 Z641 6),Z3789,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1386 32),(R (R Z2141 u44 44) u58 58),Z2820⟩,⟨⟨Z849,(R Z3932 u56 56),Z849,Z849⟩,(R u32 Z1544 32),(R Z2353 u62 62),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3422,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,Z4036,Z1037,Z1037⟩,Z1799,(R u57 Z2490 57)⟩,⟨⟨Z521,Z3644,Z521,Z521⟩,⟨(R u57 Z1225 57),Z4120,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1965 7),Z2689⟩,⟨⟨(R u7 Z688 7),Z3835,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1417,(R Z2221 u123 123),Z2845⟩,⟨⟨Z896,Z3952,Z896,Z896⟩,(R u32 Z1589 32),Z2383,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z3274 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R Z3975 u62 62),Z935,Z935⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3488,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4057,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1849,Z2583⟩,⟨⟨Z575,Z3715,Z575,Z575⟩,⟨Z1312,Z4141,Z1312,Z1312⟩,Z2011,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z735,Z3902,Z735,Z735⟩,(R u32 Z1482 32),Z2273,Z2900⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3319,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z981,Z4001,Z981,Z981⟩,Z1741,Z2433⟩,⟨⟨Z437,Z3550,Z437,Z437⟩,⟨(R u7 Z1124 7),Z4078,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1890,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z612,Z3760,Z612,Z612⟩,⟨(R Z1373 u123 123),Z4157,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u57 Z2074 57),Z2791⟩,⟨⟨(R u1 Z798 1),Z3920,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1530 u96 96),(R Z2324 u105 105),(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1003,Z4018,Z1003,Z1003⟩,Z1775,Z2467⟩,⟨⟨Z495,Z3594,Z495,Z495⟩,⟨Z1163,Z4108,Z1163,Z1163⟩,(R u70 Z1938 70),Z2675⟩,⟨⟨(R u70 Z661 70),Z3801,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1390,(R u122 Z2160 122),(R Z2829 u56 56)⟩,⟨⟨Z860,(R Z3936 u62 62),Z860,Z860⟩,Z1571,Z2359,(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3432,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1045,Z4040,Z1045,Z1045⟩,Z1818,(R u57 Z2499 57)⟩,⟨⟨Z527,Z3653,Z527,Z527⟩,⟨(R u57 Z1232 57),Z4124,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1974 7),Z2693⟩,⟨⟨(R u7 Z700 7),Z3841,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1424 u96 96),Z2253,Z2850⟩,⟨⟨Z902,Z3958,Z902,Z902⟩,(R u32 Z1595 32),Z2387,(R (R Z3234 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3293,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z3980,Z945,Z945⟩,Z1693,Z2418⟩,⟨⟨(R u1 Z376 1),Z3505,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1097 70),(R Z4061 u62 62),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1860,Z2594⟩,⟨⟨Z579,Z3721,Z579,Z579⟩,⟨(R Z1344 u59 59),(R Z4145 u62 62),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2042,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u32 Z749 32),Z3906,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1487,Z2289,Z2906⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3325,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z986,Z4005,Z986,Z986⟩,Z1745,Z2439⟩,⟨⟨Z450,Z3568,Z450,Z450⟩,⟨(R u7 Z1130 7),Z4082,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1901 u69 69),Z2649⟩,⟨⟨Z619,Z3776,Z619,Z619⟩,⟨Z1377,Z4161,Z1377,Z1377⟩,(R u57 Z2081 57),Z2800⟩,⟨⟨(R u1 Z809 1),Z3924,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1535 32),Z2329,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3382,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1017,Z4027,Z1017,Z1017⟩,Z1783,Z2477⟩,⟨⟨Z504,Z3614,Z504,Z504⟩,⟨Z1190,Z4112,Z1190,Z1190⟩,(R u70 Z1946 70),Z2679⟩,⟨⟨(R u70 Z670 70),Z3808,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1394 32),(R (R Z2191 u44 44) u59 59),Z2836⟩,⟨⟨Z872,Z3944,Z872,Z872⟩,Z1576,Z2363,Z3096⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3437,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1054 u69 69),(R Z4044 u56 56),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1825 u44 44),Z2541⟩,⟨⟨(R Z553 u44 44),Z3663,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1271,(R Z4128 u56 56),Z1271,Z1271⟩,Z1979,Z2697⟩,⟨⟨(R u7 Z706 7),Z3868,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u61 61),Z2257,Z2856⟩,⟨⟨Z909,Z3962,Z909,Z909⟩,(R u32 Z1609 32),Z2392,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3301,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z955,Z3985,Z955,Z955⟩,Z1710,Z2422⟩,⟨⟨(R u1 Z385 1),Z3515,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1103 70),Z4069,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1874 u5 5),(R Z2619 u59 59)⟩,⟨⟨Z590,Z3735,Z590,Z590⟩,⟨(R Z1348 u59 59),(R Z4149 u56 56),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2049,(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z769,Z3910,Z769,Z769⟩,Z1513,(R Z2300 u61 61),Z2910⟩⟩,⟨⟨⟨Z161,Z3335,Z161,Z161⟩,⟨Z990,Z4010,Z990,Z990⟩,Z1752,(R Z2457 u44 44)⟩,⟨⟨Z474,Z3574,Z474,Z474⟩,⟨(R u71 Z1146 71),(R Z4086 u56 56),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1915 6),Z2656⟩,⟨⟨(R Z628 u69 69),Z3783,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u32 Z1381 32),(R Z4165 u62 62),(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2126,Z2806⟩,⟨⟨(R u65 Z830 65),Z3928,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1539 32),Z2334,(R u122 Z2998 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),Z4031,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1794,Z2484⟩,⟨⟨Z512,Z3620,Z512,Z512⟩,⟨(R Z1210 u96 96),Z4116,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1951 70),Z2683⟩,⟨⟨(R u70 Z677 70),Z3823,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1409,Z2214,Z2840⟩,⟨⟨Z882,Z3948,Z882,Z882⟩,(R Z1582 u96 96),Z2371,Z3198⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3446,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z4048,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1833,Z2557⟩,⟨⟨Z560,Z3689,Z560,Z560⟩,⟨Z1277,Z4132,Z1277,Z1277⟩,(R u71 Z1994 71),Z2704⟩,⟨⟨(R u71 Z720 71),Z3882,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,Z2262,Z2887⟩,⟨⟨Z921,Z3966,Z921,Z921⟩,(R u32 Z1613 32),Z2396,(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
