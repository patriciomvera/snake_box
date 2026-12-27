import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2176658 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 508967238012370992) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 10201735192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564735) (lf 122610379350171)) (node (node (lf 1695879) (lf 136904835801273) (lf 1695879) (lf 1695879)) (node (lf 129205167055019) (lf 117659824472116) (lf 129205167055019) (lf 129205167055019)) (lf 6644359235) (lf 6913040483)) (node (node (lf 18143619768341) (lf 3326217) (lf 18143619768341) (lf 18143619768341)) (node (lf 8855301943827497320592) (lf 136354072559706) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979639883) (lf 62129454243941)) (node (node (lf 6375612447) (lf 11275378728) (lf 6375612447) (lf 6375612447)) (lf 35737953443865) (lf 5839167571) (lf 132507057873125))) (node (node (node (lf 73733) (lf 9445818463007429755056) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 14630920282) (lf 127005338427555) (lf 127005338427555)) (lf 106115691405487) (lf 51133398294605)) (node (node (lf 3422740499) (lf 17248788669) (lf 3422740499) (lf 3422740499)) (node (lf 12684992683) (lf 15435874358) (lf 12684992683) (lf 12684992683)) (lf 11953940561512599404548) (lf 15772442819)) (node (node (lf 101715094446217) (lf 3227927) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824083) (lf 139653412798566) (lf 12550824083) (lf 12550824083)) (lf 1053962173398221003) (lf 16175145191)) (node (node (lf 53330676293663) (lf 1089632) (lf 53330676293663) (lf 53330676293663)) (lf 1116998273120764056) (lf 51132995510293) (lf 8855504637150434525356))) (node (node (node (lf 1122313) (lf 4501537042519412064306) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 98966247473176) (lf 92919941079177) (lf 92919941079177)) (lf 35738356162593) (lf 52232909938767)) (node (node (lf 46732801122323) (lf 4686022498755334094910) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 12885590080) (lf 4228243495) (lf 4228243495)) (lf 15503843527) (lf 130307497681093)) (node (node (lf 102815008792731) (lf 3342661) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447573) (lf 14832738501) (lf 1925227)) (node (node (lf 11208532131) (lf 10201653272) (lf 11208532131) (lf 11208532131)) (lf 102816351084699) (lf 122610110882003) (lf 69826438291503))) (node (node (node (lf 1286277) (lf 8523800663) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123400) (lf 102265856147496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115557171377) (lf 1004422578034032798)) (node (node (lf 30238650343447) (lf 17249018097) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737416605737) (lf 16107044948) (lf 35737416605737) (lf 35737416605737)) (lf 15637995657) (lf 4353900032388126785574)) (node (node (lf 6241394717) (lf 3309933) (lf 6241394717) (lf 6241394717)) (lf 35737953558581) (lf 13893198023) (lf 1071986469458690250)) (node (node (lf 55528357437477) (lf 14630838362) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187757) (lf 66526963769431) (lf 140203773452495)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192107217) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1368103) (lf 12080783412) (lf 1368103) (lf 1368103)) (lf 69823350956091) (lf 122610245066955)) (node (node (lf 927837191354318982) (lf 136904768684216) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944579064430763) (lf 126455917625396) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14161584323) (lf 7181492323)) (node (node (lf 3246879176145877778440) (lf 3260685) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 3691421747) (lf 15704342624) (lf 3691421747) (lf 3691421747)) (lf 113813212455107) (lf 62129454243881)) (node (node (lf 10805829787) (lf 1089590) (lf 10805829787) (lf 10805829787)) (lf 106115288703145) (lf 6107619411) (lf 15906726117))) (node (node (node (lf 1122437) (lf 958547) (lf 1122437) (lf 1122437)) (node (lf 1035923583015338118) (lf 15302008932) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 140200686117023) (lf 14832853149)) (node (node (lf 12013707411) (lf 17181671612) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 17046683702) (lf 15906250925) (lf 15906250925)) (lf 15369609413) (lf 59930430971973)) (node (node (lf 7969714099905612644488) (lf 3277089) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 2213861519564692815892) (lf 136355548954736) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 7315497035) (lf 15638257833)) (node (node (lf 106113677910173) (lf 15436128358) (lf 106113677910173) (lf 106113677910173)) (lf 4501284810151336230954) (lf 4280040988602572242964) (lf 62129856929839))) (node (node (node (lf 6198790635083801870468) (lf 15168323762) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 10201235480) (lf 101716168335497) (lf 101716168335497)) (lf 292768064666533920) (lf 69825364418639)) (node (node (lf 83417800140907063963435012) (lf 140203773386943) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (lf 127008023044291) (lf 130307766132901)) (node (node (lf 120409073885339) (lf 3342663) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571348) (lf 1695823) (lf 4501492001575335968810)) (node (node (lf 11476983971) (lf 12080701492) (lf 11476983971) (lf 11476983971)) (lf 846779546229620890) (lf 122609976631447) (lf 132507192090831))) (node (node (node (lf 1679517) (lf 7986667575) (lf 1679517) (lf 1679517)) (node (lf 58827831877675) (lf 119858042454056) (lf 58827831877675) (lf 58827831877675)) (lf 141300197695665) (lf 53332690051161)) (node (node (lf 47832447049751) (lf 1157564758855909568) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318524526761) (lf 14362083414) (lf 97318524526761) (lf 97318524526761)) (lf 15638143173) (lf 131407277777095)) (node (node (lf 10537361557) (lf 3252619) (lf 10537361557) (lf 10537361557)) (lf 35737953558569) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 88255274378863047984037892) (lf 15301927012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 53332287332377) (lf 8855513644349823500462)))) (node (node (node (node (lf 1204359) (lf 141303419347177) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 12483436602) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956079) (lf 999920078253867210)) (node (node (lf 401425) (lf 8523833435) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 139650057355316) (lf 3020251173) (lf 3020251173)) (lf 15235342531) (lf 7181459491)) (node (node (lf 101715094462613) (lf 3211535) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959873587) (lf 126459138850916) (lf 3959873587) (lf 3959873587)) (lf 129206375243971) (lf 66527500738601)) (node (node (lf 10671579287) (lf 12885991488) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 14698602707) (lf 15906726061))) (node (node (node (lf 73735) (lf 974931) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 15704662122) (lf 57727649128487) (lf 57727649128487)) (lf 1144019871287689390) (lf 53332690034767)) (node (node (lf 14161207443) (lf 2089087) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486564) (lf 119859250413626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687883331) (lf 4280131071041755430948)) (node (node (lf 7969822190145161560200) (lf 3162411) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4279914870218672078868) (lf 7315628109) (lf 16712016101)) (node (node (lf 864779649745649808) (lf 16107217008) (lf 864779649745649808) (lf 864779649745649808)) (lf 105016045559979) (lf 48934106488855) (lf 69826572574799))) (node (node (node (lf 368645) (lf 7852564565) (lf 368645) (lf 368645)) (node (lf 101716168319113) (lf 125354526933016) (lf 101716168319113) (lf 101716168319113)) (lf 106115691421873) (lf 122610245099727)) (node (node (lf 99516339658901) (lf 1153061708313116862) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226795) (lf 136352327729216) (lf 12819226795) (lf 12819226795)) (lf 14564253893) (lf 1062977070778040484)) (node (node (lf 120409073868947) (lf 3342667) (lf 120409073868947) (lf 120409073868947)) (lf 34638441930775) (lf 6375989323) (lf 131407546245291)) (node (node (lf 15235113123) (lf 12483354682) (lf 15235113123) (lf 15235113123)) (lf 35738222026797) (lf 999917878962176150) (lf 132507192058031))) (node (node (node (lf 385041) (lf 545000433883349048) (lf 385041) (lf 385041)) (node (lf 10994736874783114616866) (lf 128654135607336) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 53332287299617)) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 131955757547606) (lf 132503030849705) (lf 132503030849705)) (lf 1044953874766020804) (lf 131407143297191)) (node (node (lf 12684894365) (lf 1089543) (lf 12684894365) (lf 12684894365)) (lf 66524279136297) (lf 62128917192783) (lf 62129722712109)) (node (node (lf 99517413499043) (lf 15704580202) (lf 99517413499043) (lf 99517413499043)) (lf 106115557138605) (lf 14564384921) (lf 1974385)))) (node (node (node (node (lf 1597587) (lf 9445818464107210014896) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1187924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705567) (lf 999919527894007962)) (node (node (lf 1450129) (lf 8255135803) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 14362001462) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 15369789603)) (node (node (lf 119309428007063) (lf 3326223) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550840499) (lf 139653278580836) (lf 12550840499) (lf 12550840499)) (lf 129207314800843) (lf 136904835916005)) (node (node (lf 14966579351) (lf 14362386518) (lf 14966579351) (lf 14966579351)) (lf 136902151184537) (lf 14698569875) (lf 16175177933))) (node (node (node (lf 1122439) (lf 1007667) (lf 1122439) (lf 1122439)) (node (lf 3837174991453258285064) (lf 16644186232) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1144019321196232862) (lf 69825498701911)) (node (node (lf 1220629) (lf 572024230805094462) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 128655343566906) (lf 7449485359) (lf 7449485359)) (lf 13893165251) (lf 4280131071041755185188)) (node (node (lf 50031738740763) (lf 3309887) (lf 50031738740763) (lf 50031738740763)) (lf 103915996995749) (lf 15906480331) (lf 136905372803241)) (node (node (lf 2617548835) (lf 17046741118) (lf 2617548835) (lf 2617548835)) (lf 103916399583387) (lf 4353854988144777773078) (lf 61030076833839))) (node (node (node (lf 9887797121271134814212) (lf 8121147495) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 6789194545579406164104) (lf 136349643374616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744825) (lf 140202699612319)) (node (node (lf 810733705035423876) (lf 17249067201) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 16040583343) (lf 786516) (lf 16040583343) (lf 16040583343)) (lf 15638077639) (lf 1892455)) (node (node (lf 981886983818403986) (lf 3318163) (lf 981886983818403986) (lf 981886983818403986)) (lf 4353710855362368126998) (lf 14027448523) (lf 131407411962059)) (node (node (lf 55528088969251) (lf 1106004) (lf 55528088969251) (lf 55528088969251)) (lf 35738221977645) (lf 1777753) (lf 131407411994831))) (node (node (node (lf 1433745) (lf 544999333566283832) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 12080037940) (lf 129204227498147) (lf 129204227498147)) (lf 1597507) (lf 436900847076114464)) (node (node (lf 963853893275631750) (lf 3178761) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 132504104607917) (lf 125358956118106) (lf 132504104607917) (lf 132504104607917)) (lf 1044953874766020744) (lf 1044962122311188646)) (node (node (lf 14832607389) (lf 1187973) (lf 14832607389) (lf 14832607389)) (lf 66524816023605) (lf 16174948559) (lf 62129722662957)) (node (node (lf 125905692598437) (lf 16644104312) (lf 125905692598437) (lf 125905692598437)) (lf 12953559197) (lf 1794139) (lf 508967238281003088))))) (node (node (node (node (node (lf 286739) (lf 508966138500743216) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 11274616849) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 35738356244535) (lf 121510733439179)) (node (node (lf 1433759) (lf 140754200363224) (lf 1433759) (lf 1433759)) (node (lf 129205167022243) (lf 119858847760436) (lf 129205167022243) (lf 129205167022243)) (lf 3615931174303144902723) (lf 7181475939)) (node (node (lf 48930482233367) (lf 3178765) (lf 48930482233367) (lf 48930482233367)) (node (lf 8855301943827497287824) (lf 139652607492186) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 58829979607107) (lf 66527500755045)) (node (node (lf 4228112407) (lf 12080021509) (lf 4228112407) (lf 4228112407)) (lf 66524816023593) (lf 6107603027) (lf 16175177963))) (node (node (node (lf 172037) (lf 974965) (lf 172037) (lf 172037)) (node (lf 783718705347707014) (lf 786449) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691405471) (lf 53332555767885)) (node (node (lf 3025491222364862709779) (lf 15906611389) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 15906218155) (lf 15704342582) (lf 15906218155) (lf 15906218155)) (lf 13758931139) (lf 15772442787)) (node (node (lf 119307280490633) (lf 3277079) (lf 119307280490633) (lf 119307280490633)) (node (lf 837768498751226002) (lf 131957099724906) (lf 837768498751226002) (lf 837768498751226002)) (lf 1053962173263995074) (lf 132506789404841)) (node (node (lf 53330676293661) (lf 15301640197) (lf 53330676293661) (lf 53330676293661)) (lf 1116998273120665752) (lf 4280059004650550607940) (lf 1957999))) (node (node (node (lf 9739988966106397196292) (lf 1859795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104447402149) (lf 10200989720) (lf 128104447402149) (lf 128104447402149)) (lf 35738221944865) (lf 69825364451415)) (node (node (lf 46731190542357) (lf 141304358887647) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468967) (lf 117660629778496) (lf 7449468967) (lf 7449468967)) (lf 15503909063) (lf 130307497681061)) (node (node (lf 120407194837147) (lf 3162439) (lf 120407194837147) (lf 120407194837147)) (lf 101716973625493) (lf 15906480325) (lf 61030211084387)) (node (node (lf 11476967587) (lf 11274616839) (lf 11476967587) (lf 11476967587)) (lf 855787295844221098) (lf 119311441748167) (lf 110621361574202983892762670))) (node (node (node (lf 1417349) (lf 8523800631) (lf 1417349) (lf 1417349)) (node (lf 8560118009301034107016) (lf 105564391079976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728441) (lf 1144036915530088606)) (node (node (lf 47832447000599) (lf 17249018049) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672361) (lf 16643981396) (lf 62125695672361) (lf 62125695672361)) (lf 14564335813) (lf 4353927054535982366758)) (node (node (lf 4093878293) (lf 3342701) (lf 4093878293) (lf 4093878293)) (lf 31339772813353) (lf 14966972619) (lf 1071986469458690218)) (node (node (lf 55528894308389) (lf 786439) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 53332287348761) (lf 140203773452463)))) (node (node (node (node (lf 1204357) (lf 132507192107185) (lf 1204357) (lf 1204357)) (node (lf 30239321546787) (lf 442385) (lf 30239321546787) (lf 30239321546787)) (lf 35738356211759) (lf 122610245066907)) (node (node (lf 1187857) (lf 1153058409375531192) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 128654940913716) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15235326147) (lf 6913024067)) (node (node (lf 3246879176145877762056) (lf 3293453) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 3959857203) (lf 16107044960) (lf 3959857203) (lf 3959857203)) (lf 120410416455883) (lf 66527500754985)) (node (node (lf 10805829783) (lf 12482723845) (lf 10805829783) (lf 10805829783)) (lf 106115288703129) (lf 5839151171) (lf 130307900350669))) (node (node (node (lf 1220741) (lf 958515) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 15435874321) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 121510666272924)) (node (node (lf 14161191059) (lf 140753327849660) (lf 14161191059) (lf 14161191059)) (node (lf 12684992677) (lf 105565599039546) (lf 12684992677) (lf 12684992677)) (lf 1026932878448541828) (lf 57731139018789)) (node (node (lf 7969822190145161576596) (lf 3178789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4279914871868140961828) (lf 139654083887216) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 5436448837) (lf 136905372803301)) (node (node (lf 106113677910169) (lf 15704342533) (lf 106113677910169) (lf 106113677910169)) (lf 4501284810151336230938) (lf 4280059003001081724948) (lf 69826572574823))) (node (node (node (lf 237585) (lf 8121131109) (lf 237585) (lf 237585)) (node (lf 128105521160359) (lf 117657945423896) (lf 128105521160359) (lf 128105521160359)) (lf 292768064398032928) (lf 69825364418591)) (node (node (lf 86321931657363) (lf 140754603065566) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (lf 127008023109831) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 3162443) (lf 102815008776339) (lf 102815008776339)) (lf 828761849185206420) (lf 5436465223) (lf 4501501008774590709802)) (node (node (lf 12013854883) (lf 442375) (lf 12013854883) (lf 12013854883)) (lf 855786745484361882) (lf 118211661586583) (lf 132507192090799))) (node (node (node (lf 1679533) (lf 2039929) (lf 1679533) (lf 1679533)) (node (lf 58827831894059) (lf 11275075624) (lf 58827831894059) (lf 58827831894059)) (lf 141300197630113) (lf 53332690051153)) (node (node (lf 84022336846697872777953286) (lf 3162371) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106114751783085) (lf 125358687682646) (lf 106114751783085) (lf 106114751783085)) (lf 15637979273) (lf 131407277777063)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (lf 35737953558553) (lf 16040845519) (lf 1941613)) (node (node (lf 95119098552483) (lf 15435874311) (lf 95119098552483) (lf 95119098552483)) (lf 12685107381) (lf 66526426865689) (lf 9372026984762365821102)))) (node (node (node (node (lf 1335431) (lf 141303419347153) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 12885426193) (lf 30239724199971) (lf 30239724199971)) (lf 69823350956063) (lf 999920078253867162)) (node (node (lf 663569) (lf 8523833403) (lf 663569) (lf 663569)) (node (lf 4094009387) (lf 12482723894) (lf 4094009387) (lf 4094009387)) (lf 14161633475) (lf 15504023779)) (node (node (lf 119307280507029) (lf 3244303) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691405347) (lf 128658162139236) (lf 3691405347) (lf 3691405347)) (lf 129207314784459) (lf 66528037642281)) (node (node (lf 12819095707) (lf 688133) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 14430134467) (lf 16175177957))) (node (node (node (lf 188423) (lf 974899) (lf 188423) (lf 188423)) (node (lf 2066251531580122365960) (lf 16107044881) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 1144019871287689374) (lf 69825498701915)) (node (node (lf 12013756563) (lf 69826975227999) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 12483035194) (lf 1433647) (lf 1433647)) (lf 56630687948871) (lf 3984965149814424109092)) (node (node (lf 1269787) (lf 3195179) (lf 1269787) (lf 1269787)) (lf 4279914871868140847124) (lf 14027432139) (lf 136904835899561)) (node (node (lf 864779649745617040) (lf 16643981317) (lf 864779649745617040) (lf 864779649745617040)) (lf 105016045559963) (lf 47834326425623) (lf 69826572574767))) (node (node (node (lf 368669) (lf 7852564533) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 126454038577176) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421857) (lf 140202699612375)) (node (node (lf 702645114753925252) (lf 140203706269886) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16040452267) (lf 139650862661696) (lf 16040452267) (lf 16040452267)) (lf 15637995717) (lf 1044961022799544484)) (node (node (lf 837756402579759250) (lf 3211601) (lf 837756402579759250) (lf 837756402579759250)) (lf 65425170161703) (lf 6375989319) (lf 130307900334283)) (node (node (lf 8338730055520019054755) (lf 12885426183) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738222026781) (lf 972895731106496662) (lf 140203907735759))) (node (node (node (lf 647185) (lf 545000433883217976) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 131952670539816) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595480224) (lf 436900847076180048)) (node (node (lf 118208171548823) (lf 3227907) (lf 118208171548823) (lf 118208171548823)) (node (lf 132504104607919) (lf 136353804124246) (lf 132504104607919) (lf 132504104607919)) (lf 972891882010476680) (lf 1071984270166999238)) (node (node (lf 14832378013) (lf 1106053) (lf 14832378013) (lf 14832378013)) (lf 66524279136281) (lf 62128917192781) (lf 59930565189709)) (node (node (lf 125905692565667) (lf 16107044871) (lf 125905692565667) (lf 125905692565667)) (lf 106115557138589) (lf 136903762043033) (lf 62129856946225)))) (node (node (node (node (lf 1597603) (lf 8892402629997261095088) (lf 1597603) (lf 1597603)) (node (lf 96218610196643) (lf 14362001425) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672815) (lf 1810525)) (node (node (lf 1712273) (lf 13946306040904549089338) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 14630469686) (lf 7315365933) (lf 7315365933)) (lf 46734412128323) (lf 15772475619)) (node (node (lf 88520954912905) (lf 3178773) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170915) (lf 128658296356966) (lf 12148170915) (lf 12148170915)) (lf 129207314768067) (lf 15638257893)) (node (node (lf 14966841503) (lf 14630469637) (lf 14966841503) (lf 14966841503)) (lf 136901614182553) (lf 981902380672499858) (lf 16175177901))) (node (node (node (lf 1237127) (lf 811091) (lf 1237127) (lf 1237127)) (node (lf 3837174995301750308872) (lf 17046683665) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 1581121) (lf 53332690001951)) (node (node (lf 29138736029715) (lf 572024230804963390) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 131953878499386) (lf 3154468903) (lf 3154468903)) (lf 14430036163) (lf 130307766132963)) (node (node (lf 50031738707987) (lf 3350935) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995733) (lf 14027432133) (lf 16175145129)) (node (node (lf 2885984291) (lf 1187847) (lf 2885984291) (lf 2885984291)) (lf 105015911276715) (lf 4353827965996922093590) (lf 69826438324303))) (node (node (node (lf 1286289) (lf 8121147479) (lf 1286289) (lf 1286289)) (node (lf 8560118009301034123428) (lf 139648178307096) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691323553) (lf 140202699579599)) (node (node (lf 1237015) (lf 141304358969585) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 15301640276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14027382921) (lf 57731273252903)) (node (node (lf 1286173) (lf 3342687) (lf 1286173) (lf 1286173)) (lf 4353683833214512447510) (lf 14027448519) (lf 131407411962027)) (node (node (lf 29140078338083) (lf 14362001415) (lf 29140078338083) (lf 29140078338083)) (lf 35738221977629) (lf 53332287348821) (lf 131407411994799))) (node (node (node (lf 1695889) (lf 141303956185305) (lf 1695889) (lf 1695889)) (node (lf 129205167038635) (lf 102266661453876) (lf 129205167038635) (lf 129205167038635)) (lf 4765294659) (lf 436900846807679008)) (node (node (lf 963857191877664902) (lf 3211529) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132504104607913) (lf 126458467762266) (lf 132504104607913) (lf 132504104607913)) (lf 1044953874766004360) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 10200743941) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 31339638497305) (lf 16174948557) (lf 13429734148749316948012)) (node (node (lf 125906229469349) (lf 17046683655) (lf 125906229469349) (lf 125906229469349)) (lf 12685058221) (lf 52233044189211) (lf 508967238281003056))))) (node (node (node (node (node (lf 548883) (lf 132507192107241) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 11275477032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244527) (lf 121510733439131)) (node (node (lf 1695903) (lf 140754200363192) (lf 1695903) (lf 1695903)) (node (lf 837765199746654370) (lf 12080382004) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 6778806339)) (node (node (lf 18143619751945) (lf 3195149) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827363070096) (lf 15301640288) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12175256455500821782594) (lf 57731273498665)) (node (node (lf 6375596055) (lf 12080685108) (lf 6375596055) (lf 6375596055)) (lf 66524816023577) (lf 5704933443) (lf 132507057873101))) (node (node (node (lf 303109) (lf 1007733) (lf 303109) (lf 303109)) (node (lf 1035920284480454790) (lf 1187936) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 140200686117051) (lf 53332555767837)) (node (node (lf 10134659219) (lf 17181802716) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 16107044918) (lf 11879686309) (lf 11879686309)) (lf 15369543875) (lf 8634112179769926238370)) (node (node (lf 119309428007061) (lf 3162395) (lf 119309428007061) (lf 119309428007061)) (node (lf 1482805) (lf 136355146301546) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 16712016103)) (node (node (lf 53330676293657) (lf 15301910628) (lf 53330676293657) (lf 53330676293657)) (lf 1531963) (lf 3394597273064513765396) (lf 62129856929895))) (node (node (node (lf 9740061023700435124228) (lf 1859763) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716705222823) (lf 102264782405656) (lf 101716705222823) (lf 101716705222823)) (lf 2398355985748246003744) (lf 69825364451407)) (node (node (lf 46732801155093) (lf 141304358887615) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 119859653066816) (lf 7449600047) (lf 7449600047)) (lf 118211393151171) (lf 125909316706469)) (node (node (lf 102814874558611) (lf 3211591) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 15906611405) (lf 4501501009324950700106)) (node (node (lf 12013838499) (lf 11275395112) (lf 12013838499) (lf 12013838499)) (lf 855787295844221082) (lf 122610110881991) (lf 132507192090855))) (node (node (node (lf 1679493) (lf 7986798679) (lf 1679493) (lf 1679493)) (node (lf 1400875) (lf 11274977320) (lf 1400875) (lf 1400875)) (lf 141300197728433) (lf 1144036915530023070)) (node (node (lf 30238650327059) (lf 17248952513) (lf 30238650327059) (lf 30238650327059)) (node (lf 62126769446957) (lf 17046683732) (lf 62126769446957) (lf 62126769446957)) (lf 15638077637) (lf 128108608643271)) (node (node (lf 6241624093) (lf 3285391) (lf 6241624093) (lf 6241624093)) (lf 31339772813337) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 55528894341157) (lf 1106016) (lf 55528894341157) (lf 55528894341157)) (lf 12953559227) (lf 66526426882073) (lf 9372026984762366017742)))) (node (node (node (node (lf 1335429) (lf 141303419363561) (lf 1335429) (lf 1335429)) (node (lf 56627600613411) (lf 1187894) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211743) (lf 122610245001371)) (node (node (lf 139273) (lf 1153058409375531192) (lf 139273) (lf 139273)) (node (lf 1053944579064422562) (lf 131953475846196) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 6913024035)) (node (node (lf 88520954929301) (lf 3326221) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 16643981408) (lf 3557187619) (lf 3557187619)) (lf 129206509478091) (lf 66528037642341)) (node (node (lf 12819112095) (lf 12483338298) (lf 12819112095) (lf 12819112095)) (lf 136902151184565) (lf 6107586627) (lf 130307900350637))) (node (node (node (lf 1351813) (lf 1007735) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 15436226662) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866527) (lf 1826911)) (node (node (lf 10403111059) (lf 15839494332) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 12482936890) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 59930162274341)) (node (node (lf 7969822186296669536392) (lf 3227941) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4279914871868140961812) (lf 139654620758136) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 6241787981) (lf 16175145189)) (node (node (lf 106113677893785) (lf 15704563818) (lf 106113677893785) (lf 106113677893785)) (lf 4501284809600976371738) (lf 4280059004650550493204) (lf 62129856897103))) (node (node (node (lf 368657) (lf 8121131093) (lf 368657) (lf 368657)) (node (lf 101716705222821) (lf 119856968712216) (lf 101716705222821) (lf 101716705222821)) (lf 292766964886405152) (lf 105784551419033653416149022)) (node (node (lf 99516071190675) (lf 140754603065534) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 128655746220096) (lf 16040468655) (lf 16040468655)) (lf 8486466157489704943750) (lf 130307497435301)) (node (node (lf 120407194820755) (lf 3195211) (lf 120407194820755) (lf 120407194820755)) (lf 846776247694688404) (lf 6376005711) (lf 131407546245347)) (node (node (lf 15235080355) (lf 1105974) (lf 15235080355) (lf 15235080355)) (lf 1548349) (lf 122609976533143) (lf 140203907735783))) (node (node (node (lf 918828892453732484) (lf 66527500640313) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 58827831861283) (lf 125355600674856) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 53332690051105)) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849709) (lf 126458199326806) (lf 132503030849709) (lf 132503030849709)) (lf 15638143185) (lf 131407143526599)) (node (node (lf 14832345243) (lf 3195259) (lf 14832345243) (lf 14832345243)) (lf 66524816023607) (lf 8781650092566125297862) (lf 62129722712165)) (node (node (lf 99517145063587) (lf 15436144742) (lf 99517145063587) (lf 99517145063587)) (lf 12685107373) (lf 66526963769369) (lf 9372026984762097385646)))) (node (node (node (node (lf 1597575) (lf 141303419314353) (lf 1597575) (lf 1597575)) (node (lf 56628540137507) (lf 12886089792) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705591) (lf 999920078253801626)) (node (node (lf 1187977) (lf 8255266907) (lf 1187977) (lf 1187977)) (node (lf 7315234859) (lf 12885426230) (lf 7315234859) (lf 7315234859)) (lf 15235375299) (lf 15772459235)) (node (node (lf 119307817394327) (lf 3260687) (lf 119307817394327) (lf 119307817394327)) (node (lf 3691405331) (lf 131956697071716) (lf 3691405331) (lf 3691405331)) (lf 120410416439491) (lf 13282196222757368004648)) (node (node (lf 14966579355) (lf 1089620) (lf 14966579355) (lf 14966579355)) (lf 106115288604825) (lf 14430134419) (lf 132507057823949))) (node (node (node (lf 319495) (lf 1007715) (lf 319495) (lf 319495)) (node (lf 3837174995301750325284) (lf 16107315312) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9371810785588751483038) (lf 53332690034719)) (node (node (lf 14161240211) (lf 69826438225983) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (lf 12027664488512300269574) (lf 4280113054993776934948)) (node (node (lf 32437539397651) (lf 3309867) (lf 32437539397651) (lf 32437539397651)) (lf 103916265447603) (lf 13758980293) (lf 15638241449)) (node (node (lf 864779649611399312) (lf 16644087928) (lf 864779649611399312) (lf 864779649611399312)) (lf 103916399648939) (lf 52232641372183) (lf 69826438324327))) (node (node (node (lf 630813) (lf 7852433461) (lf 630813) (lf 630813)) (node (lf 101716705222793) (lf 128653061865496) (lf 101716705222793) (lf 101716705222793)) (lf 141300197744829) (lf 122610245099679)) (node (node (lf 810731505810817156) (lf 17249067257) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819226791) (lf 14362001492) (lf 12819226791) (lf 12819226791)) (lf 13356277897) (lf 1062975421309026468)) (node (node (lf 981871590655615122) (lf 3342673) (lf 981871590655615122) (lf 981871590655615122)) (lf 2287648496959042666518) (lf 7449731143) (lf 130307900334251)) (node (node (lf 1351717) (lf 12886007872) (lf 1351717) (lf 1351717)) (lf 33539064504365) (lf 999917878962077846) (lf 140203907735727))) (node (node (node (lf 9961593105864873607174) (lf 4464643554372395663416) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 136350717116456) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933327044768) (lf 3579091739248066953248)) (node (node (lf 118208171532435) (lf 3326211) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751766697) (lf 139652339056726) (lf 106114751766697) (lf 106114751766697)) (lf 1044949476048404616) (lf 1071984270166999206)) (node (node (lf 12684861589) (lf 1187845) (lf 12684861589) (lf 12684861589)) (lf 35737953542185) (lf 12396716465226540220432) (lf 59930565189677)) (node (node (lf 125906229436579) (lf 16107233392) (lf 125906229436579) (lf 125906229436579)) (lf 12953559221) (lf 16711884953) (lf 62129856913489)))) (node (node (node (node (lf 873787397950718084) (lf 9445818464107209818288) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 14362484822) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672799) (lf 53332555817045)) (node (node (lf 1204243) (lf 17248919773) (lf 1204243) (lf 1204243)) (node (lf 11879686315) (lf 786486) (lf 11879686315) (lf 11879686315)) (lf 55531042021443) (lf 15504007363)) (node (node (lf 101715631349909) (lf 3162391) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170899) (lf 131956831289446) (lf 12148170899) (lf 12148170899)) (lf 981897982156300482) (lf 128108608659625)) (node (node (lf 8191210140627843104918) (lf 14630821978) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 864792845361676440) (lf 48933972369429) (lf 15906676941))) (node (node (node (lf 1368199) (lf 811059) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 17046839422) (lf 97318121824421) (lf 97318121824421)) (lf 35738356260897) (lf 69825498701903)) (node (node (lf 46730922074131) (lf 572024230268092478) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243499) (lf 136351925076026) (lf 4228243499) (lf 4228243499)) (lf 15503777987) (lf 128108474425541)) (node (node (lf 10404368998033204142098) (lf 3178821) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517816152213) (lf 14832771277) (lf 16712016041)) (node (node (lf 2886000675) (lf 1187975) (lf 2886000675) (lf 2886000675)) (lf 105015911276699) (lf 4353854988144777674774) (lf 69826438324271))) (node (node (node (lf 1417361) (lf 8121147447) (lf 1417361) (lf 1417361)) (node (lf 8560081976655523119240) (lf 98967321215016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744817) (lf 140202699579551)) (node (node (lf 30238247673875) (lf 141304358969537) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 15435874388) (lf 1450033) (lf 1450033)) (lf 15638143175) (lf 4353927054535982596166)) (node (node (lf 2214830101) (lf 3211625) (lf 2214830101) (lf 2214830101)) (lf 4353710855362368028694) (lf 14966989007) (lf 131407411765419)) (node (node (lf 55528894275619) (lf 14362402902) (lf 55528894275619) (lf 55528894275619)) (lf 11658630518499585654812) (lf 66526426882133) (lf 140203773485263))) (node (node (node (lf 1302663) (lf 141303956185273) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 105565196386356) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 436899747296051232)) (node (node (lf 963857191810515078) (lf 3227913) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7084346957107568115856) (lf 128657491050586) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1663051) (lf 1071983720075411622)) (node (node (lf 1302559) (lf 10201636888) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 1080978823360118928) (lf 13429720636300764741676)) (node (node (lf 125906229502117) (lf 17046757502) (lf 125906229502117) (lf 125906229502117)) (lf 12685058205) (lf 122610379350227) (lf 4169459615997977296944))))) (node (node (node (node (node (lf 548899) (lf 141303419363565) (lf 548899) (lf 548899)) (node (lf 8412526040113757855876) (lf 12080021521) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 35738356244511) (lf 121510733373595)) (node (node (lf 1695919) (lf 140754200232120) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 125356405981236) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 6778806307)) (node (node (lf 3246879176145877778452) (lf 3244301) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 1466419) (lf 15435874400) (lf 1466419) (lf 1466419)) (lf 12175328519692063703115) (lf 66528037642343)) (node (node (lf 6375858207) (lf 442373) (lf 6375858207) (lf 6375858207)) (lf 66524279021593) (lf 5704933395) (lf 132507057873069))) (node (node (node (lf 565253) (lf 958563) (lf 565253) (lf 565253)) (node (lf 1035923583082487942) (lf 15301640209) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 140200686117039) (lf 14832853197)) (node (node (lf 10403094675) (lf 17181802684) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 16643981366) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 1876069)) (node (node (lf 6789122479188201341064) (lf 3178785) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661834773) (lf 139653681234026) (lf 33538661834773) (lf 33538661834773)) (lf 5167996997) (lf 136904835915945)) (node (node (lf 87045020344130017658339344) (lf 15435874309) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 2287666513556575436826) (lf 4280059004650550607892) (lf 69826572574827))) (node (node (node (lf 11342651529) (lf 1728691) (lf 11342651529) (lf 11342651529)) (node (lf 97318121824393) (lf 105563317338136) (lf 97318121824393) (lf 97318121824393)) (lf 292768064666533936) (lf 69825364451359)) (node (node (lf 46732801187861) (lf 141304358756543) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 12885688384) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 3227975) (lf 120407060603027) (lf 120407060603027)) (lf 846777897163571364) (lf 8707854109071898132676) (lf 4501501009324950700074)) (node (node (lf 15235063971) (lf 12080021511) (lf 15235063971) (lf 15235063971)) (lf 855787295844155546) (lf 122610110881943) (lf 140203907735787))) (node (node (node (lf 1417373) (lf 7986798647) (lf 1417373) (lf 1417373)) (node (lf 58826892337187) (lf 117659019165736) (lf 58826892337187) (lf 58826892337187)) (lf 141300197728417) (lf 1144036915261587614)) (node (node (lf 47832446984211) (lf 141303956250817) (lf 47832446984211) (lf 47832446984211)) (node (lf 62126769446953) (lf 119861129461846) (lf 62126769446953) (lf 62126769446953)) (lf 14027366537) (lf 128108608643239)) (node (node (lf 10805813403) (lf 3342703) (lf 10805813403) (lf 10805813403)) (lf 66524279136309) (lf 14966972615) (lf 1062978719843958954)) (node (node (lf 88253503491431971867082756) (lf 15301640199) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 66526963769429) (lf 9372026984762366017710)))) (node (node (node (node (lf 1597573) (lf 141303419363537) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 12482723857) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956087) (lf 120410684874907)) (node (node (lf 270353) (lf 8523833451) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 136351522422836) (lf 1417261) (lf 1417261)) (lf 14161600707) (lf 7181459523)) (node (node (lf 84122774184073) (lf 3162383) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187603) (lf 17046683744) (lf 3557187603) (lf 3557187603)) (lf 120410282221763) (lf 62129454227497)) (node (node (lf 14966595743) (lf 12885426181) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 6107586579) (lf 15906726093))) (node (node (node (lf 1613957) (lf 974947) (lf 1613957) (lf 1613957)) (node (lf 22542605918217) (lf 15704342545) (lf 22542605918217) (lf 22542605918217)) (lf 864796144299262110) (lf 53332690034775)) (node (node (lf 12013723795) (lf 140753327849660) (lf 12013723795) (lf 12013723795)) (node (lf 15906349229) (lf 117660227125306) (lf 15906349229) (lf 15906349229)) (lf 56630151012419) (lf 4280131071041755430980)) (node (node (lf 7969822190145161576584) (lf 3211559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4279896855820162596884) (lf 7315497029) (lf 132506789388457)) (node (node (lf 725166411895472272) (lf 16107044869) (lf 725166411895472272) (lf 725166411895472272)) (lf 105016045559987) (lf 1761367) (lf 62129856897071))) (node (node (node (lf 630801) (lf 8121131061) (lf 630801) (lf 630801)) (node (lf 128104984289445) (lf 10201333784) (lf 128104984289445) (lf 128104984289445)) (lf 106115691421881) (lf 105785658228184424664121374)) (node (node (lf 99516339626131) (lf 140754602934462) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 131954281152576) (lf 11745452199) (lf 11745452199)) (lf 14027382981) (lf 1062977070778040516)) (node (node (lf 120409073901723) (lf 3293515) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163456660) (lf 7449747535) (lf 131407546245323)) (node (node (lf 12013887651) (lf 12482723847) (lf 12013887651) (lf 12013887651)) (lf 35738222026805) (lf 999917878962176198) (lf 132507192058063))) (node (node (node (lf 253969) (lf 545000433883349080) (lf 253969) (lf 253969)) (node (lf 10994520702001000833058) (lf 126455112319016) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 53332689952801)) (node (node (lf 87421443301523) (lf 3195139) (lf 87421443301523) (lf 87421443301523)) (node (lf 106114751783081) (lf 128657222615126) (lf 106114751783081) (lf 106114751783081)) (lf 14564335753) (lf 127008828350631)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (lf 31339772715033) (lf 1712209) (lf 62129722712141)) (node (node (lf 125905424130211) (lf 15704342535) (lf 125905424130211) (lf 125905424130211)) (lf 12685107357) (lf 16711885015) (lf 9372022478413690945710)))) (node (node (node (node (lf 1335443) (lf 9445818464107210014928) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 688145) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705583) (lf 990912328639266970)) (node (node (lf 1319057) (lf 8255266875) (lf 1319057) (lf 1319057)) (node (lf 3288703013) (lf 688182) (lf 3288703013) (lf 3288703013)) (lf 8338874188302428700867) (lf 15369789635)) (node (node (lf 101715094462601) (lf 3293455) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840787) (lf 136354743648356) (lf 3959840787) (lf 3959840787)) (lf 129206509461699) (lf 132506789404901)) (node (node (lf 12819095703) (lf 14362001413) (lf 12819095703) (lf 12819095703)) (lf 136902151184553) (lf 14698569923) (lf 132507057823917))) (node (node (node (lf 581639) (lf 1007699) (lf 581639) (lf 581639)) (node (lf 3837138962656239321096) (lf 16643981329) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 1144019871287591070) (lf 53332690001999)) (node (node (lf 7748434236364146507923) (lf 572024230805094494) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (lf 12027736546106338197510) (lf 4280131069392286416932)) (node (node (lf 50031738724379) (lf 3309885) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740197) (lf 14832738507) (lf 16712081641)) (node (node (lf 1335331) (lf 17046683653) (lf 1335331) (lf 1335331)) (lf 103916399648923) (lf 4353854988144777773126) (lf 61030076833871))) (node (node (node (lf 630829) (lf 8523817079) (lf 630829) (lf 630829)) (node (lf 128105521160329) (lf 131951596797976) (lf 128105521160329) (lf 128105521160329)) (lf 106115691389105) (lf 140202699612367)) (node (node (lf 810733704834072708) (lf 17249067249) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16040452263) (lf 14630469716) (lf 16040452263) (lf 16040452263)) (lf 14564335815) (lf 1062977070777794724)) (node (node (lf 981886983952629915) (lf 3162463) (lf 981886983952629915) (lf 981886983952629915)) (lf 4353710855362368127014) (lf 7449862223) (lf 130307900137643)) (node (node (lf 29139809902627) (lf 688135) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504349) (lf 999917328870719638) (lf 140203773485287))) (node (node (node (lf 1302673) (lf 545000433077911608) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 139649252048936) (lf 102815948431523) (lf 102815948431523)) (lf 9445602263833815416992) (lf 436900847076180000)) (node (node (lf 711652314142883974) (lf 3350935) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030833321) (lf 14630518874) (lf 132503030833321) (lf 132503030833321)) (lf 1044953874094915720) (lf 8781695141208057757862)) (node (node (lf 14832345237) (lf 1089553) (lf 14832345237) (lf 14832345237)) (lf 35737953542169) (lf 14027448525) (lf 62129722662989)) (node (node (lf 99517413531813) (lf 16643981319) (lf 99517413531813) (lf 99517413531813)) (lf 12953559213) (lf 136354006220952) (lf 62129722499121)))) (node (node (node (node (lf 1089541) (lf 9445818464106941382832) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 14630469649) (lf 127005338443943) (lf 127005338443943)) (lf 96114251522628260181950494) (lf 53332555816989)) (node (node (lf 1543675923) (lf 17248919741) (lf 1543675923) (lf 1543675923)) (node (lf 11611234469) (lf 15301640246) (lf 11611234469) (lf 11611234469)) (lf 55531042086981) (lf 15504007331)) (node (node (lf 119307817394325) (lf 3211543) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824099) (lf 136354877866086) (lf 12550824099) (lf 12550824099)) (lf 1053955576194228418) (lf 136905372803303)) (node (node (lf 1318945) (lf 786437) (lf 1318945) (lf 1318945)) (lf 1116998273120764072) (lf 48933972254741) (lf 15906676909))) (node (node (node (lf 1630343) (lf 679987) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 92369177608216) (lf 101716168335525) (lf 101716168335525)) (lf 35738356228129) (lf 69825498701855)) (node (node (lf 46731190509587) (lf 572022031244836926) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468971) (lf 139650460008506) (lf 7449468971) (lf 7449468971)) (lf 14430101703) (lf 128108474425509)) (node (node (lf 10404369013426501156891) (lf 3195205) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 103916265447589) (lf 15906513101) (lf 9150666052579048063144)) (node (node (lf 3615787041520735256611) (lf 10200743943) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 105015911211163) (lf 4353854987594686316566) (lf 69826438291535))) (node (node (node (lf 1679505) (lf 8523800679) (lf 1679505) (lf 1679505)) (node (lf 8560118005452542083208) (lf 11274731560) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744801) (lf 1144036915530088654)) (node (node (lf 47830433718291) (lf 141304358904001) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446959) (lf 15704342612) (lf 62126769446959) (lf 62126769446959)) (lf 14564253833) (lf 4353927054535982596134)) (node (node (lf 4093911069) (lf 3178861) (lf 4093911069) (lf 4093911069)) (lf 1515577) (lf 16040730831) (lf 129207851638955)) (node (node (lf 29140078370853) (lf 14630469639) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 48934106603545) (lf 140203773485231))) (node (node (node (lf 1433735) (lf 141303956054201) (lf 1433735) (lf 1433735)) (node (lf 129204361715875) (lf 12080283700) (lf 129204361715875) (lf 129204361715875)) (lf 6644342851) (lf 1859683)) (node (node (lf 1253401) (lf 3293449) (lf 1253401) (lf 1253401)) (node (lf 8855234388183685070992) (lf 131956025983066) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979623499) (lf 1908841)) (node (node (lf 2214846487) (lf 11274616837) (lf 2214846487) (lf 2214846487)) (lf 66524279119897) (lf 1728595) (lf 13429734148748914294828)) (node (node (lf 6641602578041397330052) (lf 10200743953) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7084401006900703232156) (lf 122610379350219) (lf 508967238280806448))))))
set_option maxRecDepth 524288 in
private def p2176658 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ec45d5861915ee224458788250ec2229c34d88d911ae23545838ac716162c3454e836d16c924464f28a250a1a2ec45d5861915ee224458788250ea224443e387d7085a2c2c58383c50632229c54e8a8511b223545638b0d06c22d925e8c5a30bb2173c59a4bcd979a22b43a888d2979b0eec5e5c8ad0eaa21225d5cbb10a1a0a0c13d8bab15ee22445878bcd179e2f2c5e888c711512f46286827b05062eac57b8bb111222c3c5e68bcf0ec21e0c5858789160a20b41e288cd0632236446a8a9d150a2b1c586836116c12f3e3a888c3114d2f364228755114e231c1e24bcb8ec222744668bbb877621225d5ca2513ca268430b8bab0c5201b25dbc6590cae02225d8cbb7161e14341d883b5079a0a0c13d8a2513420fbc1f283eb178601b45638a8517762f045858bc7160e2ec446a88490eb623325e3c69b10912f0646b87c711992ec65d88b0c97772a1441689e51342210c5b48bbb114a150456c8bc717822f265aa8b0c97832f045424bc786c22a725e2c6d50d9e1ccc0ff4bc190722094195832d03aa031436a8a4f160a17d40f18887073629aa5ddc9a113ca2da45dd4b97801207945cb4bb78a1a0ee4141827b144a27944d0889115ee0fbc0368bab8c4e185c5d2c5990b2e0072286ca2513422e945d58843108a0f242868bb7161e224457b83ef07da185c5dfc62700d92ede2868ba5175621141e483cb144a27944d0842d12222f0c3b2450d974a2eac42283c9079628944f289a1175a2c3c216842b011214345df4bab974a28944f289a117562c3c5e089110ed22f141e483c7063e0c845db801c978b27945128bab161e2f04488876313422f0a5e0cbab161e2e9451289e5134210b41e383cb063e0c8400e8bc10ece2f0e1f78b86978328944d08511177f0fbc1f6806c97572e9451289e51342224457b8bab0a362eb41e48baf863e0c8400e4bad87de2eb25d5c767170e0fbc31483c9108e185a5d2ca2513ca26845d7816b174a053c0a88b9b177a24445878bad170e2eaa5dec7630ed20abc29c806c974b2ebc0b58a2513422e1c5d24baf944a27944d08baf02a202b419080b5028a052c57b83c311222c3c2158425170e02245638bab0ac2158c2eb88a717772ba45dac8d516b92ebe51289e513422e6c5d78149177a007418f83c3176a2e1c3b14baf97762c344d089e5173620b457b8891161e2ebc00e831f07862ed42128763153a2b1c3c1878906da2efa5d7cbaf02aa05b45dd8b0d134227945cd8bc107862ed45db8768978320b418c88ad153a2a143c1878906ce2efe5858b6116092ebe57b8891161e2eec58689a113ca2e6c4168825144a05042168b8707861d8c18c87c70fae2a745428b0b160e0d9c5d74bbb934227945dd831f077a00745de8af7177222440ca8bb3161d2ef651289a102922e1c5cf4bbb934227945cd8a250786064c5da87630ed214e45db801d1772052428c806d01120ab416a81d297732bdc0aa889102da2c3c46a88a8976f28944f2851b0a2e2bdc044889108562c3a5dac193144a27944d082d901121f742b28b0f1756224457b8149170d2e9657b8891161e2eac51289e513420ecc0b583e507da0fac563806d150a144429b850d174a052c0ca801d0d461d8c3e387d716162c1c5d88b0d176723544674bb1905a20941bc8baf8e0e21c25d2caf711222c3c4168a2513ca02243ef87630d2a229458288d711aa2c2c5d28b0c975b28944d0889115ee0fb4289806c975728944f289a10ece1d9435086a3003a05440a58af711222c3c488c7df0fba0222482c91111e30164478890497531e9436f4ba7905a0f941f58ac7150a2e961bc8b60974723b40608ba191d600225cfc6a10a361d9a5cec76917371a84351801c973300245cbc05911d625ac4814b9591aa232a5c8c88f161e20b40a48a2513422e4429c806d0f3e1e6c5828b0b11522a7446c88d5158e2c345c9c36d16c12e464478b0f0c22194c57488a9171f236446a8b8d958e2d765ae8b0c97172d745744b898bb221ba5c3c7910f1e01b25c2c5190cae18425c1c31907be0f125c0cb0d166a2dfe383886e96fb218c20a88b896f7130c2e74b7990ca1b725bbc4b90a2a125a5bac34715092dce03a88ef12de24425b8c91100e92dbe1b6887096db0c444204b6b8916121c3b0487990ba21bc439870706da2b3a43bc879104621da5b4c5930b2a00725b3c21d0df12d8e46b8b0b109a2d9458388d511b22b1c5ae8b6315d12d96383885910e12d8e54e885d10e221cc37f8b530bb2130c2e788c30de52d86425870d10e12d762d7885b16ba2d525afc84d10e52d761b68a9c96b7011c12f4b5983da0d2a5aacb5516af2cd44394b55909a2b625a9c7070e1a2c1c3498b0496a32d445658acf0e0e21bc4268ac096a32d44552836d10ee21cc4268b4696a32d441b68aa10e0e21bc4268a9696a321dc4398707109a2b725a7c1fb0da52d36544870715192d0e5a18b40968b0de454a4b4396862d140fd8b4b952a2d261c18a5e968f2b743838ae0968b2d0c1b8836d03f6298a5a1c35f068e2d0659f8a9506f229e259fc36706da29f259ecb3b162e2c7c3808b2896772cec588870716292cee381870d16392cd659a8b39966e2b542f08ad8966f179c2ee8ae8966b2b8c57985db16192cce437884b109a2b6a598c153001601b2597c02b014e05a40a9807700d9) (ReplayFast.packedGroup 6 0x30963e688ca98470fdc0364c2191c6221a60fc5a9132530760128023065d306e1c8888898330cbc4c14c1790961ad260ac6530bad304e34086b4866721541974329865220ac1994c1191b22292607c719110530363c488a6981712cc2db85570db9302625685b6980f0e344738884980b130c37c4c03804a008411d494792d2251a320c8650b12190425985b698031f3440f4bff87ea11da5fec8d917f70fd44534bf989861c942f786f91086174a5fbc84f10e92fd61848363065d2fce2a0806c97e31a043584bef912a2fb62c1884097bb14dc5ee4beb8da61b442a1879700d92d8e2b48b6297d31f8c2b4808897cf0a0c3b44be5909a21ba5f1c6830eda1d1a5f0c21d0e4e1be25c8c7cf01112e2e42b88b896c70b640444b5d91b6232a5aac69f003914362868b09112a2bdc5b18b5516ba2e442868b09112a2bdc4478b0f16c62d5445488d5161a23645c58ac6978308240e94b5d8a1a2c244478b0f16ba2d8c5aa88a911aa2c3446c8ac7112a2bdc3098b8b8b222e2a5aacb5d16aa2d8c2868b09111e2c3c44a8af7144a27944d083ef07da01b45e086150a162dd44694bc18a1a2c245ae8b55111e2c3c1d988d297232e444564bb784fa0f2a5aec50d1612223c5878a25112a2bdc5aa89e5176e10ac46688d511b22b1c3298b5d15d12e063d28b0696ab1434584888f161e2794512889515ee2d545db87e3160e1f545858b63118622a41f789a107da01b4452879d160a1c043b583eb150a0f9456383cd0f462e045868a9d06c22f7c5358839106a209419686af15b216845e04bdf8e0220d44168ba784221b7a5c0c50d1612223c5878b55112a2bdc4f28a25176e2d8c46188a907de26841f6806d114a1e7458287d5174e2c2a5aacb630a1a2c244478b0f112a2bdc51289e516aa23145ba85650c2a0ecc4544b5596c61434584888f161e225457b882d104a2d543f085650fa62c1c3088b0b0b22233c46a8b8097bb14e44524bab908e0edc3094b558a1a2c244478b0f119e236456388d5161a2eac1f58a8506f2235c5858b63112a2bdc4168bdd0c2616445aa4bdd8a1a2c241f58a8506f2223c587889515ee209451289e5029e02243f18bd196ca2c1a5d5c50d1612225457b8a2513ca2eac1e183c505a6053c0444bab96c61434584889515ee211c4568b910c252d8e2868b09111e2c3c44a8af7144a27944d086270c5201b41f68bab16ea2f445b188ce97a32edc3008bb184e60f1a5bac42d085602225b1c50d16122b645ba888f161e211c46a8b0d153a0c6454288d9158e0d845b14bab96ea0c844f289a1063e007442388450a1a2c2444a8af715b2186c4478b0f106e209432b85150c320ef446988cf0ad2235424b849917a12dd62868b09112a2bdc3138a25134218a403683ed111e2c3c416882513ca2dd41e183c5054609cc302814f0c02022445388d511ae2c3458588d310921f842b48b53160e21bc5c085d90b9d2dd65d5850d1612225457b8627144a2684314806d07da223c58789e5084a10b42158ac701122a745db8bb1079218145ba4bdb8d3e21225ecc69910912f5e3e98b8f91ae232a5bac401112a2bdc3138a25134218a40368ad90c36223c587882d104a2e3c46587e10fa62c1c5ba8b0a97731db43574b75905a229c3cf82ad160a2dd45dc8b6116192dd61af836116e92ee65dc8211178229aa5e6c0e901ce2ed25e0c837104a1cf444188850bb217d41c885a7149e03145424bb9907220b41ab4bb5842a085c5b9cb7300112ec613b83bf174a18625d5c50d1612225457b8627144a2684314806d07da223c587882d104a279430185ff0c0e0f241e28273084a10b45638089153a15944658b8f9092235446b8b0d16162d4c5b749118172169a286cbab161e14344888bb1171e2ba25d8c75d0ebe0a041418a2513ca26845b48bad0112158428b85630bae00740578848975b10b432e88d2975724442868281050609ec51289e5134222445d68af70a3614642898ba5003a02240368151064218a45d54b8f8a1a24443ae8281144a27945c78425085a2b1c0448563176a232a5c7c50d12221d745c788cc97570f140cd8612971b054430949118a1a0a04141827b144a27944d08bb11222210c4238b69174a2bdc4488b0f17561d843b58b870f121e0c5828b0b171a0f14216842501122a745638bd7003a02ac4488b0f0ed62ba45da8b0515d2232c316856717822ee45828835104a26845e6873d0d6229ac10081e3069a2a125ebcae9108e210c41a8825091e2ed445488cb02ee18b45dc8bc1179a1ac40ea834d0e7a2a140f18a6a97ab038c1ac4bd384220d5a5e6c8830bb220dc41685f5149e2f2e07185b897831bfc38086f3160d2ee64168825161a2cd4386836d10e92e364d089e50a1a0a0c4888ba515ee210c5d58761144a2e1c4488b0f16d22ba45d883bf016a05044668bb911b22e325d5c9a113ca14341418911174a2bdc4488b0f16d22ba45d88751171e229a488c50d050209ec51289e5134224445d58b0f11222bdc0a78151029202245cd8b8700da1d84313856b0c212eae286891107822ec45e5850d12220f045d5875b10912eae2868a25134205b41df8b8717822c2c5d88281105a20944f287610d362e6c45388d3160e052c46a80890cb62e02488c9110a1a2ec45d5861915ee22445878bcd17a622744654bd39222)) (q (ReplayFast.packedGroup 6 0xe1c43b4d879b0e362642e8a0c9b0f212c04c809510de1bfc1318d8586be21ca6c1c84b0e2221ba6c0c40306b135fe18d831d003935f638f88e1110934de04d80990ed61db469b4d7b937625d404580bd01862e626bcc71f18012db644b8b6c9aef23544524d75913e0f0a6b9c84b1ae31a0c3b6870d0d5d23be4b788ee9adf026c04a87291adb130c27a4d6b834a1132482c90500e935a631686769acf12b42dd4d6581c616ea6b1c0e306b5355e04d8099012a01ec03c89bd0bde1cf412e8d5709e91d2e18483588a531d2c3a385290a09358644787b51abf103c5c54d5d834210342254d5b818a311a6acc3cf0891355e114801b0999355642c88749803026c04c88d71801354e2c18d518c3a168a6a7c7290de5240e48180589a9b0d9c4ad4d4b86ce28326a4c81b1469351e1af8c509a8b17642f785f5143a350e5008d418b0234fe06285a69a7b0de44394d3b870a21ca69cc40107852e861bf887291db23b45d04d37904228d269ac70d146934ce062832c988b16446224d319092124c6908603114934be20488bc9a5b03140f1837b065d252e4b5894a9a57121c29a84aa9a5302bc07b4c2387f2308a693c53f0a761b3a692c7d104421bd2691c7f109862cf2690cbdd0a39347e46588cf08522d8a670c4cb19c1347600d84c90de61be43e882229a3715042554d198fa2207a68bcaeb0e022bb2687cd0b0f3a1e7c6874d1593522694689c6930da53446685879b0f32343e5df806d1a1b0fe44544d0b914a229c1fb8bbe9a13164430c86110bae02b431481529a0f062c0cb8472977f18a45df4d058aca156440f4d03884e1f544684d018fa633fe2bc881e99fb0fd41a44cfb89821bca67cc38310ed33de4268c5097231f445c84cf58e421bd2679c403089133c644888ba98df05cc2a28c6e99df0bec2374ced894a1b4a675c84f06f23142674c89118cd339e0f68ce58436097a671c893117533863e786f299bf213c4ad4cdd8dfe21c266dc7a3116d33662ec887699af21744384cd5895a1bf2669c20906ad329620a8c5a98a70aac0364c4d8bb221ca618c71110e1307e20788b898331c4c43846b99366314c35c835f104a329460f46b998a626cc618897b189a20e4412802500461ae46638c1899830e4c4424c4d98a620e44128025004630644d98cc110f63132660ccc1183f26cc6298837104a009c01188890bb2307a664c69b0de533064d98c5310722094618897b004a008c1c98c1898a726cc6298cc106be30c44bd8cc38bea221a660cc53136633246608cc299a3227c3684cc386be30c44bd88890be6267c4cb88d511c626dc4c78cc318b5332e2f98888999326cc629835f194a30c44bd88890d7317642f986b9132d32ae207835699031f1c5ae4c539366314c4c18cab190133163988888990332044d94ca58dfe1cc43928ca49903314c4c18025004630e44c34c6790c63312629cc3112f60e4c6658c671992314c4c9898f10a2268c44287330e561c644bf89af1902269a667c40f18b5319e665882318ce267c46a88e3136e263c31c8cc3117533361c9888898a7314c4c94ccb99961ae46334ccb986225ec1c985d9111231366318725189a25fc4d38211130d33262ec8cc78726221a662c40f1175320601280210e123202661c40f130d319e4cb8987186225ec1c985f31112036c6338c4c9983264c4288731134532fe0fd872f0da132f620488ba99771e6c65cc3fb114d30d61fe83fb186932de34a8848996b0dfc62e4c319862261a659c85710dd31960fd872f0d2a1e04368454f90ae21ca2a6c54d0a9d30b61c48c2c986b1e64036495792d6255a618cc35136631946184cb18e0e21da618c37310ba30c44394caf86320f7c1a34cad86e6256e42e88729233256c47bc07511ee246261acc3501c6261a655c855132532a64228762994f100445d4ca382a2186261ac997194630d2652c9a71826268a651c5ef06be222439e897f06de261a61acc65186a267c4c98ca3131e314e01380230b4a0094011861b11520f341fa8c52986b30d4471898e992f217c64b4ca3804600840d2810a986b31940118021186a042a650c3eb1159327e0a883ca993b1e540364c9b8e1621c264cc3f51151325e3df88b6992b1eac45b4c9385ce112a648c639117d323e1fa83469827009c0128c12991b1e644104c8b8f3231ba644c7ab190f1a0436e4c858d021b8235ccc4b13251ace35988270d71320e39e888499030b9c11d4c7f8cb631f63f088ca98f7130c3794c7985aa022263bc71f110531d625686dc97df21545f7454f8a9e22da626c02500423132639c38d110d31c631688b698df1e6c0364c6d8f5622e2626c6ff0e7a3132635c737110531a6188835698cf08245fc8c66924b25ac4924c67934e1cf4108897e98cb267c2f4899298c71cf460d4c61833610da2d6c8bb0aae22e22d2c5a5105216b262fc65b01113176427887298b718e443088ba98b3146c30b4c57879a0ca262ac3eb0789314e194898298a3216c4394c4f8c8622ea626c23912fd312e0138023188d312639a86d0988f16042d44c458ca2146430c4c438f3e01b2620c727072e221261fc7cd119930f61c68884987717bc4414c3986120cba61bc633117530d60d2899e986718b42e84c31909a264a617c6550bad30b617d847698570094011832898530e5c613c2fb04c1) (ReplayFast.packedGroup 6 0x17d45008e09834a19da703c09b012a380c702c491091613d2701c09b012a01ec4de805f12f2133425584f49c03235437f87010e0a221451a8a051bc60e6c1c88c39140203145044df1942a286450e8a250bb636446284b55937a25e434e8b549bdf207c41087cd0f2628b43818a289a87286450e8df1147217744268d430c3637bc5008d6f18a137be2ee884d012e02546f74df180f601dc6f888d50ccd37c66f888869bff2f2c5064dfd83c60cba5e5c869179537ee25684f29be3350c50c8a1d0b0218b430d8a250bb637c45048d999b320e4c5068bcb140137c650c85db012e025442a8df11bf321546f9c5db1a81350e50e8a190c5a186c03d8077144a199c2ed8df3147223546fc8a091bf621546a14df3943a176c06d8df29bf7282406d8a1d012e025403b89bd141a03f44348309002e029405680af02620d7c1cd8399140a285403c805d06b60d641088401081e100c5168a3d142223341e587d7050d37e604b809500ee26f46fd8df9147203ec1c981309bf3036c6fc8a1c9bf701dc4de80a501f937e62ee8df38b0237ca6fbc05f00b617f43154df5947237ce42d85b89be328046f7cde9025137b605c80c5069228226f2c5df1bc937ae03b805b016a05526f4c0b91b29379e02d89790156035a6f2c8551a8134c6452807b00f201746f28285039e074469887609bcb01ec02f87650ec617fc24a851c9bc7026c04c87c70f0620726f0c2e70ff5372e5188dd1088a1a0c6e98a351b961ac26efc3cd065537462228a310d0637426ebc737146934de2c085a2987311145188683187234dc6e8c7371ba134de6eb88d51872111451886831a6d37763d186dc98731bfc6eb84451bba28d446d8c01110a28b41af8705140a0e445068c39141137762ec8a190dfe375c353805f00ba1fc43d088d5114a376e30d8d949baf28945188a3d111e218431c8dd7146a37663d388b69baf28f44308a250c7228c4447809b0132238466d881e9bab16640a94dd38d06373a6e8ca351b9f1db43584d379a6e1ac26e5c8e11a6d35a66b48a010bea35a45008dcb0be228726e5cdcb1471373623a842514222db45064dcb9ad2280450c858110a202e409286a70bb2026c04c8095137a01744bc8dcb0dfe1c443818d97140a28b413081c1040a033400e84bd09ea12642d44dcb90b637263538b329b8f0f344564dbf872222126cac5810b4d35be1b98a0c9ad3365407f86a70bb235a46b78a391b7e236446b8a15146a0e146e2c70d10ed36fe35380ff1b2a35a402f805d00b625e445387a101b2034c00b801901560c746df88489b870c446e0c581108136fe3528721180135be02f805d00b625e446a88a70f4203640698017003202ac18e88491af21a926b4cd951ad235bc6d088a89b7b026c04a8db89b43017c02d862a9adf03fc03d807700be016c4bc80d3003202ac053851f0c32199c6b78da09b77186c2d34db98dfe13d26dbc8510b06169a6d7c61d0b4d35a651e8d950d4e176402f805d00b635a46db87a10c5622b26b4cd9501fe1a9c2ec807b00be017402d8979144a35bc51c88e111c61e8450a88ad034a186c06980190156029c28f8d690c3135be425886b1b5e03fc2228a310d061ac435b87110e0612645028a2d1ade17da6d7cd950bb228c43b5876d146a366c51e8daf1b6f23844728a39142a212c42b8d3a9b6b147c30c4db3881230da6d7cd950ed6229a6cdc8d7114d36562ec8d95147236bc1a283411b2e366a6d8c8d7114936be6ca8a39079a02e42228a0906fe0ca26cdc84b07ea28541c28d8910e9365e04c80950dfe1c441318a049b2b365407f86a71462026c04c805b12f2365c3b5876d146a2384410871f01b2034c19d8017003202ac35288489b2f289407f8d9b1b4a365a6d6c40918b536964288a189b3728c402d8979112e28441f580d89b2f03fc5188d97088a28c43418d9b0dfe1ac26cdc05b12f2366a6cfc7b50db9366e06c83411109365e47088d5146a28f43d3886117df18e445b444594621a0c0ea8d831472365c6cf8a1517de366c50281e31412111418c834b017217bc50e85f51b4a2802222c68303aa366c50281e3141211146d5c5f51401111650a8a051422111405c85ef143a36961c08da71b47038c506444583aa025c04a834b069e0c1c1e68a0d06d2100c1ac835701b608b409384451b4a28025f7cd9f142a365c6c18a3914620d7c5f78a09072628345008da31422100c188835901c636526d1cd83147228c46cb8d9f142a2fbc5048393140228341af81d50632368c50e80e31b4e02e46d4c3eb0699369e2ec81071b4b06945124da39b0636862f78a3897df220443f835f03aa1a0c04c809503c628141cd825d141a2804104830906b60d5c0718401081e287451e8a19119e194c5f78a209b3f360c51c8d9f072e0e3450281e31411367e51881d50d06360c51c8d971b3628140f18a09195e284444b8d9f110a23745128a3d1b42239c51a4da18f4e22dc31c8d949b3f28c40ea86831b0628e46cb8d9b140a078c5048099012e21ec5ff4d9d86220d626cdc099012a096413182090dfe1ce43938a35175228b26cbcd831b2e28e26ccc8691419365e50688691b2b17bc50e4d93909621646c94d838bb2360a6c9c70310dd36461b68a0c9b1f100420a8d8d88e60f945084d878f6a1b7a6c1c1d51b0e28146c48d829b17))) (q (q (ReplayFast.packedGroup 6 0x1d344244ed991ba221a76bc8e718e53b5672d83cb10923b463af861897ff026404b8bfe9c33289450c85e7109a28747688a3d1c3228d404c8097141a153c5ffc35f06da0d9c50a8a0911ca2ffa769c6e50dda389a768ce19146a03ec46b8def184a289450c8a2d10b238ba761c019015a36d2711c69b18f53866506885d144a286471185d91c323b0a767c88f11713b364228979137a3b2c45c8893111e28445188b9b02a2186472fc75f07953866426886f1c321c3472f4ecb8f561e9c516869b14613b0e6d085911d86212407d8da10b22175c7118077137a17c46944deb81f637aa764c1fb04b13b0e2618ec29d8f01dc02d8ec58166054a761ca0d10ba289450c8e1914593b063d286dc9d7f216470c4ebd8032132407b85d69d771f5c4654eb992f226f46bf88489d670e542364e239c4628947598a189d6f01dc4de80f71a5202b41e24eb58f4a28c2759cd891c5d309646b8c249d630c8c4244eaf813602643d187b5103a1e0c5184ead87d610ba755c703109621c2754c85f116d366604d809900f201ec7138d991041363e6c78a0c9d4f026c04c87a3103a38943c18a2d0f6a28c26c7c099012e363a752c72511053a8e380885f19113a863198cf09d3f1e8c45c4e9d8f562e2a711c09b012a1bfc3838e2309f13a6e2c4862f0bc216da74cc8911d113a5e18c88489d2b01e403d86950d261fa2749c71b0d9d3a4618e88489d1f1e4c04d809911c21cac4104e8d912222da745c8571d1318cc45b4e878d2607ec38e86d29d0b102445c4e8386d60d62740c099012e0e345ff4e7f802e006c2cd4d8394621db46c18e7d8d061ac273dc71d0d9d39e61ac8bcd06ad244e48980749cef10044604e758e2e1b3a739c7931b3537be04d80990dfe37ba738c5890b7139be3da88b69cdb105445d4e6b90961ac2734c40106b137ae6f588ce9ccf162431785b89ccb1d2c5044e5f9cbe28b272dc01902a236d26f5c8d511ae228407d807900ee017402d88d31cca0f0c1e28e5d02aa37ac00b8e5b1091397630281511cba2122732ca39144a0c64504884f141a0d9c731c85d143239862f388728783211c28d8b9f0782186272fc6931451397603d8079137a25e45aa8b9b0fd1396e3ad82869cb307543584e578bb2395639888829ca72f2c5004e51876a1d9a727c737103d39360f182389c9701ec03b86669c931fb43b04e4786320f12722c7a50d121b72721c73d140939063b58e129c7f0c241954e3d842208d271dc4011c6e1fea71cc4011c6f1e8c4664d3b8bda34ea71aca2d1c671c0c4384e299c222122709c85303c62fc26c8c49909e503ee02f805b01f63644329862a9b2303ec50c862d147a28947098a351c5236426c6cd8d142938b60f186b49b1b026404b88bf116e10044498d8c9c5338a471686ff1c5e1cdc51c4e318be6331a717c5e717c938b63c1809b0132389c3d1882111ca2854715c8bf081e28326c8ca3d1c5236445184e2990c628326c8ca3d111e22dc3d187b5145a38946c88a389c4f026c04c881f113a206a712c09b0132238438f881e9b2321342f3886f10e61bfc6c88a290e0628b42618e251419364604d80990f2620844728d911429384e02f805b0c56180407d8591144a186c7098a0c9bb3223c6ec4e1d911e22da709ca3d143218b470e8e27147228f44498a11111e28c441b882510c6286404b8095137a25e42f78e21145a1eac71485e91402384c2e684bb025e2ebc1cd8849140a1a545ef8a289c27026c04a8e129c53388451685ef013602547148e139c2613e2714c9bd12f2173425d8baf10922e6c48880b69c4f387441288630bce38647128e23898628b270ec8631c3a28b47118a39109a179c2618e258136025443788730dfe0dcc27c85f11401388e70e8a2d1c43026c04a8e1f89861c942f784f89c3b218c64a4e1b8bde222270cc84d0bce2dfa70bc5e91c113856062832e9c271bfc398873d145228143408ba69c0f0c244204dff90a237de0f1832a9beb0b9c2234df183c61aca6e6c681108136663c187ee9a871a6c3b0433b909a17ac69d40fb80f601dc33380771432287451285db1a8618b44de80fb1a8e28e42fb884d1b320c7407e8c51141a026404b809506be0db40938a150676236423b4d99947221342ed8a091a9631426a3c5f51432287451285db0b02351a07dca19143a28942ed85810c5a03ec426885510a228e45048a2911aa36646984d479bfe2802698c731110903ee6fb88490cfe01dc03d86610c02286450e8d430b0218b430d8099012e26f44bc8df111b237d451688651a621a5c34c8695003a28c407d85f71b9a04660928119016d03ee50e88651432160403b89bd00b625e46a38399071a03ec06c80b69a8f236404c80971b9934c646c8d430132025c5148e071a8e28e46e888811a61351e50c8a1d144a176c70388d91a86026404b886b0bee351c6f1873f072a34c623a8477119210944518d309a8f28a450e8097012a35a47088e131a8e049a709c077137a03f2708c01700321a926fac8491432287451285db0b022f1c3498b55145235a405b80db1c2237446fa4e119452236450c8a1d144a176c02f805d180228d43d088a707ea28247088a3910b61c346a588749c2330e444280c5073228026f8ca151be2384451c4dd18dfe3742708ce0d1449383e24c85a29c1b286450e85db1c17) (ReplayFast.packedGroup 6 0x1b3a5dec3cb078605ac5de4f1380ea243c47c4c9d8f2e3272714c0b51c513c461b38a969e1f05dc45688a910223c024a1c96b12853c36340885f0f561b7a785c70f1bc12df65be88b91e13102454a4f079e0e218c4348af49e0f2a644308aa89e0b2a4c4348aae90b7216c42e8a989e072c844308aec9e0301a403387a09dff1844157816b17ba01b277ec6930867130437c44318866020c2184efb94d62c2c5878ab305ce10242234ef985a60a1a77bc25304a213ea77ac06900d60ffa779c5db1a6d3aae42c8eaa9de30d2c1a3817501a53bbe4338eed8d122102775c02f0da53ab61fa8eac9dd31a2436f4ee786223b9620183569dc71ce46df4ee183de1b4276fc8510b453b761888edb90ce2f4a76ac8670db938ae46d8e0c98f300f463c4e278faa10ac4664e1d90ce2102706c5ef18d5382e39586d69bd70c2c1848a929b5721544298ada9b4f14f44524b7581122dd432e88ce9b4727e40444da1832e175a6ccc01900363ac26c6c589108135ee30986150926147a6abc6810d062c6a5b6c86916d9351e0f186b0921f25ac4874d458616210261ac4870a3d2cbe4d28c35150d16d62ee8be481f708bc51c8a29165e216c07d8a250b6a28b46a286ff0e1a28d46128e27147a1e8c3e286391c3a28c26a2c22f147228945978a1916ab216c717492380ea03ac48a8965124516d61178b2f0b5e28e459a8d9314510cde185832a845f28642da8a2910a22d5451a8337145a16d41178b2f1b42289407d861b14521c043408a1910ca01dc02d897900be351451e88d5119e351c6ab8deb0db9355e2558d2b0032122c2cb861910920ef40a94d458b02176c31c8bc51c1e37aa5e2c8650b6d16d61178b2f066e16bc04d8095137a01ec6a2422f965e286451285db0c36363446a822f142a3a0450488551a8236aa117ca250c362cbc50c85db1c16289459780fb066e2d546c688d50c3628646cc85810bb608bc2d1885110aa28a450487890d2a1cc445386d1067e2212117c0fb165e0cdc5168a2516aa28d46cc8d8d11aa01744bc8499045e1bfc3848701110a28145148d5703de0e443c48695178908be24c8a2501f62cbc19b8a2d14322d5451a8d8d11aa351c2fa8a01034a176c432809b012a368c25684b10b6a13d4398873d145228143408851093e0e046d386df021208341178d7b0ef21ac26d1c337145a2cbc50c8581144a176c4328da30b75363651e8d8d11c6285419b8a2d16aa28d43d58a25165e18e44328e2a9b1b0cdc5168b55146a28f43d58a25165e18e44328d8d147a289459786390c3616bc7064ed3904a22da6ccca35145a219403c807b14621fa43d28b95147a223c5f74b5594320cdc5168b2f1d1e238451488511b32378c5aa8e019c02372a6ccc8e1066e1cdc6cc4b5594621cdc5aa4ecd86122f52732c8db110537ee3b58ded85ce200a6f5c09b012a37ea6e8c7010d5d351e3d187ab119628f26a2c73109f613e425284cc866f0cdc07d8d4511aa3aea6a2c3371b421a6c6a2884712f226f45d286030c0a351c5088a25165e28f44498ca51419351e141876711460f226a2cda11ba2289439283370d362cbc2d780fb0c3621246a2851b0c323b1c1e083bd113a37ac6a388829a8b28a450c885112f2017c2558d7f1412026c04a8d4509f535fe4bc89bd1afd37466e88725066e1a6c6d08979137a286442a878914121b3c36881f5094a2e9475c4dd1866e1c94512869b165e186c3c48a190d9e35a62c085db1c1d0cde3928a31066e2d52600c6391bb12d565978a25110623544708a3d1d6e28d219bcb2f1b4203ec04d809512f2017c19b8843108a2d5434e8693145235a46008a190956214461c8dd11cca3b4c27a4dd19432025c04a88a110fe049c6f68a009803374450c4337965e16bc5128a191ba20cdc6008d47947a18e46a34337965e28945188a35066e235451e8eb78c721e9c4478861116d0cde5978da11432374402d8979137a22147328a291d6e21545048393066e1b4c36884a511463ae4423859901a60d3275bcb2f1b4228646e88e65145222144bc89bd1d6e3b343698337866e07d45d288489d9b2cbc50c85810bb2186c7074eb78c3628646a28a089ccb221451a88511872399450480c51b5539961c88a050e1e372a6e8c719145221446e84e5d8f4a1d1270cc1a508912d5603d805f16aa1a6c7614b2f943a386451c85ef165d2fd64498b7c965f386451c8da1143a164407d807900ee25e44de807b00be17442e78b2f11aa233c46588871db610bc5fa8849077a3b545d74bf580f2386451c8b2f11aa368450e80fb119e16442e8888700ee017c03d89bd11963b6c21785cf11061ba442287371cba1fa43ac8618965f28f407d8da1143a386451c85910b9e174450c8097012a01e403b805d00b625e44de805f141a218c5fa8a15086e103c73288a111c228d475b8b2f1d9a2122597c0af1a5204c406b831906362cbc00e8ed5891a186275bca3d141a218c06d835f06b228341848311141228441c98eb69ccb283407d8da1143a164470c8a39143217445fa8a15081e221c1af8a0d10c6036c03b89bd1daa03dc1c98e649dab218c06d807b00be02bc0568ed51b3a28425faca0d00ee26f403d805f11c63a044438a0907320e5c42a8a0101ee34a450280c51d86212434a8a2903c62fd276dc399089e03dc69488a71d86)) (q (ReplayFast.packedGroup 6 0xf0c6208ae30e1a2b6c3498ca9050e08740f786f71a2613042548089028201b27cacae111562b745a3870115c62b6c7b7c3971e493ce626d88ab0dfe2a5c4ec8a19132a11bc1cb839507122b8c53f885d109e3ce47a78f489e7311bc1af84730dfe2b745a3870310322b6c7cc8ad889b726544ec88ab0dfe3ce47a784db08ca0bd41778a191ede3e5279cc4db05f622ac5a38f389f1b1d5c30b4f178d9e1b4425281ef175e3c5c00e4f1b86be0d9c78d44db87ca238c5718f9f1f1a2b6454b885d11561bfc4ec8a19132a136c1ca8389149229fc7cdc5ed1969136e7a783c3078a11b47cd84db02ce087c10e881b0f0a3e127c6cf9f11c62b8c45586ff152e2b843868adb0d263e341ca838914923e7453f4f958dea087c7ca4f979f2e2b627c6c8e315c622ac570870d15b63e347cf4fa183f21b427c6c99513b222ac37f8f4f078628647c68f431f36011c10f821d04c607e41434f9f91c62b8c45588e5168d3e6650c8995193a06b47cc4ca98d263d3c5de828305ea0bbc7bf83c519521bdc3c5824500da059c2384f9d8dea1bcc10484c31eb22b527a7c8451e9d3e6e13080471e86211437a44db85f615e423684db108a0f147a18189008e022410f826089b73e5410f86f709b609827ccca491f2f17b44394ca98d3632a41418f7f0dee08f43684f958dea1bcc7ae8f7f898212f47bf4f9389521b5a7c8c78b0ec214d43674f8d8d3622ac37f89d9143226547c68ae30e1a2b6c3c488ad19521d84367853704f612940368baf1f1f05b41e24f8d91561bfc4ec8a19132a0e5c23686f50de6087c26084bd01122ebc0c483c49f1706541e24c6f914e31bc45447858f0a1e1c0364f898ed61fea7c3c27b0785243e48780749f0b0a8c14342c3858a0b0c1ab4f83883a3e0631f88ba9eff02245d78f790789242e02c895912153df63218f7b8b1216da7bcc14b00393d66184886901c63d627bbcbaf003a0f1405a88489eeb18cc6ec4f738e6622227b8c2ef05ea091437c88451edf1a6c34f8f5a91572a5c455835f072e2b8c1ca8a4907123dbc53f48ef91de00227a4cf4908e53dbe427885d15b217b443a4ca999520f0a7b6c2b7056a0d5a7b5c281078524fe4a9896f127d3d7e3b58f3387ca229a455ca97115621a47998a491ebe2b8c78e85e506e621d27afcf5f19053cce7af8a97115621a42d78f671e653da63b68ade9ecf1cf4445c5f511153d96053816901ad3d8e0e182049ec3011c0934f5f952e22ac43485af11c63cca7aec1cb03920f0a7adc28707853d661b2835a9eaf011c2fa812e9eab07541954f5381c629227a8cdd915bd3d3e5d784bd0de53ce64718ae29e672b8c78e8f2a98bf1e8c46948ab952e2b544558add0e52317c78c8e1b14fe2b8c1b38f1d19ad317e4ca89d915aa22ac56e84c30e523cec54b8c5f1e5e2b8c78e885d1e9e2b5462f8f2f15c628644ec88ab15ba1ca454b885d1e3a130c4ca8f3305de3ce27a6c7a30f4e3d32799c46f08ea3ccc1f1818b035d317e4ca89d915aa22ac56e84c30e523cec54b8c5f1c362b8c78e885d1e9f2e242e94f4d99922b7a79dc84316ce2da262fcc5f05de2b544558add0e52130c54b8f4d15c63c7442e8f399e76276450c89950be2011c07984f909ee022429d855d0956164c2e74c5f95aa22ac56e8729152e276450c899518be2b944318f331492386c79c4f4d8e52386a799c729098617c4023826304c213e40e0821f16d2174c2e780f30aba022262fcad511562b7454b89d91432265446e8ae31e3a217479d8729098617c4023826304c2070410f8b6918be230c2e748ab95aa2a5c4338f3311553d2e43382150d1a1b7a7a4cf2d07893cbe39e85ef111522ae4558a49152e219c7978f3995c63c7479c4c5f975a317c4694f4785060f0a7a1c3c51e5a11b25bac4bb0ba522ae56d8b7515aa17c4023812f035622ac2f88047025e2a5c43386d913b211ac2338f3f15c63c747a1873b04c2098c0e08229059e21c41b38a7f1e8b0c641e14f43932a17c4023812d025e05bc2338f3f15c606ac54b886713b228645708b6106ce29fc18c8b83019a0f0c0aa8caf03860a7c5df801d00da22b425d84a30a7e13ca79fc73d11112dd654b886715aa2dd4799c7351e3229fc70d8ae31e3a3cca787c4a50d9d22ae02385f113b228644ca83e508de11c417782f5035a022403684bf0aee13cc2518d1b0a8622aa5baca971e5e2b8c78e88671e762b6c7978ae31e3a1a0456a89d9132a17c402380f116ea2b8417d873b04c609840ea81c1003a12ec27b84990d692dd656d8b7515ca2b547978ae301e217c478e8a9713b226545cd8f3f1e1e211c5d78f418976173a787c3e501e2011c2f880f315b62a5c43389d9132a0f0c1e28c8916d2164414181c90386055412f8f0f035a04c2644c5f119113cfe3d5886718e12e6e43389d9132a223c4488adf15ae2e6c2c8884906323cd25bacad5152e3cbc571886713b2286446c88cd119e196c5ba82cd0faa11bc57083df14fe3cf61b38b609e77292479cc37310e13cde32988d29e6b29fc799c36710e13cc62c888489e5f3c8c56a4c898f5622dc31685cf095a3222796c18902ce06ba795cb3510dd3ca66578a7e9e4f1ce44424f258e662212791c73d1c353c8639e888a9e3f162456b4f1d9096213c56d8f1b94fe3c660fd8cae9e2f05141e24f158952) (q (ReplayFast.packedGroup 6 0x25ce1638f34809300a40244021811a0082022c08d008900860188020808b00c4022408992e6022200ac0150111004e009808880230044044401d93ea00724e8c9dd003927364ec801c9393275400e49c5939a00724e0c9e5003926f64fc801c92df27f400e496d93e200724b5c9c9003925a64e0801c92cb27b400e495993d200724a7c9c5003925364e8801c9277278400e4933937a007203fc07f003901f603e801c807f00fc00e403d807a007201cc03900390206040801c807700ec00e405992760162004c93b0011240649d890080eb256403a493192b2253a47fc95911fd24264b2890891eb259447a48f392d223ca496c969125924864b4892091fb25a447e489b92de226a48ec96f1299245e4b78932922b25ac498490d92d6247244dc96d113501d648b80749213245403a4059921a0162483c90700b123d64848058801323d400448f391e600225f3c6a317cd39e64338e789ee3219c3714d1d802a3472605c86518152f360198bcc976b00d45da4c6f812e31ba714c0b31c513b0e2cc8ec29b07212c6c14ebd802a3af272dc5991cb5347e01f8d1e9a23239468841e9804a07a27b3c8631f053d9634a8f90965f1e4c5974d2f912634ba652c89319493d8e42b88709ebf0e6c7b34f0d8e023c327abc39b1ead315618c8c549bdf1c147094d2591ae37ba681c8df1a0533ae34f8d2497d317846754be1807e2fa2076c03301d9069e04781a683cf00940f340eb806603aa10cc035043112d601b84b4896f00dc25b44a1804e1282021c69f17c1008601080428aeb024c2ba404580420112064c02301913d3e3988e1a9e9b0a7c7b14f4391c63cca79dc38d195d3cd604c8f349e330e2478c4e8191c63a026f1c8d71bc5346e0178d1a9a5300ec69444cd807e13322bec09b0af9035601580d481a700ac06940d78056035a17fc09905fd0bf604c82fc86070264181430581320c120d9c0970365012601c8048836b025c0da41af812e06ba5b1c03f16c503de01d80f681f300ec07c4227807a089a111c03d044503f601d80fc81b300ac06c430181320c02103c02d040d06c604b81b0844b00f41124229807a08a2255c02f095508160168204840300b41004203805a080a0ffc02d03fd3cb604b8f2c9e7300ac7b24c358a6a30d2695c02f1a5524ae1ae8359041220fc6b386fa91d707b40fb828683d31a04345868d001207a4475896b12553cd614e830099ff06941bb84489723011c0974b698a3218425abc70d10dd136e43184011171091612289d914321084211808909b62da45ab82fb17221c8c67f4b5796ae2b625d2c4cb0df92d5e5708b69048a2a5c2128ae510c6276450c8421084602245ab840113b228644ca88b91d9e224456f8ad70d361f645d24f2983ee01b25abc86313b228644ca87a30f4e2b7c34d8ba515ae22445ab4ba58a321d843b48be7170e0efc5d286290c2d3c9e64588a696d32da456c4f1d872e3c9a5b4c245152e1094572886316d20d7c1cb839507123d0c5714f1b8f06229a5b4cb6905f6136c50c89951e2f0f9463784769dfb06b423b4b57880227644ca8c5b11762b543198b569df315ac2ae881e995320642af882096d32da456c4b9b909e2d925b4cb9b15c62d1c5b4835f072a2924644c5ed10ed2da656e8ae117362b8c5a384db1e3a2da456d86811ebe1ac45b281d51e223ca25b4cf1d048a10945728a971e362da25cdc4db072e320a26dc8e515b22b8412284db152e109457289d914321084211808908022e6a5d7c5190d361f643b04b9d979629225cdc86309821ca47a688bf1d9e18e456f8ad50d361f6463d44db848a116454b842515ca238c5718f1d09b62b6c78d88e516d3218c5a3887089b7239426d4b5795ae146462283bf02a22e7226dc4db15c122ae2eb8ad489b72b74122842515ca238c571870308b23c7454b88631e6a2b744718ae30e06091422c8f1d08aa2a5c2128ae510c627644ca8319195e0d240f68b651b260dcc59a8a4916d203345cd8c88848b0f946548f1709b622ac37f89d9143226546208ae31e9e2d5c17d82ef048a0934570870d15b63ce434986f91dfa12f43f58baf078a3be41e14f3985de1f8404488cf1ee206547bf831f07892d5e26d8f17195211cc45586ff18822a5c7a7835f071229fc5ab8f3915c12d5e571884f13b228644ca8b911a0e063c5ab84c31e76175a79ccca9143222ac37f8f1718822b8c26d89d9132a1c3479c8ada9e9f3c5c654847108de22ac6208ae305f62b843868adb1432265445388a91a1e1e740b9862a99530f944728ca89df31d443ec82830dae02242528f7896af2b8c42e8b569953238c57188ab15c21c3456d8f170d26136c37f89d9143226547a78ef905de236465487890fd61a4c7ca8efd1a2608742528f769f2b1a4c0f7823d1efe1be27a7cad9152e238c57188ab15c21c3456d8f1b10ba0e541c48f43949229fc2f68c5c9df31a4c2368ca90f121e743cf806d035a059c7a183c7063e3be27a4c04702613c5e1f28f9f152e2b7443388ab1e2e2b8c5a3870305f62b6c2378f1b072a0e245248a7f109e3e5a79cc46f072a3d24422846f072a11cc7968f49078e0c7c1698ca90ea23e1278bc39708de0bec7ca4ca98d9e1b4478b84a903f201b237bc643116d136e1f284db11561bfc4ec8a19132a3ce417d82ef05ea2b847ca8f4f078a) (ReplayFast.packedGroup 6 0x2a0235cd02f0d7229748048a8e8d731ae481cca692057400458046b98616160442086b92056232a35cd0010d7140be5358b0d20022a12064c401019240bc56d8b050bb62baa817c5d92042299456c8ad514fe178c524888707323c5c56050218bb240845338ae90bd2221c4418a4b07321c9454c8ac313f22bb2810c5d90bb629ac542830b110e220c1af8725153a2f4c58340c981922b6c5828a8715d6408457c4009894200244a050218b020c2c2db88410c3a19cc4f389a31a8b12042a585a70b460304295902e8193032456b8ad514fe16241858b951082250e340868315ba1f5c56f40c9880203245338ae715022ba42c1830b123718742d380c5149617d4443888306be1c9454c8bd315d9032620085810192266c4ef8a1f14d22a0c0f1830b02032e5408086b70b4612746a28a9a82031a043418afb0fae2bf2064d02120722e543d1861d0b0216dc2dc86730cee152c4e389830b4e168c04f810102ba127452080c90bea246c441894311da29e437f8f4b096d40e643586b8a0571a043418a6f0fae29c2810c581150a2e5418590071081404e54e8d4586c60d5c1058d448d6f186c45288a90ed60f3435b85a10661401e340868320252d567fc90212066401c45d8b54a0433fe455f8ffd1175401e7fc9033200e22ec5725007a0663fe480388bb15e9401e819900711762c0a803d00711762c62803d0070bb629ac8158a84a00f401c45d8a90a00f21ac45d86b9161d255680388cf1ff2408455f8ab5155e2ab455985db10c22ac42c18ffd0c3a283c4e785b70b7219cc33b88bb116e152c0bf82c511ee25244aa85a32072127c3d58574a0732ab45588583156618742d1849d096d40867839020a06f2b944308ad4a04340cc7fc9021152240d67368a78a067224c44c8b02a0433fe4810902515c940c645288a907f22e1a812ce6d152d40867fc9021204a2c62817c4a1127a250c476868d096d40b64908912a04b39b454f50219ff240848128a771cda297a812d0250bb240ac5748f170bd22b0c8148a4aa05717642ef85db149e3c5c56390298732221a812cff910d6409435c8b0f204f39b454e501b97ba125c2a1854111493516185832f066e031c06083cd07aa23cc45489070c36406a35cc5830c3a16dc2dc86730d72152c6a286870d0a1a0401b8d950182409a6a2c5831a8923d647a8928a04f12dc0048948a04b2bd4811ce6d153140867fc8b03203f39b454d501d8c46406e24f85a2a00f233c8035019950a405e541862f1501405656c8ad70c5e2b52809cb070fae2c22803cff916aa3ff47ee8b5510ae3fe459a8d85200d403e4df89ff149e40445264b55965a2c3c57a8fe516aa2b92803cb351ffa401c5718b0d14ea27dc51b8b1716022af45798a8f1e2e2b444308f170c3a078c45d8419082e403c1bd90118b06187433986770a9a242449481a702ba169a807c677033e11c4805c3cd066d401e7fe90070a9e402c5358a6d14ca29a4806c61d1302281442b88b70f4621bc37f870d14e619cc33b856f033e205c23883f91915402e42b837d14fe2a1454390098e2238ba803c54f200b40141c1837914b94016531837d14f9400e801837106fa29e2801ca5d06ce297a800c37d10e53ffe7fe8fbc9e2f0f3c78b4ffd912622445584ffb91263ef27fccff91ff62bdc3218ae89ff718cc31c8ae69ff32c3c57a862f16053ef67848fbc9fef09d43b24ff58cb6197400a4ff38aba159c27c4ff19f9e12442e94fef94c61c3c5674bbd85062ef27f6c5730ae224127f5cfeb14be0e1c5214feb86e60dc451f4fe990de215c42e8aa89fcf06540aa4fe596321c4453b4fe3831e06ba7f0c2d305ae074a7efc2210df93f765538abd1cda2cb23c2c2830f0a1d8a7edc7850ec13f6604385631faf1da44fe82849fab1c843794fd390b621ba7e8c5670ac6125a7e7c03f0076174a7e6ce6d14853f2e2b384cc9b0f1a2442f8d869f933ef47848e6d10be2a827e3c409082a2a52784c8bb1cda3c227e2ce6d1f872a947e0cdd915453efe0ca81529f7b2aac6338a929f771a0c3574eeb805a3baa736c8631cd93ee62b587ed1f6f020c3334fb5805a00ac1a54fb38d46198e18d88488cbf198c042865e9f63020403e86669f5f203440887609f2b20dc2dc45e58bca3e527d6c19901f93eae34e86f297032e045844fa98e1e1c4c58b4fa7863621240e383469f4b0d241a7831b04013e8e7d18a5f06d628fa7d1c38106d2290a7cfc00b001a0c8a7ccca4d01c62a6a2f2cf9915d217945274f9d853a1d8a7ccc5e10bda292a7cbc9bd0bc227327cacb0d15e6178c52c4f91950a2a042f08a8e9f0701a40a94f7f805a00ac1a74f79807e00f437e45b38b660d6a4f8c1c313e13dde3808a6e9e9b0d2c1a482ab04013cd639288889e2f0c2c75ec3751bed360e2018369088d347628d849693fb1d84151876893f3219c4f649f5834a0e0422649f1853e07fa4f6c31108060da45e949e98bc62f2a4f2c1e117e127864728f1693bb1a7468e49d98e1a360a4e8c5931d7900764d8801c939b26644e849c9932a27324e2c991139127064c489c4937b26844e0499d936a26f24b7c9b912dd25b64d6896c92d726144b5496992fa25a24b2c9a912c925664d28958929f26044a7494d931a253249dc99d127502264bc8088926725e44994039805200e24eac02d1e99))))) (q (q (q (ReplayFast.packedGroup 6 0x13ea842c76b0c5226445df8b8719161e7c5668acf15921a0c0f1907f8e1e1ac283cc5850d1e210282bca051302415c316863914ce164477f8bbf0c52189c1d2907f0f4622d483c8a63079e420c67f8a3ea10716442f985d10b9e03cc07881530c321584246851f1f9e2e1c840c6a304f21d8a83fcbf514bd415e45b905720f326045028d1114e61e9c83c507d8b0216e283dc3cf0342112283cc10114e1419e063832ca0b341644498ae4a0b303248339058a0ef063c2395075802a004401e50738d261c5c368505995ca416457150718eee15cc3fc505994ca0df482c8639204a2b52836c1e3066d419e0648ae51432265453290590c5a18e456a85911dfe189c5df907120ce2b6c3cf906ca0e30d7c1bd88870be62922836c9951432229c1e68c231582102422382e71c1a2b8277fc8a9114a3bfc309506783c6265450c83371e2e0f3456088a7115234443b5862915c22e1c3878e7d15bd41664ca8a1920b22b6c6878cbd158141664ca8a1903c63c5c5608d1115c21c3c6e98adf020340c43138629020140d65c388a696ab158c61a40c9a06603245aa8a90a04f179c801887296ab2a145418633206917ee2f78886819303245aa85fb161a408e5359059160a0df480cc87114d61bfc3858713160e408c585500d94d62104438867f0dfe1c2c3898b0720322c2a72bc7c50de517ee5aa8ad915ee29ac58780c9206640348139067160a41c452780c51cae160c2fd85a68c431e9c5fa45fb86160cb41eb86470c8a18842fd906ca0e317cc44188870e320e64583906f958e27e454e506d9446267c4f1830b065e0cb40ef83cd11e230345b88b09082e09ac1d6506794d6078c806830b065e3c5c0628ac72052293a806c35f06f6221c2f98a4e9a5b2c1c3d58b0a96ab03246968a7715ca2c0c5aa906916592d56572861d0b0629dc5aa8b19201a34fc52d500d8be6220c4438719073235045904b559a7e296c2f9888707322d52696c0c9206640348338d2ca0d7189431188f0a0cf40341be8e6120cd41a61be8e60a0cf4034831c37d204b21c437f87110e161c4c56d8add15c2408e3499019898631ec3c987d10df21b447e6c1c1044534b68198fcd0c6618fc31e8ad71336277c50f8b011a5a2be480c8b71121e4094526902320c634fa832c7ab17e9418e062837b0c4a188c48183d503be0ca2811c6330b0a161c81150258be6220c44387190e560e6457d8aff0f562df2811c9df133623bc0eb9024a033105c45c87a30f7a408c57e4d2d8c6634b48318d3f149a17cc44383992031418e319866d20c629342f9888706be0e645628fc71ab1418e0f1902586164092696c6330c5a0c2c2bf8d2d149a17cc44385d106be0e6406d8a9b1f8e0d62812c37b1c293f368198e6d1f9a2a6a807c0c51bf93f3681983a51fba40cc45d8409082e106481290611f9a17642f9900ea0c318742c18d3ea0bf16142c388eca05317cc8144fcd910e41741cc8fcca0bb39b454a505b95921c64565500d94ca29a4319905b14ea22dc3d1900d14da408c5388e6f1bb229bc53986930e2e31ea806c6331176102453184010bce3614806505b94d2299430e85831b66298c82d8887073228fc69fc5e91a7d416e2ec85f30b4e031451f505986fa30c23bdc77b00b2258a82bccbd14c541568018870a0a728ac4f58904a0a31cdc595504d9b062aa2825c37d10e140fe36986cf055a07fa4fac2e713e940e61088d869a832aa44fc8ad2819303246a08b3520722cb453b9001152140e67fc9033206a40cc7fc8d41166a40fc8249039209629ac586837d1791412e81983a51cda22dc3d1904b1bb22a5c30e8fdd209a1e4c40b904f8ade19ca826d00114e5412e5389001164940fe37f88b7207e1e8c737902310de2c9281fc6ff0e3621bc58f50238d2a1e243b0901f914a229c5ee90469a8340cc80f8af515ca2c0c548858106161cc48248b271dda2bd45728581161e18742ed8b21110a408c6a08a5aa0470d7c1cc8ad3079e168c8258336a03f3fe481990230e6241247fc9033203e1764752903f0bb62c247378b06a07f2b747378adea03f3fe4819903f203d412e24c81d51a2540fe8248ff9206640fc7378e6d1545412634a8789114a229c3678541208f05e4315503f9ff240cc81f8e6d154141162c085b6a0870b9c1ba8446a0830e64446503f8b1216dc2568cdb207b1a4c38c86f2a05f4014439502b8f261b3a810c77111e1032632f83a50191406678b8ac4a0271c7c442500782762e625aacf1715a52556049808f0cf5246e341884082032e1c61188a6819325542008b5501922acc5568a61156a29ec55785db0202400455e410195622e543d181011236225455c8c810fae2aec55b870f0dbe0844549491b972a04046f58aad17da2ac2080c6810d062adc3eb8ab88193032480a86b702022cd480c9039205e18bc579900114cd1ade5828aeb0c5e2be2080d01906161004810810114ce2b9c57485831235040618584010b021adc317899b13be287c53481e302011ade185840113c6267c5118a6b172a078c80386b70b46127480940c98192226444b8ad715ee29a45418ae715fa176c8158b9505b21f5c3ee8afb0d7210a45628a2193f22a6a35cca21002a0044009893a8193032459a86b9162e29b48008a868d732cd435c8a6514fe40ee8008ae28d731ae45798a672002) (ReplayFast.packedGroup 6 0xdec334866d018a3f74046810a9fbb0dec31e863f112642144d989f7204e22e48528ad111ca2ca43d98fdd16e1409e84289f713660dec31e90cb1fbb423c83543d58cd240ec33483d5200228da1eac6390c7a18fc7ee89b313ee2a9c20a836317ea42241e783d515a241ac4728b710f662ca27eec6692001249e1e783aa83af224c06483a503ae39b47ee8a5f20d22a5a0ebc1d714ea409c53241d7924e434c1bd863d0c7e0c2c2f480c5219a42144d989f7154e10545fa90a515a2239459487b303ae2dc2493c63920c6249c049808f146e179c33e49278c7218f431f862d20d226cc4fb8aa715e610541b18bf5211216441e783d707aa2b444728b290f561ecc58f890f1fda249c0d3867d0bb22dea86ac7890da9434e7cd8ae283af34fc0eb832ea1a32b8c560837d11ca2b84867c7131ec5418e571906315a94336049808f0cf9432e20c841716e143265048011002a004c4b550c782e604c2862c6810e0a1ad285ec013129d42ee009899ca05f1cb436850098f6a2c7a793c415152d0cc6063833083af075c85546498b0e03042d345558aaa16da2cec649192d153631e854c819303242ce8a9114fe224c5428a5d20122a3c8178f27217a42ec53e4f2791263c9c45d50838d062a2a793c8931412261431686391502164477f8629217a29f48418a41034a28244c2844b08920b9c1e68f271519430e54687ab1511430654587a71519420e50489850b223bfc5df86290c4e0e948418a79217f1e8c5fa50bd941226146888101151a2a2c3d388b8a1770da453c50b99152229c3cf8bbea16f1a4c368502f882a29e2804ca8514ba179c804902ea16b1c8463d502f941226145438d0f205d2fbe343868511dd16760648bef15b229ac18590b5158e0f3c1ba859d1e2e0cb458280c52146293a806c7b51611167653590b5158e0dd45e48b0f112629ac85a8ac7079e0c2c1ba8b0d20da2c1419688730b3a403285aca251342343c58281e31a22342c0808b0b0ed62c243878e7ca1672c2c3d38b08a163102485250ada0d634fc855c5850b0e23ba84ec6950da1426e4878b71122623cc481906b093542162f48cb4a0b307241424c3386b222ec06d8c329d4f036c2dc4befa0b203245f78893112e2c9c53b8ea7165a26e451e810115a6421484e508d91fa08340108238a10b30343c486950e62229436882ab177d3a9e449906914ed2fbe5f78a7720d22cb4842837506f63a9c569508594ee0c2c842909b14b6031484690a795a642961e78cfea13729dc8348b2d21362b4c84e90a38bea395284ecf171631426e07f8ea6a12f160457a508594ee0c2c8428a5b018a423456983cf0659423651e89b91a1e37f458c508594ee41a459680ff1d4e40b6569840315513a9e53b8a3d1372343c84a8d0b16321dac5c381e3211a39f45934bef97de3a9c8168a75210a4012849c63920f9421650289811a1e29b42f38d1114e61c34599502d9d4e2fbc1b1837d154d402e2f884c30ba53a9e5f7900b1d4e39848165057811a024411d502da05a1054553502da0ae22ec45c8c5b0c7a18fc51b89f706160cbc06080c5205a2a9a82bc1e31cc226d451c8d0f162d402e5f790572015126e2c2849b0b45415e5f790570c7e18f431c8409117242141e78cff1cc24226185832d018227dc51b902d86b20b0c81680eca10b42142f38aa6a10b21cc553505b8be2174282bc8bb0812402e7308ad08a9b15343394ea79cc229d25f7d0571d4e0d8c1ba837b152a2fbc31c8a0d2122422482d900b1a152fbe851905717de0dec1b1905b210a402c8525085914e22941fb909aa0b70d8c0f1908897df0dec1b18bef141a42240f1900b8ed6425484686b10d0626245c38aa297df229c45283f7045e2efc005800d001e25f48148bef13993a9e82b83a5212e416c842909d0c5a18e4849900b045e3a9c50e8a350b223b2c3098ec71091402e18583a52016429c4cc90291c2a25f2853d0951a2238545c38bbf0c4e1e8c85687a715de189c5df8b8721062952849c30b2125427684e90a39b1e22ea805d00b1151427685188bb080239b484e5085a12e0e94853905720b6421485150a98bde3a92842c337079a0f3c84288a8a147402c453505b83aa078c82d90a5114e22941fb822f177e00bc4d286d71c161c644d887ab1351416e0f183a51e1218b431c90a72146416a853c05b00ba08bc1ff88a8a147429c85187890f3e1e4c5df8eff0b222bc43d38aeea147429c57585911dfe18a464590a2a0b7078c0ea87a3074a229c4528ef50c520ffc15390a91592416c85586d1159e1a4c857c7ab159542a645a86390c5a229c15388a50c5208bc1e681e30f460c2c1d2832d018a42a48558df5215b018c52b908315e142ae3958818a153018c575908314a1416e564905b0e561eac56750a5a14e42945148ea70f1228d43d38a30a14f26943c48793135a1e9c4d850a5a12a343c68890a3970e428658a87a71625427e56687a7159d425e45b8639212e22e45fa840116fa363c1859093213b0c2c19b832f079a0314454909908de0aa484dc989177d42661cc8a42a12f415c0f188b917ea2df46c79088a12b18a46865093914e22941e683f7045e0cb45df80c521232664814897ca11f0f540ef8336a11b1c3c382908d1a2225f44d485f518ed423652b8b1d211717d47525089953e262468750878bde)) (q (ReplayFast.packedGroup 6 0x18bc4dc893b11aa2e54467914705b2320421683bd0112159430c4c8191aa233c8a48b9505b23204423842f066a02140c988a70fd21d3c30c5149884a3e7c19a91409903236c6405147908e003c032862d0c7226e446588cf0fae1f843f191469903211c007806516ba320446787d50fa6451e28f8089032618628a2c49f093a2e628a1c7310da545061c68f7ea25f176c7fdc581179537de6fb88e3227e22a26fbd12f13722664007800d00163fec6fb896a9ff7268431c886106323fec4c64df7a25e26e44cc89a1132a176c4c485810c7226445e5897d00c200ac014800f001a002c1b091411276450c8a28127025221fc45483cd1bed45164238fad01fa06443095143908e06c40c491330c2545064488ccea27b1f647eb512f91aa22a41e68999134226542ed858100c2003c006800b131244fc4c89141066a0c641d7896b119e0d847d691331bee2f2c4b44df790aa0c1c422802b0052003c006800b0252049c440839b1dd6253c6fb89a4866b44fc030800f001a002c7cf8335225e44f44b4514191aa22a489f8847001e0034005862d0c5e2e54467893b075e0b643098193085d44fe006800b07ea0f94191513d93123e7c7bf83f51322263420188d5110e0c1c007800d001644e489dc5ef139944e61b5913790d22f5289ac18d119d44be46a8887005600a4005912f0be63eb40939133831e06c2898c393198544be5ca88cf05b210bc0cb818d024d44b631c8ffaa2573dfc454822f177d2de63d28b789cfb079473e478b8f1a1e2c036512990ca16ea893c73709f5156e247855b0999449625884b316e5448e1fd83fd00d92fce45388a507f60ff45f94c53914e2294368817918a544862a188a4a23f10041e2511d8292185a873c5810bbe439a88dc485099944666f78b18a22f05b41e442bb878a0a841e541bd857606f413751159c8e0f241688f84a22707ec36851118e1e3eea87bc85321ed443e358910d907a0caa885c50d11322aca884c50d1565441e5128013002226f25cbc1dd172d395e34d8e56a20b0e2c657510391ba40a2880c19101ed0b061ac82c106b541b639a804709ed2ea63448ba89faf21147eb4c978026005401d46458c8a325a138c37d20d906ee0dd829104e143fe3868a6c996b17ac65a50fd8f5643d287dc2df088d43e61bb8d3292330abc1ff464d9232193282ec89320b943de0f18dd2a1eb024c048880098871e7462150f3a0ae078c51350f19bb22c92877cea3163d43b601b80330b750cc618583d7066137c624f87771be12ee63418bb8875b1a4c1d650eb912632f456750e986fa0dd456850e7818a16a23d9c7b31171437e2f38a7e97432e845488893150a03241d290df11c629f420490e50c5a18cc31c8a83117223845468a5d150216444718a7d05ce2a443d187a70f562a2c544869b211e212428c851b21c229042f984310ba202bc079896b2192073c0e582db0ec60aa418250e5a19a29f218bc3170755438e3bb8802a1c30e040d2844aa1bf2e845478a8514fe297406490df200a239454687131c5d437e5d08a8f150a398453f50dd842231a2346c68d041a1b7a800c69b0f121c6c8008762a1b74014438504d881238625d0c1d701922e844718ad3079e29dc4708b2b05ce41325d0c1d714ee2c3c5d08b2ca05f15cc29787f89df71a54817409f813e03b20ebc0c903ae36cc77d50d98bea331277dca6b074a238c4708ac7079e0dd477d50d78e621b42869c37b1a65162e2c585b69fdb024c7f650cf8e3222226d9c1d711260c2c0648db311c6298c20490cf0c6618e45348a670b22429451f85f314be0d8461950d1825a04bc0b781b0a19f238c8668a629b67075c6d980c8a19b102467150858d36410e3928c7a9b67238c47090431b6640ec56286331e11410e8219084896b251425a4f358bea3cd2240c481096d42168428f090c7240ec449830b148e2b0c2c885f31f8e2a541b18c329e13224c784508591260c2c5678a5708120dd462d8af10b2217cc6198aa4a0874214821508f8ec2422644e8610a10b224c7e388bb18b622e431687ab214a2b0c56590698b222dee2f78b7aa0c719fc4205043a1622b3a81dc409204f0f3c8214db391262bfc6d98acea04b156c2be50239f7e185a3fac7f50c2140663c086cea0231b544f88766a00327c43684fdd8c4a031c6ca4cd58ae619ca5d0c37d2002179c8128b3491eb1c5c34987930da1069e5928683162d05fe33b867302fe069c2b988f4966f036c1ac492984123352484c195016d1fd60ca86168833084458f42bf952a239455241d7912603240eb8a6b161a0df415f88bb08122b1c47290cf16150afe06482bf20463fe21d6c71b18f50afe3168a6b15b240042ec8b370b222a745fa82bf158e239458587ab16f62c1a15fca6b06fa3c5c80c8b0483af224c06481d7057e22ec20c841708120eb450189c314d229d453285e71742404215fc63314d22b5c8348b0083af224c06481d7057e22ec20483ad14ea299453185e70c4a23945398cb5112622dc50188bb082e10644e187b1121224a42f38409034e2f943fa867a8cd31e2445643ad912622ec20483ad21a10f567f6867a875b224c7369069154d0afe30d830b0c5a18e41ea8a6514ce16443098133138625fc501863d0c7e224c33488b9075a0eac14982bf20d62dc2334c41514bd0f5633483d52076) (q (ReplayFast.packedGroup 6 0x1f8c04445c7801e003400585c7003a0cd44ce8845005e00b45b089a50da61bfc4ca884d10e132063ab83c68b8f003c006800b066a26748c085c722de23944d08991190221cc775c00f001a002c19a899d06da2702640c00f001a002c19a899d0bce2722404c2810ec5171e007800d00160cd44ce8c810b8d040e0cf80db005600a42ec8103025225f22e3c8090b8e0d7c8c0800f001a002c19a899d108a21c48bc86ff1dd626944ca87030bba26a485a89cc9013171c1af800f001a002c19a899d101226e442b917722f138ce4498e849013171c1af9181001e00340058335133a2114017802d0f9a259442c88090daa38cc4d24809801e002c00687cd12ca0cd44ce88592302211440288091dd626943818875005e00a42ec84faa303003c006800b066a2674422802f005a212c4d287930da945fe3888874a2ef45dc4ca517d8f8a42d28bcc00f001a002c19a899d108a21cc43b884b0dfe3bac4d245c7801a003c00589c90b8e45be007800d00160cd44ce8c8190ba27022e3d1790b8e0034005800f190225ac19a899d22f645bc007800d00160cd45fb899ca2cb00a40169164a2df003c006800b066a26744228029005a1bfc77589a50e2245ba8bdc3671381171e007800d00160cd44ce8c8112d6213c017802913220de42e383cd114e1e4c4c489a510ba21cc43885d90bba1bfc38189cd09ee130c4d45159909e30c2699c19b032a0f1a2e3c00d0016003c640896b13220cd44ce8379109e0c1c2e38d3312d1171e006800b001e32044b5899122b226e48bc8335133a0de44278061005600a48bd917d139a171c0939135a26644d40d845c78b8e03cc81288caa2fb003c006800b066a31444ce517b80c200ac014818aa2f3003c006800b066a26748bbc5e713414566007800d00160cd44ce8379109e215c65a897d1382003c006800b066a267442b840f189a00ac01491789903003c006800b066a267401580291efe26241e68c8122b226441b6899522ee17642f5897d22f304c40cf8448a2ef003c006800b066a26748bac84d22e70db44ad516f9302459617d8262a2b30fd47bf50258faa1f4c0444c8193120c644c68f7f001e0034005840322c90cd66409025130a0c644c68989066a23848ac8401082a26e446688cf0faa1f4c32e8088a2b30cd48ac9025130a262418c898d1902003c006800b110a221c771871f0be6253c4b2896906de3b7219ad025130a45647bf800f001a002c19a916587ea271219ad025130a26248ac8f7f063210ec19a89b9131a003c006800b003a45bc4c0916522e31c9c8328964a2df40944c2898922b23dfc18c898d08060f341b48df4a2b332042f79158a2db1bcc8b5c6f90fa2088a8acd025130a262418c898d071a2644201800f001a002c1c8894f06be45648b589b10e3e3b744b2516b801e002c0069025130a0e4c4b489a1071a26440d28989063226342018391129e0d7c6495159910640944c28989063226341c689910806003c006800b0722253c1c9896911c24562619c863186545664d0800f001a002c00e914d85ce4382812cc8122b22384471902512fa17cc8a6916980c200ac0148131025a03cc0d851678d0a1a1c4765025a2b232044ca88e3132203141bb88e110aa0c1c812516580c600a4016825f04c60b241805025801e003400585ef204a1cc439e8dfd9bfa26928accc8122b230ea199c1e30665458e1e6832ca2c3084443386dea2bf17cc8aec39b110d456637f800b001a003c64085ef0e621cf43928737110e26944a78965003a078c8ac515b85ce08d28acc35f1902265442a85af060e0cbc06290911322262471ec2e71c79455e466865d0cb6109c0444dfd9bfa253a8aac2e71b05454e4348dcca2a303148a4c85506592de63448b78a28f16046fbc5df179537ce0f1870f221d32064cc884500c200bc0158029001e0034005802d134237dc30d8c81228e221c471889d1142265436a8f7f134a25ac4288df312fa062e098812d031606c28a3c9991342003c006800b132a451c2fa914912d1453e3c187609f3f003c006800b0dfe1c6438f8727134a007487b894e9903266464089b91f3e238443f914d90fa4096017802900ca13dc81284fa9f3f26844ca85db0b02451c007800d00163e7c4b48bcb1311452e1838840a29344bc4c44f9f908a003c006800b005a0e641cd89891322253c667888f12da17d44418f9f134a1e2486b4f9f801e003400587370e4a00744b287ab17bd32064cc89a10016451c6fb8061005600a464089891f5a3e7c4ca912f12fa0e6489991438bea04a27cfc9991f3e37dc0058c811f5a23544d0914713122684030802b005201944ca862b225e195c32c860112fa0224093842b036223341f282d3078d450639288849f3f37dc640806100ca3e7c32c862aa25708444a74f9f933237dc64088d5228623342b58661131a23541838063001e003400589891f3e0cd4898912b228225a41af8991080644da8a1c9991bee002c006800f1902235418380630802066c8a1866113123e7c19a9131225625a41af9136a287018403286570c55320646a884500c600bc032802d172a450c64087d70f9a0cd445387a10e321b4a640d14300c20194640862aa28723544678b9505b22114031802f00ca00b421683af0112229c3e987dd22861e828a3c847001e0034005862d0c72) (ReplayFast.packedGroup 6 0x2532229c62d11950f56393888881c31274479401f9342003c006800b003e26744c4885d1f35007e005800f001a114c4e685ef00ca26444c489a10016003c0068453139a26546268dfd19fe0f6c1ec88d51372238400e85e9034a141406d80e1003e19dc31686330ba2164449d401f92ee25c4007800d003e002c30e893b0b22174c2e885670c5a195404482b307a937f603280ff064a221c441873d07393136032899113120cd4030800f001a002c2008403081e25344dc88d5119a233c329865b0cba3f9c04482d3079514164d089950bd203140328991034a26241b0810688a72684007800d001627244c480e30bc601944c881a506c2031408340c9910e220c399839c80cb0324005800d001e0f9462689b511c622a47a1802d1e7625ac22989b9131244ec282896906ca2684184833500c2003c0068065001626543158855018a42444e68591110e220c42483970d7637f289dc9a1001a002c007916322750cce0628332a2c7458c2fa897ca2c7003c006800b22af2724848c639225d3bb64738737111931360648335005600b4626898507be0d326edc2230de9345611186fc989b262422989b9189a34526d9c7bb121d00be017802d1bb53456007800d0016253c6d989a5005e00b468a8ddb8dfe1c2c8c34db38e2234561b3884f10c621c2677c02f005a1cbc36b4c4d9312114c4dc8863001e00340058c4d12d23e6c4d04c4d93120d9c42784531372003c006800b072a313400e8d151ec5313606483e50052003401682fb22ca16c412c8723084208a22d8c8e519dd03264c48453131a03242d8897d001e0034005899d001a002c007918f12d60d9c42789b9082a0c44431802b005226846d9839506b2036c626812c8b63003c006800b133a26844dc8863001e0034005918f1f3625aa23ec85520c103264c484531372002c006800f231e25ac471898d11260c44431899510aa03241b28363212226042c08c4112ca21047b7868113490326005800d001e238c4c48453137226844ca918f12d626344498415019211f40628c5b21210326006800b001e463c4b588e3132a21544c48453137226344318887072e0322282c02b0052002c1cc9029026204b40d580fc88fb238c4d0847d21222684006800b001e463c4b588550622458c4718eed001a002c007918f12d621546ed88a888fb238c006800b001e463c4b5885506220cb41e688a90c3634fc007800d0016160489d445b88fa1412229c5b111b223348c2800b0b62455c7d6898908a6462c4da800d001e463c4b5836512fa460c46c918d130231041af8029005a109c114845b04b1251e4a384b688a726242d8918522ae002c7d688d9001e0034229899d232a233421384290112195c2cd4453801a002c007918f12d60c248ab899911b2018403288cd0802109c21480890cae44dc4be91830c56114c454515791b2455a8cac989230a16c4006800b001e463c4b5884f10ba0c2446c83351092233433f8425084e10a44c680890cb6195c4cc893b113236328c2c5b11f2f23644654eed8bb617a48484d6d81d216e22d8c5b1231e26122d8c989001e003400585b11dda46144ce885d085202140328367109e3e5c4e6865d119e237c00e857d10e200bc01486ff0e0e35b44d44f97801e003400589890b623bb48c2899d010600a40168f970dfe34544d887cd12ca08a4385898105f6097268ac6ff005e00b438687071a29461e68989a89f2f0034007800b230a26742d78f97109e0d9c42e8874a30b10a4007800d00162374467862d0cba06640c789a11332460c4f48968a1ef1c3c87b5183805600a41cc81269ddb16c4776842923013bb6007800d0016196432e91868b6326242d8808705a61f7c3f18eed001e019428f9183001e00340058db913913bb64d69195230a003c005800d12ca219c776918f12d621544e45195866a003c006800b112e464c4a6517790ce21447764db9801e003400585830b0245da598c86706e230622d8c98900c60034044856b0ad2157c3f087dd050e2cc4007800d001636e44d688d9230a463c2d8896a9b7300bc0148db88b63003c005800d12ca1a2446788670f46003c006800b080246544c08f6f133a462c42783590dba21d406d85b10bb217544e6519590ce08448c68356a32710948c8c3e50785463e19a802b005a0fd41a6518b866a0d7c1b3918aa31b0cd41af836323173ed44c25185801e00340058311230a10944a6518391b201840059182a31310944675187927616244cc4b3181121f744d6800d0fc2003c00589650fa615942b5898900c6018403289a50f422cc44da88dd230e460e4679183084a054a8c3c8dd119e10944c68311112e3bbc4298bfb13092cc6044856b166246028c2c335001e00340058311061225344c283df0785460646c88ce966302243ee806500c61f84007800d134a26b400589650aca15ac4c4897900c210944c68b310622225c8c091838afe003c006800b0c3224ec2c189c8a303212c777507b91322102775c2cd05fd171e203907a866b003c006800b1382003c006800b066a267442e8eeb0b8d14b646c8d1e82bf112c0af844682c314ac2968d3682bb0594224816102ba36520b2c16502c636528bcc7a3117d44fe1da82849eff23644534eeb801e00340058335133a0d7c7758367138a261489f8f7ea2ef2734329893aa2df)))) (q (q (ReplayFast.packedGroup 6 0x34e44a6839312d235ac4548bbf137a24ec69086331fae1e8c6974d6b801621fc4de8fcf22ae273269cc00b12de0c644a68893060e211c01e89c1081e1e0c00e879100fe10ec1808933170e0ff43c480391a7226f46b580d1067a25a412c914d129d35ae005803d1382256401c8fa504c221ec3938fcf12ca27344e4858110a2454a69cc3fd115222140bb873d1f4933be00583fd12de01f403f8cef133a0e3447188a902e605dc2388349063210e2677c9590e1a215c5cbcb971379314634d86fc9733116462a4b979c5e2722597c00b00fe25b47c28d391d9d27d63258413117d26e631c8672936b127c24e8b968aa716ec2a985b8935b2fc44f289ac936307844d6c1d9173105962c085a903c626a424e832f065220f418781650d6223cc14d890693530774186832e934b038c08348098d361f6c40449a18fae23324ccc8d711992656388887693230f640f2832885c30b840f082349313214c78b4985850a1d8a4c0c5890c8616e24bec1a5020d25e637f88769257224462745c991ae233a282c8dd11090cd64718884820718b4467408990c2424a032c5810b75018e308802f8ad61d82016c7dd0cae234a015c2cb060100a6469880d119d007e2ee8c50801f0b9c38487fa801b1a5486a400b866a25e4015802d003e261408189b100ca26941a6800b13022cbc677400b801e002c0068065134a018c4ce80290bb20224017887680cb003c006800b00c62674425898910ba00a42ec808910e5018e044801f130a01944c883350056003c006800b005a0d2c1a6839107260f344a7896900c600741738d6b1341018e03189b900ca26444c4840f001e002c006801f130a0cd4015802d06960e4c4b4834d079a0224282406380520cd4015802d003e26141a5887f00ca26444c48063001e003400585c90802100c4a688cd1c4e233c81287c7050e06541e545c9801e002c006801f130a0cd4015802d06960e4c4b4834d079a022403289910a0b38644d0423190d224aa014c989005221744338863136a26a44dc81031362236c63b41038052262442e89b50016003c006801f130a0cd4015802d06960e444a7839312d226841a683cd00ca27d44c8402980160034007801f130a26240148311129a0cd4015802d1b5100a600f898500ca26444c483350056003c006800b005a00a42018da9129900a60148089803e261419a835f1f6901864708c768053007c4c2806513220cd4015800f001a002c0168029136a0d2c1a689a107260f3470c8968805326241ac8357003e26140328991066a00ac016834d079a11242238103046221da00fc01f131201944c885c91372103c89d401f80ca01844ca802b003e25f40148989061202244cc886913220d842e489b9081e0d6406d8505024d26562ec8089133201944c8898910d20d84007800d0016459489a8089133226842e489b90c7201944c88989081e21a400f897d06120d84007800d00160e6c4408995129e21542c08357042226a48bc86f50cfe1a6c420888f135944d604489990b9226e403289911312103c4348cd386120d8466945c980ca172489a801f12fa00ac01491430b92002c04480fd1f5a065c5d9513580c2235489a513b931202244cc8869003e25f4184806513220d84030802b00520d6406d8505025136e61ec81df0655313621583c292b70f641958297088d17264c48089133221a44d0800f001a002c4ce85e100ca264442785c88a0b067c0d8818d031214122e4c36110e5022600f897d00ca26444c48361001e0034005899510aa02242ec85f312b62672044c065003e25f404480f3132a2154041899113120d84030802b0052003c006800b0252067c899818d031231344dc88cf11a625dc4a6833500c6003c006800b07960a1c3e387d711aa00742e489648a0b01944c8898906c20cd4007800d001611244bb83cd0a093136032801f12fa022407989a10016003c0068061005200ac09491330ba2164449d89891322263644885c18c66319a044c00f001a002c4e480651322262404489b9003e0d842e080651322262404489b9081e218c03081b1003e25f41848361005600a459b81288b832154431897d001e003400585d90be621cc4ce4089803e25f4032800b001e00344c4899106c202242ec85f319be2672044c335003e25f40328061036231342e088490cb60224005800f001a26244c8802b005245a409480db0b9a265442a8db910ba219c4da89a9073644ec349894f134a460c78b898ca30710ac7cfc8d5119936e6005800f001a313432989a11b72215432d808900c23f9c4c4806513220cd48c18d81129a10ac79d83cb135a1a9416982cf0df61bfc7cf8e2f1339360618483611b01460e005800f001a3134329893b13120c248c145c996ca26722e0c02b005217042e48128a307003c006800b0cfe1a4c34a8965135a219c8b7c8951081458e2e684f2989b26248b1806500c206c44c88361001e0034005916f0802313446788d3133a235c89d884f003a2d944b2516f803e25f44c4830900ca26441b0802b0052003c006800b06b2036c09485d90be6459662e899ca2c7217443389b513522e5489dc7e122dd419e16c84369e770a0421583ca9bfb21a41848361081a03a41ac4d5990aa0f6c833423185ba0824014802d0dfe08c412e898092ef0d842018d5892e31e9c7674505878a) (ReplayFast.packedGroup 6 0xe341c88a151e16281235dc7f1110608bc03c807700ba017c45488a50d761e843a688cd1d5a08bc4548887114a01743f8805f11061aec3d0874d119a113c50a840114521dac1e68a2506be01e403b807b2192214c6f98a05073633fc50051c19bde2812700cd79145a38ac50e8e8f1452214470051bf8c5a2f2a8decf5d044502c605880fca377025c04a8077237304c409780a501f946de2668491091a1d828dac2fb103146ce1fc89baa3630fac7a251af8eda1d122d9c869107e16ca8d6c85f1d9d46ae1418766a34b0d2c1a38175234946a618c834707d30f9c1f4806ca34f0c6c34c834b068e1b4436981750a864696157806c92cf23dc4b351a38e1a3fa215bc2b70f6546863938c1aa33f0e441c98048a33b05240bd519b809213d28ccc6990da9465e2cc8597138146562a2817900d9463e0b38154a31b0fb4453518b915222941f78c8aa30f26ec1fe88a8a21b443435a5185843e1bd28c1c8d918fe45c48ab917f8cba45e621488cea2e323648b4c7e3084e23328b2c8dd1881455e5068013002200544e0514391ca0bec41046b3804e0094359513f8bb6448a4b4ca01002600540088968a2770c2443488531b9944d6184836106ad44ae2b986231371448e0d186250ced156e27d855b09ed4436413910ca1ab1e9454550ada15a21a41ab83590422038c52950b994ba2a2453c8a7d13f229ea856caed1dba2aba69acd251a692fce17289048b1711ec2c5400b80162fca83ac00b2245325e0058c969887002c621478b80161e2a81ac00b2069314e0058c529dff002c77f5031801642e2080c00b0201342e0058d0a9fe3002c83a4fdb801640c23c2c00b0f092ef60058bbc80ff002c03f4fb180163ec27e7c00b1fb501f6005807c8077002c01d40818016020201ec00b00793de60058fce807f002c01f4ef180163de2688c00b1fe131be0058c6e93c3002c4f04c9d80163272687c00b1de1322e0058c8a9847002c6874beb8016308a5e1c00b1a212efe0058bbe970f002c5f5406d801601b24ddc00b170d25d60058bc2811726ec0458975132303140d289a91322042c85688fb0089424e0bc816d078d1bde44886f69e5314e428f4f17912218cc45e4d858a6a1472644c2a1227d2e5e1538300965f05ac0a949bd8e261c344a781fb12b1201e0058c89172e23644b788e31e2e00741fa807d00fe2704597894d0872201c4de90251b0a22b44b78f29217e1d8a794c00b133a007403f80811266211434a869b069225644b287ed02ee212c3b28b310a6e3ca44a75025853e0a124decf17172e2364471899d12de0fd46448857137a00741a38845001600f401f89c91c5e3afc37f86f912c93616310896c900f32245cb88d912de238c4ce83f5100e0d1c0058c89172e23644b788e3133a3c5c1fa807f126633bc40382ad069236144ac81fb18860bfc0b7846c965f32245cb88d912de238c4ce89bd1e2e00741fa8319195e0d24005831910ae01f44998b2f115a05dc86a896d204a10048498c5b117222ec4e687ab0c66259449d869b1e61424e005885712662094448893b177e07dc4e4894f0bce424a812c00b063231541e1902502a9435600589330f4e37647678633080224ec1e19025853e2efa597c31919de2cbc3d3896c99132e5c4de88e3133a3c5c00e835f07120e2c4a789690e2632225cbc00b1e2e0fd403f8b97204a0e2417f82a9114d40960058b971e2e0fd403f89331932229c67782a90a8a0bfc03687a102ee07ec1a74d85909636125cbc3f51152002c1fa902508ee24cc5cb90351e2e01f401e80391382229c62185450f420ab412c8347069e253c42381af023e31cc7e789c9133a2cd4426885d21270dc4439502580160fd44998b971e2e00741af838d133a27044538c4312b221745b04b979e2e00741fa902508ee0e341c4899d129e270442e8713172d40961fa817311513c5e78b89c1071a267442e838b12d20e244a7835f11ca0fd44de89c90bda2134453879322fe25627dac173035d3d8e0b681549e2f24cc47283f51e2e0bec17c88a70016322c3c98fa502ee22a278bc00b11ca0fd4637847699af0d9c66b4ec987123b226c2c01d0e1a3d8c4b6888f0f4e2e2c42b89c1082a103c1b3894d138a25ac18c83e5165d201e6778319129a270420a8fb51b0a0ff44548319129a270420a884510ae33bc4b68f17001600f440888e5100e1bd44e28d6112c936160058cef12da223c42b88b1007a00fc03f80811b0a211418c894d138210547da8629137a24ec3198e6f12ca1bf437c88050fd53ed6005885712da24cc6458f1792e200726c2c00b114615144998d851886322c0368959003a0ab4425870d068e0d7c7b14d859146215c0bb89c9137a0d2442685e71b0935ae34d87d70df933be677899d138221743c489590f06007438689c9137a179c5994cef801624cc5c383fd0f0600743c489590f1e1e4401f807f007202044e08cef11aa22a45df8177095615f46908d3906323f5c3d187d712ca219c340870109ea1b7c39e912a9a730d241a68391040133be005803d138224cc5c383fd0f0600743c8878900fa01fc01c896f19de10dc4e28301081e34e46b58349068e05a41008c5504c245c44a64d6b803a0e4c1c88969129e0b9c87089bc9a73002c3c1801d0f121e444998b8719de27144b789c107fa01fc04088470632)) (q (ReplayFast.packedGroup 6 0x238c6208a0500f601e403b8e81219222c404c80971c9e11d423b83e50871393e0f1885106be0e645068a01061238526c7c8510116285403c807700f63a048648d8f06be0e5c1cc900e9b1f022c50a88e31b1e393c42f8099012e11dc1f28a11112622e2807ca0d140a2804184900e9c9f022c50a809b01321e8c3d58a3511ce393a14dc1d523a10a6614c829b089930e661c8a24a3ab23ec01051d3a39a08128e7ce21147146ee34086de9d5f081c0e94e3b8c6617a471ac61d0ced02262ed8088941307041004933870630c2045ca0d10c6022c502836912662e2c5168a09237538963bc89029717218c3408705174d28264998a0d081e218c5128e21141128c63d58a3511c23aba499c6a701f6283403c8077144a111403d898d0d7224cc41a8683199e319c5188a1d0c5a164430886130a3638ec42449339c6a28b403b807900f62894506898d0d721e8c35380fb116210ec21b8445239e389451a87a71462474c5c58893142246c418c82831265474e35380fb141a022c502886300f222c403b844500f643244298ba103c628448e98763115a0a0c1da8932a3a728147128a350e1e47463b586b0a39f2834431808b140a0da48ddca391863212c6184b8b80ee01e403d8a25131a1ae46678c67143a18b45c54e35941a218c3d1808b140a0da43d58a351d5e238471a4e4b8f4e3c2a71ace3514712e2e2c88e4a8117026c04c808b146a2e2c3d191bb14721ce4470881e926721242cc85971265473604c809504c6070413051cb84c609840e08204a3772e2c3d1808b146a2834431836d1c69394e2ca88489c6b212c512844510e221cc38185e1145a42d450e4b8b811628d47298a39141a0db44258863081e01e403b8a250d4e111403d8b8b117e3b3c71988910c5a18e45188a110d7203ec3c18a1d0b221844309851b02a224cc14187630f8a38d2729c08b146a2834431840f045e3b3c51888e119231e0c4524a0999222872045ca0d10c6022c5c98a388117394c0458a01073617cc6318eca8117394c50c8a0d06d628942f488510456022c39e85ef18362822729ca19141a289450e86390b02176c729839b0bea46ea8e4c727045209628e1c7ed0ec5449e45d8183830616e2765c097012a016c098812f014a035a5f9c2df17e53b1e3d18b8a9d8310dc0e483ca9d47165c424455786d60c245ea45558aae15525c6c59917193a560fa834c9c971114309884906323b1a71dc0b31d8e0c7c4994e03908e1654069834c9baf1e9c7194bd5881e2f526e7c51b0c212ffe71d844693b339fc5ec46c189122122222c4451b9e28b402f86c1238a026c04a84fb0dca13ca222c445147236242ec86c113b228d45ff8a29088a28e4425887297ff111451c8bff141927666e78a2d0d361b04514844513b228e26e7ca19088a28e46e785e71449373e3608a29088a364c51c4d4991ca3262692c491099931ae2078a3c8d83111451c86c1109a2862360c44514721a4c51688590d2a28c433f809b012a1b0437f86bd10de176439684f3146a12b476046c1888a28e43498a2d10b21a54518867f0136026404a8c6b10de176427d84f90d8212b436e87a30f4a3522635c693145a1a542228a390136026403c807b0e0e28d4692879318d536f60a883c89873179c50c495383f61cd4131474d9c5e286235dc9530ae9111604d809500f608bc35d844514521a4c34b85ef0e62133427a86c10e9a35dc725474d987211145148693145a1a5451887310136025434b807b0d7617bc26684f50d821d3451a87a51d2a2874432822f1086017c28f807900ee184435c8895172a22dc51e4c398d7628942f78a1d00be01ec2228a290d2a1a5c28f822f108601e403b862d0c5e375a3a6c09b013201e403d881b1042236c3f744459872111451a86a70d76026c04a805f238a17bc39b874c98733a8c37f86a70d76026c04a805f238a30e42f7874c9873111451a8e250dda36f2222c6a70d76026c04c809500be111437f87010e1e28b4502869b1c4217d450e8a011432471442884f518721bbc0628261072228223a6ce03092213d2222c44514121fc4353822f00f201dc02e805f1d02449c45288a90f421d341f58dcf147a10bc4664dcf888a2824117912711520fac5088e81142a373c50e8ea3145a21947658e32a24f373c50e8ea3145a219411788d5144a28f431c91c29d471aec34d8a1910a2372a6e7c5ef0d75111635d867f10a6111434d85ef1d45111651884451b9d3a8e3508a2d0d4e1aec1178e030e7a21ec5028def0ed6229206cc5f501b131ae3f7881a8d77026c04a805f18d6471435d912714691aee02f8c6b238a28a435d8ea3238f235451e51c5891612aa751c09b012a13ec27986e5095a3a8c51651c39d96376445b8a311126284434d8a2d10be1a8c3508933108a210c03c807700f622dc45f889108021ae40a88e5f0c2d470620788be9baf184435c4c6b8d7631ac4708a349b8f054430b4d9f84520972635c6bb0e62222434a8a310d2628b433f809b012a238c46a8a15144a28f442f8c6b140a1c2427c84ad1b3d31ae34c8693045e026404a807900ee01ec1c8839b141a08a48648a01081e097467f86c31b8d1aee4418731145201ec03c80771106221c6358a35045e22943b586bb147a3b2c02e805f0f421a6c8e190c9145a1cf48e046bb91061aec6eb51c39452) (q (ReplayFast.packedGroup 6 0x7543688095140217d4765839b140a0b9c02f8a2d0e123ad202fc0951402170c02d8a290bea3b2c1cd8445141a025c0ea86d11c9e25e4747807b00f201dc8648a1910aa374c21d8c0f11aa227c21b8ba10fd6017c5084095888a016c5148a0d012e07543698499142a01ec03c80770b86432450c8855018a02542f78c4714390256222805b1452283404b81d50da6286403d8a250136025427c8099143a446c84891c7181d026607f844500b628a4506809703aa1b44512897900f601e403b85c3219210ec04c80951e9e3884064839d1ace235444f825d1b12072451e84370786103c8528a10812f01ec03c80770b86432450c8855045e0c244bc83611ba6025c04a8e3f065e38541e680b9140217d409488a901b623546358358942b289402d8a291d1e28d450c809b012a17642ed85e909f2287450084ad09863d3c51690a3073623545028a3d0e1208445188f7092f301ec03c80770b86432461c8a39142a33dc5068dd3073228044bc805b1452286442a8731045e238c6a58a111aa2113c6bf88cf110618b42f79147143935fe2e18ba09aa330e451c8a1511c608bc4544d4b87ca22a267bc05b145230e451c8731066a28524bccc39147228541cb897919bf238c6204c39943201ec03c80770b8643246a58a0d144a179c03d807900ee170c66f90c892f3016c51487350132025403c8261239a08a24a9c5e710ed170e4bc8a390b86254c61c8a0492a7170c1af805b1452026404a895298730dc450649799d5a3a0450a45c3a3b228547408c39147225e451c8c390b8633dc50e45c380b628a422285c3094a35fc42485c3093228644268c39144a01e403b807b0afe16446a886b88b87111404d80950b853ae620a8c689ba7219c6e98a2c8b8713ec27a85c309763ae28ecca19141a3ab451c885d18722d7a8dfc20918d13ab602d8a2923b228748df90d91d5946fe50e83931d5b280450c8581045e283461c8a2500f201dc8488a3d11aa22a475691bf119d476602d8a290e62283451284450136025403c807700f617bc44184fb094a35fc79888d50d72263451e4c3980b628a45128c39147228642ed85e9143a28041c98f4e9d6b1dac7278eb50ff533de67b8a189c7f0d8471f51d7842244d28e9c31f1091473e47188a4a3930fd4820c8e5114d3e6e19e88489c9f016c3c48a289c030dc443b45bd8c7216f26f3c8551c29378e2f884fa9b9739fc4244da5891a18426c4c05b1452026404a81ef039609726bcc38f06951d361cd88888b67103c89a40fb8396088a058c1cb1091022e2d98bca80bf46f437a405d91ce410202dc08b147a1d3446a808b147a1d3407d8a0100ba378c02d8cc71c02286202dc74d011628f402e8e2b1af228b46f1805b088a21246d280fb1402025c04a807700be362450287051b9602c4094405f80b611146f3884880bb01ec03c8077146a017c864874d045e22a41e6805d1b4a362450281e30e1e393c1af910e9c9f1d3407d8cc3140136263a680fb1ebe280202fc74d01f644c4500405d8e9a08bc3b588a50e9a022c8e3405b80b6022c51e874d01f6280402e88d5198d017607d8a010bea1d3202dc74d01f6280402d8a15073217d4765405b8e9a08bc0458a3d11aa22a4452876b00f601e403b90c90d4e017402d805f08760ffc18f83af040a36245028def145a35e44d087a09b131d3407d8a010132025403c839b2392098a3a6ca391b121d32721c5e11ccd34d60e182008e9b34d451c874d1449367e14187629a6b28e40458d35147930562c88c149b3b005c06b4d6f880636721c3c425119903ee5128a190bd203ec51a8387145a367c51c8d6f0e0621446aa4d9f811628f46f18e010e6e39926b3c099012a01e439e8d9e99e70e4464140fb870e28b4380808b147a1a9c07d8d67147223544528e431b2e33cc50a4e438ed60e1c516868100f201dc03d90c910a637bc5f886af140a07546418e430132025439e825c9c8712641c3809b012a01e403d82290496006c44185ef099a13d2679ca25034a022c51e86a701f623544548e43079a0fac5088cf31419390e46a835f110a393c50a83811c85393e03c807700f60fd450683652191365e46c8c989acf0e1c5168a250bda364a1c3ca251ace28e46cb87290e42281451a83871b1d365e6b38a39011628f407f86a7144a35bc8e787cd1f35359e0458a3d1c9e359c6cb8a0c9c9f0c1c39286a7088a026c04a805f1c9e13d436084aa9acf388450e8d67141a374c6b14e4f9432388450e8581144a17a45068dd301c6393a8e7c4450136025402f86f318f612f42fb84ab09f5403e184835a92cf236421741b98d0e06e435847c392ce1f0a7cdcd8f1469359e6b38a0c9b8b1db43fd4d679ace022c51e8d97088a082467a8a35144a038c50e8a191c4217a46e28a389acf022c51e8d971acd393e25684c30b7628726cbc36b06de0dcc50a8a0522ca28e26b3cdd30412289450c85e91ace365c51c4d67943211147108725143a1be42c08d669ba721a442e91cf1439365e222808b147a33d451a8a251b1f17b46e24d498e1a212c6e94cf58f9a33d2045c07b00f201dc6a490c91b1e28e442b8a251f3628043a68d491b1e28e40458a150d4e017437f8711140a0e548e98d969a93363c51c8a251432179c0458a150d4e03ec42b884b1a922d5c51a4d8f9432363c516808b142a) (ReplayFast.packedGroup 6 0x2ad4687808701061f7c46688cb05aa19846638701156e38662618d6a998f016c015918716ae26ec559878324063ff455f8d0f0fbe23340418087119619843c892090a8a15f45568cc70f1205dc451876b1e5e2af469c88450ed234ac8fc8e190bde467c2794f2f905a20944374d0f80b600ac8c38b571376480c7fe8abf0f061e2455a81770f22228c3b588351a1e2334465819b0682158c50c8fd70d3634e41a68abd167a39ae0ea8e6a9a1f016c015918716ae26ec5568ab324063ff455f8783240a1e24558817302ee1e4445187dd0fae0d0455b8d0f155e197446781971d7e2af469c85ef108e174270ccab5106a0d3c7d281d51e5e39ac55e4d0f956e331c3178e19032e343a70ccab7198e233c0cc8d0f952638645228d0f1ec23e9270cc83717952d5e02d802b230e480c30d8837104a229c1fd907507d614dc7fe8aad15662afc5ab8cc71c32483435088cf119a25342b587df00222444484520d8ece1d8416982849c33016c5ab802b114e0fac8c392031ffa2afc83a85370d461d9c3b082d30fba0d044678fb30cba39fa687c82507260e3c6878a9296af016c01588a707d6461c9018ffd157e0fec5598aad20ea14dc1fa8aab02f20f3430d84011906483c16c87dd0fae481455b8341032e064c5498b570d460c6c3b3822f1c32331e2ec85e70bd22af46638a449c3320dc41285a701720d2c1af8e19148a0e4c1c78d0f957a2cc45304b57906e2094904876710862114350894d016e02e40668a450bd2169a1a0c05b0026004400a894c8057016c8c39203074a40cc44c8b5707f641d40bc88a30a6e2b5c57b802b16020d04907920519061f5c75f8afa99071d849068764868340cc46688992066268457d83a50f8e3afc902402b80b6461c90183a5206622645ab83fb02f2228c1fa8ac520ea14dc57b8837241e00ac46789a1119a18b42b58afb0fbe1ae432e8ae7153627e44f48a691ebe2932015cac5074a00ac1a087670ec20b4c22285c324121f5c117801715f62a6c4fc8a69072209641a588870246343a1a0c05b074a210c42286a30d421a6c49d8afb24121d9416c87dd0022065c0c98a9b016e27e41a08c8314d1483e02d87c71f9e1d94466920d8d464826168828496af016c44c9187240640d457b8ad7074a229c3c1920502ee303457c879115362d5c58092092417320c7d2520991320e341c98391158a29345349207880645325abc82d104a179c5ab52059576226457f520380b6189c31490752069461e02d91871149480602d83eb206a22a40bb8348a3ff016c4718100a3fb016c3c98f1518a524264228843033224228fdc6cf0dae13ec34c804703fd47e62b0848d0a3947de39386f4826b23c447780bf026a028a602c729180947d63f188d2a3e71c0c2f38cb29f2b06447ca51ed833647b28f8c7170de947be38d86f4a3db064c30951eb82920f228f4c7031511479e3da8a8aa3cb1cec6f851e386e629e28f0ca1115152dbe42e8b6ea3bf011c2fb51dd8fa6232a8edcbe303aa099415842ed85da20728ecc429084e43228e6c0f500f9095602d82550091471e1cd8f48a35f038c52051ad81de01f28d5cba114f545660d08feca25b16042ed85b6a24b09943a35111843a097a887c415118144063da8b8aa1cf18b46ec50d58b020e6453c8df71481434e5448eef1515416653d831114f1414e29b851ea04b176c31786729fe32ad40f18a609fbf0d841ba8a5e9fb3065c2174fc58c3218440b681529f2b02b40a94e1580b6233c70a88ca992f016c0088c969d9b1a047664f718d02374277dca8d21aa2a22766c6dd0e0a1c045394ecb8e021b7275ec0f101ae04c275ac5590a6615f273cc49d1cf125f6062837712f93ab60d881b302de011c0964e8f8b0244ea740c899227539f632d87dd119539be3ef88cc9cdb0b643f44a3986c228e2731c365226d393e2668e2189ee13e429d84aa9c2b065c5b14df3808e098a6f8c04704c1374e16b805f80b6017a6a2c83b1a89359e4298d669aa308ac6a8433386f60cca6dcc76d2221344621d8d1083af0c940eb4d8990be33ea5eac36b17a935fe1b28a3894531dd451447e780b605a403647e58fca021c3f3417f92aa05fa6a2c8271a89359e1ba8df29aa322c45d049b1804a26c24dac025136934fe01b91249a23218489647818f023bea0ebc8b103ad33ee4478e6e99ef17b47044cab91263f125eac86117a93226429910e84e3212c1384c7990aa439a635c37d22b1311e4348f949873269c8294b7d91262df25cdc683235d28f64318caa947321a47664a35909e335a518c3751b7128b63878df09453214c73e4a2590aa34fa50ec85521a5279638289e4943315ac7ec4a1590863442508c7b5235924ae430892a941b21844c0401f909a007a4d4c8531351191644886448c9321543244a058d3e3f7a500c8931cd925e635191aa8b870b3c82c4445839e3222117c1c32049032605691008137016c0098011002a259204cc83310463af204bc05b0026004400a89c4812b33ec03c407b80b61f845f080770df101e602d8011002a004c778407780b631e202fc0131fe1016e4bc843b00f601e403b85c32192016c514805f0e621cd4396871b1472401451a8b9b1459017e512897900be28e403d807900ee170c864884f141a0d84731405f941a25e42e1805b145211147478a35012e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x254c10f92aa92a7215c42e8aa910b2216c4a991831529254e42e8a5f07062a7442e8cd9154a1c4c4a98a96a5c7456422552e18d261c7437a5007826e401a955c4c32555336642b885d1552216c42c87cd19b22a5446f8c7f119a4a54213915699b3215c42e8aa910b64b9c66c865d0cb64b9403b899899b34b9c42b885d155221643e68cd925c21a7c97152ef85aa088a971c22305aa234a970c85d10b6215c554885925a31f3485a4cd990ba216442b8aa925c24b9c971885b0f9a1c8c10e92d119b24bac96986f2a5a34b9c42c821d043e1c8c97092e310b6017c95c8ce110864b42970d2e710ba4b8454f885910b6215c554871114be087c9728c24a5db34ac27a52e58cba4b92975c69f0d3a2702973c85d10b2215c55487cd25ce4ba639086faa5cf216c2618858a5c710ec42b885d155221643e6885b06be0de41c1838514f2297c39192e30dea1bec42188450d3e4b4c06680f1016e0d240b58c250cba17140d8812aa5c721741c18a5f06f229e421d838510ae2aa442d8859043e08749718843108a1a7437789c1019a03c405b85d7032a4b9632d805ea5c721741c18a5f10b2087410f872310b6215c55487cd0de64ae432e8c2499b3165407a8cd90ba14b8642d885910ae217455487cd0759499e3499266a5bf43dc5754f559eaa1b4296eca6b0e262c2a96dcc1111520fe462149998faa266296cca53214a2c1a96bc729249507460e88f84a5ab4294529524b8fc2492a969c4c9007d4b4666c85cea59f132437e52cd9fa21482965c2cb10394b263b68f0aa58f004400a896ea58b4abc37e52c38b2a164c4b752c18fb61f6464b52bf8f9e1f4464b492d925a241a95ec7cd13314aee28d920ca24b44941e152b98992132c95bc011007d4ad600a801100262732959c17701a54ac63ee88d2a55f1a7c34e803aa55b0a9417f52ab8e521bea954c4c10df94a9e3f087e3192d3fd67fa85930bad4a962f38daea5472c8453b8a911d0e2c62950c31d063625ba94fc58110c2210294ecaf915b62c44575858317894a6e2a288e3253611cc2378173073201b41518f2d078d4a6e2a282a900da05b484983c5058e0c7c17f8783050d4a661cb846f08e20bd40b9806ca52f1d943b081d1050936ce3de8db2a52b10a4466528f91464a3a949c0d106914a461f58ca1251f0d240688c8aa51b38bc5824815902a204415843f187e60fc4036528b8c2618440a4851300d94a26421876913fa170a943c5970b322592942c8e71c194a0e2c489e89f0f0fb47c3485990b221745504385870a291c1b68a42870b0e141b98a94a5032bcc52c8b01154e2c3431789e8a4ff225c44a8ab0a04b1874812527d85420a2293dc725066949e60f786d2a4ef07b41a3527591522294939c79920e949c602484f284ff09fc009526f908e07c41fd834ca4db1f8c466526b8792064c0aa526987c60f8403652678e360252932c8ad24c70fbc1f6806ca4c322a4452925f87de310a92ec4ff1209496e46b918aa4b3210c3f088d30ace1bf292bc3690626082c51e5209877e482292ac35f0696400a929d25314da1c2c58852538e061c4453751b3961a1874580405b80b646ca8cac05b2329467e02d919ea34b016c8d251a980b646a28cdc05b2335462e02d918aa34f016c8d3452d80b614b2005c05b001541d602d90749887016c621478b80b61e2a81ac05b2069314e02d8c529dff016c77f503180b640c2080c05b0201342e02d8d0a9fb7016c7ed478580b61e125dec05b17793f3e02d8fce8027016c009401180b6004200ac05b00293fd602d8ff493c3016c4f04c9d80b63272645c05b1915308e02d8c229a3f016c68f4beb80b62faa5e1c05b17852efe02d8bbe97c3016c5f04b8780b62e1a024c05b00912d8e02d8b6280db016c03649bb80b626ea4bac05b12e949461e483c31ec7064c7b1524f8b0a161c5da4c9b90b2326a926c8d91e65492e26086faa493016c02f8011002a004c01f86fa99eb1f3467a86f3098201da923c7830ec94916427837916c9490e1558204a4831a7c34e899ca47f1a5c34c899ca47b016c83a88a724770ab41a650bb80b6005485d4da380b6195c32c8da2a46f016c91b865d0cb6004291cc8ef11e20c34518523780b6197432d80131fea267291ac05b03f6444c3698543234948ce595840f159d48c654e8211160d48be2ca80f687d3016c1f4522d855e0ab41a7522b81a20e2c7d2522980b61c9427a84f10bea0122913c40111a5489602d89bb0ec5488e2e785d70be203da910c05b0b2e01b45df850f0c21487e02d83ef07da0ecc0368bbf0a26185285ec05b002a42f290ec05b20ea486e3c98f14a433159490bc5910c323054308921582da3e525bfc85916fd484e5508a9d154e3afc5525211814a03da907c42b07860b4c4694f8b83363e2a716c7050d02214c7165205908a1be47d5920185ae088a83fc019002e12ac03582049e5f075411a4d0f90be22fa663c83716af18e45e5402b80b6461c5ab8789114626ec3c8816d02ee00ac18c920107920d343aa8751050607541008d3907120e3c11f82530a1a1e0c3c4876b198e1bd459e4cc7906a20b441286b1162e2b2469d8a508057016c015918724062d5c3c192050f122ad44dd817711461dac41a8825198e0c6c1a681d503da41fc5304cc78056461c9018ffd157e2d5c3c192050f12) (ReplayFast.packedGroup 6 0x4e8e2c885991f614e8632b939f8c224e762cb859901013e0e00a80111f0612aa9cdc8e510394d160418d2b07664e1430b861126c213a404384d326894e66428884d162d4e5e9cb8893111e2ae29cbcabf112e2c9a9cac8bb27272c645938b2b1ae62cb29c7c857271e2cb29a2c6670ba64d147ca539190ae2c7c42f8b2c9e7b2cb479e8a90a6b7029c9ad52c58ba602b4962538f90c22bca9c6caeb226e29429c5c311271316047775387815a03249ad8130a70b165c2cc807ea707215c86d528da51a2b6a9c0d3691552219c590537f83e20ac29bec8bb16593cf642b8b1916563cf4554505190a61ad2811c85710c62a9a1d9d05120460ecc34c86cb1d5e4df4009814f0336185461a82830ec61c6c39687eca6fb0c7c16a937784fa074a757c42b085a004a1d9d023063e414400d84ab1a5601ac985819b002601dc13e83b30e7a32849bb8eae8767066c009842b084209f403b831f19424ddc0e982070e760ecc333537ba28e29629bcc38510e10ece2c8861711d20ecc457537790864c225c9c85716322b4c5958b9315514dce45d9372a6eb2ca458b8a751b722c929b9cb19164e1a0c35a537196222844589536f963a36e458d536595be2a5c56d8ae115ba29943d38b8aa6bb29dc4998ad2a047006c00b935d10861af42558d2b00d2408c308535da0a2134c27584e90dfe4d94365871b0e6a12a4398935d186a4dac009819b26d6004c0c981970baa184c9b7934908614cbe45d88b9263e1eac997536f908e4dac009818d032e1004214822703a609e403688ad20ea05d49b6d0b902523f4e7e9884f10aa2b8a7e9cb351fa532d655e8aad196a29129b5c2d905a21d8a9aed35d26d6066c009807705a2074c42393450c2d4dae30a8143002601dc16881d3108e18429b2d051003612ac695935f00d2005c0a9861526ca185c2c88666a6d3217c4318aa0a6cf4bdc5725339a6722cb29b2c01702a64d8e30a9361918e22929aed35d26bf066c0c98614a6bb005c009807702a60b4430b884703a54d6e0b48152a6b3213c5d0535590ae21ba99dc0b10df941468288087010a4cec2859355269210d29abca6f156e2b2c8138a88a6ab30442175353825a04bc0b780d6a5ab2c1c55b8acb25aa2a229a8c857267a2bca9a7cabb159e2a3458590a514ad4d36570858115e14d2e56f868915b948c69188a6aa67f16442e7533ba0a24cec0428087267e10d4254934997d622b29a3caaf0b022ab29a2c16b11594d0e2c8934189d2134c2e7533fa6761b2c34c9051010e021400b8657264e18440a9884700ce134c272871b0e6a15b43ee828926194cf642b8865163d4cee8288087010a006c00b84ab1a5601a40a9932708711156456845511494c9e32b86149e074c9c7818af4a6732c945088b1ea0134024592530596261ed45885051a0a21cdc828872d26094cde8028876a667401400f5305a0a2006c37f84ab1a5601ac4bc87210e764c244218591260a4ccc6508206a66722b459a831f0762074c10493331e062ccc99acb251b0e2c7a982c6570fa64c12999cb2d1632215c6e45277872249da998c391068d4c6e98d8aeaa65f2c1c31c8aeca63f2cac57886391615414698f873120a14cb65908b0715da3adc58d532596562c746c38b22a61b089c0e95051a63e4c3418f801b0802126437f84ab1a5601ac29d897909d213ac26987250e7a1f94992862d2612210c7a18ca1115a081c1e683b103a60824828932d265e2c4c6c38b10a65f3c3456e8a6f16362a2442a8db89e07217c781532d963a2c8c3da8d0ea0a32cac53b8b1920a22a446b38ad2a657355c589868916214ca65878ae50bb62bd2993c8651e054c964bc87e50ad931ae42b8c6aa6472bcc31c8b0ca6430bd4158531fa61a4c7645688a507ca23a298dc63916094c269848616a6330d1c1a6838f01a54c5e34f91d2a62b2b6c56f8ae11ae62b8a989caf315d62bc46b98aeea61b195c9865311a6224c4c52485e315b14c4e2ed85df149d4c465748ad50bd2292a987d30f10d2219c576530f95322194550530da616142c932530b8c2a4c261d988ac9fa73f4c5538a591afe2bca983c857154e21a45795303a6062a3a982c4ab0a76134c2b6530390ae29e45468a87167e2d82980c3ef00d94bfe1b39156a5fb2ed41ab51eb87d247aa97dc191015a03f297cc3210795398642b8e60a5ef179c5874dcf8b2e373a97ac1fb07120d3a963c013258d4bce17d872304c136a618c8da8a5e3214435750518ed62c6469584ab0ec214ec59384f90eda41426aac84b1aa92176950834c90af217442b52eb894613d42998496a52701b41f89292a30707b488849538a6e25e242dc7d711a52166424831b063a00fa42bc85b10ae2aa442c918312a53fd6422834a9b1f1a4c37986fd0e3a088a66cd00310ed254e54e885d19b22a944a988571552216c42c84c325e21ca47fa86fb075a31ec9728a9f10864bac2eb80f114860e146c74ff590b2216c42e84c312a6215c55487e122ae197497992eb10b6216442e84c312a6215c55487e122ae197497992f1152a33645528c05043a27047fa80f314860e1497a8d8f153d4bd642b885d1552254c42c885b09863fd406d8a970bce1294743897d14f14bce2ca80f50bad4bc642e8a970bce33645528a9514be1c4c67c52e783ee0d3a4a9c85d10ae2aa442d88590fc6)) (q (ReplayFast.packedGroup 6 0x4f9c28c8767077e18629f3d36b27cd50ee0cb8c96a86f4e44a1b9439a81a4152a1bd391164a29d458f8b2926c62a9aa19c5412352002c9ffc45911d14fee5df83ed20612d461d98d1b0e5a1cd438d84eb0d961af427482f90dfe3f4c5a84bbb8f4a37821d7c3bb075e0ac25a8d30f08561094181842d08022cd45dd85990c0a03f45a8839f26a62efc9ff83ed056209dc4ce4b51908e2cd4987854107d2505c1e4806d04ee2d444ce4bbb885610941818bbf07da2eec1584fd38ca64d0a17cc3b305f21af47e9936b28661cc49fd543380364c2450c819b00294fee9fd8fd305f21af49b583b32866180c3b0871b0e5a4dcc3f6543387664fec7e982f90d7a4dac38d872d286650d62ff87610ad61fb2a19c6bd0dfe13a4269871b0e6a4e4421c81970baa509ca0853fb9fa60be435e83b3285a1cc49fd5431952629841b190aca85f2374639542d8bfe23243b0542b868e0d3c18e80d2a7f70ecc7e993fb2613165c98453fba6863f4c17c86bd0d960ecc2a086ff09d213ac38d87350e5a50ac9b5940326a22cd4200839f085e3f640c6812f27f64ffca02d40515c550aea1588470c06505c3b0876700da23141508c0ca85721247d9831d139225944ce894f13822134a14c3711935509e4248fb3063a01f2984c0190a364c22a12c8e318454eee55f8ae527762a42a11cb0f15ca5086548941f944a296a9b6c19b0ca201dc00a82d90df93f4e9b6819b07660be436586bd0a821bfc27490d709d61c6c39a8fd3177e10c421c8c2317d6117416882b0a83b194400953f586360c747bc4fd3833617f42008653118e21243149403001644cc9fa80af01520e7c85c81271fa54fd620080fd073e42e49a98fd2a7a301fc9e8536d87664db400c859727e9506656f941915c9506e5718d3715e550665088adca82f05dc0bc834ca6e702149b95415955e038c522541387e24bd29dec2d911954db617c86cb0d7a0ecc2a084010dfe13a486b84eb09a61c6c39a872d26da4e445df933f277a308c5f5845d08b20ac4a08834705a20c6c1465411966a502ca07cae3280a4f12a05d40b17425036427884d14fd502e5f28aaca77b4e449cb88e900164cbc9de54098bd61774525536d8a82435c30d8499267e4d445df8629166a500c9b680b916a2501e2d28ae2a6db4d4459a936d0afe16645a88ae3157a2c9458f8aa7133a225c1888eef24de501642a8a8ea8072364611536d886a10040d8842f010e0b441658c350562186483a8f9526d950064268d36a7ff2f945708ad914ca29248a68ac0a7fb0c4477753eb8ad6005217cc2f907664fac2ff91cf0336150468d91c50036286400a53fba7f640147d18ad0a7f74d444388abd14ea2c7c86e8aa6a7f30fc41a452cb85b24b2a9fbc67f0dfa4caa9fac48726114ea67148152886b02140c98c350c310be61d98541093234ac26984e51a36471400c859709d2115430c819b27ea0be421a866726e7021c21c44358ba62124694843111c640a217cd3f5033618b45df9373002a10d42b5865127520be49cd5373977e1bfc16c82cb27ee18b498a939905b20b5437e939105960b449cb840108622fac15881d526e54fde9cd8430a7eb165c00d8019118e4fbc45353f38b023b7a9f8c6b527d94fbe83a8eb0a7db2b6c5f28b16a6df29bc9b78b10a7d70ecc6958d1b0b2e0064984c61908ab05b40c98152876711541d993090d7a4faa9f3c7ed27ce1d8a9f5c66907da0fbc1d8806d0a6a1d9a9f3c3bb196d4f861f4834ca6134c241d94b698e6e1c943f643b388aa4f8435e936b0766066c25488a526924f9a1d9c45527c21af49b583b30dfe373c27484d30e6a12a439893e916d2272401d899d0baa27342ee8669269241d499b4b698b322da400853e9832601f42cc8612a7c311541d993e0a7cf231c21a53e5909e212c54353e3953e0dcc52853e19a564d7c8e793e1273a184450c856b238a01ac64153e19a563e0c00a86170956210c035920ca39f0b647fb8c8288ab473c22a93df915a4f761f683ef27b712a403653d990ce4d8a9ebc99d13924f562da89cca7a72e349da86109b8f16646e353d18ca6368c00a8011166a4c1c5f289c8a79f42ec9b0d2b50b6a272222ac45526c14f3655f8b2715ca2a445908af515520c2c9c4538ba79a4e2c54053cd9bd6075c55c934715263bbc55b538b94f629e45458a7f27162a229e5c5d70b9e17cc06453c990ae408c59653c78fd601e29e2cabd165a354453a50c1a1822a429e1cab70f562aea9e0c3f106994d869b08430a773215c4385361a6c24ee2493c30b124d4efe781932ea77b2b945698af515222cb41bc801ea77721545d053b987664ee42cb8599270a01f421753b98c2618440c98c35276f021c21753b5986a121c04053b39fe229ea9d8cab9156a2af46b98abaa3cf479c54453af95520d9c54853a39592433458c530b871e0d228e7d1cf261334ac98588a5118e0ecc9d1859726114e8e69584e927464eb630b815127573de47d84d158e4e34529d3c01100394e961de8848a6c708445d44b45968a2a9c1b08ad0968b2cfc5a2534595820db454b51cf9a564d7c27283b309324d149b18435274a3e0c9ce86110c5a19442b593a7239e4ea69cb8401271e4e526b8cba115722ad455e8d7115754e9e472939b08a222ba9b1cd2b26be4e847c19362a74b34ac30b86150b2e) (ReplayFast.packedGroup 6 0x3e54036907528e64f840c486ff09d213ac39a9341166a3ce485c9351025232d4233d33708cd00b620c88a5115a500c35e82f90b221664986802d165e521432b88c309a63bc4a45548f95de52365e58a54a9171bfc39a84a920ea522c373548591a6416430a402d8832500c36586bd05f200b438d8735290a1d8430488d2a90b1664a4080130682026c04b948521794c3620c85991b620be432c948900fa234c42d8083108e4c32a45cb35266d4c3636586bd0e6a12a4986875d04f218540a1806ca9131964041808511a61c6c3f454878022051ca39806c98bb215c62e548593f2465aa40c8471fc24e129e8c95514453cb632b93d09ae311bc23983951e5924b676288488dcf2af4233ca75163e2b444fc8aa68833106468d86e7108616442cc88a5115a12ac695806909d213ac6b88085010652043b0892d271e23a43f683f508c6119c39480d7026230445d08dab281a2a3a608ccb514f524b66b886e7108634aca40876704ca346c45683cd09a6164417c86ff0cb22ebc608861526a204cca2d8abd15a22a9c1888403074d079e49681e6a72b4e5454b54818dce164420c84990dfe512a6b8c6e7095601ac0348d2b0b32210c68d8d710ec21d9ca3f920c9ae31b9c6958d1b0b3212ac03481530c2a18b42c88419093235c43738d2b1a361664255806902a6185445284d30b22210c20c84990dfe195c4618ef12656520458b8b2515c62ca43b693990d5d520e1888aa6a9034d4459a94638dfe2cca778c079140a3bc2373cd1b28c61b9a9d8c85306594e4e10b80e71a7d3ee69d893788dcf1b9c20c86ff272613a427584d31f7146be8d78a80a89f029401d4fb99a3612ac69580690c22185c9f58f950c5a3ee43298c11036204a4a27946f961a2bcc5718aa7225e2962a27cb3526a22cca9d8d3992753212c56d539588062b029c9d46f0dcd35c69c7939727264e546b8841527613e0e1d18f4c8dcf346c37384ab1a564ea26b8ca9f15462a9c6b98aa48dcf1b9c68d8419093212ac69584d3262a01a427487290c2e3e542e9938f2732229445688e907ea35c2373cd1b289e106417c8657186a185c26984ab1f0601a4035872922e21f8c7628305140a1b9aa3fc15304fe15ac30a547d8ec20b4c3b3547b86ce0dfc5215479956a2fd454f5477956e51d65008aa09f7f2cfc4384fb99a3612ac695806900d6185c3fa8f951f7e005c2e98fb90cce1d9404382849fef1f7c7fb54738fbe09d43b15471829a01f25d7c85b0d362ebc4d08659118635ac3b182cf00f151be34d8baf1a3612ac695806b0ece1fd413f920ca8db234c82c8610a8d707dc1a34fbb962e3eec5925469968a4c0aa33cb51116d515618d8bdaa0b3159461a44198832346ca2a884320b23242a2ac41909a613a468d8db119222034a2a54659556103c54954559a3612ac695806900d6184430b87f528a9518e69587f4a8bf2af45538a01165951761b89156a8af1a8c13f8762a8ab1d843b28fbf015a1a8c14285d3010e199aa04c6a304f21d9a99ac143029a4cd403653eb8c22517430b5335a10201f282ccd2b1f5d37ae9ad834c9b9337ac82c441989321bfc9f5939728be210c42385910b32346c2558d2b271e01a403587210e762f0c20c86150c5a3ef49c7945488332cd49c78153010601f41449457044e4cd40e981d51b9229d420c8aa69b933724a045335a8b64cd2a30caef1612512462d545f9a36513c2558d2b0c2e01a47df87211c2202cc424545d832a4d6aa2dcb351665516625885b6a8af4f24a2acb1926ba2cb2a29ca01154d51465868a590bd22b8a6e4cdc928992cfe59f8b4514f1513e6958610a89b2ad42048ac8a6732af456884092671512655c840915994fae68d8db0a7c300440a953a98c2e01a49d446e785160b6c373884885f34f8425282f8a74b22e45a8cb510f561e9c58d4b51963a1ed459143b3871a0d2217cc2f927c24fac2cb84350916121c5a883b30e7a165c9d28bbf1e860fb421b943f26da2122651cca301014f865a893e10d7a1b2c86b53e19a360eca9b6c31927c12d465a884a526d950fe16882cb05614e962cb944927494db617c8b5126da4fae24584870b2e1d9c9b58b6b077e18640cd93eaa6db0ecc27484e5287e2d442458485090e165c17c84990dfe10d49b6944f27221f94989944d08420054328856ca89b2efc1f6944ca89f4cfca25d30726254db637f944b26da4fb69c79313966a2ee698a939926264fb42da8b2517722ca2a26c8e9114d4db62cb936d0b9d512e21580150cae1f842b654498856195c00a5447953e0d9c543543f96a2122c24382f907662efca1f944584f61d9aa1fc2f907662efc39d872109ca2d4424284870b2e126421a8bc307da50fc37f84372722100416882cb05620754a048b17165a2c9453a8b1f22022a9aa04d32b2812305c9b854438bce29aaa04cb19161e2b942f38dc8a74b4e9430c540195ca2bd4a049400a88315b400a543f885610b400a86570fa615b2a1ec437086b066c21a54338d7a21229f0c31f04054cfe329933ea79f0c649f04b5187660be437f8d1b0d7a1b2c26984e50e361cd43968b51279d4f9e9b5827b0ec61d9c28c87eca79f346ca1993e7108e16442cc86050c0617f49e7936b12f21d8404087eca79f4e443f2856d177e0fb481883c911d20b4413b8423279d4f9ea1b936b286a))) (q (q (ReplayFast.packedGroup 6 0xee43b35303a7ba00b28c9c31f29b144369968bafa6061cec0168baf232653ac08886ff115a4e4424c83cd07ca4432a34d46914dd4436a50910ca8d31ed45385303805a4c748c9cdb1005a094c2338149029e51fc18f801729d62ebc08882f90dfe13a427584d3267e4d44a36862d0cae004c13e91930362035c97d930328d204a4a378dab10e153ae129802d0d7a474ca3f54e98c22184c29a94e7829201b2a6fcaa3081e2b32a3fc02d04a64f4c5aa8dc7133a215c088896b22f6213c66e5377829e0f2a996c253005a4cb49454ef1864221225d7c721175d35de2b3856b0df92ebe38d8253005a04442558d2b09a601ac3948dc70fea1844103931d0dfe195c5d788451aed2ebe5d7869f26ee1bac7784baf933a25ac03f8959003a215c5d7532d87da22b2943c27703a53cb618f94e29aef212418f8f2c84a700b408884990b32094c392932d1a561cf46bb8979250d35de996811104a61cf439b87250b2200b424c86ff1aee3d0c993948526e251fc5458e2d14e151fe9b2937110a22d449938f03111e361c918947f116d537655290f714bd521658c8a771c5a2a42943c96b12b24a1c716894e9aef35dc129532d8e62094a993d32d16394966554896d86123bba129c591005a044424c86ff29ba25b49a888ad079a0f94129873b166a2ccc886ca7515c62c5c54781e321d24e648864253805a22b4452896d29ba34ac2cc884304a61d843b390591186537a129c02d04a64c72121c24305b5094e24c8111108e1664a6e859112da4d4401692590e7e22b41f284ab00d2035c2748d2b10860be437f9327290a2cd40d894e903a6094ca7354e98e7e4d4437f824b29cf3d249818b3315c64bfe5798c7914b149664ce896b00fe2564040807d003a2ebe97f8b6092db53740168721263a12ac03581110e52081c39084d31a56166401682f9175e49644b58959003a253c87b896ca9cb29d458b8a8f21ee2c92a71c07f010201f49e35233a4662a92a70cacb081e2a82a6fc3b90c2949664238843290a537c7ae925926ed537e4238843264e0f2c0e9860b0dd6234a10dc8471086086aa6ed3df0059536614183caa6e32a7c564840f26e14f5e18c869f03da08749bb4111805a0c6417c86ff29b215042748d1b07d21b2c26987310786391c1a68347282e054430087e701a6044413b85d5260e4f5aa6dc34d024a0d1a10dc01304364ddaa6ccca1005952160a786592909535e0e486fca9ab215c71754d38c160f2aa68caed14ce2bbc8808a98a6df2b745328adf22022a5a993c3b904fa5214993936ea6ef4ddc009536f8cb2004a82cc97901022da63b0947d0fd900b6016906f1a36229445688e316d23bd42554b69a0de346c01688ad07fa41d429a841907f6229447188e110fa530424c873d16d221249f590591fe92da6392873d1a824e04421859116d24d94a26885126de5344655544da89a4dc2a68d47f19f333e455954cf9742525ca4c94cd956a298487b8a7aa8ff4c7c31c8aeb14ce36e45774fb7810e3eda724c7ab17152da6392873728fa39243b0920d0ece16645b4808528fd532e3d586e2a9931eac60f54c796a22df2a62ca5d174e29e2a61cacd15462c6c4fc8a709c9351f40318e489a832afc5908d4114ed530601688d5114a229c68d8bbf05561af486b54bf962229bc5658989151152e65398acf13da2a92a5bca6d159227e454f5059838e3d323aec5ff11a641643ef875d06060ac2a58cacb08062a82a54c5810bb63b7a837c73100593fa65328ac11fa727e454b4cf9a0de29aa658c34d068e0e4c0694419908e185c3fa8ec4805b1bfc20c86bd0d9600b427484d30e361cd43968cf9296e4e44a4f93910c522efc2a0800b07f623a4658859127ea52e41a3835f0716034c05285d50ca219542ff801128fa21dc3168cab26cd32c659a8fe9109a2b745708a6519622a5a67cc4190e6a1c6c37f94031fa64d4459a8cf9157a2c7c53a94bd15a133e6a0194b119f252a2a5ec9ed154d52ee5868b2d18b62bcaa5cd3f5278132f64498639197952de58f8b2d16521eac99b54b5908e4fd2a59c871070652a2a58cac10b6a2b0aa57c86f295b2b8c5868ef315e552ae5308ab715762cc454954a994ce16d4532549fa81a2e84a4f540f9c662b4299ccbc326714d6655f9359152100b620c802d281e22b29a2d34510ed529e3d58e32a94b4e447df54a39126433449688b6a81f1bfc38d873509524e4483a8beb281e5286a0690daa93f29848258a7aa5ef2b9497b8be4a93b1a246e05449917651243da9492a91318b4655ccab29122ae2a4dcb2b165a2c8453b8b311551526655d81d71519525e55c81d715155256056803aa05b40b455f4c2f8b2230baa49cab708122b2aa45c199291552469918b2ca917064430a5097a12e2b92a44cdd915754cde99b8abc82cf059c762533797ea2a9a031c51900c54c3613a90af85d60ac2658c371196100be28c802e996b2acc31c8aae98232a441bc8ad2925b42bc567444582d63b12016c4190d7a0be44568db1005a1114a44846702d624b2233c6130c2e195c61a4445805a106445688a528061af417c8b85196a196432988c309a62124a2b87610ec62ebc29a82a1088a41d4036807f02ea05c405793510dfe13a4275873502522cd42338c10996b00b45c28419115a500c35e82f90c26216c308816b0a6a) (ReplayFast.packedGroup 6 0x6c00c91c509321bfc78184e502a602140418b6906060a34a4290750562075440a8fb910a24dbc5724fb9902a4cac35a4815a89a2c62272c5fd0222150435e84ab0b2e090c9a0873727e61cf469586190c522efc27584e9238a186c24c83ed288a053c45381b125f621f4424812f06324dd2121c6bd1a5604442a084ab0b2e17f430c8bbf0c52006c00c84eb09d24714269861b05f2126437f8243267e4d4459a84e51f2a054c041818900521cfc40a8b9f05420a7414f88a711b24ea4837822904b20e3ca5693511f7141be9a88b3501ae04a45998ae325fe2a3a40ad3511771139637f83ed288a366c5dc42438d7a34ac08885410956165c2fe86190c52006427491c509a6126437f93910486173c0a98b35010a13945b48bb889cb1af469581110a8212ac2cb85fd0c320064314824302a6020c26984e90b9e2efc8e2861b09ca2e7c15094fc89cb1cec59a9391275212ac00d84990dfe4cac14684e5001641d440a81d527e1139659a93912816506a121c6bd1a5604442a084ab0b2e17f430c8bbf09ca471426982f907da51140a7906f0e7e1f942b6801505d2090a837c6bd1a5604442a084ab0b2e17f430c814f177e0fb427284d305f21cec453880d276a4db235ec6bd094a41baa19cfc7205942be55c8abf156e2aac6b08a928ebb299c5768aef1532084477446bda15e1cb436586bd02220be45df940307da1cd4a19875d288950ce17c8111177e533c2fe8b6b0c0e50caa67c8470c0a0aeaa19d0af094a1cb42fe82f90c320544a19831f11a60204a60c07f0fd14e2642b8b1f10ce2a9a857c731215d4d8656c8b0927122a729a1c3e9063232c2857c72d0d961af42fe81110a820be49c88bbf0c520fb481888e9215e134c27284a523861f94a6084a50dfe396c9a19360a98315b4301860716d54d869b0814f29f201f29b0d0bb00264d82a20ca6504222a5a9ead3cf06320a7ca6c51c3a88a09ec303851929f20aec8e183c6a76b09cca2052f7807e00ec2ea4b6b8c3253e415d8321276927b65748a8518f2293a2fec2ed022218042ff85fd0c5a150417c86ff16d627b432986510caa13a426987310e7a1c942e991c5192e2da49ea93f325ed4d8e9c09362a7ab2ec45df536595c22a3442a9498a5ef4e0497b936526c72c8453b8b2726c62aa29b2d39729e14bde5398b1d154a08449924d73a4d20f1a4f6c2ed022217f42a089ed177e235445383ed2982006400d848b27dd2ebe5328adf15b643dc53f49ed96d60bb408886010c360be424c86ff177e18a46b98fb70032122c97b84e909d61cf43928f03286a4f549f99327175e4d945698a77157e27b45545365a89a4d94a5494d0a90b4eeca6794019b5629fc4288a86a7e7238c68553d587da31547a188a701ae3eb443e812d26eb4c44993948526e24d949f994d0a62b11cc43e846c9ae7044430082f91ae54bde39882ec9ae700b4a7c82bb06423ec25b5c73705db2dac97b865327aa0bb424c86ff094a4ea47dd872926ea4c5442b8d729f774c549d493911f7635ce7178b05161635cc58452f7a60e2cd41768b6b09321bfc5dc84a527a90bb65b582ed05f204443008bbf27aa5004a7a8bb1272e18b437f872127222f0ca7f9391272e18b4a24939125ed53fea248b2ca95f1bfc97b4bb187da2ec2a00c2ed02224f5430d940085db04445df93d50cae196446b84e5002a1f541765401966a126437f938f094a4ea4a574b6ba7aa122c00d81110bfe18b430d82f90dfe2dac5cf802f28fa1e8ca7a80150cb2063ca7d920d05420a74a7e8b691da61ca49d48b35271e186c24c941100164df6474846d06be4df29d4d39927522b8a9bec87128353b4e9c784990dfe303438e88e9282211b41af838b28023b4c9be5401a8022cb29bed38f10e22af45538893082a4df2a7ecfaf114d53ee13d8bbea7ab044430085fd05f21bfc01684e91a362efca1994f9064227244ce8f79260e4f52a7cc31f04ee0f2a088c1110032165c243848b076f22b430b87f510920edc59754f788e63bac46654f58ca2195400a54f38ad61faaa78d381275553be78393aaa9db0f0c163846ea15f49a4857806c85e70bcc2394deb965e37aaa75ce2f14d5358e54b8d6314915126a2488b6a9d329fc0f18a649f772c9458b8b290eda3eeaa52d40d29494db69b68814a9b30fa41e1547f894601b29b6d36d07854eb61f090aea75722ec1dc8dd9246542be13990aea65b2a9c2078ad0a6072b246338a9e848709cc12182b096972d2c4b5c36d06e2298a40ec2231aed18362ae856b10390ee65668c671545018e2cb87f500c651f400a425396162bc45708aa5225e295a088c253005a22b408883ed29d10446456860d12d6094c016811105f218b45aa8dc70c2e1fd40a483b707723d0c1f688a511aa21ec43e88e1109250cc9d58bdb039a1f94981865100260b6c39e8304a6074e0424c80fd01ae13ac39e812d264e52145a89365116e223c72f510d91b6389a72fcaa315de451c52a4baf96122c3c9188d868c1b4cb4456896b04a600b417c860d07de0fb4452806d11aa21ec29a93ac92d722b417c802d175e4434306930304a6044437f896a8c1b25e4306919292d751fc72f8dc7133a25ac51a89c09cbf21143068e5ea8ff34aca374f47863e3d1a8e1c321076a01fc8e1504ba09625aa981cbaf260619a2a37c61728db)) (q (ReplayFast.packedGroup 6 0x18041f6827b288a21141e4550f955e0c2c54050e5a1ca29ea406c73b1019543613d8dbd2a0a2672a84c0810a3d4aee00d86a1257554160f58279056135e60668d78a873144c4bc5339a3d6144c3b351eb863247ac03651d79086180ca224cdd83ee0ac2408d07511512036406879b177e1e0c4088cdd23164ce2406c28d19ba2c7c4068b250f6a2c5ca868a74901b2f0c66e9391163e543c568950919ba00b4a1c880d151e29d45688b1f27222a9c99691d6901b41d47c488a7177e203413d9081173e5412a87cbc30c5a52442c8802d26de29d4568950f297a2af2a87d28b07da09ec6de899d1e8e0c7c84083c9029e419aa86cb8b154d2ef6351831f17791efe3df84b30db9542e21084231f7154268668abcaa0b36f44ce537f84f24dfa9b7c6a10a364dbaa7ec021047553ae0478091089542f600890bca93f152c36e54398f06144c2bd86270a8d4c06a1c8f8726013e2683a88ac99bb4e4437f8f89051a4ea49c8949f19ba0dc454b549fa7221bfca4f83711c5e2a729e8d3d1294b285c2f38a22a93f0a349d4939119b950e61e283c3029250da884c893221134763508d1ca86f09ec03646e1806e00d4370528b977e4a2a9acc5130a8d34d614f8d3488b7154422d50db87b61122194c0c707b60ca27c4d4eb14c92e9e55b87b515710c0e37f90da851b0a34596824327223e245d386950f120c0c36a93ff26b207e40f78bbf241a50162899348974f1cd41468f8915522c84593868917862cac3d293910dfe2e9c53b4f89851a2cb4590824315a61cb45958f890d2a1e2418186d527fe50127c4c735051a1cb45958b21164e1e9456986ff14ee0b9ca1b8f890e5a50e2a1bc28d15a61cb45958b2d164250169228a90a7ff5414a7e428d84864e4439693ff051a1a543c486d5286e2c7c5948abd0f5650140f781f9241a2efc2899349281d501655e949f2a1250145d0549fa81e2af2a1bc243051a1e2434a86d527fe1bfca1b81fb03de07e49068bbf0a264d24a52543784860a343c486950daa1cb49ff93910dfe50dca4f950987ea53f60fe8bbf0cd150de3c494fd05562efca1b55079a7e1b72a82c2ab0f121a540fa90750a264832a81d40d270554060349348a9ff07f4a44cbbf115950e6a7e90750c4e50de47488a4991f2ab4234ce3315810a363968b5127fe4cdc39693ff04864e44a1b828d03f6323c621879d0c5211a4a09838902d2469442394890c25323e0fd86d5108a50e41c48c8ea8732d44a1c54fd91d240c2146d4370e5a4ffc12193910dfe0a3462186c907fa53e4438884d215e2ab2a7cc35f29e23faa857cb5117ea484c54b446996a242ba146cb5127220a3445683f5215d0a369c88627177e41d40fe90310daa23a442188450d2e1a649e08347100e11a405382b1051a021c28f94890c3150de39a9436a8734e44857cb7d215d50de9c886ff28714ffe396830318861e74364814907de40c4a1b91a927fe3152a1bc73506061cb43c486ff286d53c6068834ea9b31a2c36e54ad8bae13742e8549b950a0d9c54e4f119e2229fa86ec41506e243728cbd1971d222702a26c1470c2506060c281810211090e3638242a8974a2c30a88470eae0f22a08c7ab2381502e45d88b724661eaca7043e187c20a8c1e153fb92da2a9a9f8cb2921e343c4596532da65a2cb240ac81527414df632b91dca0b30ef428a8618860700b418186950daa471482593f126fa470c5df866907de01b42898dc720b1470e34a82ab27ce470c33453f18d2a1cbc40693b593e21d8a825d3fb11490c0e39a83030e5a2cb4572884d29350c0e396939116a20c0c422904b164a48fc0a8931d177e0aec2008ecea0971cd418186bf0d321a5c422872d27221bfc98e8bbf07da40c44749439100e32bc0a8845905750c0e396802d0daa4ed4825802d0daa471439687e513e24c745df82ab03e640c46de88e906062672825c02d0daa1cb482593b583f24ed29f6c5991091412e01686d50e5a1bfc82581f3276b2efc98e504b8daa47144f887e5272207fc15590311b7a23a4a0683032096253a181c9f103fe0aac6de859716ee0c0c2118421002936f61908dbca38b32840fe8bbe860707fc15289f10606053c8e2537d8b2e4dd628d84970ec215a45b4536f8976125a9b6c5970c2618440a4850f00d94bfe2568e44a52718b4a3351c5844a0b6c00a4b7796ee020285dc02d0da90c0e4f8830303fd41be1c592929f73004485d4ed3a6d63daa5d9cb2d272252ba179c42105e5205628a80808d7b145400a45fd9c8e0f24168828689cb2844592430385560f1a17cc6970d3200ea088c38d1e9900b61218725048617f408882f909321bfc016885b00520c0c68d85972682512a14ec597002a053c30c402d848604442a086bd0e521c849d484e5005a121431485970bfa121c30c8f950032054c6178b35271e06245df861b05f2126437f8bb928222e7c0059075053a4df235ec1110486139401684850c52165c2fe84870c323e5400c8153185e2cd49c781890106021400d8bbf0a82186c17c86ff0e2e1c74a08800b20ea23a46c787a30fd62e7c14e846d1da60d7c43b949089cb04445df82430bfa150417c84990dfe533c18184d31a564714a2284e90e42173c9f643038e36090e2fe82f904862ecc12193f30bfa04442a086bd0956165c9a0873d0e6e34ac30c8629177e) (q (ReplayFast.packedGroup 6 0x1f54a1d5337a7c200546da4805919620146d8528d8bb22cd499f85910ca638542e852098ca6065ca5651db91ae13b28b1c39508e93c4e2158bbd00fd3b463e388ca80c71a8428d80629cb3210c0a88ed11b790c0e42b83029c5f194c4654d71a34a34761a680d1074533ee2cb8d1c988b10b47578015002227225d9c0f1007520362fb84f28cd7231c90486188a9b194c2f892f701e252b2276c28d17650ad606089b4851b0a349d49391051a0ad458b86ff25190ad637f9391051a203439f8e2f16523964547916314b213b42a682b5164a19ac58f42b5961a2c943b6888f163e1eac11582b515a22efc15182a9113a228c45c84011ae20f1c99b454d901a38bc59484ed164a2c7c146873f27221bfca9d854d0cd733ec44787ab0c5a52442c895408a9b189c5df8beb05ea2c943b68b1f0d021ac4592888f163e1eac8ed42b5834a0ddc3d58a3713ee186c57180c50bd225f408586771e1a1fec2a68185008a0ad478944ed9c5e2c7c4068b2922c6296472c8a8f27221bfc58684ed13761e44314953700b62b8c0ad876b0f5628dc4fb8c45157a19ac2c38c818d024d62335d42b0ff219ac5124c458bd20524a25862d154e31147fd8af2988b164462286172a163202a9bcb2911d22b44a9e9501937618a48ebc975115113b67178b1f101a2ca43d5939123ae4c7455e84ed2aa14d665f889b50d5d13b640691d72a764c74a808591005a22b45f5851326b2185c26c84ed2a6d54ee4068e2f16522c7c9c888e915a2229ca9d953ca3af38bc0168b1f101a2ca43d5828d0e7e553c8eb9336aaa34c8ca15554f901a38bc5948b1f272223a4568930d2a7924064808940978309945e0554d8bda17ac56c554b8b22184ca5680ad165d552675a857d0abe1d82aa3ca850bda2902a86c27b1b794c363139263114d458e146880d0e7e4e4498683951c5e2c7c59487ab22c62c9444795430c5a52442c8950d154e28445fa8401157a0f94aa09545977e227417a846eaa87223ca33550daa1a20347178b2922c62c944478b1f0f564e442c88cfb0c5a5506308953f89fa2e6aa86c80d1c5e2ca48b18b25163e0a3439f930d072a189c5df8beb05ea1db402386ff17e20754158825926eb0b3c0e48228a2c738bc58f880d165228dc4d9939122c64c8c57993750bb22b8c2c08bc5096212cc553907d179a3c329bad30d1c5e2c7c340916326ea26ec0d686290f22016c3b58af3051a203439f932316521eac1ca804727221bfc098812f116e05a441b889315c62cd45e28abd25e212b4a25849909e615740cc8666a6eb0a34406873f26462c7c59487ab272200b4a158abd263a475e1f28bbf05ea475ca8686a126e950ae44988b6a2c70a34406873f261a0e5402385910be2458c146880d0be216447178b1f0e7e4c341ca8047005a50aca9f880d051a1cfc9868e2f163e00b4456942b8b224dbc59487ab0c4e2efc5f582f52a1a4cda717d391285638ba8b1c78f137618a40d68131025e05a462291629c5f2c1c37f8e2eaa7f0f945f583f90a26185c9f58f95025954de7ca85d2a2c715f430b86131a56458aa15c80d1cb24e4437f8d9310e23c442f38a8506ce484a986d30d285620349c8930d163e2ca4568953711d254f44ba953aaa7b1eaca9a553ba4c654e631388a4aa6f203447488a7137618a4454530d9cb24e44857c6ff1f7d3eee4dd88ac9cd72b2c1bc8a889cb30a34406873f0dfe39ac58f8b290f5642bc7dd83f5071254c44568e59195e4cda857ce6b101a0a3439f86ff008e3eec1fa930d2a7222b472c9105215e2af272cc76b1cb13eee4068e6b1f7650aaa9ace33157950ae5928b1f265a284272ccb1f0d0239627ddc8e90c9d39ae146880d0e7e1bfc7dd83f52a6e54d4a9888ad1e020e24a15876b26561bfc7355535a6560fd41c480472a7222b47809535220a0d1c1a7831d08320c6c4038eb51a5614e424687a109e60bd4a8a811f04520b54236553987120fd45df81f705ea54541a3831b04520b54167846f113a0ac2a9bcfbb051a203439f93910dfe3cac986953107121644a9995370d022c1c717ce2f15b954ce1fa8347069e0c6ca99553787ea54c445695358ed639aaa99c3f5115a1e3c4dd87911f1a033c9f5851b100d3e360a48f8d23d554c61c483f5177e18a40fb942aa61b0e241fa8047261a22b44dd80d1035a05ec0988f610be24bea986c64f07ea2efc44e81f705ea5454986950504513eee14686ff1f764e44a2d424b9b9e01a47c483fd068e0d3412580cf02d233bc30a86a30eae074a9fad3f5115954be18c83eb19424fd698580d113753eee9c886ff1f764de2901c40123613eee40688e90c9e0a3439f86ff071e011c2f893f5240612647dd53f58c9e164477f88a51152195478083eb20ea06c45ee93eb0261480e2f88047071e16443138bbf20ea07dc1a38845063a0c6c9fa8b770976255e2be84f28c9f480c8c34181920623c44ab88fb0c9e01140c0552d93aa0962a95c28303a554a67a093f4aa4f23944578477035a322aa57cae51a6e2bd299cc201038e070c99c480da7222034a578b2ca50f0c7c9435525863e0f2283bc19b20ed548e16883c4aa4313f430a4dd58c22375430a551f84e60f0aa8ec581152d546e3cd83f7115d441e00a9106aa3349a42108472aa2f005c0695515871207dc12c55139c223bc2a88cbbf0bfe) (ReplayFast.packedGroup 6 0x227c0a3899d1d8a05a418d81ed06993b16181876b15a22af4553840306224e245718b1f162e28dc4fb86ff151e2d148478af3166a0f3c18893a90d023f6476292f09fb34ea46ca80c11fb1495699a94871f71423e59b94ac83770c0c5688abd09da00a455385130266373c5718b0d0e822c7c58b8b29146e27dc4d986ff0d461d4c46993e9133a22b47c48fb9013a051c1e6954b07fe2a3c5a282b315e62cd414793a903763f643128c809fb34ea47ec41bb88060c449d486810eee15343128903122a3b1435a81bb074d3b162d0832c8a9b4ea47624257977e1e44840861b06062b442768ae327522c5c55e8029146e27dc2a69567211e555ca39851b1f722674406809d154e095c5798b35151e0f3c762cd95018e3b144da8e3e9d8b4ea469b454d977e1e44840861b06062b442768ae327522c3458f8b1700522af451b89f70dfe1a84469899d0802027412b8a8f214a29642a68af3166a3b147eccd95018e320212bc4ed0e7e3f6412b4ec5954e1004350908115a22b8c5868abd151e0f3c8528a590a9a2bcc59a8e3f0d5a34da6f5c42708523ee25c4d351088b3704579430380520c0c5c48243088a210c76295611e563efc5df94a11bd607d4a4087e89f7f1e7c0f986d49d8b11142c88847108613b401483031712500c12188cb11a6528466c8ec51f7e310c364879d113e49541a686151af6034475a856124e13efe2cb88430daa07d49f49385085d3b1642188cb19b2234c423940303f6482436a879d113e49546bd4cd9977e22740fe86d4888b00a41818b890dfe3b14ab0957f19b2184c308856529423efc59a84449f7f18447df8612a94313b45c4957f2806215c37f94a099b300a4abf84ed06062e241218ec52ac21bfc5df86270c521e7ca608b3519b207f41fd86d5108a1a5c1a6943f26b61862a60d5611b6950fe2b2851e9d8b13b41818b89298250fcabf8ec52ad949564568c430d9255f2762c61316721bfc46991ed088b4d6c92a84451d8a22b436494f910ed5606a5c8b1ca4ab1bfc42486bf24aa21daab6cb392ad955fe39a8b88aafb05a41a6543f89da2e24a018243177e1e7c39a957d07f607f436a88450d2e1a64aad88d3069a0e8ca1f80cd00f955f61818b8929821cd459a956d8dfe3362ab2c01b0d2e3ac2a60c4ed28063cdc40694c10c2618449048fbea98313b44068f372806189c31492091d852e2637f956d17114a360f695649e5716642cb939d29812e2601483031e56558437f8b890c2618442b28fbf166a4ea49aa4db5a4323b0a5c4cf2b060613b437f93a92ab218a431388570dfe48645c48db49f7f52b47ca80ad00d2488c25d851e9e574ea4014830310ae13b437f8f971f7e4a34795545b959a0db455153b795da1e945784fbf9f7e00a439f8bbf07f607dc42b84ed0dfe516c857cbbf11963cdc406889d287d3efe27686ff215e3bfc46c88571f7d4a3630994ad101a3e54aa58f01115942be42b84ed0dfe42bc44e928ca41302149db50af89da42bc46c8d0a9d8752b46da85f11d8603da406d2091e6d054e04280190a2a054c30c43038052203439f87890d2a090c36a93ff281a0c0aabdc6690c260aacab5c16b00d90c0e014880d0e7e13b4a0186950f12090c36a93ff0605203639a93a910ae13b437f880d11b24a32406c8570dfe55ac40655798a263752abbc6ff2771203640688570dfe55dc30885130e9e3e247df557789da20343ef87dd10ae1bfc5df8791005a42bc7d9936f28b555d6a1387592abd4dbea56936f01ea325a857c857215d518e59a94629667215c599536fa6de00eca56546390ae518aab9ca9d152e29e45128a42901b13b4406957191b20402406c6ff2ada2032ab7cf890a261d82ab6c8572ad71644a2d51b7950e1a04544487190862efc30189fc901b13b442b86ff166621c459a8fd9167d095e32784ed177e189c44e88a103ee00b4840956b010a15f48db8cfb00fa0c741a68347019a095c406556b83ee234ca1fd43f085d3f66327934126de52b479b8fb31fb200ec18e80ad1e62184c30c8753177e22840fb943eaad3282c4da55679dfe2efc3149035054248926f5c599108e15949ce861503ea37aaab2cdeb290218542b287e8aac715a42b284970101558604280830fd1557e30c940928e148662b49218aabb02b476186190a6e184a938c5f724e1556e42286bf068d463634a918ca90f515ca43807e9cbb1a2472e555990ae3caaaabc51913f9554eaa988cea51b4a34599555589622f32aa9c2d90b224824a568b632432325aaa8c18d032e04baaa7c38903da0d3a9fcc38927f136d6a56933f1f2a12ec6da554185ea11b2a9ec0690a8a3752014c72d005152f658f9389297954ee29b8618aa6f2ab4a208c69152d542e52e82111511476e34a936b231b1d8c11786d4805313b4014886f91ae496c402cbbf0f364632014cbc310de13b440280291332368a402c86f09da235c8ed8af315c616049a893a9157a2c7c58b8681154e0c444028da31192506c592944b912e2102a0dc2d1248e17fc648480589da235c553840123b61bfc402861b177e32ec5478b451cf32cd458f868115e62b8c2c08abd062228dc4fb89b32836302c73c4ed191ae3b42a1dc7d511994f8631d8bb4a6b3004c00a8958a3b7194c9ac486f89da476c9d488570dfe4a3443753598b2238bca56937d0052))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2454a8a6304223932ac0d5811575561e5649585a1ee298a913d2271519560e5758a8114ce43dc577557f950e1db4545557d9c5255b29d3ca8714ba3c2c53e48819e56044409988d5119e2e549f98d1f212a04042148e6d0aca157c9d38bbf11460aa4aba8881073201242798d1b0b2e054aabac88708ee17d40d7556d80321664a1f8618aacf04cc08888d526de193c9b29214a74f235446788a51e024e9aaa5c627177e41d415688a6822304cc3988110a6b340c45e09074822304cc39e8110a46748cc9a7422588ee4dcc0c68076822304cc9c081110e6e36ac9dd82251742298454994c11c924d62a9cca9114ee0ccc52d549395122c1c5298acb29264292a60cba1156d52b624f890711fa53f2a04ca7721ee2c9a725d29f15e136ae55a8a87163236ac0eb422590a6214453f411182661cf4a04938102664dbc1128ab716422c445508a6f11261054a56811116364d943b68e4b159552b69978b20a81304cc9b794091639529e4498c94a8131cf411253a7a6be3752112c13326de1bfc9d3822526ca50242c894ad0bde092c2e7848d0ac23e5628f80690c4e3e543095365a7e6238c1c6909507ea32645df9131245b0ab49169365068d30065578abf1566300455c54a18eda392a9d3c13326de04448ff93a72813502455f8ab514c239245495409a81251c65828b0f14d6392454e54099e06343ca3894091a821eaca3c8b8b153151e63d586391a5d51c6a538a76a8132c6498d8a9f1f8f224c6334d0f95a62b0c4968fc70c72343a9d3cf0315762cac98f94a2a6df238465d8bbf24e949ce93988a8a6cb02a4069475da61e1d729accb2b10be4c129a0c4011afd4cd66f78a64a60b4d9459552f1897e12ec28f824aa51b0b541145271952249565728af51bca296a913caf115c2379452b46638d32198a90ac8cf119648247364957807e02044ab50afa8f22c62847cb510f4a2c9a7ecc013274d08965918b2b14e640e455241118b2204cc2f785cf097612fca9494ad26823ecc424824b26de0894a2787590ebe044421882db060a0a94153834c9f2f00449ac4f2b8e6e04ca793c89310813b0e6e488409cf3070401e4db59e4e2ab267dd305163131d656f87b515c904d618886810b021abc24f849d0dba1b7c7a584b3042e2f3409a8b70874f232c1d388ce97831e74a9c492797ae3ee22a6c8571081101e1b18a8e874f4864736424b8c22485430c413382661cd4125430383f20ac2125c30314ea04cc276940315a252f455e413d861621545c4413386062c5c1258b25157a225c099813d163e1a0427688d92aa64e2455393a915c6370c579424b826655c42764133827a00a439f8303162e2af45948b1f146e27dc4d984ed0dfe2b440998b252ac22c341258843108e16442cc8f2b15c64d445798b35036e0e9c203928d151d101e3b689271c8a101420384b31a7e2dc4514906b0c910e9e2cc8591108e15fc4218bbf1fb207ac4679481085d092e181802902662ca455e8b17164a1db444b8b1f1d8613b4014813306062af458b8b25112e04f4ab08b1f0d02189c31493a915c62a9c6da8e7882670c0c568813d162e00a439f8abd16522c7c276854d1086211c2cb85910b324d444ce8603178207b412589bb26322a9c7c483cd0622100c28987670c2a099409983a6978326740db8af30fbe1f747dc817d15a21e8c3408abd146e26cc37f8a8f06160f3c63a4603977e180c3c894088a9b0c0c09e84ed0fbe1f747dc8b1f162e1a042a6864f1f662f8c44e8bc097c7373ca388612978313b401687dd0fbe3ecc9b793511f721e8c58f86ff177e2f8caba454d86062b4409e84ed0fbe1f747dc8a8f17822c7c0148b290a9a2af41858b1710a61a045c48ae28a9b2bcc55e8ad1151e0f3c1858b170fbe1f747dc817d0f461a0451b89b30dfe20b42a68dcf0c2605344ce81b718eb2a9c5a2840304ae43eca83454d905a2bcc55e8ad1151e0f3c1858b17146e27dc30d8ae3166a2a9c5a2840304ae15325f1cc7519f52f061818abd295a03cc52c8b0d154e203620190a4827b13b47cb8303162e00a4594813d164a1db458f87a5157a225c340873f09da1bfc5689227101a210c2bf88470b2e16442cc88cb166a4d444ce8fd9124e2a3c0f686df17822f8a493c897124e397409995209fb32b8c9d48b1716522c943b68a3713ee186c5df862911422ee40f59319151e2fc42d38ec5818e0ad2406c02906062af4594813d162e2c943b68b1f112e2034761c1bb0c212036276830300522af439f813d162e2c9458f88970d022efc40693a915c60fec0fb8aa7215e39e61888b88901b0c0c58b8a8f10a613b437f8abd027a2b4430d86270c523b145538b45080639e44068ec29d8b0c0c55e813d15c60c2c58b8853164a2c7c44b868109da2e245c2d2091e6d06ee27e8e5c827b00a439f8303163e13b437f95710376210c42385970b2216644389351133a04f4ab781ed049626ea09ec8d30802165c2cc899d0b222bcc43888432ae22b4457193a9162e2af45948a3713ee26cc547830b079e48245538b4504ae04f47628b8513753b169d48257115a420477a806d170b056c640413d8bf21dac3bc8777115a1d8c84094571dea0994036817d02b6240c492813c84af039c1ac413d827a0e9a0ddc4ed04ae18442898613170a373c014873f06063bfc0dd92551376) (ReplayFast.packedGroup 6 0x554c30c8eb5186a158427c4b8b9102089447184ef08aa0444731938b16a2530455b8ab515262e2c9788a60a98356dc9c5cb2116564e2c978c5ef1835398e47192f11cc62d44993cf0316f94c165298a4314a21c04aaa91baa5e34cac58c8af515ca2afc5939097155221445b651e18b46160456150b195ca2afc548885513d92d5e5678409269d27b652d8a912b1e2b4a440c22511c613bc22a8111270222044f6956d27764c145a88b57292e2e84a608a9314c21c2481c4b57ab6a2ab442a8a7a93db4e04a42839b19964e5c4f695b7156e2ab455a8aaf14f63a3c54949eda8024cac6e49381272e2bd46e08ae491031154112889d177e186c471939709de04444f6888116ae07e4600c39d1e9d2d5e2c886d10d2e17bc2e885cf097e56c2440d3111cc650cc8588e4d0b02220442a8a85148229e45ab8a9093db189c30d822511c611549cb84ef280222042c889ed0ba24bc42e749ed88aa13bc9cb822511c650042f78880844b11542778111044a229477f88a9108616444428c01284a2f049ac8c4302d635ec9ce90a327020e7473181ef286642c4369849913da531c853ca5b214e2a42600c1111dfe221445288a9055e165c2c884ef1e021e845ee85430a7e375404284cd18023bd41c98391233530061cc83972335089622a939709de044430d8225284a4d6444185ef0bea220473194332162215454491e11521089627784550222089466093812b3e5212112c4ef08aa04441128dbf26ca30ec9c093272a7a300455d553da70252e48478b7d27172c643809362844b186c22a81112a7a089461d938aaa732c545468a57066629ca9e6d53916314e2ea009381272e4e2c9e64225977e4fcc15482ad0c4e2fac1cb9545044a096aaafcae115e2295c552931f225d54f6a008455272e13bc0888c3b11034e049888e63216250cc7268581265e169c52d80c5152113be08888810163238490a88e119221e0c4538bbf26de0a9c40c87cb10420aac5e1888511060e74277825d0452180c35180b0910323840888881242b17d44415101a2022c1a440c8e11c1a4dbc6e48455178623840888e6328662204682d0310f2622945df8883054e0aac41084e31c1522065e1936f11c234143148bbf1916229c15382ab1102206465487ef05ae096c1af95a89a0b23844528eff1152322c3cc859702d6221425586151af634142b0855904aa13d2766ca7921222a42731caad15662abc9a38abf148a2a4c31c8df6910350049c08ba088ab044446a88852aca1154327838d2429115608888d5110655942f7888506be2e5446782d908021e8c22a91ff085e05f40c98ecd0c4e18a45df9309206a26ec1e682a12abe1d6462985f528023724987934f1cc6393453d88811525398ea008dc9261e4d3c7268e6328962a52731c881148244e453e4881983a398c12b8a53148e27fc52886810e022202726ce4d1501308e56c8ac114fe4294524445582222354ab28885119e2e5490a8e6d2ac2308c9f983970732347c227855f0aca54f402488a909ea55f422a8d1b0b2e1862ab2cbc326de3b44715811111aa220c442835f172a233c16c84011b9210bc0c99565108656ec2fa95b92b53500498795a9152e2a5453c8a43079e43e2ad4d4012b5256fcade8ac31afe291aadfca81226e2902aded32b2b7a0f3c87c8a4aab7b398c52a88971b8156a656a95a914fd56ee5e0879318a556e65578aab14f6291451c8a92a35f46bc5618a4714fa35fc54a51afa89646bc1ac544b94f22a748528a42a35f46bcadc944b14a956e68528e6315d13d4e7a98ad4aacb4df47688eff0c32559431386292afa147c645801b092a4fbc6cd55b796a256d69c08b7cab671c2437155b18496557461a851f05f256aaad7d1a703f6098c12f82ef045156b62078a10ab5714e43674b9da6222e728d3c1f5234d4a860fd92350da6129495055a99afe29228e3c5f5238d568ead18ab88ebb2bb45788a670e121d72ad3ca551dde294aad2c4e31041568e31c8d88a2a30d948a855a1ab160dac520558f879e563aa3ed47d045e1d9aacfc39b110933362fa8ccc9b5b2ab456c8ad5158236b4572559d8bea1d32858cad915822b9453f90b11491566e1c990d8ab33482446955978d2e1b3aacaca470806290aac9c1c50da1564689c8a4eaadb0e6c86c55658c26186429b851f2ada5592ac7c30b21f128765288a1d14d944e62019138ab170d841b28a46ab132b045249395152e2b5489cc3112271559e30985ef019217425eac31117a9554e053816901a5541e69f85b6a2032c145878a6b1612440454e54318a8a14f441050b995b23caeac68a8482673ce4093411182661cc40884e4d955e2ba456190a514950446099873d0221220687d8f4b2a0d0446ab3813302222e5446a88cf05b210047959553110237249879215085e064cac08ecd0c3618a481a83cd1c9a42e42fa94312b165622ac6cae91bca293aac5cfa31bea29ac8528a3eab132b0c5608ac71bf2291a726c13302223cac44088d5242a233c5ca82d9085e064c7268ecd91aa2e54452874f0c293936099811111aa221c1af95671e5622045ca9553119e0b64217817d2412485420087a30dfe189c31493090afa40d42668d1b079a13cc02090b9261e56046e493571c9a37d44bf8a0314da297c533825721f63d2c69f8eccaabf557c42187669c9b)) (q (ReplayFast.packedGroup 6 0x236c442835f235e32443c187c7177e0bdc40c51af879e2154185832521f256548d755bb9582341456d95bb2b113416470872b1a0956eeadd959f91c21ce4acf55bd8e6e17d473255bb93122992adbd395184556d629f857cab63428c55a55a9a19a2b92ad0c2f503f232f269ecdeb119d2f8e6e7899d0b322f8a112c0af15c6215455e8b1f26a204441928d3d0cfe1a043448b17164a0894a018789088a2e8436784a903f22efc9a44d3d815e2cd45718abd1a7a0892646c57b191954a642a80c70c4a169a69ecb0d15e6160458f9351146e26cca9487f12b42500c59e8b172a8a34f2ad0cb2d2922529aaa2c855203a563c478906b018e169a69ec58113ee28dc69e8c0b2a8a2dc2ac7c77903ca2fc2aa2c7af0dbe085c553552997862ca2112c0af157a0c94112499190aa264209ac8510269059642a8164929721944a553bf90aa563a4d6c705135948ae45893be9e5b0c8479648a391463d0a8fec72d23f94876396921c87e70fcc91553d98e124f62a8dc8571d41423e3f8908e9c5f1f5c717869b134231fc465865d00ee1bf403c82d10ed24dac29c91f8a5fb21941ac80e901ce4bf24c8c377132104d6434813482cb312c0b2551590d237024a5c08f129526b635989ac9903214c64053efa4c64fba86ac38d21a9095e43482569f1b3e3403653ab91624eaa8f9c85123e5541e4308c949a8b00dc6a254f990aa36524abc03912ad52ce42b94b2a9db0dec6f34b3f8bb62cfaa4ecdf32a893cb64228f2ca9031084a7645fd863217f29c3c191270d4de642b9378a0ab215c82a535d90ae4d7299dc69f26754a6e42b81d6a5230c6494848a391464a6a91ec06b247948ae033922aa257176c89551a39096468a2abc8690aad445618c91149aa30c946a84b5f90ae2d7a208c85f082143e642a90f899b333649ac47bf90c21efa5bbd39d16ed4076428901ca86753e480153d580d64f529f4c19b27d125f62f4897ca40b006c90252178ca6485a67ac72119e9470643191c0998f178c66349f590c227d260cc857183134461d28d109a77215c69d433190aa0cc2997c8472a513c4e3ef8f12a6130bd4a8a508f8db2423a93bd3091b9d47be18d92769d37215c74d5195909a39828c7c69323dd35563818d548b6b215c2da4c3190ae30c2499c85712651e1635187848677215c19d4bf790ae2fda84ec85710e921ce42b887297cb215c5f24b6190ae2d827eec3a528653efe21d95a09eab2394a8d45278d323efa22dc52708b52d161928b449def210ca4041678312059a774c189231d36162438d849be70abc8ca4d3d8c7641f40748aa6997b0e546f949c5a05e1282283c66f0895120e0478091089911163c4909c844b08940578b3502222c7c5718b0d15e62a3c568885506160f3c22289c5167e141c33f868109062c5a59fc8551fb927165a28a8e9297068433795068f8318ec3dcc1a10ced141e3a083cf06162b8c42a85f9056a1a54241c7891ea90ad659483cf06162b8c42a8af3163e28dc4fb89b3167a2c5c15a80c106590ad61e7830b10aa1604196833703ca077415a84550eee320222ac903129623b425884831816141a222c0af088a2b8a112c0af044a1ee2208c4110f8222fa112c0af044a3b443c18b3526a20444440940d174211544e28b3f1a7a2a124e2cacb138a364c56449c58d2a427436781ef03f212942548bbf1dd2271259fd40d167e2a0465e8a909dd31664abd4b3f86f23982440d35115a22cb4a4890cc844b02bc11287b9957a2acc5578aab17d229ea277c7b9042e3ba2112c4ef015e4d441128ad1159629f45668ac3109a0c2c44b949c844b02bc1128881109a02bc59a93511a7922060578445951e215458f8b250d12225c9a8830b088913be0578ae308ab2b6456a825595822fa453f4225951e2a0459f801e815f0444277822508aa02bcad185910bde1744444824b233e3ad469584fa815f0444277822508aa16448ff85ef0ba2173c4448883049612ec75a88811a56421c08b839d0192095477b8613177e228444e950505624bdc3af80af1e61220634a878921ae3cc405781c506451156112888108aa3c0c8ff84ef2b524cbc55b8ab3155e2aac54987ab1ab54cbe781932ea64f1eac99355a99e062aec56792d9a63e43326adc6392381333634a87890d9e12648ff8ccd1ab656a449690c30f56102496c4d5ba6222ab45578a4514f621546ad55a99e0647fc5be54c1879e38faa15c7ab1c662b1ca158ac2a65f224ca19932e999b2d5c55d48818222220466694c0ab471a543c493ff0da1530622a8a5b044a2bd48ff8ad329822afa440c455044a47fc781811127765674858422589de11540888881044a16442f98ccb0ba2173c9c0839b072612ec25f95b1290908960888881199a08929b1cb2126c61c2453b422588aa568c97884ef08aa089447195b72b473724781939715ea2b945908b2715221a24abec8551b81559e2048e4ca85718e4a155565913e3e4c83a555f950a29048488a7891032204aaf85912acd557e11284551e06238c277953d16a22df45598aaf15763adc55c5555aabe2c2aa9ecaf5298f2afc52d8ad3298344e4554538b8bde1742978cab71566568c5574b8b8a721e82440c111110233345c54e6390a236525c5c881044a22744508bbf09de04445c581fd0da21b5c421884526620d1c1a6804910fe) (q (ReplayFast.packedGroup 6 0x1db47858cf314cd07a60f48a85153a193c9ac831116122c1444b885126c107a62c0930f03d2193c9ac8cf32262089454a8acd15920c4444b917685db29445e58a9e844b176c2c094b9044a2a8c54f8a5f056b1c043b68bba844b2f2c4fc8a3e83d3176c2c08a7d14f227e452e8bcb1ebe290209ec0af0c5a04f4781936f21ca2a4209ec0af0cae196446d936f1a0a2a04864940111361f54a0d8dc914f2571c54540b1815e18b40178ac115aa29fc43295a926de2354570864f26b22b7c56d87a50eda2b040588f0b0e7a2992058ccc12b1100be0588b1f044a04f433f86810d122c5c59281e9056a3edc3c48bc3005e2da4a1a9404856b500c58b41e981622c7c09e8689164a1a0458b867f157a0c2c571885513ee08945688881079e195c32c8da30fbe1e24a2b94732576267404e8aa7168a100c4fc895b03d238fa09ec0b1157a0c2c5718af30b0221549a8813d056a3c9c59642b586164d4457988d92afa225c0808b24827b02c45718855157a089456883cf056a04f444b8b250d2a1e245538e3f03aa111417686d4827b02c409e8ae2856b02c45718b0d15e62af456882250bf22204790862d227e2cd409e8897168a0ad209ec13d15793c866d1830b10aa1f5446b8aa72a2a225c5928e6fa83626626d6c3971e4136ae58c8789164d307639e888296af280454c445595a643e452d4219959243e452840b1844a18b422a882f01622bb455b8b5715960864497d0cd1641086655b8b5715962b7432b865911aa307404d8b1d277e294c10c90a31621095e3b588028433269c56589eb105e0acc41e83250d0e355c3ef88cd154210041b0825726ae2fbc115892f043244d2058cb5701610d0664a8ae081630d04340882f106a18b40588abf156a341464a8aba93db1e24222822f0ec502c61a08325104e20bc0588ba1106a36b4316818f064a528c4f640b186821a0441783251a0a4cac6d5873901610d061a08b57a84a47fc99543418cb2195c34486810cfe2d5c46a8e6f156a2ae49a583409cdf4bc446a86890d0219fc7379595214623543408a9f13f23d7c53652f191aa1a24340867f25e250b4acacacd26962b22a16c6890d0219fcaca934b277e29529a5c7890fbe4dac46652f1812e4efc4b44e6f8022005400990a312b1307646d867f1a0a4cac3e38c910f0650b44664b578cb2195c340867f26962b6c50e87df11aa1e24adb4455844a115456e8aed156e21542c0830b16ae2c847818f2696af195c32c809b1cde237421388cd0fbe2c6c5ab8b1d15ba30749789425162139be55b862d159639bc99acb211e064332737caed0cb2195c04d8ab715960f3c1858add1cde4cd458e55b7919a50b44525335956e2b2c9df8a5311aa0c9455084031ebe4d5a978d0f71ebe29ba737cadd113610045508a3906c2294c682959f162237fc5374455844a18b422a8bc31cde3c0c9788aaf15ea529c57852f19cde4cd455f91ff25e14cd699a858110aa39bc781830b23fe56ea99ace6f1e062f0c3168aad15c2529c5724e6f8cae196499a95b7183938a62138e6e983b237432c86570c5a0c9484a8fe308ea307495a4475a7e647fca1288dd084e2334166847508e60e5c5f583f71be6081c29c8ef7165f185c7148b2e983b30744b455c197962a7299ac8dd143a109c46682cd284a4fcc84a8adb0ed64cd40d795b7873256c62fa8ed8a66b11d41cb93349ddb0e642fa8eeca857296c747cbcb155130768a3915696af109c44d4a1d80220054ae0445588aa20cc7818865155e2b0c1e795cb1586570c56a489b91b650ea22ac2250c5a287422a8abb15662aac5ab889b157e2f7e3d591c11525226e55d862d0bf222c432b865911aa0d041598a93155e2ab4ad885db141e273c7478f5f14c22f7c62387a50f5a03a444d8b7096af2ab43168a45155e451c5494455844a2874adb8855064a11545d08b57031f17d4023873d1fe6199c0cc818f1ead2d5e42a832513da50ac5ab4455844a2874adb862d0cae196460e84551586572e54c88d513f23d7c533445588aa2b3c04b88d5214617d47af8887152a298cac3835f04222b343ef88cd080231a222ac5f908aa572646a90a292ff2a944fc8a7288ab2354ae28f5f1fbe25fc4fc845514d525fe8ab8a9f14be409c6f784010eda23343ef94c288ab44fc2ed830b080627e412b8a0312fe270c5368e8f0e02225c2c0901d079e2154185832d06563b140ee81e508a9571e44b9514ab8b3d7cac04c1d844a2874adb862d1839570e87c8a4a983b0c9460e8ac31c9a100c54c4c1d983a291c8a38a94ab2b4efc5284c1da62230741b083771485307642a830b183a4efc2c089ff2b2a290c5e2830b096612c497e55b78c5a2b84adb95bfa9462b92792c39b1e4956deadb88d52b7d570600989c8ab7f2b047af9395204e2992adbc3252b6d54f63d28ade943b089450e8aaf15562384adf95c12a7a2912ae0cab3155a2abc55f88e11bf2186c64892f0ab7f195c32c8341133210045498a392b7a2912addd397108154f639b9214a35f0f3c87c4a1d844a56ec42a862d064a28745d0959f10aa0c945d0873901624e5c7e4953c943b341411295bb2b7a236c32c865710aa287456180970b021f544cc941b152a2db45664a1d879e287457492b5149626642008cfe943b0c2c39b83cf0b0246bc50e83cf061643e44c48a3ea35f) (ReplayFast.packedGroup 6 0x294c06d84ad008e0e6c2fa8e2100324d4a4aace69001e3c0ca00886b005e255428686810b02302e4208309153925563df8e69001e50044aa8dd10e02304c6058a0306ea43ca605c5db0b0218e45e284b1096626d46058a5e9ba326dc51d8a7718170dd417381e30b021c042ed8dd1145a0594aa2823b018a47524aace690f7e003c11585810e02176c6e88f032802304c3a68fc70c7202243d585810bb61a043808c0b0456374436e89550bb626449824fc79476264452d47bf9cd2003c6858fc714e62cac58e870503c61a0451989af20a21efc24e9177936a2a927e3cd0b1cd22c2c11585db146627cc4d789910e7a567452b4e699a16003c56a8add15b22b9457087ab0c72060456049b58612103c1b092fc8303470454b400f9a1621ac01788d51fee1daca80818116262c4456d8aeb15922a1c58a87a5136a003c53649b591aa3d7c54f90d514a10606435802f11aa3fdca80876b1a1650040c08efb150229fc5428a7d151a4e9c5448efb151a1c044c18a0726561cf47af888514f229041af81a501c6176c2c088650d5e26946fb85532376127405e93e0830321ac01788d51fee54043b58d0b0bf23f1c0c08ac3159e2b34ac28acb10ca235439e8f5f110a2a54523835f0612038c8a3862d1cd2233a0c0cfc7265623544589401136a2c1c5858b09030243dc535418195d21c044328a23133e08ac39e8f5f110a2a74527931106be0c2407186af1c8a127c259958f1ab2060483e49b59f8e23544da89971436276c5788aef2b0643dc7af913394964c444c849b59f8e50044da50d59472451c2008102a0330b7c3fd4dd1806e00cc89449b58bb64cac46a8c4b203226d44f58a2b163643dc53789911ebe294a4dac5db0b0254a446a88651bde374438090ed0d6226d430d85a111520f346f790d5140632041878fdf0659435639e888506be0cb418783092ad126d66f28649136a280c7af89fea033176c6258b1d13e628cc6f78a7313223d7c52b4fc791aa2b7457087011f8d3fde98688a49f8f2b544328ac115b2285c4c98adf16f22ea45d784b309623d7c54b8a492622562c6fe8bb5034a02ec4d24f3b8bb61604a948fec9d473a8c19081511e751d362fa873d0e993c4e28d829c9d471f7c1408f130d42146c3b443bf877e1d92622c42b1889342e435802f100b2384402918a82cf0d846fe913506b24e4c2db4135917622dc20087a3177904063508ea281630da451e402f816200bc5968abd2922514a017c16701622cd40178a8f26a22bcc55e9403154e2c7c58b8ae3161a27dc51b89b311b22f0c6cb81011a162ca459e8bbf164a1dac14787a5026a18ec074907c82cf02c455e816715a22cb4449840929753c9e3c986d1243a53fa5f1c1fb234e0ba20b3c0b1005e2a3c58f81670cfe1a043448b17164a090e3c493ff2b46090c36a416781622b440178a8f17c6059a790c55b1091373e5df861297c72af458f8aa717c627e439a8a7497c72af45538af3297a29d444081fb071e469c5cbc04705d3098c12f82c90451059e058802f151e2af441d8af317c6225c592802b02ce18b40888ad1157a0ba4497d4bd14e90ba65688abd154e0ba41c78881a2722962174caa715a22af4440913914b203444dd8047125e2efc45081f7068e098c12f831b05d208a20b3c0b115c62bcc0178a8f157a2cd441d8be3112e2c9401593a915a216045538bcb14b252f453a8b970cae19646d188c3199a059c06680d11376515c031899c82cf011c1c7816727ea0d2c1fe907503da44cc28993851ec24bec30b4167908e0c7418d8fad133a049c28d81670c2d33362ff8bbf113a3fda5cbcae30b022f2c52c838f022216045e58a591102011c05c80d11376365430d892f915a0d14497826301062e5a440c64f11020c7418d899d1b9e2efc45092e69103193c1a488a111012f8e0588ae3157a4ea49a88af316af370c553492f87fa55e483a488186960d240f683fd20ea2f8cabc483b91ae32ec5df92731b6107a634a9018816300bc05881e926ca2a220f4d36503d111d65ab8af483d302bc3168a7b150221945e18a8d03d2529c54841e9815e2a0453f862d0cae196446e90c9212a11d40d790d52b6102c6057862d005e02c441781e9156e2b2c4978f27151107a6058883b005e1a044408aaf14f62ad4057862d03d22a4a440c0b10d121a044178835015e18b401788811e4233347e387312b4651245934fc78c5a4e8a666c82f104e02bc5488ba1236e2a2c398818f19993c8605786570cb23c84793c8d50c9e4d649954f218d1219fc8db8a8b219223549a54881a6de34148db42b5a91a2a8a112c681296d02c6057862d005e02c455b8acb266a2b7458380af0c5a2bb42c085db15122a845e58a53027b235489840b1805e02c453d8aaf10ca2aac057862d15264dbc55d813d28222afa09ed36f15762a4c5559347155e02bc316813d14c2089455a81e995662ab42ed81e8844b235432782b5157107a65e5959b148904f646a8cf2816300bc058813d03d23c0c057862d1102089457a4881805e02c40f480af0c5a22045878ac71f8e2a72687ca6327b22a52440cf21005e02bc058813d03d218b44408d0f28f23502790c02f015e02c409e81e90c5a22040c79327298d22067818b2b044b224ca0541e9827a02bc31688d503d22a045618af10c9e4d645778aeb0f4a)))) (q (q (ReplayFast.packedGroup 6 0x412e5839471161540be9b88b189f1b2d4445f4e69863217f41e4806b00ce34d49a14dd190d600bc1f5831907224cc41a481f70bfa1d34aa9499f801e4dbc4cf4c799bd23d324cfc00f133e302e46a864e933f21ac017800f133e210c35086a313692e8e69a8201055636f24dac31907d62e8ca868f8700fe26d25d1cbbf19421e3c7c6499f92aa21ac017800f133e2716141801706320fac8d891ef079205244dd8cb127ce4ce24cfc86b005e003c080c31907d6267c6d483470726554c424810118aa16649c289b580fa10da4cfc319133e080415693e71f0d267e1f58319072207dc1a48bbf2a5e3284aa9878f1f1a31542cb938527d210da4aac86b005e11fc0074941a7b2299249ec06703fa2e1a492c3e900da05242fe488b96562c9c55493d914ed1b6e1c88d308d171ccc1c892348cd70c641f491a9069207f4068806c8b431cc4445447f86324d641f5895508f611fc44e86270c522efc8e28cb1235216640a88dbd10fa3154139943d0dad11fe1f58ca118861e743cf814923d6315488a827d086e066c0428d7a88f71a543c491c5008b1b5401686d0801f21ac017800f12aa011457a800f15862bb4435802f1a0a11fc207847b14222bba23dc6950f1211ec82588a1177e09eca2293e70a4f181c1e3447b8f1219a4031847b24c511fe54c8045801e21ac017804512aa2b2c435802f1e062c8429387a31a0a2d4434a87890ec21d8c289827b08fd149e5838b211ab62a82022c00f10d600bc0228d0512aa1684595852716a116864aa8d050a4e423a2cec769273a19aa293c7890d2a255439884450d9e129425491c308ff498ca44416585760a1a09fd1fb0d9e1b5c27d82ab053e149c34b8dbd0071037e20582df0895028e0d28377018a176c4d2404582ca003c435802f008a028c06f8a630e12341456740dfaada2b1c2c08a4712aa2b4c31c8df71529028e56385db1426263c53e88650b0225545698639011216dc25680a314c61a3454a830906c603a410880e706ae106c69f40a38e62036c0518a471a0a04fa051c0e31529011643281650b02003c6e887f122ce01145428a910bb618e404485b701b612b439880df0e12028c52e40df8fe2219406f8a5d14f253141b48211107a28f206fc581150a18e439885db10ca16dc256808901b6028e09f955e808b459c43281650b0221ac0178855008a143406f868b181501166e880a30e12059442a916710ca16042ed8c4b008a29dc50186390b6e12cc25889b514bd0116007956d008904fe1cd80470bea3d5c83684f91d5a12a4042857c8217349c2be404582ca176c6e880a30e12459c432800f0d4e04fc52180c506ee06946f28c790216188c022858b0c722aa209fc58110ca176c876830906c204fc51d917714b504fe4328639147a1b6c2db40a3a2ce028c48080df961e288c4cf886b005e143454e859d1369028e0b28dd122ce003c435802f074a17e42d086a701be160443285db21da215462595291202028c52f813f14160dd4173868d0c4611fc0ef8ba30b51240643284b129b1077e47c89030042077c11d447f90ca1a9c23f84a1218a25041878a3100b104fe4328a5f0d1a16044e240a38b0221942ed90ed10aa312ca9486a706120d846fe8f4b1202188c05185a9018204fc8998211147a28ea09fc30910ca29dc501813e9203160443285db21da215462585a30c9211fc81790c481bf160443285db21da215462580c506ee06946f2897d18f2042c31180df08fe39a402245a1801e05948b3874d120104fe31c840f02cd028e7a5858108fe16842508009127a039c0518925027d27162ed90ed10aa312c35385a30c9211fc4e249018456176c35391d5018a0ddc0d28de518f2042c311847f008b011448084a0a3ab21542ed8c4b10ca160452d89ff0c7216dc25984b1136a290a8bbc1a50bb621942c08fbf01c637dc2dd8553021218ec36d804506ba23e4205890e938b23b449e89c4a18b1a9c004868d1e96297a734c68d001111fe43284b108fe1b726e8c00f218a003c734816510aa459c4328581001e176c6258dd0a2cf21ac0178955001d44ce432868d042237f43719135081634fa862cd05151939a66828b0a9ba334145198b2b263e16dc25984b122ed155e52785571539342e32c8181885a233a0b2c00f02ca0604435802f15ba1eac4aa8ae4830321ac017800f15822b644aa8ae50c720602609c309147928ae5e58a9692ab23543dfd0311782498a194c39b198905966828ae0801f342c007816515122a0453f8a85150e2a3454885810bb618e45e284b10966260c50380891e1a2f3453c4165801e3c0c734816516322b24582931b15d6176c2c08a2713462c442db84b3096226d454f416582ca2b0c5658d0b159e39a456385db001e2b4c31c8581178a12c42598a13131e02247868bcd152905966858165001e39a4a00832888f7144ca1c8dc713990ca65788aed15ea1eac38089db1436265c781958f08f6299c1ba81e305ce28b434690c50476127419488f1120623ec4768021061e379a23dc22b0e7a567457489db1436265c89941659cd2003c78194010f7e25545838c1314de2c8431c913f0bb628ac4f589a70e1e0b9c0f183750b0228b40b2823b0b6e0304062802111f223ec8b3923908f64142609cb0716423c0c39e822b0c72176c51589eb134e16044c880890b6e) (ReplayFast.packedGroup 6 0xec2eb4e69a3de018c007859111c647fca1288a32052544c21184210bde2dd4a0e8e68a3df003c03191eb872e3c8a8eac3651bcd474e11482609147238c4518d4aa38b1a648e951c3aa460f2217cc5d10b9e03c425d82f923a63de28cec211147945de4108817059a0bf27b9cacb1ee62a528b3c6970d322722199c309066544ce5638c671539018e0078063224b23847064b759ef203dc5ba50b189f213dc29d857c80c742c403191251a81332e1c98ccaa24b4e0403180af0c5a2f7a858d38100c602bc316800f0bde318c0d78bdf216144765598ad9158e293c8d78a84a2030e6c66550c5958229241b58a9697bf2f7c7848aaa97bf51dc8628f0917bd43167848abaa0a7217ca33504ba0722a5a79fc61920a6184a3a5cf3f1631035687b8a9080c7018c007859101aa544c2f7874a9d971004508474b80c6035400785910e9639a4316865501ee174c256938126560ebc5908b191656423c7654e698b22174473480c901ee1864309808520a540be5d78ae0891713dc2458e209fef43dc5374f8d8ed6227c8924dab9bb22c4a3a5c06301aa003c2c8874b205e36ac7c68b2115a62cac53b8b27211e4b227c6c62d27020eba6d5d3810b9e12ec7bc8f8d19961bfc7fb8dab1e7d3fde1f58fa69b5736ac7948ff71f870d841b48a5c9f1b4e041af83931b563cfe5489409165536ae7948dab1596298c5668fef20713ca653c94dd154536ae20785d101b60edca85835c8e9706bc007447faafe2a321dbc3610e9504fe54f8aa30eda2a9206ac063001e164406a86970d3211fc7bc83b702a22b745728adf18ea04fc42f888f18e133163ce88ac88ff17bc00743b781aa11fc031800f076e36ac1ce8cc49b571a5c2c886991ef2054409f86510caa004442280f1016e3d3c39890a3024236ac6e38c351d6a421a1dbc00f00c6035434b85910d323de40a8813f0ca21954008862d08fe1ccc4418dab1b8e3ca41db4dab977e22841398dbc876f4e046e388ad186a0f3436b81d5075e2a445698aa910aa38fa1d7cf8d29c23e346c494de827f16442e785d12aba158430c40d580c64e0406a8add15822b9456f8c75152e103c76740d5801e17bc06a800f0b224e044248321063e0c1c23f80631ef23cfc316865129ea0edc3148bbf0c02310c5d8813f08020b2c1d781d51f1a2a4453b94ed14b504fe007806301aa11fc2c88849063e0c8479f862d0ca20edc3148c430c4e15f47bc8731094a04fa1dbc59110920c8418f8f79270211fc35383b71886052430b8c35207e1bfc7e18b2116562aa453b93d91b553f0e5a88fc323823fde5658f7394c640e456643b7876e22b428792629e7f16447bc85cf1cd21214246903f0c22189c9f7903110fa436206ac00f08fe17bc06a4f1d8d9e22b42539262836718a45df8c431f410356399859110920c8418f8f7311063de41cd80d51cd219540d980f70ba612143678c43113e22748ce4e698b22173c2e8848d01921862708c2ab040d30762f78c1c9ba317a44c8406380c6345ea808ff680c7003c2c88063108a1a8435185ef1ef205444e68dbd1cb20f141408655086d273645092630a26371a031c591109217bc03141af873617cc79f40638b220c7c1908f790a36018c4dd889d2239018e03195110781063e2939444801f21ac017800f139a003c5e181af031e2bd4576800f10d600bc5788d1711c647fc9f983e51a962bbc3138bbf05522a6481c8a67072e4a647af847708463ed263cc8eb1a6906be0078bc3035d302e4738f1c835f06bc9b2800e835f003c435802f035e273621288dd07ca352c31389c5a532228a0d7c9c5031e003c435802f11c64fcc1f28d4b212a2efc15489cd22020e5ca4e847708463d7c0d749cd801e21ac01789c5031e273456e824515b62b8456f8ae528821c046c349cd801e21ac01788e31a964fcc5df82a90c3627142c089cd1522302c1cc941e9817238c6a593f3177e0aa41f2909508de108caba49cd91c6352c78189cd072e31e445149cd91c60f947818c7908dd27168ff800e92ab2b74570894115bd063ea12800e82030e6486c400f90d600bc007818f020227144aa8c0b1ba1271688688db26fa342c95a49b583f64cc2080c18f15da04045778af5158656b454c4101831e003c4358101005d038642085a3062a0c4c0704101a6de11ec4e281010d4226d24e2c47b26de1a8c4e249b5939a16644da418f801e4dbc0c7499f8c5a36220c7c955133e21ac017800f1ba2063a5ddc7091775374618c83eb11aa229c4548f01177e552c1518dbd1961063e0c78955133e21ac017800f06320fac8f7902f1c2232846e8876b16422b4c5958a77211e3c2a708c0170c522efc0f88cb09ba325540c7800f10d600bc1f591ef2096267c00b8f03063232847808cb1038646c463cc40122cd222e4458b20831f267c4aa886b005e003c18c83eb1ba238443528491031e39a40a78149196234d410091b100d60ab465088a70c3643b48628437205e021c428857d226631e28b3c6391f1944ce8cf887f10fa13e2876cac115b62b845728adf29422992862c5db26522b1c836cb0516162c24a508a6a831f267c4aa8dd10d4a21ac017800f07d60c641c89331069207dc5df85fd26da063caa94dd190d600bc007831927da21ac017800f07d6267c4aa83191ba239a40a48cb104020ab465086051d2d)) (q (ReplayFast.packedGroup 6 0x2040a88619171a14dc34d8087010a081c9318dbd1f0a3d0c21b5365ab062bc28dec3991e693ca628c87d917cd396e72d831f109246f435e86051e5146f610383bd20b3021c04284369e530c7c3138bbf24c609dc1e44e5b840e0ef49ce8ef1109241640404e4baa76396a5b5c725001d28f62cb859923c10f067ae807716c61bd21dec00f0e4a003c1de86930d361a7c34e936516d50ef60078725040e003c1de831f17b60f045cd86f500ee108c0a78a3c97370b643f54a3d801e081c1de831f1e622f6c1e08f070802082410e81c907920fac931862726ae185427e8a3d15a62a4489a8aa8947b500478390ed27c228f479a835f173646f444786831e524e4c86087a70612392a9c9c88f0e8946f69f38aa2973704fc23f830906ad28f6aaa8a3d0c071e9c4478b9a87830c7c90f8603050622b41e4814913750ef677883bd0b2e4e14a71807d23fe10da1decef1237a21241de86130c3218a41e094e3091a4e4c16c82d50df90f061dd91ff0782489403e90669de3166477851bda3c2165c42491bd077a18a430c83c1091a0a72103c805040d4e7e07c9339836a06728f0c03d007e1be28dec6110c26053c7ae848d007d081e0078db9040d3fbe26092289e5b12f414e4db999be228a5b5c00f10861a7434f869b27ae1c9c7e346bd91c6352a10dc015002647ba103c00f040e36e42c8821b099617bc2e7421b8c4e164410d869b1cb61af210dcbbf0c4e16440c78f311cb60c7c796821b25a62dac9d1829c9b7316445c6861304361af634e869f23dd086e424831f25a64f2a103c00f040e086c422869d0d3e02040a88b8d05762efa10dc6bd0c36003c1038087010a1c9404a87d90f4610cc92f84c1043618a45df91bd0362533c02188490c324bec19083191eae2ddca009311093252bc98894011e0e28f44478db9183e47845604db9953a4e7c5524a3d95de2b34a6f8aa3151628e452a46bd840e003c04380850e4a02542af87d90f4610cc10484c104362e3435e8081008648a424c84ab0a863284783940126721d2c9f08f2927ce1a0c51e8309151a36e452e4a3d8d5e3fbc7e18a3ca7cf4f9c54553e1a7c22a7a99ccf0708fe4ce423f813f27c24f9c3b68af11616356c56753e7959a537c89a53e195924c6c58993df911e319a35ec087010a165c35e8610a7bb2a1c1848a9e853b1be437982d70fd5081e10d800f053a081c34e869f0d364f5c3138d1b0afa396c01f9228a7af003c34d869f0d3a210c5c6861127a600fc75a9228840f0a740078207177e063ca6788491e5a1c949d3c4bd24094e8e5df94cf031e125c3038bb127271fac68a527396162a149c98b08a1671e9c56f4ef7a1662c3a103c29d0436003c5c68bab0e4a49cc423859729c64ddc3f591511dee0f0c1f691b1040d4dde37a822103924ddc924539394d643dc582429d8436003c393829d10861a7434f869b1f8e4d963138d1b0afa396c01f803909e93f1e5c6861127a600fc01c85579d6a13d214ec00f0e4e155c5df94cf1092063c79684bd26ca1be410f829c831f189c9318bbf0c5226ec13d818e8aaf003c393822b04362e345d592730afe211c2cb94e3043a1bd43d187eb0106454416693d7078637c41e695552602155c7e3537195024a7e5128a4a9f8f3c1c9b84557a53e4c442ab9393273e0c247e38a80a73f2a645548eb715454e4e7838aeb1632356c54f530195822b0c5638ad3152a4244523529fa62250047839301253e4dc656a8ad915ca356c54b529fa6224a7c2abcb0f15d2155c542529fa53e3f1c57a8a811496103c67f4fc79e0e356c4db89fb1f8e2a4294fca9915522a8c4478683253d4c065758b1926360bb2939c8490c22184c9398f2c97572eac42393010f1e144c456946d0c292eae424928b17561e444565365977e123430386f317621faa978cadb15d62c6498d9044878326ec1e05273891a053c7aec6f91ba61bca10dc00f0e321a4c10d8085010e10cc92f84c124ce157c93991bd24522e3425492f124c63d72939c693036608749cf525f8aca158437951bd8c4e498c8de4527a4e6497c367421b801e1c64349821b26ca11ec29353658e321a4c9b08bbf18ea533c2528f2d10914d869ab814918864f7c36745279a2e1e242229361114227c4293876684371a4c0d9936126ae053c0a493c71886086c36791c527a54d863c4866927ba1b3a9abc6151af614d4ad5534b8c3205441de930d10914d0e2b291c50c32054498695629be31cf41cd8df0a6732caca048b18a66b4e9444553278d121d1a10dc083010e4e140f7821aa62b1a5c34c807ea61b1a5c34c8080a60b3b84978cb77094a020264fc321193d49ce369903f13e20c7c1e15259855a081284acaa9212a2a4291ccae515ea2aa48a38a5aa2a32e3413e827326da01fa88cc69504f61e2c3b350959afe296a789cc750d9e14e40364e69aa3a2a6270acb2724b22a426d6c30922a131d636982ad0d9d2cbe04180851e25003e0078591015e194c2f7933f0ba2235470a40afa472018c00792850bde39a463a9397015e1954316859111c64fcc9b29095205236b4441876b165e3f8c9c08bbf1be60aa498a840124e62c8453b9119152149ce5a888c0a47350940314b2f91520fdc5c58b2e98eb47fc0314a2f88c6470a4d5cc7515b924164d589ef145e24128fdc9a313ce289c48251ef807e) (q (ReplayFast.packedGroup 6 0x11c52c80a3154d119e329802f238a195c23384a50d2e3c74ada8c4309ea0524ad8861688cf194c0178fcb133a05446e384670aad57865948b1f15c618b43298af3294f4d445f4c581178a12c42598a37136641f45d48bcd154d2d4e3298b5316162bc45678be915194dde5768ebf15d12d4e3298991294e2d343838aed160e2fa456549918ca61f8c4c88b53164a2a3c55e8ad115c6225c1859377162e463c1049307154e100c89a537795e6160442a930712352d4e3f18653166a50345a9918f043e40125a9cb532b2a4ddc5858af117d22b3a9bbc70d2bc22c125a9d40d2ab126463298b3526ee2d4c5928b29161a2a3c58b90f7162e2b8c5688a8f146e27dc4d9842b0fc629d439495ab193e25cc4ea95d5132229629f0c3cd1c7d4dde215860b0cb2195c38d937727c20c84ae34b5390ae10ac3f18653166a196432b862d294e1bfcaca937727c2327c91c82cf0df612b49f7870d16a657865758be91591529ea068bb78ca655625d8c729294d24664548919114918065df86011761182e423860b176e4e12aefd40d29b1577659e8b32abb7020c043885b0d360f0299bc019266d0476239811d08dd542e7da8472a66f542c99b55d9a7ca1862aebc42d11a5575610f95d3808e0972014c7210051574692993b8a5d31f3497449a5934a2962879ca0721e6280aae7c71114e548ee6f9923aa8f72d145a08a8ea4f31cd493c51e3a8f6478c52055cd863a0d22a8fc1f904b531d638d869318e94f962b0848d1e7d2e461ca8b90a33307d48cc51518856547a626d15118990aee216814f057541569f29054934b06944d255cba20e178495a55c78d262122ae1d5c3169a213ca7a55c3968221da4d2c36b134956ee26a825cab6f3e2483a923aab6312347e555ab8e52087c9f0869f0de9567625e8496ab2b2a343868a86ab273bd4456519b8e7e466aac2c84b2b071c349aa5581967a4d52abfc8492afb1a7434f807eaaf32d049dc55758e52096aab4c363154d557e0a68618aa971a5463a554585ee07dc131553b8d3207cc368552f988601b445682ab0da1548e21588d2aa3b0c7c009827d1d5e0f0aa88c38f246924667808918aa1b0abc5c5550b829a3cfaa80c42900f153d61c28872a00b401443954ed8d3a1a7c03e54df8d8e00b2a6ec5391159081e34e82069d6706ac75954d9968221caa6bc21f25c1534e5948b15151a31ac53954c78d6241540f18a8ea97700e401f90b0a97312f42784f959f2a092aa57c0a90645529e10f86faa93b0c649e783e7053e0f22a46c48d1f5552263f09598a8f31a7442454778d3a0202a38c14f273d51b61e78446a237446c858545386ea28faa24c6570cb20052a1ec011002a00e2a1ccb1d154a219cac054358d2a050c0a6878b2b260c8aa16ca9d2b222acaa0fc57d09e13ac689c8af0892b10bc46481930c323cfc00c801b092a3ac2a0ec65718f9506e58d90f71511504646e865922f146163ed9184a813497c2468f5ca6fb165c28d8fc4a68f2abc5569347152637dc52252b9807e00f403f91e10df61a6c3f54a2f81f628bc46a8d0a945f03ec0078a2f0e3e236c886937d0f9a4922517c00f0e4a28ba10cc219150d28be07d8a2f0cae003c9bb92b9002210aca02c8d524d94fa61c98f34a6ef1a7c18f80131d5e1f8c9bb52b981f628bc32b800f25721a4c8f08a3d1eba3a5c00a8be1090a1bd410f903ea57303ec51786570ca618b400792b927c31f8c03f84bd1f554ae695a801522ae441c50e85db1ff6478401f803912d217d42454a2f81f6003c7e392b90e4a28ba95cc00f01f63f1c00887e117293f1e21591f4945f003c517869f01f6004c3f08094945f03ec007880510861a7434d8693007e00e40408fc71a3613d429e857c900b478410383c123ea0052103c7e1098e1bca07dc00f040e03ec34e869f0d3620140a7819b262d20164028a2e9de31a4c42184c30bde122c2e98889022e0122517c00f0e4a3bc400780fb0d361a7c34e8845040e4fa432893e1007e171495c8151110628bc44453e99de2003c07d869f040e199c7db85670ad61bec111839706693bc60078725001e081c9f485671de14fb63b68d66a7d3003c07d869b0d3e1a74422820727c2021c0408151086e05929f0d3e100ee2e6c37d53e1a7c2492437d807f059e327a9f0d4f305a6327c03f40fb900a03ea9e3d147149d4c5e041807d064205927d8cceb00253bc6261866681f7081c77880fb033636e40074f2d9a6a0f22778c0fb23fe003c3928207001e31649e383c124723bc442394d29de3003c98b800f040e31641e093c72472327c9f040fb900a03ea62cc5670ad61bca07dc207001e03ec62c831f17b6182c9f480830336464c3f5872526ed3166778820718b2165c2c88fb098b3003c77880fb040e4fb40a7819b00fa31643928f2c98b3063c62c4f2d81f64fb40078ef11e5a01f29f7caf1269a16da9f6c00f040e3bc45b593e0a7d3004c13e83cb27cf1c941e053e18cce4b4c7ae416582ca0f2a9ebc2cd05921bd291cc2cf05a61bd2760d3ab247103ee103800f010e35dc2b3856b0de61c9c76080fb10913b060438085108e4e743058ec0a16742cc5704d639ac62b5210ccadb27ba08629d1c27b0f0e1d8a7c2d4d70791396e8508b18840f20141034e4b82a2392c5c643bd8de2206a103c3bd1cb6210c007869f0d3a) (ReplayFast.packedGroup 6 0x30943f18fc7166a463c9d48e6f157a2a9c80284ad1ad62c949fb88971b8540162d78581260e16da78ec897123539be2d78b351bf733d46d1caa5153e34663868be499eb0db48ca4ceb96ae16bc59a8b0d22ea2a72666c69b0ec631de912889d2899308e2cb848d1f892d5e2d7802923ea0b548b887e3166a2b8c5608a9706da463c32cd3a910e5195e17394fc8ca71c643498f5c80532d5c46a80290cb2195c0078a1d0ca64ad488385db0b0218b48ab8bcb211625a25abc02916ad2ede1be801e96af512432c86571b46287432992b522ae226c04b8b5386da007a44dc0130022287440390c904630d9c00f4029805208c4007889b11aa26824eac69b0e4e461244dc00f0d36196432b93e688cf2dfc5704231805255c4014846700523a8c3298231005e2cd444d86952bb9226e0148ea30ca608c4017889b109a1f7c32c865713aa1bfc59e87892b461114a2b9473169a07549c28bbf109219a418383cd16820caa4eac89b00523a8c3298231005e266659a8be493231e2485d8444913700a47518653046200bc59a860b968e4d12118c02908ce08c2300cb4b10e5119e3ef88d71cdd08c6014869b0fbe08c459484670dfe461491c8a750ec61e247d444678462194c594802915a22c3459a8ae30d3618b4553912308ce180453a44679d462af420187df0566409c2338a8f199a193a300c69b0e524612233c40313ee26cc173902722aa0da46ae8a8f07a255bc7f68dfa846300a434d8653166a1f7c118884d10e64d5437f918524721bd4802896b0ed2088428d919684632b841188991281908c60148bb70d361bfc389918514c900a60148231001e23748b442318052194c118860108ce00ba300c029178600a43298b350462500caee446791b2109c1f2860111510bc65a39403166508c68b8802881471c4c9aa402981461f54014800f1136236c38f82d5059631dc37d84d71a3100a60148653046200bc0518b351076577a118c231014509c65a0801e84ab095456c42318856180492d40298146196432b80290e2e1a4c1e089988053028c41d80a30cb2194c014846705e209c49d48b351b92182c1188aeb16262a7c2c088971e3a266433f8cf4846308c45689333158508c65a989d5164a2a2c1188a7093ab225c34189d496a72bcc540823114cd27562c08f1d200a2a9a305cabd14f62ad46358a6085e333ac178821f0c1657541d095748c171f544ea820505b60ab4463881888cf10ac4cc42b597962962138cae315822ab456d8a7f14ca08c61e782708147194c0518a2f056a431432980a3001e0ad41188a2f0c5a119c9f493110c162d4c5ab8aeb0e1e299a5abc58116ae1c3c1764b57947e2f2c52f4b53814628bc15a82310ca6003c23386ff27d9182e37f8adb0e1e4fb4532446788ce2d5c2338b5328021bfc44b8c230fc6182a5a9cab516a61c3c530446795be119c556423181460ad4517865304624316570934d15e22c8c58a8abb10a21a0c5b68aa48b6b21a455242b5801e196432b87190d260f04a0242318462028c517800f0ca618b42da8b0915de16042ed8b5727d20ad25abcab9159a2a2c5ab8a71277e1d3452a4b5785ce0f3c1ba8447080250122dac231014628bc007865316ae16d4051800f0ca628bc1188b570c5a4fa4abf9347218a2ba45618a671532481c52550c58b0243145648a9510a21a0c5b650c58b020bb47d187e3218a2a7452f8a43280a561e200914ca18b214444b90c4aaff028c007872527db23546df50c588060c44494c8690b0221041ab90450cfe24a27f8c6830b022db2669c3111e392d5ea0087e30e4a2d5c44b8c230c1737243058ff119a62a045758a67079e4fb2669c403112e16044348f1d0cfe1a0c37a8cd3150d3fc654f8a791312297a611c7e3043e47dc33f8dc918462b0ca8a8a9498471f8c10f91f70e9a372433f8c23080654547264f1d90d22102611ca9d14f223547af926d148610048524b5794f62ad4341876d16a63fc43584b53955e18b454991470e9a2912305d58714f908c60518a2f001e194c56f8aad08ce08c42dad3e9262108c656a87e3152e4e5439293e91ea64314118446795822b543f18a7f08ce1c6434986f504122a5c9ca88692269119e56d876d158229fc1e793951ace308c3a68a648147194c05184670b6a00bc215860b16ae2d4c59e4b5788ce194c2da8ae3163e2bcc5948b2526a22cd43168be896a70c644248b57247d16d632984670b6a2bb456a8ae91d7e2bc22dac65308ce2cd42da8b47109a2d4c6e3cb1d109a21e643c8aa496a71c1c5659173154116d62da8b5296af054462a4b538ca62cd49a24557966a5772233c0a308ce1f8c32c86570aad119e5a986530146119c55e9307164a2c5c3418ae327322bcc44b8b5696a7028c23387e30ca62cd432c865716a6371c578870d0aae2baa6e3cdc7109a1f8c32c86570c5a160478e957f0aae2c52abfc8570fc61c445398bb11f9712b48224f1d8dfe215c3f186590cae1c4c38685570fc62c4c5368ab5043e225c37a867f10820c4454f4dc78fc6196432b8ae10e1a155c56d4b538146194c59a935513231f8c32c86572752155e349918f0e3608847ae9385097a2162233c42b0632182c62a81512afd028e3298b3513222d4c59295e1163e2ca43848a75167a1bfc329802f0856182c5718ad115e62a3c586860108ce))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x88c0e48be90ada15bc4014999a98e29d231bc029184a0aec216892f0cde266431b4be98c1e142c93183c896ef51dc5bb492f82ba00a43949249012a081c26083cb108639ac651463795c62b04293cae1152e2b6c1b68b6087971a7c10e843285e34ea459a935515c50aee01488d30fc20bc442182bb0e364d84a678bbe85770bc42cc8597108e00a44698c25166a0574181814f262e0aec62a83cb078a0c040e181c907de51c431b95d3205e149c3a9c66f1652573c58a466f9f5243fc53a4637966a1bfc394902f0a4f18dc5948aa5146a2a32178c02911a61f84725866f238a1c6c3498e9705e2478425285268cdf00a446987e11c96309459a815d0606053ca76861918aa3cfc9f288490ea61bfc394866f205e2f9459447539cd64812337cb350dfe1ca4817863797ca5392181c7e11f72025c00a801322ae3e5c1b68b6100390b4e2c88b7b001d05760ae800f0fc600a45ca415d80520574213918082bb05743378af306061f7c79b82d30d2a1e249b542d382ba19bc57983030fbe3cdc16882cb0052232c1698abd15a22a9c20186370b222c340418be9125e34242e792231d6a144c69585f118ee29648cd8753214a3374547492f805218dc337815d15e60b4c5688abd154e0c44201830317d24e240888591125e174406d824b1d6a34ac27d94bd14ea011c7418a58925f0b4c014866f161a05745798ad1157a2a9c201830317d204443ef8f3724ee0b4416582d5119616442f88a59214a2a3c7d9899d18ee1d4c3b28513074224ba5f4c7df1e6e0b5470c43038cde0b4c55e8ad1154e100c0148637165205745798591161a020c0438b2517d20c0c0888b1f0d121e9436e8f951e7e30542e884ad09a217c452c90a5151e216491f814718861b5c0fd8a750e123b525f4cb2516521644041808706062c7c9c48b3d0dba3e5497f8c148dbb00645f443038b22020c0438c2285a700a47e393890cde2a9c0ae842b11a60b341698b1f1d462c945798591010e392c31b8b290dba4f6453a91c5133a33341f6879f0605370e6e385e7160e2a745638dc31609371e56e8ac1152e2b6c6e1c70316dd2e3e55685e7156524e634991f08cdf00a43378637171e55c46e1811112722cf479d90c50b224ea48718dc7166617642f585e70ba203c45274cdda0ea3e2466e8bbea1c71644ab88fb32af1137e0fb834c874317c426f826104ba0e840fb8bbf1f1143169d48ac121772dbc54b4f3b805218dc6e1866f171e044449c85569cd734ac75a8b5723be13c23a9c753211131de3ef88d311960b4463b936a9b8f020c9be807e9b8700a431b8b8f0fbe47d434d95db05aa0b4437e87630f12130ca314b8f8052021c3378b8f1b9e370c1d388d91cd6371c5704e6b8052021c3378b8f1b9e370c1d388d90c1621349098b7f10e60db45654dfb95662a742018ac69b9f16442ec933f0ba212ec7ca4dc3971e16443378083010e00a4611d1f50fc60b546118d6d9f2a33ae2618c14971f057459a8ad515d22bc45c78ebf15d92e3e56a884d22e22b0c8b98a9890f30d9c5a6466f99d62e3c014866f281a18dc43c8b411cc235b236ec42b1e6e1e8c04380291d4616447258fc701064cac59e86dd095a488a6b6cb41281a2d945854ceb971e00a4337940d1f8e21e45838e6b1cc133365df936c97d312ec9114b8f805219bc7e3863710f22b7453f8ac1248a2b825c3c04717c52d265838707161518ee5c381f900d9119e31d8d6c883f119c56e425586da2d220aec5af0052057412a8637083e2fa40178ccd28062b2c5c78ac6999b09540ae85af17d200bc014863718992fa6014815d0c6e107c12a887915962b1c5688b8f9d7e2b3a43cc42b230118de3ea8b8e883f10ec12a85af02ba2cd420f802f109a18dc43c8b1c9273020c04387df0d2a1e247b2945728e64aeca4393851b9d18de2d78b3502ba095420f802f109a2dfc283cb531541107e12a815d0b5e2cd4159808700523a8c2158ccd161a2c7c5948b250cde2a3c675952305a6327c98a841f0e120bc453a441f8856327c98a866f151e2c7c7518b250f4a28dc4fb83a5087616bc9a882b3010e22c45f4863b0c6e01d449c82f114ea0b9c87493d91002107c2834be99d462fa45924ceb963e2ca43d289f713662cf458b876d19d618ec3fc87fb05ca3cea675cb3d163e2ca42d794a68cdf0c641f5866e999b10ac751815d010e00a4666952305a6327c98a8ceb1b861c1c38582f114e5370e58e871305e229ba675c2550b5e2662666c2550b5e0574626cb35167a2f925abceb525d919be6269151177d0bc639a81b326c1095657185af02ba2cd412a8ac117860bc212ac15d15c616bc59a843b0c1620ec12a415d8b5e2cd401491f50fc630948b882d516ae463c0ae8ac915a23464567415d810e16bc3f1802923ea0b540418fc71846463c9d48b570b020b4420088cb22e2309459a82b319d6370c31d86371bf626cc4fb8a37157a2ca45538b1716e219bc2cc8ccd2aba3cfc9ad8147036240740ae913906be0da452c8f6114e933362cc8ccc8cdf18dc31d82b313ee28dc5b880870fc60b548c78b17154e26cc20080832afa0f0437f95ab14ea0b9c1b4844b02be19bc87190049bf71f8c16a918f1bf505760ae9005a9d62fcc47883d1088d39be1e888f09847006434e8c230df9370e6758b570b5e00a48fa930705aa) (ReplayFast.packedGroup 6 0x4222402ccf9160d1d6e014815d00f202741df85910436216c34d92770852065c2e885d9284e577a04ec0790b2200a40ae821b013a05362c881970326576460a409d82ba01e479b80290b921fa446788d9013a373c2c8821b0eb621344028f951e7e30540a686ed25a6536418d8f30900b1d6c426815d00f23cdc01485c90fd2233c46c809d1b9e164410d84c9185e03cca7a475b82ba01e479b80290b921fa446788d9013a164410d8857155a2a5c560939506da35b4556831109922cdc617421b8022086a1dfc59125161e4413d83ed1b7a2e7c1df8f4723dd027603c859102ba00a4725809d077f10b4757801523dd0276014815d00f23cdc2e487e9013a053c2c8861927ca173c2ec8c2f01e63154a06846729e9027664b8be1182901e604e8079077e00bc3eb869b0eb61464aab87690b864aa23adc09d00f200a41df802f02ba1a6c4028ad1154e216c7dc8193031a49dc20087d7157a2bcc768875b1652144c438889b151d21c6a13907510e255bc4dd817b01a2220244dcaa715a24c1c34d8b4506223b94813820914ea1ca437a480590b61f5ca8047af8f5e226a2abc1c904450efe1df8ad5109a2cd454c8557280645cc561465983aa53022abc3bf013a00a47688af1166a201457543bf813a01e459a83bf0fae155ca0186950486577a2abc09d077e1f5c0148ed10aad0efe03c809d02ba00a41df86590222240434a89ec920300a404e8ed11899196603c809d02ba1a6c32c878913da537c8c64659813a0efc0148ed1166a368c01495711da22d4c5678d1915910efe014809d077e55c40ae80791da22cd45608a9706da19645a388768eb74d7c43886188cb31a6c32c878923b6537c4f64659952e2b041b68658877f00a44694079813a05740148079031f16747dc8b2f085a063caeb4079813a0efc42680788b3b1f742ce88ca831f053c8c9818f00fa1d6c64f40798052027448080790f7e1a54462818f831e2eaa480c029013a01e446986950f12487c3b194fb0cd101e6014809d166a3b440ae80792b01167628c8be7273a4e84945889d04f61d921dfc15d00520efc3ee8c45143a2cbc0a791931a2e01f45c689cd1cb2063a1dfc02902ba575c46988cb143a14645f3939d2742186444e83be80f3216c3eb869b085a232c03c85191e52555c2ce48eb997a0704114487990e64d5443c921290df2a641b38a8090772a941b38a8c902b241c48188f31746039c160476f960e364c582460b819a459a277c1fb0dad0aee0fa8a3c813b2cd401482bb013a500c233802f17865772233c8d92311057e0af92e284e30a7c143409d857609c4017809d10de2ca20b0cd0b124d027615d8271005e2a9c568815d00521fc4283809d06be2d141b58369151e296453a831907d64c2c066834703ee07b45df8814813b00a40ae82bb04e200bc3f885070a922bcc5718581163e2a9c5688b25161a28dc4fb89b326a22cd423393d914ea0584547831907d620ec1f583190f4a2de42778f4b1202182c69f815b013a0c5498c92fd11d6480a0b0cb25163e4f6453a8b0d15c600a40ae87f10a0e2b4451b89f713660582305c7a5184613bc7f68b710ff21dbc478416190aa160423385490fe200a4a9481610dfe2cf45f48401226a0edc10b821501ce426c17283d9088d05862c09529061221543d281610c1520ee59e81fb1b520d1c05c838f134919be0fd838f068d182e3d2890125f9141e3f495d71f7109c61388ad515d22a6467a8ac284e3141c59a860b0cde2a9441d82708cdf182c00f8b4106da20ec567460b95822b8454b836d107619ba283c2bb166a31dc3058be50e0e141c565460b8fe2182a63bd37715a9308e17287710ff52fa6469856517d2186c5df8d37299e12649a14be9971a18549868be882c343d4625858108ce102c5b881610ede40820b0d0f518961fec3fc816117e52fa698289998292310a44dc21723750aee0ae8029057623644678c7d08524ad46f59157002a226a497c76d0f523782402c70d166519bea06887280cb00dc019806513b518de225815f0f52456215dc029184a2cd415d8ae116522b3c8ba8aa4857700a40ae82bb291218dc402866f15a22a9c4cc8b4506d22a3c4978a74933319bc15d8ad1154e00a40ae94890c6e20149838999157a1a4c5f4871b0df212f442c8847147a07d40e986d10f3e0a225f4caa7080646fa4cccabd15a2100c5478999204e29d2337c02902ba0aeca448637100a19bc5a0892f169519be337884d06052e8e48788ed01ce154a402c6930022004c38d8804925f1a4c38e81b3222624bc9ab49998d261c740d993570286310cac9952e8cdf18dc34982bb0052522459a815d143a2b0454b836d0cde503443b86ff0e26299474381b3222630d430a892f8286310a337cac1152e0db418146378052309431b8ae115e22ca45678b53154918de9d482bb260e18dc5718af3164a2a9c58b8abd0b020c4478e4637a7522cd431b9583159118de9d48b350c6e0db4ac18a9e8c6f4ea4181cb3510e50aee0ae82bb085a0c0c3df88c524cd0c0e15d842d005230940ae86370fc2004418146378052309415d842d125e18dc5948acf162a24cc53946378052309415d842d125e05749d4866f0c6e3ee45928ad1162e29d4341876d05ce266418c83eb17d2490434f8ba31b520d1c06683a297d30c6426086fd1092)) (q (ReplayFast.packedGroup 6 0x8c6316802927922cdc4f687130e0e1bfc11883f512ca2cbc59a8b4092cb29bc0fd838925ea0d1c8d380a9108a33b44b24b4180522cbc7db94f310e61a4c1af91a71bb621e634983f51d0e3c6497a81b3246a2d5442393ea846327b41188b35165e2d242f38b46846300a49e489ed0dfe1c1c3898b41046221e45a342318c5a2cbc6ec8adf151608c45774b4180522c8453b869316820e249504b4180522cbc57a8ae5275e007a4f6c62d00524f244f68b379f822aa24f6c02913da4d5459a8b2f09da4ee4aa6835f06e22cdc2f38a49170e299259bca4f170e29aa597c6930e36259a4f6d35513da179c78893b893db335c54249678052259a492c62d00524f249f8862d005224944f68b3d005218b49e48b37167a2cba4f6cb2b1646362458e4925912e18b401493c913da2cac5918aa5162a2c2c4478b410e2229cc49286550ca2130c3ac8cdb176124960148b2b15c218b47db8af114022aec1f28231151a0c641c48f8b195e199c63c81f703da36f45df892516ee150c6504b41a9aa2b824f6c62d00524f244f68b2f005218b49e48b379bb2249a597c029161e535457249ed8e1a27b250ecdd91515269642593b8912f18b401493c9112e2694014862d279228744268cab15c928763168b2e92cf1944261829c92032b948ca8b0e912f225c01488e90f7d225e3168029120218b40148a1d12ce225a597ccab00522aa4569936722e528769e489ed9b562c624b3d3c90e1a43c244bc62d00524f2487893a900524f2444b862d1bb2259a4e6ce5b215d26966558b2c92cf00a45c9492795be2c24a6a8b24912f225c551490196562c8c56793df1549225e5928b6f159921c66a48dd91659119e54a8a470622119a406c36b14b11e1e3c38f9d10311d6e0fe86d08eb300547ec46ed8e3a444a374ca451b5a29ea2dac383183116769fe8abc8a5b1f8c46545158d262162283c70b213912560d59162886b109ca1d43bf8dfe42721d0c5b515e1063e5128a4682bb1764752414d8b023c7209fc5c30ec502763938dbe80f3505c658402980f2003c01488d5172a233c63e87d7027e064c04e87190d2640c45e093571be6314a04ec13f013a01e40078029172a1f5c46a8c7d119e30940a685970b3201f402183bf0c4e346c2be9228829b00a403c88d5119e04fc0c99411013a003c5ca87d718fa3094517815d086a125430c8eb519e648a209fc09d00f2003c01488d518fa3094517815d0022017c009943d0ca61c945ab86f910863f1204ec079001e00a45ca87d711aa31f446786ed17c21ba40c9888309a2027463a8bbf26ad027603c8a2f095a00a429688d5119e003c5ca87d717c2053437488830bb2064caec857f2116027420087a3184a063c12183a1027d0efe45288a92a1a4d7a09fca95154a2a7c09f8a43214a29e46798f0b14bd0e86442835f06220e84428938c87430e84188888506be119c1df8eb088cf44dc56143bfa2723934679914d14cd0e865258a551fe22942121cae9153a5644563418f955e2a4c7828d65148905867858a60813b5624556407982c201e40c7809d0a320efa04ec18f02c20274586807902ba00a47dc8abd154e090c60a921701e6065c28d8a591e6e55c43ac8ad1101a2a3a121cabd154e090c0888fb90b2214b456884030742568c5478881214a29621d0c4ad04864e2458f8ed1162e2cf43408ddd157a14b45688aa7048652f453a840302223ee42c88f371196065c8f685d1177e189c44e85f121022964114836b034a0e8416e844a84873ee442d819719d5063e0b080790052063c90c88cb11b224020c7c09d005201e40ae8fb9029a3cdc2e487e916521e8c59281610b22063c58b84c3182a485c07980c9186a184c63a8bbe831f2af444b84c32a7e485a0b0c09d154e2c3403c859102ba00a40c7846715a2058412191c50a0e21c42ce8c152712036c3ad850b0a2a15949319509289e3cdc6de815108020a1ca4e83b7151d1d6e2c88871010a18640a892228a0f01e42c891c50052057404e8161031e3ee47258507029e267430c8ccd186a31d20b0c8d702c1090e0c78591124e30544d2875b1f72036c2338ad115c616441218a590192484430c86130a162efca4e8966934b036c2338ad115c610b40a780f318aa29644b3c97d151d249e0c78927097e141a493c591099613247dc814f1e7d1e5e3cb881a91371a4c38b86f2874f2a5c56e8ac115b60db4755409d874e500c04e80790052226c480d2191709226e1d39403013a01e40148bd7010a16440ae91c50b3a21c460a85cf0bb21b742f89223289e03245c68bbf0c4e5274ae148718b2215a42b0934b1e6d167626587e11b1d0e9e04e807900520e9c28c859d077f12fc90b43a7877e027403c802917ae02140ae887124320e9c4b38f3690e30efc04e808500f2164401484bf0eb7544c91143bf80f200a42c8809d0996173c2ec941d11b24ea4a7a82438b22132c10dc5f10b9d03d6aa68a490bce293a04ec09d0052057403c859104360efc3ad811101ea065c8f68c150ba22efc268954b113503d6014815d00f202741df875b0222164410d8f37119e55c4438889b0d2a111412186cf1e62220425284a9038a55ec8f794350c5203d499c489b8eb602740148ed1167a4ea403c957102ba164410d888126f11d662c894271f661d64aaf91ee910303cc82d48718e9e) (ReplayFast.packedGroup 6 0xe5400a81550a121984a6d824f05d211b2330c845108e125a174c0b907ea0e54127833d08ee236421c82450bfa2fa46dd93f4815f12441ca8047015e0bd4177806d097203342e588071846128c70284f5091e0ba442444d391b210a423842e9867a0ba225cc3f501de0e540238cfd1ec2553c18e81ab0972201a057c4ed0922044c2f885f50bb203bc1ca804704c232f410481d503f607dc0f6806d0cc233f47b0848b108a211c18e81ab09a601fc16b82cf1f6e4bac2569225015e2cf49a88ff9264a249c438929c8cc332f40f68395008e09841fa8113023e30541144577819a201a276c3f509220e5417d873b1786322ca9391430a7a18aa25cc4a3002a12e461744d3822617c4245808705ae0b5423588d2892303bc1ca80d1035a3d82245c395008e23ac130411d83ee0bd465e411381de2e440d58047072a04b406684d307ea172c403811d0916044c03681f705ea32f4394873d18f20bc46228664891712ec25c846b8cc200a4333411d808e0e54077812d019a134c2e5880707ea2e440d5846b097a12e400a82ef015e04748f282d50b6102be01480af244213b40fb82e8823b03bc0238395025a033426985cb100e2e440d584b9002a0bbc25d84bd095a047421380771ff23b246f88b35253a2cd4aee8b2d21de2ca208ec0ef008e0e5409680cd09a6172c4038491091e3e6c023839501de04b406684d30b96201c25d8b91035612e400a82ef07ea04744718b3511b23fe425e930f092212342568cbd04b21bfc39a820905ae0b3c9d48769124e4c9494e95831c8a2c7a235c047072a03bc09680cd09a6172c40383f50baa044c03681f726124c6442282f5197a1ca411482cf0e760ac4023822905ae0b3c04392252b6a36449878cbd0dfe1cd439e93128227128c27b84f30e7615dcada853d115903be08980ef01e203cc26985cb007612ec2c992230226122c235873d05e203bc26980f10b9600ec25d8c4501e6011c3328c79810e157411484f3261251fa622c3f511b2365c5d4c8a709b3151431544d3872a034420fc1ad1e9103f65948b1f17522c92077c113072a011c07791b901fa043462242f1805213b2077c46b0e7a1cd49d492fb0e76122c0898395008e02140778197035606647a480b901a231e426984d9099a1234178841f18aa2cd430d811117d2169a20fcb35083e2b8a178c19704964beca45854727524d4437f83f51b2e31544dd846d26564e5c1279319060e0bc45f4884098f3065c12585cb289e128c2798c238a7a14fc1fa88ac97d3160c2c08ae68b9707b418d83f5263111ae2458113072a011c235808501e656bc2e5801b1c9d172e2358113072a06ac7a480470916034461184f7010a03cc1748d25067a3c82235c113072a327c5f4846b192e12fc63c446b82262fa42458395008e0bbc65e826103da11ac07884bb0b9617348f74c9f8916044c1ca8047019a03440868c9f289e308c27b84bb01f9327e00d81ed234e339400980fd097e3882611d44f09460fc403682f51845122e0898395008e1ca48c18c77193e325c2608be909f213dc066944f0abe12942458c7b01f9327e3948395008e460c08980ef032e06ac03e8f49097a034427c84f70a76092e1f8954100d9044e089808507ea092a089c395022617c463ccc4501f931de10f82ef04c1092e089824b0e520e540239183022a0d3c60a8c9701de065c03e92af08da12f411e86f8989b1304617c57709e9092e1258395022617c408a83f511b211c421495cd01f9092e1ca811304960fd41a7424b872a044c2f88c77189a0fc467e831d01fa065c759824f049630ba63bc84519f931360f68c4d007617c40898395008e0fd467e884701fa065c759824f04964baa626c113072a311618e8cfc985f17c497d81ed03ee07ec2fa9351022604542ec8395008e0fc40368c15184605ec17d8b3d16ae30bc27a84990956006407e8085032e1fb42388bb918aa227494b4c2f8be215f404280fd063a4fe2611d1d3182b021c04182ef04c201dc2364be9872a011c7a484f909ee06b429d8be187e24b9c036424b872a011c12580f1097e12ec079803b19ce325a125c395008e092c1308cbd038211ae114808701062f82125c39505f60bbc60a846508d64bd4aa791c71e922cf45f485d9108e0c7418c8fad007e123425c824b0fda3fe47eb89272bba2cb46c48b1e982b0e540238be9063a0c6c17480fd0672065c0d5847097d30e5467e48d1805219844684be1899a006407e4bab81de06ac7b04ba38d263a4a5cbcb2b172e4fa49b14b9795a62cac5728a77165a213438994b297270bf416382cb07850b365c686cf059a138c40b4b8dab4a1b3a5c2c8e100152de62c18b0296ef0fd447188a696a70e5c5a980fb15a60e445488aa906122b941cd8a5b235e2afa5a9c39107362d065818b0f166f2a4452d847d15c911565488abf166e2b4c1e7830b08aa2b9259bca91157e0c2c4719425001e2b9462093cc965f2aa45698a5b01f644e455f49ed9ff22f2a4b2c8c3118a06723c5c6950f161b540fe81f5241a14dc0364925924a2b74537871329a9249675f8940912f0dcc5b042318c5a00a49e4823127e121e610486fa8463249444b8231154a2c2c570884d0bce2f9443986ff06be0d9c1b98371151a295c53991a703f621e45cb42318052225c4928231109a2b949e4862d1ea1))) (q (q (ReplayFast.packedGroup 6 0x1992407c9bd002a17640088013133a203c01f8039192e017c3f88c27220e17a44b490b117f21d3439883990726026c85e8959012e455c864821105ce37760f18234984f00542ec8011002626747bc859125ee00e464b91070cca17a476c90d112d126f600a85d90022004c4ce8f790b224bdc1af91570cca3b6404b8f2306d242f24cecfb90026005400889bc901f004c00a8011101e26f47dc480f8dfe17640098015002200fc01c90b10bb2004c00a8011007e1bfc883880f192e399400789c90cca176c2ea92b4901f1bfc2ec8013002a004401f803900be1bec613899d1106203c37f80150022004ca5d4c278022017c0098c97002a00fc2ec86ff2b96285437c49bd9392179c883494fa6aa1bfc1af80150026004401c805f137a026c5bf870b0eb2309c4a749bd8dfe0d7c00a8013002200e402f945d129e4bcc12f801d137a45ec8644dcf8f2636c26e3c06704f648926dec8e51e3536ee4268793168d36ae858855f09f100ee07980f11f6200ea6d1c5cd03323d726c8cd9716ee136678084d89adb130c70f90430abe0a726b2c693207a0fa690086f883a321141f493cf0fce0f248e1875503a1352680590b501e64afa697c3f50f264102692c541282e18aa68ccaa915ea2b946fb8a5a9a2f3d3c8cf90868f6f14043db87449a23287c0148a3a9a1718e43178aa900522a6a684caa115524e0467cc7ab1d3133ae321950698f32aa455f831118f1339e34d8e9699cb0f4c7374cdd9c12292266bd1f90ec133364958af69947382452d45cb958e172c54e4c9fa85a2b1a63cc92315a62aa457a8a5b1f4644da622c69f29da55f40409248901f203c27c4c238d3a12148b64bab95822924572904d155911d623a85ef00c12df654b8ae5131a2b5a2e5d10918cd11d62e58475063223848c583eb114e322ca0b816d1e5911d638f8c0716fa4fa4988936f1afa3fe41af8bab08ea5704574447597563fe4988892308ea308a617caeb10a22b52611caaf17962a4a23ad31108ce3fe423a8bcb17d334445544bab9486296c5278a4714963ff4667424384862aca5bed36f10252d8e321904496af425c014881292930f241e1819320cd249e54b8ad515ca3d4c5068ad69027204c5f48ad4924740b47ee946491ef31a4a0a835c91d72b54524887190262f2a377ca9b081e2b122e5c5cb03ea23d22e5c5cb0e3e1bba409cbe91e3d1bbe25284bd1d0e1422345ca4b15d2382456146619fba31a22e5c6930e3e478418e868b11c2220c28484d120551426349916b113513b644d87cf0ca5137643188b889731bd440d93d7044512de0b881890361128e54e863315350ee69d583b910c62a9454a8a930f4e34ba248cffd16a2117e5be946511710ede20783b6852f223c4488afc845b038c43485e31ccd079e3bb8e2483732fc43fd81b9052e08b40f3445da3662b8a228cb0b160e2bdc8858c95161d10e656d8af90c3a2c12168c727110908165578a9314f63d64522414da4be147a08ec19908d5001647b89490b0241f42db8923000a12da089d5a127b500f6023839518ee044c2ec85f10079044e27c9551097a4ada01ec11d008e0e5463b80af0226081402f81ab007a0bd465e82ab08ed00f6023839518ee02bc089820500be064c0cd8429084604747af80ef007a210c34e869b1e7e053212cc5410c5505367fc930719563cf201ec0af0226011c1ca8c77040a017c2118285032e06ac0938193033610a408e8f5f275203bc0a6803d02ee12f47d58b570f4618547fc8401260e09620a6cdc90326066c983840101ae006405582d10de612b4912814d077a3fe45df91ec829b4ea45718b1715e62af40a68b24877b4fbc8d192f085a34c1c9d487a30de22d5c27a8d1b0c2a0b42102c26104be0bd410241138d26044c174c4290781044ead08047072a31dc089924908460ba2089d5a1008e092c08e80ef072a31dc5cd83bd09ea12a4036803d04c21144606403d80be044c01e43bd872a011c3788b6304c2108c17a82e9808e092c349839518ee10e40d58197024e01f4065815885a33fe412cc8bf165a4ebc439411d81de011c1ca8c77015e117422f8261197a017caa88197084610a40cd81930bb217d42f88127045e0474102869302b2044c73c824b897a129427a415980da310c78a411d80d6019c0fc80d7003202ac83f84f5095a1bbc37892250a3e3c1c30c8ff927de4bc465591a3165903be023839518ee0bec9798cbd00be06ac07782ab11ca11da077c047015e0bec1ca92f3197a087407781ab00da08140898e79097a129427a811d092a11dc0cb8175024d04764098ba282270e540658baa81df01a4035857b040a12a464e83bd09e902be24880ef00da02bc1ca80470e52460c63b8c230972033440384bd094613d2077c0af0e520472057c491022617c42fa80ef072a011c27680af0e6a13a426e815917c201b4066811f2612172c946824a82b30fd41ca815919fa553c18e88070cc214dca6e415985e21bfc1fa85d9072a033408f85cb100e0564177846d05b20b442138ff90a121a849124159819a172c403811f27520bc41fa85d9072a08a417484d30cbe21c4657834704b205644228847033a117480d487185e2134c7fc80850fda01ac37f824f08da108c28489bb0a224a5a284d3a926a2249c9aa954316590ba606685cb100e047c03583f50bb2) (ReplayFast.packedGroup 6 0x1d543a88283133a100451784371f16065c2ad887b1092164c2478fab1391156e4e0855b139311445748ae71532263457a44519ff2204c98884512856272450a4451a702114250acad7152e3d4c50649c9939224ac54d49c9a12224ac52646c194a62724590455b8b2617420e8c96f04ca28bc03c8ca111c2235447188bf06320fac1c8919f10fa21fc360834d1962554c03480671e020f248e181d10ea20a0c11188490dea26742c984890ab527265768add15424244583497791221eac57f46c186320fac1568d35040246c41e4894912ee006c0e3819300d23c0421b8769010e1472132c96f06320fac132834910fe1b02132c07919421e7c3c483eb063228bc3b5896f11c2235447188bf2aa60f248e18e470bfa0994200801b039210dc5ec81970b362fe49c089c9142a2c0c5958b27112a423c9934a15852e4e924e4cb2115f62a845a8889109b91b0645f83eb063226d40248079194225bc1a48da910fa07d436686c3133a212424784f680f325bc46a88bf06320fac44e80fb24a201e40e1829f133a27240bb89bd06921a5c43e86c10d9d27264ce80d300da0d2469c854110fa565a4b7c9c9145e25ba4e4c3eb114e22a42a2893b0632005c4de903500da4454053923c937b019c0bb8d3892df0fac45388a90a8a24ec18c9251054601b403c8177038634e245fc31907d60e4c1a38349145e03440668977053e01b445f88a70a8a22a245fc31907d60e4c1a480cd068e28bc06889770386267414f806d11c6235445f896f1ff23c1c4de8083050e26ec28886a10ec21e8c45b882d11221bba4e0c3d5219e34d24dec31902aa470c21b8e46933b020403f807d003925be18c8393069203340688a2f0be625bc040807d0cca4bda4b7c3190b26212450a86a101e605542fe48bf91aa0c641f58393068e28bc1a480d1019a25dc0e188bf12de4b0c42486971e4634d24bbc31907d625da45fc8d5161e0e4c1f58a2f16062b9430e8319069202e457a9329117e26d47318b18917f238c46a88e106320fac1c98349019a03445178347172e26ec65092510c5615040e18d3512de1a5c39886ce905b22fc41688bc929f238446a88e3158e2b4c4a78a2f158a18cc44893e9159624b47544977a4d646c24b4c2872361253e1f588e3158e2354569894f148d25667f990b092af2b3c6ec88b7159a1a6c496494f95920c645178ac1158a187442885e90c66160c339856f0b46169c24c80b90692467c4a6c87d10fe13ea49dc31907d6229c4548c0d18861e7c0b6941703ea17f2407c8d5071a2ddc1fa8d97027a1d62403cc430d9253c23acc75908e2233c0b98fe28eb310a42138fb508ee0aa417f46e391ba38a473e917f00391ae631990cc81373da456d409790ae437202fc7890d2a404200ac71d00bd004e1548300802300540098011139200540098011138200747dc809b012e1d648ba44ed98861e7c3c483ef1eb5026e00e8fb901361d644a7801d1f72026c3ac88728363160c512409b803a3ee400a80130022213c40390c880bf1a4c37c401d803a441a01fc8650dc500e64488cea803b017c0098015002200fc01c801d01361c940d8401d80be004c00a8011007e00e400e81b1836242c200ec01d036313b401486b90026005400889c90bea25a40d892b50c5e1d64407401d802a004c008873112b21cf485e86d909da06c4235805f11aa2e543f4893b1a36004c008801500be007445288a9230e3f6c3b583cd2192359c04b493b807e00e44ab84f30f1e369a407cffb138113b60098011002a017c00e92c7101e026c3d580110026005402f880f09da026a407c725257113b60d892b5258e218431c86d9116e005400980111122003c49d41b18bde004c00a801109da06c44e044ed80260054008803f192e175488384ed012e3de42c886b9139218743168759007219dc0cf81a5025e25a20d8c013002a004401f805f0072203c00980150022441c7bc85910d72272430e857f036245741c88969144a43220d8c35f002600540088c9700be007427680971ef216444238039217a0b9c4ce90c9073a25340d88128929b035c0bb8175115106c60cf81b11dd225dc2258171223e25324cec4ed012e004c0088015007e325c2ea91071ef2164435c89c90c3a18b43ac8e311c1225a2276c0150022004c7bc85910d722724276910711ba40a4639896908fa4322276c0150022004c7bc8591007e325c33285d480bf017c8ab92b5002600540089107139213b42fa89bd12d113b60098015002200fc01c91070e6e267404b91571c4213b40078e650d722634963405f8e6e004c00a8011007e325c02f8bf90bde003c2ea8e650cc926f684892c7005226f435c4df18c5e2f2a614c6d7110a0cfc4534c278f2621542d184990dae07549f088a6933b26746138e2b2569309e4ce80290d72455c009801500223bb488389c912d226f6317912e933b1cdc02f80150026004401c89bd133a301c86449bd8e7230a24cec99d01f61ae400980150022272477691070cca25a430e8de5256a17bc97b499d8026005400889c9129a455c85e83630612239c01f899d09da1c7c4ac888503c60e646f38968933b455c9638415217a0d8c184886317a6026a407c87d21611d660098015002227243ac92b50bb6441a2cfc59f065d1d664078759002a17640088013133a3de42c892f71c56)) (q (ReplayFast.packedGroup 6 0x4e041cb862b02e611dc17d8e63117a2c3c585910b0f5623041cb8e64917b28bc4718f430a8a0f9494c8425072e22f4732cf231ff122f61228e65145e01e44718c411e8615141f29299080210941cb862b02e611dc17d847d1522430c44888bc9ccb28bc4718c411e8615141f29299080210949c083970c5605cc23b82fb1cc6399452b8a5b0f563c5a732c8e31ebd398e5838afb1d422c824e2d26911c627121f0c3c507c2392e0b6806c9c6b0f9435e8f4311c6228c3c792989c4b0c248ea4da3850654926d0c429084e0042677c69f04423f8437a4bf98ba6368c2e74be194b61e9c52a40f581ea514240ec81d00212746349871b112d27361568200912f31647ae46b38d361f5c5fc8d6a8cbf197c57c45f78c662b622bbc6b31345134e21183c288731f643ed8010877b108c008424f815e03e211ec8450d3a1a7c2bb8cfc81f30fd41c480f90872392c44b80f907ea0e244e6834f25ea0d24aa788450632326403e85452a622f840b98c2d08ee3c04177824f047a17dc37c84d3095a3fe471a93070bca0ef24e6c0f92566326244bc8970e5203e41fa838919321514959834f0692553c5f0884525a605cc37c823d08ed225e07c83f5071210e618e8cfd068e033c156806d0a8a326207cc72901f1091e2cc859700f906a654d861d153903e647288d907ea0e2407c81a9048e3e9c21c8845063a3964969829d010a31644e8443987ea0e247d388e511b2392c67e88492b8e554c34e9115289e0cf431693c9139a32ac5958b2d14b6225c554433d8986175a123c3891086211c2ca923519fa3c0406941a9913a0fd41c4869b137606a40678247068e21240f6859319dd091e4dd889d035205bc06780b90d3646143c488e51c960fd41c4884706360c6419e8cef25a654cc2fb86f30df202143a784970932090423682472162176421c4b339ffa22da21cd3a908721174a034439966633342d285a90872160c32fc70d15fd09060cd8da083531a6c8c289bb07ea0e241a783492a9e0c6418e8cef25a617dc37c81a9047a389207cc89d11ca236472583f5071217949c78e630d3626ec3c4918501f20d3c1a4954f06320c7467785f7035205ec0c9814308da3fe471a823d0df212b41de40f99c96398c34d9185137623649c7889d071205a4067816f0482211c18d8319067a33bc07c95330cbe3fe471a8e651ffa17dc653819c9c9f468c9f188728bef1a6c00894092279090673189bb019e1a6c7278e4b0bee23941fa8389068e21240f68cef0912123c37986f90fb209042be84fa9cc7393c47288d907ea0e247318e6b0d2648d2735ce87094a3962732ca5b15522bd45728373003d398e780922d0f41393e725879d0f1e14fc29c854300d217dc46c938f0bca227447283f5071213c425684bd1cb233f41a3955301a607b405591150c2e393a72cc84506360c74a714e4f9ff20ef471a4e4b8e4e02064718c3c80ff1e9c594407d80fa020403f80109c77211c422802911b214847e888ca9c6b2cb45808aa7157a2bcc3218a009c4b05ec0c9846c9c4349a421184729c331f443e780109c0b224c44c8af500522b9a6fbc8b11ff23ffa6dbc69b1f9d359e5128a809a732be43878a6899d7196c32e84c317620042666cadb0e1a2b8265fc5ed10e532c63c98cbe992f3fe45004c539582179c563495795a600a4562492d95822244561863910c222dc4ab87a3125a1c947e586f297f3170c3b44bd9871e011c39a81fb2a22469c5f18d13063a12948f04b978cba196c00849c9806600d480789ca858b22dc16288ba93831ccc28249b5884a228a4cec6950f1225de45286cf12df1504629487d94ae3d7c539455baa7a2b82176c2ed15d5114690488cd0ad6233a132c38d184101e643e855b080225bc132899d00f2238446a88e3117e0c641f589c12aa602ac05291c308a210dc7c5938a8d83217c41689771175114636c84510d8121f613286d9133a01e400b896f11c2235447188bf06320fac4da804913922e5c8e18e4705461e2434a8cb701560d2443e887f086e1b3c042911a972f26744b788bf07d60c644da804900f205140538c430692328443e887f0c5614f42a084fa939322fc1f58319136a01244ce8079002e25bc2ca8849196e0a8c0a280a718860d246d48ca110fa21fc362862b0a7a13ea151c31907d60f242fe8067054509964ce807912de235447188bf063209942ca884913921a4c5658a5316422b745838afb034a38ea4e4c265063201e42ca8849133a005c45f83eb138202e4aa980cf07920a8c2fe89bb0d3632845298add160e2c4457d861b0bd236da151c06b054618ac65049c1933a01e400b831907d634e403580670c5656da132c99d12de235447188bf04ca1b024a7d4a114cd1b065738ae91ff24c4456a868b8c3a1a2a132c3eb063222fc03c894f002e09941a3834903fa554c0558cb70bf909961f58319117e25bc46a8079133a3fe44a789c1136a006400b887d0d8209946b284010a2a02d462a49c1961e2c0c52d85890bc63a3a4a7c96f11aa26747fc88bf129e156c2008265161e2c0c52d81a50bc638d4572499d92de235407d455b80f2005c18c83eb18aa029c9ea8d3884cb33344958a4d15ae424454d41d194aa2bf49418aa280f325bc47088d511c622fc18c83eb00f23284132894f03a20d1c1a480d32aa63c041e491c31c8e) (q (ReplayFast.packedGroup 6 0x5e403682ab21ad04fe50a88d511c2238c5728ae1158211a43d187ab15ba1a6c39290430dea1bcc25e8f3f28024004222878903f23cec09f4f3f95b22b5431c88231e7d11a64718ac111aa2b9441184690f123d5ca004f3b9eb61a5451792630a3a19a42b281b1276911a64718ac111aa2b9450a88231eb2500434a8731088a1b3c2528f3b1eb611a492f851d01f62ab27adc6950ece51f44f89263036219a279dc8d515ca208c412800f1e762b5a7acc8231eaf01e47a8ce3315593cfe03c90cd15593cf639391009e773aa445b4e858f1e229402fcbdd0a82017a50ac78f142a1a54a008b7700f22ab47428f3795ba2a5c56089f914ca0e44791874d2b113cb675495be942b01a40358f2928023a140078f2d19e60e44791874d11aa30bc9888a1515c93cb6742806900d63ca4a00878f16ee2b0403c8aad15ba3f4c5324f298e620562599c63316653a1641188251d0a1c647b2899d0f461f5c4718ae51582307c54b4e858f1e208ca00807916ee2ab45608e850a262f7456b88d51d5256a2742c78f16ee2b0403c8aad0d36208c41287610f461f5c7428ae49e271c647894321864201f23e5cd850aca1d8a375c01b002e39e437586d08f931f243e580109e431c14483908d22893c7e5879425160618742d788e30e62040461e927098eb1c6c6898c750d26238c7b79425109230f48548e7f03fd3c6e2ca95c68ff31c043d6949f0ff124ae4958af09e2f17bc2ca85d09e2b0c641e44ee98c66230276cc70327713b564218ed18ec615943b34ba58fb22e92764c8430b261644758c7630ed214e428e45958b2a164c03e4eaf983e2b1a2ddc5b70b7618bc7cc4ead85ce1c3c11a4dab9b56328a741cad3034a17a47fc867699472d5c6518af49b572a443f884550e4a4fa42f784c300923bc46d586f2994734645978ff8899b1874581445595ca2d4c65184cd001e03ec79a8454899b3c8c5ab8ca315222c3c5818ff90c3a133456988e31ebe4952651c73d07223c8c57a8ca305a23d7c4468a5b155217645ab800f13d9328e57288e307223c8c57a8ca31ff2018c79a8b2e99470e447918af5161e176c2c088e315a63ac40078b030c3a1d3465144cd88763ac40078f231e062bd47418eaf1ebe238475385f5008e1cf49a98f5700323ab404284cd21613a0e5818b0f0c3a3a0a758cf351e463462757d32916a63c8a0dcc7012b1e1de40dc4ea991aa2b643198ae48f5f219c3d74e099c122a44747c8d51839394e1908e529c1347ac5178e8f1c1218cc03c8a829d1f01e453e4e099d1e1b061c88f22836328bc30d80790d8206c446a8e0914fe2a145418a7d152218cc747c74d1c2e2902704c1b111aa38245878e8f10c62a72747ce09145e1b040d888e111aa309c7478e93958e2c3c5858af72216128c20788b90f463bdc3d59085160d3a3e5178e0915ee06c446a8b0f22161b048994e099c12309c51781b111aa2384360861b1d1e398c7498ea9158a385c5264ea9945e186c03c86c1036223846138e091d1e23547318e930b062894523817d9122319c0be4e639cc62c0a749c62d0c662bfc5268e9315f628942bf8b7a9d27031431985e910aa1eac37785a710be20dc45c4e8f835e309a704ca2f15ae06c446a8ae50d8233765608ad9131a2a5a613ca2f0362235436080790c363fe4409874d2622508c48d8c271582337456c4c279ff23a3cac6929f125605f4207892c92374c4452088bd950a382453e4871959e2bfc4c68b2a83270f241e18193086d06c603c861b183a21c40d88f5f1e5506c64388a2f0c3601e436088bd02ca307439c81b102fa28bc03c892d12362b9c540897b88fa292a48dca2f00f2246c520822d1505246e4348a2f2622204c30d8855061244bc526898d24aa25ec52a8895184e246c528497b8f061f1c45388170af6498a496cac3152a44bc52341b1ab3e05920beca9b14f206c45214165983a059454e816510e201e430d8f5f148629e46fc8a9882cb3d7c60e816510e222f43608a2f00f2186c40993111e5627545208a47149a263492a873d145e01e4520830913fe25ec525861b10263cac4969311261e22141af817d080210b421580110a92359ea2c92fc82fb28bc4ff897b14ae292c03c8a410c36204c795892d26224c3c46788cd0ad61e8c235817d2ac226745288701178a12cc2588d66979f2f3c6994d67a9f203045da91ba93ab2f2c6b3492d94a644bc576416590e222f43608a2f00f2186c39382d111060e6c2ec8c1d125a275474988cd119e49b43f0846b032a059418f8ea39cfe2f6a0b2d31702ca1a7425e88470df2406c124862b24c615f41258ea19e02229a749c42d085600443f083cb25ae31f42b3855d040e363c1248d1b09e9275639387d71d76275434d89a103360252496ca2f1026508c7478f2b1122319c4964e8f95062bdc5128a4c9d072c0c2c194229cdf31fc7328e6b885a10ac0084e6598fe233c936865d002121c651788bd1ebe30745249311152e21c456a48bd945e22f456c8ad70c5e307456a48bd8c5a28bc03c861b117a233c2008c1d1cca2a1454e8ae91afe3d7c5274e659026405c5128f5f149a18bc5254e6388fa296a45eca2f183a3fe2360ca2f072e0f947a188e30a8a4a64620862b080210940b9938108ee0bec73188bd1606399436048bd945e238c6208f430a8a0f9494c8401084a) (ReplayFast.packedGroup 6 0x486c252851d0aca021c4c2459b827e50621d5c2cd15820174a06886b275204e48898a65070604fc56e882b10460eac5e98a9687570174a06886b275204e425c911314ca0b34200805d027e2b74385886b275250344138a97272a458455687a30ab60fac6508e471eca392a09cc2cd027e017443593a9281a166c4928ae5171a2d1c02e940d10d64ea4166859b124a2b945c6813908021a5409f8add0ab6209c9ca83ab15592e366cd8db111ae41d42a0853d0dae07ec8bb43aba2ce0fac72380a7171a36a209cc2cd0b362494572802915ae017443593a90d2a2b7ca068cf7079a41d4292813907d62ab209cc82b104a0eac1d48269027133de02e886b27521a5409f8add0ab62d1c166859b124a2b94014940d115a33dc69286d699ef04fc56e805d10d64ea4a068827171b07ec5329161152d12be69288ac827309ac136805d027e2d1c5708add1326285c4eb8823027204dc8038903121e12bc7224925827e2b7402e886b27521a5456f87b515825034411892519423d42492cad9027e2b7456f87b51249166e02e886b27521a548b38843059a2b04a06806b00ce07f41fd8f89069a033405380a5149222ac2cd8ae4915700a4315459b95b2186c67b862b0c5a18e4aec88aa859b04fc02e886b275250341fa859b15b234bc45388ad15c223645728b8d0d2a2b7c68e81fd0599347609f8add0f56249602e882512492e3602e886b2752503409f8add0b3634bc57083f5114e236457287ab115a2b6441284b9124b2efc7458ad68b370174a06886b27521e7c3ce906f14921e2409f87931b762b6407a84cf03f6362c53244cf95c22b7c1fa82cd868e2a5c1c48924827f017443593a9281a04fc57082cd15820fd42cd824f0f3a310c3cf8a650e26299443584cf071641bc068831b063a0d3c54b807d0d920dc4902887725a62cd22cdc05d10d64ea45d1813f15c2017443593a9281a0b342cd8ac08f17129c03e44cf90d6133a2cdc6930dda299438983f510d622b42a0871b094a12e436881f500fa0c7454b906f06e20c0607a8876859b017443593a90e3601741808a65027e2b843c58ae500522b5c56c886b27521a4ca068b8d0df21bd425687a30b3607d468e876b0d9e121442c8595059934763898de08b3700a434986d11a261e74621848520ea216406784c30b352e36180805d087621ac9d48693281a08245c686d11a261e746219075094a033c03e831b1a3a469a067c31d019e0d325c6c13f15c20c0453282e700ba0e0c3898f2e86031e2c5728029087604fc02e886b27521a4ca06871d0dda07ec25c8789060208745c68aad06320a8c6d495112aa52e3602e940d10d64ea409f843b0f162b94349871d09720c041048a9706da20ac4118ee4860307ec743871d002a4b843f183012b751e2e21d813f00ba2b6443593a9281a208c45888e912764d6455686b915ad1c7e49d8789230e303400581790f151426067807c899f03d46c58a4889731e7c3ad413f80ba04fc560886b2752503434987170f261b440fa8cb10d9e24f44128a970a12133c8bb84b911ae1e8c6af8ae4859b3a6c56a413f80ba21ac9d48d2f28190176571805d027e2b8438f88e100c22e346058c0728021a4c3c986cf0da20b347e684d10df12e3602e813f15c22b8c6be806111c21c7c79f94010d261e4c5c682cd0da20a9412682fc9e7f2b8c02e813f15c223849b78f3f15ad3cde73f91c49e5b2214845839c9daf17bc1d684c30fc242c2754d553069104fe09f8ae500522b5c02e8ae311aa3cfa174c09b1e1504fe1748ac115c604fc56f87a7104638cc6ec8aad145e17de2fb8ad685d33aa456a8ae3027e2b7c3f882e915ca3adc56c4ea995c6017472ac8e321511ce64118dd885d32b8c02e813f11ba31d434987190e72399463f82e898eb00a46c894008e732b8c46e805d22ca1c948458739110a30f41af94011e6e1a4c10486f909a2344c81f81c518e91ce646e942f11061cc4a00405d95c60174570873914ca2b7409f8adf27b22a5a6b1c5ef1ca92f8e46a88cf119a5584493c56b08d501760078ad715ba04fc56f8be3124e3cb476b89271e5a1ce456e9441152e3aa4532882b1046500453f872b06c601746b14f2d924e3cb4a00872b11053cb6560873914ca2a5c1b48add288220ac41180791dca2ab2754c9270e72299456e813f15be220c37f8e2b20962b92493c73915ba17d42f78a491eb2299239cc92728023aa439c88e11b7d3aa6493940119e6500403c8aad001e2b5c41188d511c63cb25f1c8db15ca2b6459bc6331b11249e49388e11ebe383454b800f15ae292456a882915b24c446f849278e9a2f8c4938ac11ed22b6454b813f15ba156c0078ad72622307446a8ea923822cda7b4c92715822a5c0078ad7104a3da41cd85a111aa3aa46338ae49ed32f8c4938ad9152e2b040078ad7104a29247b48ad5183a23547548c67166d3da64148df0924f003c1cb88e313823c8c2d09311124d3d764718f6e97c70e443998be3152e003c7918ad5008e292456b822d15b13d6e2ca88489eb3510454b836f1e6f20ac4118d62942b0c6418e920d090e01f2327c47108ee0b2c17f413f827e2854234940120ea229c327918700f22ab481a879128023cdc7abc177071a482a79bd40115ae3cdc79fcad9105242a40ae908b15aa29246f88a9688d31a543c48c0d114a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa44718f6f08d228723f4c34100ba215445e41e98682002c02e88550fd229040f48a5d150a177c4c2846911c623544928a830c3a246a4c2c05d10aa0d04542898500522a0c54087e9170b29041168a78930b017442a8341150a2a2c540800b1d6e2a42492ca9101f6509453d8a7d10b30b9c20490e08bbf2a0480b863900522a420f4c05d10aa0d0454087e91482216453c8733133a2a2c2ef800b10522a1475b8a91005207a242cc05d10aa0d0454087e9148223547668a848fd30d0402e88550fd229747af88d500ba21541a08a910fd229741cd87331502209419a8a7d150a333c53c47e980ba21541a087e914f111a674284688fd3017442a83410fd22a02403c39906691fa61a0805d10aa2094ae48a910fd246f453e8ccf15091fa6115800b00ba2154544870900ba2154544800b0fe2209c41190c329891e065de85948ebb034486347598f46117a2cdcb0f15662a7477b8bf486830d0403c800b0fe21cc4acd8f4f0bde0e348cf83910b36235433186bf097652d43ac8cb71246002c3f88823104a4cd23acc92300161fc441188250b2a07d422293348d7f256485885cf0baa021491746638bde1cc470f84c3075a157c858460b899221622cdcd630681156e31993aa89cb129c36a43418ab60e4c1a083f511c6020440388a686830d0445880791246002c3f888252456156c1c98341116201e43498719097233048d384e51aca166c3168ff9177e28f46d285148b37208c4128fbc8ab70d044588079104a156c2cd892318b6327a2cdc34100f2238ca12871f11623fe400587f1104632aa2adca9900f22abc1a0841500161fc4412922b00f22abc20a86930e32156c5778789088a568c367947d24be36122adc82312e10d0603c800b0fe20d0457a8ae9155e235438f86db14ce2a642ad8cc1187a22145258ac306be06942018c928ab7235436d8aef0e324edc3ae43418682238c46a959b1945139634981fb0dda310c44f94f086830d0438c8cc1187a02740ae935900f2133c6b284ad193e208c41485ba899f39fc331434180f2002c3f8805d06821c7c2678be30db6203c2288e6d172a066c23544cf9e3e222c7928ca2868301e447188d508aa3502166c3fd1885002e0058b0b00ba002c4288b1510aa2a344268b29059a133c57f86330c5e0d045958af111aa38c2267c62d0052003c834931e86830d0431680790c6618bc5958af111aa2e5438f86db119e0b6402484510fd21c6476b4341871a0fd4471942515fe18cc5958d9713821d645bb42cd801601744268b2910a22c5439882cc86030e3493d42cd801601744268b2910aa2a341668a570bd20d044288b1510460c021a0c82911aa220c2f78aa517962bc2180c07915762cac875838d1e9e5552166c00b00ba2154546884d165201e455d8823059a238c46a8acf219a2caa166c05d10aa002c546884d16520e4c42885a11629002e02e8851109a002c58b940111c22c1439b8e0d185e0b346608a50859b21444268b17153e4dbc1168af880170174426885500162a3c16688e121450b3602e884d10aa2a3c68288e11c1a29e402e885514822a042ef8829150a07a680b8bca8273229482388a6812f1a640ff400b8f26002c470872b170a30a2005c79300ba213404b800b163e02c63498e7480170174426800b012e07a45928d2f15a207f43c98823059a1afc5c68b2d01621ed45df8138859b025c3c9872d0d9d02c602e884d01622cb20f4c72d03d1025e005805d109a025c58f805d109a1e4c69781fd0d962e345968ad103ea2a9c1668bbf115a3e2419c84a700fa1664ae342cd80ba2134586898d1601025e02e884d0f2634bc00581fd0d962e340fd809714e902c602e884d164a2c3459b8b00812f2cb4568882b154e0844058400b9a5e1e4c02e884d20e6025c5c2800b163e235c596932d0f02139209fc31b063a01f209ccca12a69025e3c9872d0dad017602e886b281a4ea409c8845012e2b9409f8ae10f26235c6cd800b06721b5209fc05d281a21ac9d4813906360c7403e8845027e07ec39a8cec827f0174a068139152e0b34560836d06322ab49ca813f15ba208ca9b42cd80ba503443593a9012e2b9409f8add152e0fd446c8d970e3e229c56f8c4302ee4bd44a0409780ba503409c8319027e2b744128db5012e3a74570409780ba503409c8a9706322ab4422813f15ba21ac9d48cb1012e299209ccad900ba0b34572813f10d604e41788ad70c662b7441188250682017409c886b0e5a4ea2166c13900ba21ac9d4940d059a0eac46b805d10d604e49d4873500ba503443593a9027e04e456c82cd06022b0457082f115ba209c5328a9728820b9c26788ad0b3618ac25485370ab60d1c1a686d50c160e8a2adc6ff0d7e45843d187610ab5166e02e837102721bfca068f2f282d133e3ce8c430d9235c21d5c8a71152310c36494168603236438f88a70d92133a166c05d281a0fd443593a907d62ab409c813f15ba1cd47f44139859a2b0402e886b275204e43c98ae10f122b7c3b5813f15ba0c045dd8a6486030b3402e886b275204e4a06879d20ea04fc6dd81fb234a2d0c1c7830082730b3402e886b2752503409c84b90d9e0eac5c68ae515b2166c5568ca1177e150456b806d02da3154200951a8b370174560940d10d64ea425c8b8d15ca1b440fa86cf074a10242cd95a328fa) (ReplayFast.packedGroup 6 0x1e2c36a444980ba21340f48aa70892017442681e910aa2a3c83a93a904660a1462184a90da911260f4805d109a2b4442a8a8f07d62af420183cd275208cc5868693247e2c7c4fc8a751af229640d2836b0891170e1fe80670f1219a4006941708bb0c6c50a428580ba213400581e927522154547823307fa033c91f8285051603d43f8848f08ba170c1a680b905da1b4c24c85a48b870174426885503d22a3c11983fd019e0c6c03e93a9247e0a1467682ed83d21cd49d4428b871e53c2142c28503d201744268ad1001629d41738855151e08cc0348aa705da2c32142c1e9050a01744268aa715a229d41b4800b05ce4ea442a8a8f04660ff4067923f0fe2123c5808b0d13ee26cc0688da9069a2af418d840300fa45541e8828b094a2bcc00690250c6e2c92142c1e900ba213442a8a8f00161fc49d4848f050a2c02247c02911d24d62142c1e900ba2134568800b14ea0b9c9d48855151e08cc1fe80cf247e01a45538b0d0bf20a14579828b05db29641d191a9157a100c870428b87fa01a42f880d1069a211c99794b50976129424b800d25990a160f4805d109a4ea442a8a8f04660ff4067923f15a2002c58688290bb618bc5e58a5901a20d3418d807d094a1b54369876b0dfe3782119c1e900ba213458689f7136628dc42a8a8f2752002c3f8882903aa07ec0fe8a75091e2af41428029160211741768af3166a18bc1458693154e170c5688bcb0e3605640ad836908060b9c81287c10ae215cc80288fb16e2008410782328b871a4c0fd83f511b245c46cb88a7255a3f3462186c9086605cc6f5847285db170c145c05d109a07a442a8a8f275207ec53a800b163e1c24145882705d9170e0f493a900ba213442a8a8f03ea16540fd95c7063a01f4969871b24090a2e02e81e9109a1e8c9d4800b0b862c943d28b1f0516215454781fb1f9a463a145c1e900ba2134553805d109a07a49d4800b0f46170c59287a5163e020c043869305161c6c1e0428b80ba21340f48855151e4ea40fd8a7500161e8c2e18b250f4a2c7c142917115a20da43f881fd060a07d4247828b157a20ac41182db04123b922e1c1e9050a00a402e884d091e2af442a8a8f275207ec53a81fd00161e2434a871f28fa1d8c46c85c315a20b9c5538d83079a19a429b91f91ad652f2142c48f03d24ea402e884d10aa2a3c0fa81fd00162cb439c87a30f561e9c58f8b250d261e249ff947d0ec60a140438d8517451ce60f4805d109a2c34596848f10aa2a3c9d488230e722c949ff8b3316011ce63a0800b03d201744268b2d091e2af442a8a8f275207f43f8882712360fd439c8825108e2c041188bbf0c2222b427e876b2725246e02e884d03d22cb4411940e8e7307a402e884d091e215454793a903fa0fd44128b01177e22b436187391e624c8a39cc739001520960f4805d109a2c3441185f91665123e0f493a900ba213442a8a8f03ea07f400587f1104e209449d83eb0632246c3c4879d222a2c943f38349091e23a459684590f4e3e32247c1e900ba21349d4891b0f122c9442a8a8f063207ec53a800b104e123cae38b1f154e1e94461c70922c1123e0f4805d109a215454793a91276236456881fd03ea246c3c488c307d64454621814500fa2c94364876b03f629d4005848f1f562eec58f491b80ba213442a81e9151e4ea449d81fb03ea07f400587f1104e32845df8925130a23a450e816d00da150429b86cf0dfe2ddc461891b016a3d8c7f388d2923707a402e884d104e215454793a903f607f449d8319001624944c287f111d229d450e8ca102da01b429b85410d9e1bfc5bb8b252b8e246c58f48c58f4a4582461c31907d6230c462920f12d12dde53a87610f461f5c1768b1e943b07a400587f100ba213442a8a8f275224ec4c288e915a2209c49281fd19422efc580831907d607ec53a81f5161a26cc51b882b1052208c62a85fd23861004462842d154e3f3400888490ec20da42a485950a6e47e45798b351ad618bc6b38b1e930b209c02e884d001607a49d48855151e24ec49281fd19422efc5808b0d1046209446c8b2d0c6626146538c54930b07a402e884d161a21545478ca1177e2c04319800b104620940b6806d0a6e22dc6ec87a30ec22c92492c1fb14ea1a4c34a86c5163e0b4c592891b8f4a0bb68b08aa685a71bfc38486d703f629d20f4c1e900ba21441698ac9280201e455a8823160a0bb40078af912361ae458c491b962201e455a88d519e652da176c05d10a207a4a00891b163200a446a82ec923701740f4885128024fa400587f1117b29443928b05153e424457585ef0986318c02486be8d6f2ea445442ed90524fa475290a90bb21adc17647e987fa3a82169c05d10a207a4a00800b0fe20d0463a82d316310d0647183f51fb62ddc81a87911ead0b4e0f4805d10a25004471800b162631cc2f78b051d6e30ba0f4c2d311aa358c0f442d3917a07a402e885506820b4c52085f31522208c4128a850fd222e4867839914f2103c53e48bd83d2017442a83411522002c3f887a3075a430a3f4c00b0fe2017442a8823104a003c8618e8915050b4e45e805d10aa0d0454881e90fd218b4542863305a62a0a45ec34100ba21542f48a848fd3017442a83411522208c3f48a8301f6509487247e980ba21541a087e90c3a2a123f4c05d10aa0d04548800b1046)) (q (ReplayFast.packedGroup 6 0x2ab41e78baa89c72a0c2c18a7e843308645418a85095f29ec233c6331401086610c8467158d08664318dc9095e0f3c10c83e0895f2acc2e08ab0849b18746fc40d9810a020c3f74061849a23840309275110a036464588a907f2220c2fa839c88cf2b0423e8ac488af2624556425994f62ab423e8a44816f02dc03e406380c6185c30985630a3e1a746cc424d81b2322c470806111520fe48c5824d124622141af959f110649d46e483cd0bde11549808449223a09648268a010c72292a10cc5c304321a0c5668a5521f22b7a224ca9528962a4a126c8e100c249d48c580d9191622a41fc878304990e1e5408a85202e0b265e58a40849b22c47158b57001600a422d88e108a23724126844884b32a4c3748aac8233119c555406181b21e6c47082591016018471588cd11960eac4428457059611ac17e81b108a1018612c80d90f362efc892806103620becacf84ae80c3093406c87830f362efc8928259191605b46f988e100c20e1c08c8f032656204c1648b03164e11d644a83e085934cac409829707c104661838dc917260f1422b888480c3093406c87830f362efc8928ff9102609644058c8b02da186c470901300c211d40ae84e305fa0b2c16482c727ae1bec849867f1086211434e8c45095a116c08c8551106616dca8745518016108c42044e39ff2204c22b83991e0e228c271855114f22a7484c8a25152d15466e4800b179615422e1d083150d15465228a511e3a2952271ca8115aa4a7c57441cd8df61bcc0e6822288c32c3c7318ae484b303643cd8bbf11c2220c12c959f0362302c23085ef095f204c7fc8f071bee3462230c0d90f061e6c5df824d04b206c422d838711c2372400588b11c5634045ab844988920eac3e6932b261e21021d5c8cd0336232a12cc38711c2221406c82591c563404ade83ab0893004423587d516b90eae64581731be60e742148472839f05b484983c5039e0a1a12cc0d907560e1c9c08783049a238444188850f36322c0b98bbf1be6186c3cc85ef0bea204c7fc9271073a096414b84732a32388420080110af2207c3d188c08847108c587886115d1108e81b942110c24dc21d5c38711c2221444180d9191605cc3cd8bbf0f0637cc30d908b073a11cc2f783ab103e135c7ea86fb0d3e4bba1d5c4010f461f3470c8ff91e0e108c22d88c124e10e1e470888301b21e6c5df824d0f0637cc6458799180e01e477183ab116238ac2288b57070e1484422884706360c7403e844918465672224c45b2656112222dd27f1572226457e4449a61e0c1c1f043ab88ea4e5c99585ef07550fa65bc8ae487c3002c42043aba702002c409914b070f505c4de81c71b950c8e5518acd1612263457e4259a656002c9cb8ec281b3036447088a5114e05e4442888304b201b483a8beb24c60a9c410881919521e8c2f785f509ae04e401480631cae1f4437c83870646212451e804307390c8e0e58322870f00a49cb80170b324cdc11189231e0e18b4460845481b3238445288a702f2210c441825900da41d45f59263054e208440c8ca901b2135c09c802900c6395c70c87d129da242499b425991c222140bc806b286214f4230917703623b8c1ff424d91c21cac3c98259110a22944538179054e118403685410a7a382c1269176851b25bc452428594562b5212cc7930e5623844108883114a229ca18817900da138c1558e0a84670b5c164881883d317bc39284c316f615ac5fc40a791ba0e1a03ac55104de24d449880750c8e116a052c8cf0852004202ec72d243500be69783f3191500b62a28df307c1002e01781e900ba213442a8a8f050a0fd411993a9001600b43ce80a5001a1b5459288450d261a6491f83ab069a2c7c17880a711b21e9458082a3104a2cb2052c1e9275200b43ce8069005e01744268855151e0a141fa823329be0964257402d83d201744268855151e0a141fa823327520294422802d0cd226442e1862a805b017442681e910aa2a3c0528319063a0c6c4238845050a4ea400587f1104e2c94016876b188611246cb83e9165a1e9c1469393160213f411881431f89112601781e9275200b4363879f188601744268855151e0a141fa800b0fe222745df817302ee2c04a09828d165a11246f594f6889301f47e8956311950a3600587a7104902960f4805d109a2154547828507ea08cc9d493c1068e0e2caa980cf08920292067c7890d2a00344c884ae814b0a1402e884d10aa07a4547823327820fd41a3838b2aa64ea4592802d0ed6310ca0b83e8805b07a402e884d10aa2a3c14283f51efe00bc142805d109a21540f48a8f2752002c59687a7104a2c049a4802d051a1a4c66c402f83d201744268855151e0a141fa82332752002c3f88445019e1b4436b8843108a1a4c91f84a9114e12bc9e08347014e029422c823118aa57642eb802e819f017442681e9275221545478233050a11141fa876b0f3a310c3cf80cf247e1b4c252807d0636469c9e0941720de554c1f48449973224ea1f4c00b03d201744268b2510aa2a3c1428d97165a1e9c3f88827104a2c049c982312a410bb61f486f2850b002c3f881e9275201744268855151e123c11982851886112412c834d068e12bc36a86d7247e033417683a284b3310c42286d504b222b2224c1e927520a14621823300ba213442a8a8f20ea1124422831b063a) (q (ReplayFast.packedGroup 6 0x3cc41fb8c41193238440058cef1e0e0a240e9820917420812069c00f067e088401480fb01a61c640a18c43083254bc45686d110920aec77a4143801e034c38c833f044200a407d800b0086097400d814318b210cc30886150412072c73c859102d205ac7838923069a2e8447d88f71525050e030800f0442034c19f8043009201a42be8e1f00520884069800f04ba1c6419f804301f6002c152861126ae211c0a1801119de07d47838923174256e2152c221005203ec14b862d08d61fd42bf8f07124622ec68c425d8e320cfc03e8a3d0fea184444b8c59099211aa021c061001e1c640148821008628f43fa861118b211aa021c71903de0f2c10e804324f247dc26a87eb27ae0972069c061001e0cfc110802901f6034c1528f01115a05ac30a86170b22165c7db807d29e63c1c2669484854b00a407d806101a6003c19f822108323cc41528f0729090cfe34e869f00f90a96030800f0e4e00a407d84191e62212426b8a3d079608743f591f681a70884030800f005203ec2a380d308320cfc152850e8a8f01a47808f88867f0884007802901f6106419f850f80fa165ca3c433f844200a407d841901a601240078bdb24de01b419f88a9115a0d242a1853f12990cfe0698221001e00a407d841917b649bc0368725067d142e10488f6867f0184007802901f6106434f8f31067e248c1218ca309ae142c0428c591ba9142e7838297053a1fac26886f518b62224104835f0a15135e01480831f6e375219fc00f005203ec20c869f1e62135c44f88851e0e248c1af833f19de49f40e982090a1600a407d8923052e090c62d8ca289af0184007802901f6106434f8f310092151c49182431946135c444835f067e33bc93e81d304123c1c14b8c5b0a172a646348aae89cf2bbc52a90911545135e26b8c4d05390886030800f005203ec47088ad27e62dac27380690a1e3bd4069807d1cb20884152c39116b108860308029001e2dac273850b0a1e01f434f88e1115a03ec9f98ef51cb23cc45ed860f0c1201a414b8f0708624e7c008923904420a943ac8ca291c3018400780290a721c94273c4e7291a31140a6450d89923eaa273c5650fd650fc041957d28110a5e14b8029145e4e5a14bc45b052e018403c88d5137a139c47088230a1a2bf45418ac515ce28745998a9b149a28ac56b450d88b601e444a8a8b16a62954286847d15bd2d4e14b88d52116139a599c39b05a114b64678c7d0a5a2c8e21680109457235486a4a1d94d201e45418a1d21ee2be250ec9bd11aa01e44c2c7191e59139e14b845b00f223544de84e712e725f4ae4839d1a61139e4b982971636018422d8aa3137a2b3403c8a8b11c22c4c50a8a7112e60a5c22d88d515be2bf403c898515de457c2734a1585ce084438483611bb925ce22d8297112a018446a8a9b00f22a0c57d88e112e630747af8ae717c64d0452649bd91aa352c7a184250a8a27124c2c89508b60a5c46a850d0c5e3d7c0e8497d82fa309c9304973912a4f645344297852e2c9c44a8b0292df219c0308acf151a29cc5918fc30612084481c868916562f4c36f88d51c7124d653e83091269089e16a822692db00444b4c0f30ba924d67778acc9263219ca64492590ce1b6453e8a912186307a48dc40f088d2426141819291f723ec5239453148123ee47d837b06ee298a47dca7d07022972470caff112a2c8a182c65b23b90b6e54e896d16110a9616d81d3054a0c1213fc59504fe3b2226cc7dd0fbe0042266c21d23ed09f648c84d90cfd09462668ae482fb1ccc880817d0393164c00d80190bde12ec2e785d303322dd20bec17d10423d74399852311623074791823f04a210c416a928d063e1a640e48cd1032509460be8f23047e307439982510d3207240e5827d1aea1b42128c17d1e460924399910100c217bc35f84bf1042003c114807d04a2020c16792f90cca032478b48558c3a19e2414cdc9223909f64108f5d0e6607bc222827c82fb05f412847e59f7e562c53e449188fa2a32128c82100c2003c7ae873322023c8c2f7827d0d2a1e2422286cf04a251f425491f90d7d09f6030852326d2003c248417d9042003c7ae8733220206c413e86990d2a498446a87e502fa2df456047e58362498446a8f5d158e14345878a9d18ce2c3c4108b0710be01840078f5d1d2505f6030800f00f22354414817d158a29343f2862d1e2e213606d897c8fcb2c0c14b905315f505f6007861d08fa1f94523863302f920a6541861d1c111f9646a8e628a47307446a845489cf20a4584427d80c220840078f5d0e66394c03e831f03de074c94384450da61b444b9827d183a3c8c2f781590952227c12e88d516a6148c26a84e70fca0a5c9b4882700224a4c2b6482994aa2bf423e8a8a904f05047c583c5032e1752412c21d1809208e46a8e6e90431a4c261903d008616540f4425984b22ac23e0d0a7157d1e2e97294f28e730c7496982ec8e57140492e46e995a6218456146c993423aec363c19b08a211aa33fc8a71dea04e2323ca690b062992030c73700c118de54c85891535170e57a858916051706184836323391546716849f03c628c46ac832f01823c82224c44915b5138e7838ba088af2634559433395f229a45418a4d06662b5a224ca7f1582115c53242199246112410c84e30aa2160c57b8ac5214a2ac22a8cac115b2) (ReplayFast.packedGroup 6 0x1dacae48ab51ebe29843848e128e733ff4319885f0e71116e50e845a8aeb17bc63180490e4a130c35f44a1894224fc2ba4b2f8e224d5251ec71129a92876014939693fb1c34a6a430f861e030419749c5953e1c3455249af8d3a1a7ca27496f83324b0240ac8691029059e43381668373015c0dc496790ce359a070c85101c107a643181e8929f214c6a3494d9162502a497c5e30cf5246e1b0891a8ff31a043fc492b80c22f8a1d7d369075d24669b48bde85a71c1c16948fb80c2203a47bc01b18452386387892e88471f5c21147b78d121eda45fc86116c51b762c986dc82bb057459a48bd82964c5a446c7012b1d21fe4288c4a90fb091c9e948718f8a36da3fac9c50d791bde43086f68f5f1c043d747eb909e4a6a0a8c7d71a8505168ff804280fb051403e414b829601f2065c0cb00f90336066807c81af054403e40b3816601f2054c0a900f902d605a807c815702ac03e40198032035a0aac01902a9005e00b815481ef005c07b47e58046160400580270b511f061c0915a8f7312fc2f885d48ef7002c439465d95ba002c5b28ae084ff17542e9865d0cb609fa3accb6527721c2c539474b8c3a1ee239cc8b729464f0a364c0fb14ad1ace6368afa8ccf06340bd4181972e060400e460f8016168a304c8dd1c52232c46787dd085200722cccfa3148e298c1b78a948b2f190c54c840f158515463198afa8a1f29ac3198a68878311dc1e0847089ef24ac57f44e79832298204ad1850129051e0a3807c89af1c4c53b44d5864232da1bcc37923290c8618f8320899b1294a5c409580221f6404a40f9815e03e44564485914e10ce2a2847108de05cc154806c877316bc31783b9263d108e34d89fd0d6510661fa824f114d0f2e6cb8545114d0f0616592ac80570a5c0158468877300a457f40fb81f60aee1cc85f518410446041819281f7072407d82bb15e20ee45468e31199622fc46a8abb16562c2c44983c10c5a18cc0888afe87730ee458588d5165603ec0078aff0c6622440e483c1a8162caa1dcc2bb15e206bc5398acf064a17d407d8b1d1106428c55286ff162a25bc18483b91c5a078c42983750e822b8424f8d59146626bc3bd8bf08773214c51842bb959e03ec58e80ff146627cc4d782bb151a002c57083b91ebe21f47ef8aa5061208441e08b2b2b92154458a43c198262a321dcc0fb001e2bfc2d781c911aa2cac98f889128150aee2d78acf039222fc55d82bb11aa4b6459542bb81f622fc0e495c481f703ec15d431d87fa3e9215dd3e9151903ee8de832505760c7458a80fb16562bfc5678b0b131a2a9207dc00b05762cac0e480fb2ada52621d0c7a31ab50cfe0f188531c7d0c76429832505762cac0e4874d1616526455280fb10e10a261cc82888577235484542a58d361f5c4d08ebb0d920eac215881d08d6158c5f342898bea1c94446425d91aa220a102c725201602b4078c0f1255d07a63928e9f18f5074e0cd83c08393072459581d30742215c59490a9163a219c55241d390ae235459441c990c62a920d9c4c309ed05ae791832507360e5c52b8ae1246628bc23e8afe829b2c1c8068b0e82871f945218a7906ee2a5208cca9d1a162a62056c1e918f5010e0218bbf023205340e483fb015a07dc1c89331069e0c7495940ad829a018400781c9005203ec0d980ad02320c944918f07028636ac14b806282a7211418d8738829b046402186270c522efc030800f005203ec38c86930f3e1b3ca9d816b147a0124424814d0cc6074a0a6ca3d0052053424281530539053651e814d00fa02cc30c41d39f6e53cc6ed41c983a6072401484548393074c0d98043023200a403080fb2466189c14b892303920812110cb0914aa429454542059c9a218403141c9801e1c9c2c881c916f6130c2f78d1b0ca2507a0e9c043023200a403080fb0c36521441880ad084506ce08c80430c4e2efc030800f005203eca1293f311c62fac1548c4103660e346e482052152002c78381d2840b54e457041d38e962e84a669496836711dc237818d1f6905ae34981b28087010c08cc061001e00a407d800b052e46f49f4874d124602b478393bb00c65262056c061001e1c942c88b7b1de2259a021c297005203ec0b58061015a248c021845507223c8c78380630285034e5568a4515662a4c8488aae80c725c4a30404380c2003c069816b0086018c0568029003239642cc8e91002e046443d887f1e9a554c309862d052e3bc47838ec0823300a407d892300c2003c3928ef111120d7c87681430232074c5978af483a70a5c83688bd09ce316c4a7414383a62b3a056c16b01a6166405686110c5a018401480fb1246050c3e08b0e82870a5c1dc40ad82d600a407d80d30b3200640a1851f0ac6158430980ad0bae018401480fb052e248c7269095105218e41dc41438a72564a031c16b01a61664007802901f61a4c74888490166185c309806316aa01a4789404382d6034c00c800f02861c643499359178222140a680430739050e45288a9055e034c2cc8eff02d60184007802901f624645c587a1013a1fd42a1853f2152050a0e9cb2b15762bc452b8bd5154905ae0698599001e00a49f988e3188222a477f804917d62f742a1853f0fea387c62081439fde199a069c00f0e4a0184007833f044200a407d80d3284a4fcc78084191092165c03e88e31152)))) (q (q (ReplayFast.packedGroup 6 0xc8c3d285050b8a2d9c5cb80c3084e2f6c5ea8391044117160e483230f4a2bbc0e483230f4a14140b58b9900521e8c5ca862d03a22e02282c16b03922e6447d88d524290c8e0b581c9173223ec46a88830bea05ac0e48b9911f623543d18f9f080222145c08a5306462f6c282839117811416529816b03922e640148afb0f4623545c0850516ce2a841168aec8a0b05ac0e48b990f4623ec46a888506463e7c20092d486470d7c7cf8401172a02040538427072e2a846e48b97215a29ba0e4c8fb02d62cac3d181c885ab0e3428241c991aa2e547cf83ab110622141af81c9010201e41c88acf018610bc2288aa514e60b5423585c50df62c744338a1c83932c2c0148aff01f60724570861d244d07267cf8401172a235407d8b67172e109c9a7416b86461b240e4804313122a943d3816b15e2038c4c0416b8646010c4c488b1039223ec77b8633172605ac860808100f243ac0614b9396a223ec3d18a559de231ea3d3c3230d9222c477b85e921650c8e52a80430f4e0c8a52ac043131222c447d833501020e648608be1216611f477b498995fe1e9c57e48fb91f61c945a8497f9e021ada47dc7a3172623545ca8f9f07561c944bf846b11f62c7458d8989241201e477d873d1fee2eaa4c4c72512fe23ec5768aa1160e010c57d822d0576294a47dc97f0e4a2e4c021898917b623ec77d8a55177523ee46a804311f61b6c6c84a5597261c944c48bdb0f4a2a8c4bf8aef0f463e7c2008d7f057629524c4cb930f4623541d58b9512fe11ac3928f9f0802010c21d920900f23bec5dd87a515460c241b08edb0e7a29c24bfc7250f462e4c7cf8b9511aa2d9c5cb80c3084e2f6c4c4817d177a2f544bf4bbd8e4a26240be8b930f463e7c5ca8b97084e2f6c46a8b670186100458e8b0714de409c77d8e311753453452949898e4a2e4c3d18f9f172a2e5c2138bdb11aa2d9c0618ba917a603ec8af8e311df62ef44c44bdb959e2b343d28aca97a71c945c987a31f3e2e545cb842711aa2d9c06184010e7a2f4ca1c8bd58f4a29c44fc8aa297a72c745838a53178345345374bbd8f4a530a5ddc6c915fe2c2c578822d15492e165c28a8297571c943988ba996222c4c3d28b149733423c5904b939656423c3928b20971b158c3b44b7d8f8a1d8a4abc62f0c72255a5bcc84f10d603d4a7a49d1a01617c407989d10b9d2ddeae3871716eb27741904b67919623342158b9696bb218c5d04b5991222496458892489232bfc24886c8921324242ca49259512249453c4989931229ba5a9caa321ee2a92591caff21ee2bf255cc31b1d4511a638f8468943b084477346e9916229f437481d6935b38cc061498b9646233a209c4131f01060646d910d060a060249fc297183d24e64308f7c9043195432880108fdf206465487ee90370e6428248078996174a078c4cb0ba6173c07980f1112d132e4218b670b2900ee26484cb00751f0670c881a8c97192c893445786e226521d0c7210af2205a13ec7cd0e2e41cc46f8233927208cc7e642598e3a0bc2069cda1172e233a061ca9301861c9406982590f8230f212ccaad0742291422b8aaf04b209f23e0c3a108ae505455780d3155a237455f80891565115e06983a100c2030c126c5ef09861afc024839707a908667a78663072e0122069caab07422914069824d155d034e06983a1148a2aac1b58061018617bc85484c311aa1afc55f919f009209244108c050d36116c021821881a70e84444888511aa2afc2f780d28743030c1d093e914f50e8640383a1018617cc79e888311aa2afc49182051de216447fe81e8874317d455680c31e0a2abc5558ab3064a03fc44488830736235455f8639227e2634558804308ae0e84800445793162abc556825911aa2afc5598061157629841738361064a283c55a93b30e1e246ca5483d929590966556861b1566187455881451556030c021869b00c200a455f8abb0016096455a80ad155e18e422b93e90e9a29ec9d98a6105ce1c3c549891b18ce0f3441a8645a3a222b222bc029157e030c021869b01a602b63928591015909660618725028a010c0308029157e2aec33495a3079a0964410874d01a5096653d8aab00522afc53082e712362a4a061caad001e2ac450e800f15622acc22b8aab0c8a29140d28aad0bd219dc3178aaf0cfa15bc06187310b06002c12c85a30932345a22bc645001e2acc22b838d04b1115e22b80c30e62003c5588ab70a0a3d3c55f8039155d1916061810101862aac55986452b3629ea322c4570fe224fa22bc061157509f66f28a7a849b2acc0708abf005208b45584161845a2aba070ccc7199d030e5498161148a003c0618abf1ffa2ab45588ab51566187431985e9156e217c2c186811316283c4e78f670c8a0b14070891282c3003c0618abf15620aec55584571525030e0078ab700c2235455d80c3049a0584679827c82c32aac55c87a5156a1db40b0424d956601846c882bb04b1030e55980c314f61f043718aaf049a0aec522424d955a003c1268ab08f8329ec0078ab300c22aac49f825881872ab40078ab1156e2ad42c18ab30c3a018455d870111aa002c4c58a0f139e0d0467991311556298452285e9203a169c2d180c3017a12744d889ad0f821de41069144943b1874559493f95762adc21d800f156224fc39c8abe927f0c9421d88d50cfe) (ReplayFast.packedGroup 6 0x14cc51b808114260bf4519870f0122023c3c38079141e288c225848308120f3468880910126095c0478093115a229c30d88d50116205e31986788f0f0bf4519870f0d4e08ac8794081866a05140408399142e288c50f8a0708fa27fa299c2fd14661c3c425896f27710bf6468822b00c228dc425871105fa2394509838327710bf634d87c50f061d8c3b08819102e1e1c163853305fa23f65f58dbc91a323f4468896f86e2282a492c5e7142d234646888fd8e4a28da468c04d009e01bc038807300961c6c61891fa91831a6c26486fd0b9e25bc2e9475b8d2a1d6a22ac69b22f9022e22a808a90fb52542eb485d93ee26cc5b944738e5e46d20e9cc5903a50bfe23982ff1dd6021c04188d090231a6c5be47f38e4646d23e5c3210791198e123887d16aa185a2dac5710c6219ca26bc8471d2a1652247c663064a2b4c4748b2d16562c3c24787cb1632002c57285e70fe641d4408862b02ee3afc59086930b6a21745f286ed09ad16d62da92a290bb1b34252885c8fe72c643ce84a917463afc59047cb95ca2cb4595870d29aa2c3a3a5c6350e95123e3318b2d16562c3c24786e9963227f45724663965a2c3c6088ae5232a2cb232bc735133917168eb88a48b2f242c483893711fa195c1ee450f8a261e3c313946e8a1329a45418d51156113de00d86a30b8905ae0b588b689c728bc22f449180c60204392800f06830fd4471834107671fa435b425195fe18cc585422189222c2a105c731053905ae45c85970ddd018e398808b00c6082c0b5829d052e0ecc6008251124a0884537850f1b1229c2110c0fb052e088427142519e9e1cc412844e3958229fc54b840f0b822b7434981e88767082c7fc808b0e62018c14e829702d653ba14ec695088a1e244f886cf0f961d9a0b5c29d04161cc404588e3114626740158d63080205ac1bdcff91e0e230214ec20b00c61cc4005808b0186035414e837b17424da410c8f0686f7002c03180c30e62082c06a829d0092022c5d0885f10c20dec331949286f7002cab386e8853b022c5d0873126d23c1c86c82518d260a72105c0630016003c5178693015a138c06140638e6201e403195a30085018e03c873101aa018c3498081011605ac06188930415018e39884b91e520ff403180790da6129409f8347071a0d34284808b01aa05ac06188932b360124267866304174e0422f40638e62082c040873100f20354acd804904a2022c03180c284a317bc25d86be841701e439884b901aa07d479483fd027e14241d981f5011601e40618f5b00c7248c44984f71e0e018a06ac695088a1e24a3e86cf1b0a12a42528087045e1712045cb0f01161cc403080d50d2a2b9410586cf0da212a44ce88e306f6566c03c93ff0092296ca3e82511d0647e42f786be86f729dc0308b2b01161cc406a899d11c62b4c173869504161b4436784a509522a4479d837b110a030a105c08b00c21e2406a408b94ee022c548820b06f70dd41bd8ad30576296a105ca771632022c548820b00c22cac59086810e0a078c5548211129e08d43f9916084170184105446186422122105c0d50d362cac0458a9114ee118456983750e4a2c640f1820b09861be4441c2091d59082e57284611656022c5488a7715a60dd458c81e310a62c3c51d89b713f62bd49948aa91e0e0c249dd8a2f1ff2094489f86491de63ab4518820b2289118615d808b15220514230408b811623ec180888291f74fa403085749107022c9f48883145e31e2445d3a7027d022e0458ad314ee2aa41b48b2104224e0403c8ee70185220e57a8b0f1ff2170c441408b811617bc132408b81163bb41a080d4811729dc5908a5b15520dbc1088af501c62c3c2f18b2116ae003c8948ff901152216491946c8b8b1d8c3b385650a3916863848800875f1e8c0b58cd70de5088602180d502ca0a5c11088e3075e2a6c37784dc875f088447185a101aa171431983ae8b8b17d439880d50c66059414b8693219e0a7478388b6853b130c6b6829d022e31643dc45a181aa059414b8ac7153a0fa620784dc8443002c021829704422bdc2c1908b05b70b6c583422181aa010c14b822115361684845886307320c8e37786b2844303540b282970c6617d46079369116d03565728221008611544458b2b164e035458c869308aa0c8c5a085f51e6a0fa41d686630986045c14e856b0ba90fa63498af51e0e4ca47fc93bb1e6e3f2c17640d588aa29dc06a8323864a02049f48daa84432dac593800b052e0fa45548725164238549fe807901850596191822102d623ec3d1816515ea2ba40148ae7172a097446a908b0c5a0eac2ec8a99149611ac5ab8ad5010e3164925861d0d3e088c6df89d4895729441168a9e8393021c041846b1f8d0596021832302d62d5c3d188fb04420c8c2e281c9172a3e7c46a819b110a11ac043856718b2492c103855d0d3e088c8b2824908a213d40b29121095507262e28323044207240b58b271dee3fe422a8e5b14ee1a0c3b6870f129e2a449f4888394b6178ca1545c5864608840e4816b11f61e8c349903d231e130425e87a715ca115478f8883064a3c1c9dd85c51e6e0c842548849016a088c93191c2910736acacd8a908f4f2e540e98f9e8b8b1b4c0e0903e8a0b159c5ca4323844205ac47d87a30a462952110c1c902d623ec3d18b9911aa2e547cf88850802)) (q (ReplayFast.packedGroup 6 0x192271c035006e1c1ca6544858db2003a1eac71b0d26130c63d86f909e2344c0e0855f0b2a2fe216dc2db15090f0e22d8b1f0b3a2c9211bcad50c3a2ba20a5c42d078609ec1e2814100da3d1c0a586a1046e3e2c42d89bb0ec2229c3e388d507aa12142a0800b10920e0c2ca9558890b05047dd44658bbe2a121eac42d078a0f0c11b8f4702961a840a089bb0ec23e2c45388d911aa1f1c3d1827b10b600a45808ad1115a2c3458f8b29137601b435084790a822b8c424859515e64d4459a8383154e012c317858313660f5458b8bc5096646ec5e685b887ab056436a873503aa29d41b48e3c87071bfc3678b3c846f0a0c13d814b0282144403642198f0601844728bfb151e229c5f588e50f0601842bd8237162e086453a873b228508de34a91fc8433078c03083e5157a0c2c1e6800b2ad20caa0b5c73b2369024e57f806116010246232826104c60874921408f89c605aa038c69b0fae1bcc28287a6809f0fa4563404b80e227fc0278a3700961d34501407180e2286c04780930706288a038c071009e28dc0258a03046e0e441cd8a0713fe003c50f8219144501c60258a03009e28dc04883d50bb2288c0478093046e286c038867a846f012c501804f1e4628da048c4850096280c0278a370122023c1af8397142608dc50544858096280c0278a370e4e28ec6888a2311aa2ccc6df89ff0432281a1c1c071125d0dbe2ca82fd8986274214ed1431b4e2fac4534237881e112a040c2fb0101023639a81fb068e2114676813e81030e548f2402d805a229a039c07d00d9013e511804f232a285a038c62f0c723442027c04f14260db4505406f911e22ea027c04f140e0d9c505404f809e27fc1b98a0a809f012c0578a02809b002c9dc404b811a28dc4b78a171446023451b85e7001601bc038804d00e6012c02780810a0e30e210cc00b20c2285a046c21914763444511808f012602343d18237172902360378071009a01cc025804f010230e4030808d146508660378071009a01cc025804f010230e40308a330e1243f2101c63328cd023638490f48103080c51b80610102080c51b82fd140e0234422804d00e6013c038804b00de2414115808f012628cc87b8219144e071438c903f03fe1b340358067008654bc14e8a1f0c3628ec40b8a22853b23541464219840614cc51b420384320bf4503822b109e080c51987132705080e17e8a07053a0bf4115808d038a07fc15582030e2e211481f86cd140e213c42b8d9b1476288c5d08855141e2dd450d420385fa281c046822b0405086617e8a07011a08ac10c8a3706de28cc1c1820391120714101438386de28cc17e8a07043228dc4278857011a211411587170706071481f86cd094a0c84507827d03ae28ea1c1c2fd053a281a1b7c2fd140e086451b884f06de306210cc08d108a0134039804f00e2012c0378081120a08640308a3302ca238c048809307050866030822b237a28cc3878a27043219d217ec2fd090a4fa451b438387061ff2242c08d14160c64507836f0122023c24287d11425121617e838b0f0e02345058319141e0134039804f00e2012c0378081120a08ac1fa85f50802105451d8d9711b212122fac8570122024c1fa85f5114e1dac0178803146517d646c88e5147625c451942fd811a282c18c8a0f009a01cc0278071009601bc040890505fa17d451b885711a2284c46c88e5147628cc20a897091a3023418c8a0f14160dbc048808f0fa3100c22545f58086238c46a8a1f142628ec51188630d710bf62fa8a3705fa1e1c1b7887685fb28dc17e89fe8f0f023411587868beb17d40468845009a01cc0278071009601bc04089050456024404987f102ca0e0c3fe87878dfe222a1c1c76b0eda289c38c897686df282c1c1836f13fd0e0e4b78a3706be3cd217ec5ed144502360468383146e0134027806f00e201cc02591fb0e22212c17e4383809a013c037807100e6012c04691fb070607543c390570e1e17d23c3c35f1e6a27fc1b78a0a811b1e1c1158383011a1a4c38d86f91faa1f447e648558c724f4211bca170c5a2152046c71b0d260754115808d146e40f437c82d71f990236519871b0d261c4c048808d0df2082411b47878456130c3c38a330cea234451b4675942e286c047809300c622c46888a230c3a18bc2ed867491a30e0c0ea871312de415a3c3c78700c228da3c3c6930986286c256871b142e1e1c5db8a068f0f1e4c2ee8857243a3c9c6cd8a1f16c628ea1c1c383140e1e1c51b829d853a28cc444c37d009a01cc0278071009601bc47a91fb03c61c4482b429d909e0a72299ca33010214ca1c1c383146e1e1e04085330beb01845194533809a01cc0278071009601bc48287f102ca024404987ff21ea1dac3b686ff216e289a1c1c383294a1dea25cc84b165d0e0e1af8383068e0fd450944838d26056222ec0d10972056217eca23124a4d5214ec37d183102064688081144e267414e8a1311c6239451b8a330e26288ca6a8a16853b0204513869b11a21e243678445045610ec12b8a3707060a7425c845d05fa11ec1f58ca10a82285c315801f02ee286c26b95c688f7111406a82fd88f64ffa14ec22b11a202045138257133a1a6c3c48445053a27c401487630f8a23a212bc99d00c22354031408191a214cc51b80811426095c1af8381111217d44ff425791a2) (q (ReplayFast.packedGroup 6 0x12c4834533809623c2282c04b120513de0258bcc89c7012c5da44cd958e255c56144859402030a236c9790a6e13da1d9c5c328562bd21aec3eb222e1ada1add48315790bae3c08e96855300a41fa88d907650256394869b012908f60b6854682371a7434f91cc821f0e24046410d940a2e5a056c13f0909019646f830500c900de2f88d49098627742e9869f176500be266800b0be200bc057838b10d60fd40878591178602b40d6823d0236043480582f105524cbc1a380372ba10aa62f8895909763e9c066423d978616441fa834f19fa00dc7d3813f265e34d44e68b9f046102b65e184cd0be202bc1c5886b047a33f49978231015a18a41e0423d978613342c883f50be202bc1c5886b01a202b49978347006e08f445683c10c220ab45c5423d87ea0e2c2f8932f068e16445df81f11e820332056cbc307ea0e2c1188821078226ec0568bbf0bfe0bac8e7846c821f0fd4057835b015e13341fa85f1005e0e2c08781ad047a211c18d813f06ba12ec62185d3139a04341a7423d821e0fd426685f1015e0e2c4358cfd068e046c08682a9010e12fc3dc8fcd1fe615742b584f30d961cfc11e86fc8553043c1c58cfd021a0fd41a381ab015e1334271800b0be200bc33285d5098612ec15480cc821f043c29942a983ea5742087c38b015e0a2426684e307ea17c444e83c1021e21144238319027e4cbc25d85d301e619947e893730a86129423682a90f41043e057838b051222741e084cd09c60fd4005802f10d633f41a380d1055a310c837859d1412150c29f810f2ba2130c28286fc8a6702bc26684e307ea00bc1c5886b115a0d7467e834701a218ac035853d0a8214dc08785330b3a157a2deca6b160e2cc4585459d838e033434b82008abf002c017886b07064ee2299c3f50be202bc1c5823d07aa130c5048d350dfa1d9c282ceeb173611b2087c5f1010e12fc7e684f109e6043c3dc856b0a0a080439f81c70df914160fa955b0b2a3f44066435d80160d749dc428987ea193c1448cb889c70fd41c588d906b61adc45381ad0511133601782c6860721ac1814485819a0d221e0c3f51f7619a41f9437988ae2c121adc8e51a5e0fcc35b42c790d62cd43bd401f8016007c5338c1915e1007e005801f277229943898ae0815b10847a282c708d900de62194fe805f00bc1b88a9d152e179c00580af29aa2cbc37f870b0e262a7c5508037154900be0578a5f015a0c645308a6b06b617c4533802f194a29da1adc0af015a29ac52f835b005e29da1aec13f108a1bfc4458f0f24a500be014838b07ea236435b88a7286606b401783c086b702bc18c8a61194a2804533862d265d0a2623b82a90c9d02b60578a65288602bc53280ad17ca0e2c0578cfd017229b43868a73178629ac532800b14d2191c6d740ad815e0fd41c58347069207d40fe80cd015a41ba091c4a50d2e1c6c25e8d2709e2048c27a40ad8d2e01745398a6500162f945bf86ff14de349c12581230999019668180108063275c01889f700ca26fc2f5800b0b7e21ca032c0ad1386275c1ae89eb00660192056c9d7006227dc056855e82131bac37c4065806227dc42b806513b500de349888b006d02b601885dd13ed00de02e893d20dd00d646c841880671ca426185f101e100c601889d306ba27ac39289e3006600a416a88dd13be271c4eb847d051226fa019c0ad13b6278c4fd863910c200dc89689d6806302b44ed835d13d600d401989cb10d2278c01889bf27d2271c184836106b500c60188033034a0dac2f18108815b0d744f590a906ba27ac1bc89df00861a6c056437991c6274c46a89fb13c622443198c6713950d761ae886713950d761ae8379090a276c271850513ce1c1460e89c28a0b12144ed835d06f2358a271c48513b60d741bc86e10d02358c4f3435d801627dc42b8379090a276c1ae89fb0a6617d44df85bd0a0a27bc344859d0cea270c1ca89cb06f212144ed8035006627241ad89c70622138c4e7467590ae1c2c370459d8b3a17744e1459d93960d9c2ce45bd93ee274c2de89f713c646544eb45f593ee16fc65f89e28a0b1f1c28245bf86e6272a299c9f30b7e26fc2998b7e8b7f16fc4e187590bbb0dc44e545bf93e61c1c4e593b916de0d9c4e9859d815e271a282ce7d1b422332271c3df06324624a408b9686bb138c4e58505137e0dcc1ae450593960d741b3836d06e2271c4e980af13850d7628280351d56279c4e5885700660d74807840f138e0edc4e945338bda278a1bcc9e306f214ca1dbc389011a1cbc0fd85be86f316741bc89c7076e27dc37f87070e161c0c4f989c313ce07ec1c4808d0b7f0fc43ca8f9289c7138c4f9459d93a60edc4fb859d0b7b0db44e5459d93ae0edc4fb855fa32a278a1bcc3b713ee0de41b389ca8a670edc4fb94d513ad138e42b84e286f30de44e983b713ee213c29988e513e50de61bc89e28a670edc5b289f686f30de44eb45059936270a1bcc3b706f227da1dbc0350a0a279c46a89fb076e3c344f943b78a66235447389d313f6217c01983b7139514ce46a89fb10be14144f3848513b600d401b89c7190a1c1436089c28a0b141446a89fa8a0b217c28289c3006a00dc03089f30f5656ca282c48502fa276a242c48513be16244328033006e16fc31789e2890b21940198037005227ec24289f713c617842de40658bba) (ReplayFast.packedGroup 6 0x424457385ef1e46130c40384cb0d7e173c0cc82490cca15ac95545238e9a2934262872701c22b142918ad6898b1cf457d80e1158a2b5c3a68a4d098a148e45888d50a4636fc5738a8314562a6a262c86b0126022c3d5885f15ee2b5c3a68a4d01c22b140158af90456266c3d08a8300f226b2070c3970e7a0cd2015c02b01c2238c562441b88361eca1d7c48d0989038601580e111aa022a191c8632269095e57d885f0645038645880e102fa018403140e180c21b6c57d86930e3203843d181651eca1e241d740e195ce095cab68af7149a038454d42578db62bec38c8ae710c222c47fc8257052e22da36dca9b10d6024c3d588b11ff24702015d0a3149a2a6c3c080611ac62bdc0158ac52146293438288cf08022bfc5738a9b229a29a436d8a3915051c163168d630e0a2a6a329c6531d751c1657390a315ae29349888ffa8ca7074c4d0402b8e0a3dbc8518d630e62002c56b8813149a2b9c16a8a8315360c244ce802b15fa451c777862d15f631f44678d1f0852194a382c70515351ace20a86b2898b13145b4470595ee428c6b18ad70e0a29323c0caf71ac62b5c382cae71ff244ba199cb01012626f47a186bd011615143fa84011536218c19983c392e22bf2199c6bd1e862a6c03c83e500c211a481a8791036205cc327839906650d3e043808308d50bfe46c88a711520f0c8b8878111ce2bcc3df834f18861e7c0b98ae3154e1c14464843305fe0e549bd470580524a5423585671b1e39fc99d434f91b20d3c38247bf98fa34f23c0cc7f246e34f21e1c8d9114e22a41a783c28e0b00a43be43c38e0a109455380291602002c1e1477d92fe229a1e1cae30b060f0a382c8d908662c945948b1f0f4a1a243828a8f07122a9c4618a748e0b00a45808b25112a002c571858327f62c7a1a7c8d91152186c453876b181a40d458b815b02e60d3c5478705167a2c7c5718b0d0f02368473e877c8f0300a4580858308e22c7c340894f144a29d41ca8a588efb2cd432487b88e0b2364372cebb134210946f585630ace108a1a7c029160223645718583115240d40bb815b181a2c5c30d88a70ed62ca4714834f163e1a6c20c87d71c5e3aec94a881d1cfe3eca1a7cae300161a0438086af093a127c5f881d5069e0e2c1c480f514b229d42d380bd0f011b5629b8c8311990ff60bb83fd0691198e5f5932084d309ac13480308c170e5c4e045b38f461eac7cf808a8a87150c4b0877c8b4334cc33243dd9256235403083dd1cda0eaa07cc3f501f1143e1c792e689b71b9430543b987722bc21eec46b00224ef44674387870e29e21cfc8550b7d0dce1b9870f1eed0dce539870516390bc61b9887685c72ecc09442598d2a51f436a4231833234a203fc16500fd07ce34b86990199071e34b884882c72c945458367154504ae095812904920e7a03fc07f164901161d287bf07d60fb40f98045114207fc12c8163048e1efc44f88a124c6143c3678663094e035a022cabd07d62a3c0f981ef008a29d20b1c029165a210c34a86930d2e071c5928b1f2722035c44787b518e2184a022c00b154e0c2455e87bf00522cb40b181f305c601144c88c430f26227459281490b4208c44478b1f0c2615fc77742e380522cb442286950d261a5c34c8b25163e035c44787b509b60f120f9c7bf1142227c02286950d261a5c34c82f101ae198c36b4163954e0c24192822b080e07546ef8325157a08ac47689f100524f2459681f3048e058c58f82e3165220445e18b77164a4cb4473806e82c700a49e48aa7165a08440b18bc30b662b420b1caa704222af4192822b13e207cc0ff828f15c60754184840700522cb459485c10e1208e4195832f1bce058c1ee893711fe0082171c7f1157a168400582e291db27c43df879d0f3e227c47881fe8b431a4c3df80451322310c3ce879f113a227c118814926da18543098d7b064250fc12385611f090b8e5538309064a08ac2038abd005207544f888ed06560cbc0b182e30b4207ce0f988f1177e33122d0c029157a1efc0ea87f104560c9459681ff051e2b8c58688e908761682171c325045627c455e89b305c60b9c1ee89370a862c3429288ef11e30c7c0f994e7079123be192822b03aa2a9c184840700522cb45718de7225629641b78af28b432a9c18483250456101c4d9832b1bce0cbc0b18a5907ba24dc2a1857322562bcc1b78b1f0f561682476c3250456101c1e683e515a24cb46fa48e7961a2bcca48862f00522c02203d00314ea101c55348d183ea4412116cad9045a2922399c08b1ff22532234d0490e6611a2444c5c30a0921960308b1490bb157c282472b96b22a0a025c04b10b9165e02585968063012c018872a80eb00c402580748373012c0dc4855809633920f3c04b03cd208602589668f87012c01887c2800b00c40258004902f00c40259144902b00c4025881482bf00c40af41678096059a004c0310011077e02581de8ffb00c40258bf28fa3012c0188ec48f73012c0188c808f4300c40258dd08c9b012c018864c8f2b00c40258db28f0f012c92747818062012c4d84759809634fa375c03121551b86018905e8d97012c83546c180622fba33ac0310096432a2fac0311fd917ae01888ee8bbb00c447945c3806223b22dfc03100962dc22cec0310096244a2afc04b0062243a2a1c04b1215016602580588a7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x290c2f480611542306c6df80790bde235439c8119076500160028cc300c22a9454e88d50132003c6848a9a81333cd4002c00511aa02648518a9e81332a5c0308aa50736297c387839314f2078c00288d507322a541af800b01fe261c8458aa10d020264828870f03c60b9c24e823b004223e418785c28133078c1068eac800b2a5c3f28a9b07322a540308aa50736297c173839314f20d7c07f89871552128c0318a9f03c61c3c3e983a5000a0f641ed838d00c20e6c1c98063153e02643438aa514be29e40f1870f20a102661af839314f22aa41cd8a5f152e01841cc87e50946018c54f81e30016261c0d48a9b0b062a9438780ff152a0b9c3e9800507b20f6c04c832f061e205c51686b50d0a112a04cc30f061a0c9c40b85aa800b29e452f8a9700c2018c54f8aa916a622442c18aa5153a026468481350db21a6c39282ed000a130c54c47d3952a1f4c53c47e587322a540308aa50736297c173839314f20d7c0148a2f0fa7221454947bf8e2e074a306c60d17ad0d76216842b00221f4c3c18bd70ac61d941d888a685470fac18c86b706ba505c0b681c305451ece93a802912760fac18c8d9b0d6e4a3c1ae9417071e34d23ccc4c325d108ce38b90730f9a08ca145c1fb188641d41454217842e102c1ab47919df200423c0c4a5027d07ce0f98ff48b2f03fc3808b1115962c740058add11aa3d7c1b9913115422a241b085968e0b1f7c5cb459795120c245378b1103c62b2c4d38a2d297e38fc5188d590b2d1c065658add0e025724529470191aa358c58385e9034a00a457d861d083e19da160c30905810bce1ca8efc839f2d441798701039e4102380c1cf16a2018480487a307ea2fac1f291e70a7a2e9c9cd82fb0fd50bce38087b505e51c065a88f5500c2402447288b10e0251a43828beb00da22bc3c98cfb18d60fcc544470596a2018480488e50f3222bc1fa83e523ce1fac5d3470196a223943d1870085e72d4447287a305e651a4380c2fb072a549c5f5879902d50bce5a88061201222c49c888e504560bcc3cc88af07ea0f948f38ba7109e075a179c22b1eaa23945f5806d115e1e4c67d8c6b07e62a2a0e7c8b116a2322c0a6862900c240243c98cfb0e021ed457d863302e637cc3cd939111ca51d45d382f3039e10040374701963647cc56f4323881e0c8a377c01917651b6e29785a28d7f389c1828b9713151ace6e68a508cdb00a401585831486381c520464b90d216ea322c725215217bc26188db0d7d16ce2ed90450fca351481245559c2e294a1f8c08d1d0e12a41f8420b8052082a0dac98d011505be0b781b4858b2c44537941b1639001643085db0dee0b143258c670aaa00122c9c7a3199205922bdd0591d6112d64338701190e3d2c3fc85eb0969155e4338dcc8aa300a434d87d70dea1bcc26084bd1d62148e1678556898f006c2638d8e8a131a5c2c98e9689b71a5c24386ce86370c6c74a4495922e16fa1dcc3b91615112e06080c71111107e583837515d90f0e5848aef06eb18e4317808b005200aa1b1c8cf11961f4c6d0433388521252144cacf06da2a92128cd2d04a21eac2a842499db22c1a102c73b0af613ea0c8c395083d06265b08b0a812706240c8812e805700ac57c824914d2024c0308aff05122b14173820515fa05946e2420580c22bfc1248a6905122b14173820515ee23540158333114e22a435b879102ee0d8c54180791f4a030c54d8393080643845264363840a235419986b702b6229c3b58ad700c22bfc1248a6905122b14049802b15f2266c0f1837519120f3c1ec8a9b145a38942cb4333849229a41448ac5012600ac57c83cd06661dac3c790751506078c1ba8c88866709245348289158a081446a813917ba054457d8333150601e451080c2866700ac57c820511aa04e45ee815115f61a041e6806115fe0a245628093049229a454d837505ce458422384010b650a261028af705121b8c3048ad715ce18b454d912f05762932144c24914d200ac57c820500c20a245918a8285130a241544093849200ac4358d390125081657b820515ad095e3d885be840b022c1248a69005621ac54d8093040a186c12b80790186105436d8289158a45348aa8a4d079a0e4c4568fbb0f2203447d2425780562be4428861b04ae21ac04982491536218c5348a830a120d8c1998ac50dde0b9c633866d0895095e43580930056092469c8a9b14d22be441a8ffd00f20ccc5418ac503c60b9c48d83cd0c890816045886b012600ac1248d3915362be4534899b04ae20dc14b8ffd206601e41998a83158a0b9c7248a2512362bec52683cd0d360f0c2ed8ae7208608143ed884712110f0e17381e312360f6c1ec83631dbe0e3624f859684af022c43580931536218c124825700f2030c1e1857f10261b6c1448ac50a461acc2f98ccb09b6173c31690cc85130184471838d07ea0a248c381730d6d1b6e435809300c20924534802b15f22bf4a50834115890f0e54d808b04ae01e4061841510d6024c43183c31536022c12b807901861054435809310c61acc34d93e903d2293498889ed15cd095e045886b012600ac1248a9b10c62be44288a690a120ccc56286ef04ae528457e869b18ce07a47fc415f82be37b2199c86b11c60cca291ca4d0492216453444c583c6220a124c52301161d345268af7098a1c9c0308ad71536) (ReplayFast.packedGroup 6 0x39c36043bd945e00ac0458891000a218c1de808304821ccc236cd150de50ef6015808b1122001443180770dfa1ccc09ac5cf0bae17cc694404f945e006c3518283009e25d44dd8f471b4605b40a085c50d7a235428a857a809f28bc141802b000a11b41de88a51e861e8c46a808b112204d4319804e826b28bc015828308da229446a808b1122001443181348ac3151429b8764885b10b4215801c8a2b1364833450b963a05949648b1a802b1a8c00a437380c20dcc4328b110e1229b2272c6f70d151386256859289a33e3c35b422184422b82267c6a10eaa01f41e444c195be362456e4237846e2892251cb070b0618745128a5300c22c7458890f70e9a29ba022d26109461174319802b145e18b447380450b2222b44cc8612894708fc46a8ad0889b1ff41b0844d01be0f6442e449181862af222ec08b1659114628184ff111110d64258873167217b40198a5a88333b4c0c942b185ee0ac21f8c7a920310f76270812887b714cc35d43bd8d46367a19cc845027e0ce427240a98d26571c38d845d09ad00ae01580a915ae2b1457b8b0119ea2a6a1dbc8d70f650ece3498c250f7e4af21aec7c711ae0d744664399a2e22e5a052c8d922e231f405240a980562c040548a83109e2bdc56b85e71a9a2a6a1c6c73502b10cbe47283e5084a1724466892720ee202c799430d87ca23642129189119a2f3c49342f191b2034e73e8e2901a50a8e59c8b7e850f23643c48c0d17d62f742548258847f236496d421f8dba2eca106c3df06320d341a483890401038635186a10ebe158c2b0887d1e2902a610680a915fa0e1c57f8af701c200ac580821f0d3608fc12786ed23462be211fc0a915fa0e1c57f821f061a2a6c57b80e100560cbc580421f871a08fa106caf701c202a457e838700562c0446c800b0e3e08349aa40a980562c040548b3900162a6c1438cad1499019646f8065086a2e5a032c8df22f20192054c00b043e02a401593551601087e54d839905e21d0410f4287805600bc58040a995ee00ac58085ed0151087e14382a31562087c22d87cd160610541db421f91ca0a1c37f802b1602226c37d83b315f2087c3888a68876f00ac7638b0087671bec379869f0832088a151c8e50546352a1cccaff047e0c341c6439380164d52178ca9b15ee00ac58084c3005e0e3452685ed05e10e3657d802b16020a1c3838afe850f00ac5808afb0e061c2c1438af8870f0fd46de43418b2a0a0c76a432f9c0229a2193c1691b510c7eaa98da8861f10841de424d80fa0932186c7f100562c0432f802b16021c4c534838907e10a1e1db8a68847f00ac5808af729aa2b5a0f9c1fb03e62f6210ec40d0b7d074e1c78735170d03860158b010bce2b5a054c02f149901ce19092692b4201cc1e4407b872a032c0934015863e54aa009c71b0d2600a40e980a900f6065c0958013169e07ec26784a9094a04fc42480ab20ea0d32009c6930e36074c054807b032e04ac21684290802004c0a188b116ae00a410e80e11c9a21a411f84ad0a16005211fc869262216ec64f421d805222c45ab828682572094092c4c30b2a175a009c71b0d2602a403d842d085206340cb87e10f9a1004ab68033260e51ec11f8013043a011c2168693024a07bca578848802755b43e6871b0d2601ec214804700662cd43f082d92aa242c409586f12ba6004c368423f808e00cc014871b1cfe0874055824b024615f210ec0332ada51ec98380471b92002c38d8127025217640958d1309a200541048873260e0d5c553412b801608fc00a84ad10e62bcc57188e7208902a6349871b03a631ec97086f329ae499c10e84c1097a065c0c684290152211c05588cb061e0c34ab6804702550c3e38d869303f6444c44f834c81531c6c34986f3097a1454970871b0d261bcca6b9267032e06342148c7b09820c34023956d097a087438d8693109202a4095c127025608fc2688d12861b10a44588b5700521e9c143c5e5070e2de4940424d878e08ae91c8286841b21ac59d84190ea507be0f7871d222106a66c98a9e828b1a6c329409988a20f72002c09900c2051403180e101322a5c1068a9500c2001400781a91536160c4079572841b051454b806101c2003c04c873100c609742f781190419051654b80e1001e051408c822b041a2a52115c0e1152e0184002800f153606a42c183412ae505162f780e11542026452f8a9700c22a940028a43153a003c54d8145087608ac03c87391552083446a9587020508ae00280e1152e003c0d48a9b0b0655ca0a2ca9701c2003c0d48a9b0b06001454a82652ae503860308005028a026439280e11c3615d41ce414581c2001439292850499038608c80e10052051454a8a97041b2a740028a430352385a0a2c0e1005218dc0028a9703520c04ab940e1841a3c1c3f881191532026454b8e6901c205140d48491000a55ca070ca97153a001452180e100f228bc53c81a91bf103865548f091525026654e809919be2a540708a99045629e404e807911aa2fa4549422b952e026466f8a9501c22a6454e8005148637e40d48a2f277e2a4a070c0e1041b018455240e18132038466f8a9481c302643f8800501c215d453c40e1952e05f454f8a9d0456001452189870f4102660028a43152e003c54d8583153a06a404c8a2514f1026654b800f1536038439e8a9d000a)) (q (ReplayFast.packedGroup 6 0x54458d8a8b02b7219c703415180f228bc0158139003a05442518a8882a33a3c00281b10d7a28bc015808b1b1218ccad68ac6827305f409c9285027228bc015800b003a000414b816502a2160c03c89b511460b6c045938108023ba20a8c01d00022554002413982fa3d3c09c8079073904e62f9832900c25724031404f90821a0ca47401d800a0074027882311aa0574296862d027206c44be82d1166622a4452835f079a1dac0a893c715d1054603c8a2f00160004002802b0c3a160c9b889e902a2290452883090b461aac1954151805618742c189e903a22904528868329f2168c3e886b08273013c46a89bd00f2029e845839d2281013e0308a2f0002029c02788e307ca018c3be404f800a022c4318061145e00ac0008297009e156c563404f80c2001404588630002013a053c08b003a337c03c8a2f0056160c01f8a7d158e04e43a6818e809f059449f403f80c2000414b816507d2001200eca2f0056001400e8ac115b206d40008061003a01e446a803f130a40ba01fc00510462b5443488d502ba28bc80a802b16663d4c738401d80c200fc027801d0115013e21288dd1cc900760008165145e0a5c0028863003900fe517800510262b5401f8eed202a2e7201fc005048a01e453f8ad5145e29940008adf00562b8487b8adb020208b200ec5f7116d0006517802b003a029c0458891000a218c02780011e86018401f815b115a06c40a8415b807e28bc015801d014e022c448800510c6013c2ca80011e8601840ad84610d3625320add2630d421444728884882a316544a688b70d3620243d1846104464b3a053c8d516ce0eec38288ce807f21ac31680a7007e1172053c04f003a16540008f4300f228bc01580050c662a1456380a7115a229c0d88a6b0b822c1c34d880908c2088c26488c110f60bb2053c00500023d0c517802b0c662b1c207889110c622e41f7804f003a16540308a2f0f46094434d8849076a489200ec0011e8628bc0158005014e007430d85c511aa022c4488c6702732b0430e8ac6803b029c51780011e8600ac00e81b10b8a23540458891000a319c047cac1158e1d34496401d814e00047a18061145e001400e808f11aa124c80f8150811f029c517802b000a022c6748a2f0056022c4488f07003a00047a1804f15822b0c5638acb0bb61a6c40488bf011e12b43d1846c803b029c51780011e8601e4030800510d61b6400e8a8d0e56117446a820b0b8a229c09c91b7004a1e8c71b83b10ac1009652e870910ce531200ec061004a23544538139079a149400e40a7945e18b47fc803f972a23541dd88ce803b0184002802511aa11a400e8ac115b60cfc53240258db2107200ec0610db2204c015846906e61074012800510ce00744d18ac915d62c1453685db042253e489a80c1080210342058e37007e1a343ac401d800a1a0400e80a701fe04d45618ac714c6176c89d8def188e2cfc3bc817e826b0c244338361067e29ac53385db167e085c6fe86410abe1ff40f38bfe814f0014184800b028642e4196892d018a285451f4025877203ec129401d804e00948284001803a17140d8878900c201e40278975137608840b68a2f026a1344424857f0b2a0f243a88241014e0a941b9930f085a15245ca862d08022eec0ad876b0056002c002849300020ef42468681062a2102000c83922160dec26780010a2a29fc54085db01ce311a28acdef14ca299c53185db06c220821bdc83915920dec54344cf9072133c53e8a5d1f863b6a267cdef0f722992246d30f091a0ef2249cadd15da2c1c2cb912f14a512360058681108215dc7b88bf106120c4ca748a5d13ca205a1ded3dd15922a1c588837b94da0d8476d4241945e00ac04588911ff23c1c6534135937600742e2816d12ea018442382410ea20f1c16c83bb06f60ef4042856b0ad204d21dec751145e1fb42d0859286f728bc0158241137600742e2816d12ea1d441e383bb0116224420087a306f50eee3ee842c848326ec00e85c50362013c4ba822100c228bc12083bd091a10744668b9507762e34216448d8642228c1dd830f0a2e1da21dec2410642013c4ba801d0b8a06c44dd816d077a08840308a2f0dfa12343b48281077636e47cf849284830c840278975003a17140d889bb02da0ef41108b67259e09021dec52325de0f1a120c3210976211c0308a2f099e145412083bc8a2b211c3328134899f01845178321009e25d44dd82210a2e1da41dd83bd9c6a0ef200ec04f12ea26ec11084cf064215d400e80870a2915d62678a2f11aa238c4ba80610ea215d42d0857b077a164e4238b7a8af728bc46a88e30f4600ac0458891000a218c0474575908e02142b585690fb204d420e44cf91c623544ba84cf0ea22522267c04f12ea26ec11088490b2a238c46a8061145e00740439059092601f41e24221908a133a00ec89d137625d40278221050200740a08515064211841e280ab0ccd145647188d500c228bc24983bd099211b21dec02b011622440028863077a18cc1288eae877b0ef40154493883a12f4236441d9ff200ac04583bd91220014431894c844328bc01588d501162244002886311c61e244dd8975009e01e4030800b1d6216843b48493091a212418383bd078e05049e5801110263fe415988410442023c45d930318ce1ec420e898f15822b0c56385bf0112) (ReplayFast.packedGroup 6 0x4f452385e3000a038c43484cd0002030c4358a0108ba00a4733802a803b007402780ff0285013e00e804f004a000406180050806393200ec00501320d8400080c3079e30ac024804f10d6023c22e80290056100c00e8dc906ea21a46bf858918d2054409e8a53042a1cf40b385d904b9054600080c3000a100c04c836110d231a410483cf003a1c9c0a8839b00160cdc0ea8b5a82a321ac047845d003a1c9c00080c3000a100c04c836110d231a4104802900561624024804f1b92029c12e85d90c9612b437c800b20c5050e0128a4b027b1d3400e4135800a0004242408f800a00040618403011e009400e804f00021d3472640a78002030c4358899112604d204cc04f004a2a0400e804910d6026422e80290e9a2e1204cc005009e0094540886908ca000487240438d0645ba00ec0a70016026400e8042814f002c04c88d5009e029a021c025000a018420f8492803b00040058099005200ac02786d9003a05f4224401d80520094021801c8133001402780010132030a012c151028600a42f7804f027a29f453188d504ba42a46b180250dfe2b2c7208ac8827b054400581430bde0014030804f11aa42a46b18887073a04f44338596827b00a4015804f000a000406188991b9201842cb89f90c8e04f20a8ce8f02870544027800101860014045886300162e840d781430e7a224c49185ef1b92130c2658c3282a30184000808b0092003c0158633123104d6015802908b9040e344916e811b299c57792df15e1013e09a804e80c700a4015404f809e0544398839119e602340fd9564809f01840a88103009e018c46a8d6300390546081804f0002030c0a88acb1622294c00294b106d6056c53780610a15056e00080c306220e44791913715d90546081815b005605440058583009e4cac14b8001018600141888e1c82b7013c00741518bf205441c88c631e4629242ec8813202a0a120a8ca650002030c9ca85990002030c76e80048207013c00080c3026a0014188815b02062b74524939510ce44dc56a85ef18c654da081c04f001e00ac09a80d502ba33cc007800b005605742c180610002030c0028311113205940bf8103080205440c0418f90ce1aca0c0c049159629bc5d48b1c82ff012430e817d0aaa2b2a0bec5830002030c0028311113205420b2c001018600ac44c80490116248c9c08c3682bb012400080c3000a2354233808a82b7013c0078135000a0004061835f0b323c8c67988d5192e022a0a8c867027b089442040d580021cc406a4135827a0004061808b1126013c024800f005618cc7e440fb80ce034418e409b8b9e08c42e9404f91f64fa402780610002026c5338ac300922bc40618a4b240e001204ec74704d21d1204dc04f158601240308af10002030c7028997013a468446a85d901162b549f48a4b000a0694633863d0c7e026c2b986230cf9026e1b581a501be0e7c826404f8b5e4fa498880fb102601241ba804f0e321a4c00288690136235404e8ab918120bb2027c5af27d24c4407d881300920dd40278a4917960012027c04f01f600ac024861d27d20dd45648e1714a1013e07d802b00921c942d793e92622000406188991026002c1ba886b026a11740388005062221a4027413580921c9403083750b5e218427284e10b6d03ee014809b8116023e430804906ea000478480c28093000404780ff0486000404d8805011e03fc04d804910d603ec322845c81f7000406180051bf62b1c0308b0b1126218c07d8e330002030c44981650d3607a207dc931160d026e04d8f23011e03fc00083911051026e5748001011e03fc64f408f949e1d3404d88d5149e023c8458b068137026c5428a6b00c21b245638001018640ec045409b949e4fa40478b0681332d74045408f949e1b64000874d1009010e46a8468804b000433f401d8002235404c4001804a023c00e809b261e000414b8061008626f4451816501163fe473b4025811e009400e8001159a2b2c0308d0f159d023e012809b01f6133404740fb83621af203cc397184100fe0e18270804b00045178079004a026c409800b003a00fc6ab930f052e0014420830908ca2a0454289e90e9a2902012c03f0d4e0094000806100f240ba012c151145e00ac04d8001003a00fc6ab86a7087600141b9806100f223540b280fb24e61df49b2862f0bb60f3493184930a4a21fc09a802482a328bc015809b0002007401f930f052e0014045840f189e534209cc49504dd03ee04d8bba807f21ac01f845d013600740008297000a002c07d807902724cac57593dd2a2904e603c88d5087625ca07dc061003a10ec435803f08ba03ec000800515be2b6c57088d512fa250207dc7011621026e0308a2f0056002c0a8800102ca026c09c801d052e03ec0ad858300f20e7416d85fb11aa05720adcae114ca2b6c1748ac081f703ec000809b027201e45d7809b003a000414b8079001628bc015858305b604e407d815102ca4cac002815d0b2e24d40ad8a5d08fe3c2c543415d945e00ac00e809b02720dcc0a88001000a022c3198ce91ee5054609c800100860f94471877c813705441228ac102722b6c00e8add0002264c517802b001616bc14b800515b205740b28ae1013617bc6318a7f0612155c2c6858f09690576002818103690546517802b00160074000813926560a5c002858300f2))) (q (q (ReplayFast.packedGroup 6 0x4d541af91e3052e2a2437f8335008e07bc0198a8114fe18740858073151622540094073812a06ac8d68de91ec1004e0d78135150a002c5468b7f15124d5437f8335099e478c14b8047021622c40198b5714fe2a041af8c770d26004c0f7838314f2018c545822b055601cc53d410b8d260eec085824a80e7011c03988bd09520c766268010855704d442b82ab0d1e1a4418e80e71ccd0c7630e8135130617ac4a28e9b0b6a1202155c3110a9906be005813506c62a1c1558873277230c418e81af0e0629740198a8885570d8c46f813506be478c14b82fb008e1cec6808cbd23964764155846e86c7002c09a872d00ca2ce41b1836910e5134654290df026900b61838dc907ca00b2267c77b02690da609a82a1069e237c8f1829705f60ccc3c8425584aa05441b4817e898f04dc005813d02fa187477944b58e42165401b441d9b262b2a029c62f083901460298050875f13241d744a388b651821ddc7e107750cbe032832e873b23641ce44a180ce446224ac5f90c55005e2fc801682ab17e40aa44938bf239fa247c5f90a4112362fc851c82af17e40ab402b8c2e00aa243c61100551216309802a81af035c0154147828e00aa23fc5ff005511b6314802a88d3181c0154149829200aa0a7c14f00551196302802a88c7189c015445f8caa00aa227c5190055112e328802a8893146c01544358a2600aa123c247005510ce2c8802a885b1a7400d84c905d9107e3f880a6883b18742d941b98ce2252a028c0510371077e60181de813b225404e42f98be20be21d7c6a1075d02462318090880f121c71d403d8e5200f21ffc18902f900de019803687d3088422f43a7874e04da1f3c22119550f2e1108fbc809f165402743c38e5e18ea1dec52b0941085e43382168777021c263436391be0d8a1dac06b0cc5008e011844a8223134c08841138e6a044a077c72901dd009e035949c8013009c00443b184423c2204cc65b01310e8e34e92ce8743218c75c439f8f9e0e821cec3f507950e6e6f9843287330b5c3c543978d362e921c8c8950f6d0e0e39a95a084971c6c125437b8d3646121bac853111907ce1c781f285130a240a143738f1a1d6a1b5c69f10490d864e2815086bb333409b435b8d261bb219ad59502690cb65a4817c865721bc09e4329971e124218ed54702690c06a2d815a85ff511c06a42e99e2204da16dd3af08b90b5696e817c85a73f9422e42d1968e04da164cb4d02690b16801817e8577185401542b58c3200aa153c14301fe05fc38480fc809f2ecc02742a594020542000c0012011058e000816285430004a3d42978002101a142c0010ea509ce00088e684e3000417f426f80023e0a134c0010dc90996000848e84bb00041ad404b8002012a129c00128bd09460008382834f00040d3424380020b4a07ac00101e903f600080fc84830004a694237800252f2118c001171108b60009388844b000499642218002408a10dc0012791082e0008b4483d300045dc41d180024e620e5c0012789070e0009306836b000499e41b180024c720d7c0011f21063e0008d22830300041d1417f800229d20bec0011619059e00089b282cb0004568415d800223a20adc001164905460008aa682870004594413d80022bca09dc001179104de0008ae2826b000454741018002296207fc001163d03560008b168187000439f40a780022cf2050ce710b1202844204099897e086a047c0010dcd02365cb88c71ed500a63e3835d11ae1e0c6488d9b00520fdc36a8bea8053235c648808d0f060d743e3802902f20ffc15382a10c1a48943508d21248d02363c188d706ba1f1c65d88a7230e1b5483a408b8e06535203cc001070a2a9c4068ad080e3000455382b515e501860008b34809f032c05b40498faa0042012c00113662af4592813b026e114200ec3e704e63c52007cb0f08ba4ee49ae8703086a2c82002c39901490006002804f003a003c024873d0e6e203c00788b100e22d5c02780490e4a007400582bb2622000401282c915010096988800b11622d5c0008079261e00a40158061004a292a030d1470115000600080c30622018400e408b846e2ba2038c00f003a440c007804f00921cdc00e86e30e4a23742f78c730e7a00040618311005200ac00580a7058a1df41e6902f0b06434c6d6818e8093007446e92151876007400080c3062222c40058b57009201863168609011d012604588b116ae007400080c311ba00a40058061066a0e5c038877d089e094c7cf804915aa2b6c56f894316d9012672f808d228e0122038c01d11622d5c16a93110116237400580711fb64c3c03c861b1e564a7c012c0a7228e19b40128a50811722c45ab801d05aa2a042328a7f150a206c2ed82c8809f007400788dd005222c4005800102021cc46b182d516ae00146e480d5009e023c0458a81228e2902047c01d014e18b41e180a51dde107a045c01d05aa013c11f861b005200ac85c897b003a0b544588b57000a00046e493110016013c3058029014e21a48a395a70d2616dc2568d650df2072c4ec404f91622d5c002931100522b5452490151795003e027800f1e0e002c00e80010186337c1808ba0801f013c0078ff9026a022a03cc00f11d5013e00e8e5501164da42f7800b0002030c03c82651741012651f90f714a100963408a52803b007402480251586) (ReplayFast.packedGroup 6 0x54412e8309048604d20e9c45d0ed6031c06a80a10bb201840848001106620e40e98c71043f16542e88881043d074e06380d50d3211743b580a100c205f408480ff060e056c4248b3708650426349871b06de0eb4261810883270a840e982548143044418380c701aa05f40ad80a1068611740c9861d0866571c07f81a3844a28420c9c0c70686117408880d502b60ef40c9822503450f7e21995c683471dc40a1883f10561dac2d184990162068a1dec83f10561b6a0c9c45d02ca03540be876b044a064c09a83bd0fe206d60ae893b036a12421dec8330efe114c4af419388ba20cc0c9817c8687028406380d502b61dac1de834302690ef641e830704ba090e03183eb194214243378e7302a205fc0a1824301a2033424a85412331090e1f584d71b522124ae386c501fe090c46240a1906620fc41e882b1072031c0be813d04e60ef422e80630c3a168c050852f0b1605441898008877b0d0c09a80c7022222c4139813d106620fc41580d502fa1dac1ef8ca1077a186c4dc43df84e6059441990cd09210ef62db854b194224ec30d815d0b461fc42c583bc86870c240a8405980b2258c3bf41d184e6376422e411184ba074418380c701aa1dac0a88309026a44141ef838b11a219ac0568069249a22b4088846f09a507460a88309026a09743b58ca102a2031c06a825d061204d41ef876b03a22ff48e4845d00fe0d0c37b813d09ae16541d1c1772a2d0d0e23682472a2e0c6a0e8c151018e035412e8309026a3c640bf83070ed64724ae381d084573adc09e41d18286056c0e3d3d901fd06ce1398d88825320cc41c8e888243035c23281c6818f1dac353822b018e12441eb83a31066056c094845d0eea1dcc0be82250242064e192818c82431dac0ad86a7045604a409b80c7074608940b2883f0922074422e81351942186c0c983431b5202e409080f50b4d04866d480b90ed6328430d83eb106620fc18386a7071e536c090815102fe0c4c18a84370036346c35381d10b4e16ac03086a9207203fc39081b2886f05f40b380cd08f217ac209c88f1d9e1ef42094343892204d41f5830702b6117444783430222134c270816d02ca11740be8151086e01b44c68462886f059422e93d503ee10dc15984ce89c305b400b81f109bf118c03644cf82a20c54189816d10661a9c0be8167040201ac24a84cf01ad064e06384910ed632841f5815b02520e8c1128307068e0d241fe811109a6554c0c9806d08c6055400b80cc89a73c548e1803e8327054418a8313060e0d241a3816510661174447817d02ce0a7c0f88193019a0acc267c4790bd6104e20985ad0b7d0446041803f022111be0aa846287471a9c09b81d102b604a422e822b0d061dac1d19381060a11bc1cf822488df056c094845d0746068a1ebc8e51e650e8e09b815b02520e8c2c1845d0d4e0744447868307ad0e8e353813703a2056c094845d111e1a0c26780c709221dac1d1801d8866328418c9455109211b4231869d00da035c013801d135e112c19e43a38d4e08ac09b815b074604d20c6c165026a223c0b388b90b5a114c3de819b0a0a063486d4453911e104c3ca88b8874710cc19887750ee6059c3b582cb0202114c06286a703a20ddc6ac8de71352141435686e10b510cc607a82cb8e4200da152c17d0202213419e40c78d4e04dc0e8815b02521174447822b0eea1dcc341817d02ce1dac16582a50c6618fc31e83a3026a11bc26980c70b7e09ac19883d784362102198c6830b0a0cc402c89510a510cc61eb83a8818f1b2c29980c70662077437544d38d4e074444786830f7a22cc42090790b0e059c2df804b0a66077419843a388ba056c8e481650812068c22e8165081209cc0be86330c5a223c353821b09a604fc74f84c902a23eac1d187230412095463444d3886609be19e843310921a74a2a8bb3292a26bc242826f08da118c83a84df00d90a9609482a48897117c2258010899f04f47838dc0890311f4080446f8812114e0b2839f91ca0da645388a508c62faa063c0c70d4e07442d586ad06610a96152845c860b223c5f642cb874a09720dac165061604d4419817d114e41d445286b908c5055e0ca81568347284407f419b8346068442e418d841604d2094c1370d4e08ac46b876b0336176403080f500ca1afc1828129119623341d58b9700ee0b2c3cc88190e76023a094c8d7060a1afc03287d50f9a2e5c008808f0b9222040798047031a16546d88d9b025e04a40bc838f1b39066e03186a703a2160c0ad88950456235c341819b0f9a06d409e86bf045a0d3e12e88408337235c22988d702fa1dac1a788cd11960da40cd930e86d3018c30e88d706d22e5a1a7c17d00c6187446b876b069e04f40328b67119a0eac2178369a09e4b2a1a7c76b0b5e0da409a819b069e03fa0dac6a7045605f4031861d0bb607440ad81b50d5234da0dac7cd01fe018c0be85db0b5e09cc0da8f7b096216242dc86410f461a0c0b386df09ee05421a7c063112a162489d81508337235c61292bd069e066c1cf801086d3018c2c488d70d061dac453800b07d60d8e248825d20f50aae25890448457056c0a1876d01a906be29182230ec61da400d878f0ac61232085c8571c85004e09a8013150a0a848ca8a7e80e716541a08e6b1e8d004e09a8a8521be04d4542800b035e2a3403184cf16fe)) (q (ReplayFast.packedGroup 6 0xa5c02382a106be042c17d873b0102237c1998d0104c6374c0e091b50f26496208acc770639042e150815123c6042c54e8297016e0d8454b94d502a102de46c81ad00c6011c1c18735047e044c621806d02b206d429e84fb09ea493442188450d2e047c08a8d1f02ae02da085c151153a018c53c884f021602e417485832549042e54e8151052e0d7c7a48f610be2036c085832a824f05240154019a3c60a8413081ab052e0214023835f0ade3ad42be853d0266066409380691b3a006405580b9032a0ba400585e11b2a1874015413385d2478c2f085af02664bec81282ba84c309842ae82e90ade3ad4229829723c61784023813385d20d7c812806305b618e44dc867b0c36067c09982ba84c320ec2f082612b0a0bfa130c2a1052e004417791e3008e15f429d853d0b5e11acada8eb510760d7c42b873504c20b5c03b82cf0eca058c14b87350d9e210c469848705b618bc6ec44538bc216bc42b80db08a60d9c08c907c88a716bc06d85df20f90df602384a500f6044a192c7090e0e05fa162c32506fa0b1221bce0702a110b600d869d0992165424b4417878a211c24243a98b06381a1d1c365020108de11b817e873f11f409a438182fa385c0b24299826e160c1f040c79b1a04f2050c137001608c202cc15b00b2117403180c7014204dc2c1800b04ef03fc34481ff912a08b442041d189123662063c0c701aa016422e80630ed62e8c0be8499001604dc1828d5280b3031c06a876b04ee1a4c0e8813503fe01640fa871b0da107fe063815b04ee074409a81ff0922035414c876b027e0d0c094814286871a4c38b88f70d9d016606380a102b6223c09b827703a204d40ff849100b21dac06a830500163c6c3b5834309322e8a1a1cd3702790166458817d02ce1dac30d88ad07ea0594204805883ff031c0e8813504ee04dc06a876b063207fc83981f507020d0c30d8ca08703160478d813c8687031c06a82770d261dac0ff87170d9e1264182860f026d0c1607a810900c107fe0e8813506321dac06380d5116209dc0ad814307d624ec650815d03fe571c78d84d711a20e8a0ffc22b02f9074614c827702b622c406380d50ed60c142488343028606c40ff83811e0e07421c0c433051b571c190871b085907fe19286930e361b4436789f1051a1504450849500ce05b40ff81c507910d0e458821b04ee031c06a87170d26056c0508299060a12441c083430afe10b4230434381aa1c5c349838102fa0d0c31989dd086611821a1c00b111e0d0a1c0c8b1026e002c447813d04e63c1c2c08343916e1d0c42043058532002c458821b03ad0a6606380d504ee1a4c458876b0e3a0a64367830502ba0a32182c8b10436031c13b876b0532050c0ad830512e10c8e252815900f706b403d430581aa0444349871d0d9e06d4126c4010e3a1a4c252815902a20fe420a824d09210a6606380d5116209dc182821b0ed6056c19184010e3a1a4c0a8841509221b3c02e84a524d20a62191c88f064609cc45d432381aa3b3c3d183ac860b09dc06380d50ed60d6c09a871d0d26056c0b2832302a20c1437a432391621e8c185c21b060f0894767430584120c8a13bc0a1018e1dac183830b04ee056c07f81b301aa0c1414ac43311620ddc0ae899f0e5e06d414a814901ae1a5c26d86cf0786150424342958e5e121415a846d08c6136c28f943f00da156417b879684ef1dac06380d501420c1c182830b02b603fc1f288ad08da118c03681f9076a09dc76581219892211409083c480b31dac30d85310c4a2294456815d079a1fc41d4829500b10c2e24880a1060a056c000813701fe22c49c0817d0616161c2c28d89142218f431f8689111e105c33a804b123a09b4294430b8d12002c1a1430582b603fc34488b1270204dc0058304860f00040ad888f061622c4112830686ef4984453846324c50d0e4478840861705fc0ad80ff02a208446c380ff02fe1c240a180a111624e0409b800b02b61dac3448305073d0c1e26e8150857b2fd40a842998e2e1a4c08883c3049a06d634c8ee082730af409c41a381fe050c0ad817f27b20542094c62102a10446349871d1f410286050810102220594185817f07020c1c0be81a5106620ac063813701ea04a409a8ba1018a0a640d185310a5e16920d1c1a30fe205f441f816700b2189451241a382fa124441f876b08a606c2094c30708ba044406380d50ed606d406380d5014203d409b876b02521a4c38b86cf093220fc41585a30c36328412e4129860e11740ad80ff14220c1c22e8001018e03540d181fd022205940be876b080210242488ca118aa05b409484de8347031c06a8111060e056c3b5907301fe068c22e430b818e0c1c088816502fa0284080883f01aa1dac09b8343026a0c2c1bb80c5092210dc0ea845318ae22b2232c46d09bd10de09a8137020205f421b9263115a114e30d8a24886f05f4512861b0c3a06c439786d70da2129c29a88430d32035c0154343814203d409b80c7060e11740888165106620fc41580d50ed60d6c0fd800106860ef67198490868732846d4861b12210c1e0508307018e03543b5815104ba0c2409a834303f632841f58da9282e22acaa9951700d617f21a1c151061204d412e811101420c1c0c083eb04870d241a381d3aaa6134a050c137107a0c1c06380d502b61dac050806103a6) (q (ReplayFast.packedGroup 6 0x2fac02d816304a609841318ed1002100f61508297003211b403682f5044222c40818beb01d20114023805b02860d7c13981632a0a00f4129819704d3098c768824a84c7211435080d707910986236806d010e108412588451f0d00f6023872918ee1a6c0999549002200f4759409182fa22443198495192a06b40bb80ff1e923d8401985d90121040e150801917d6016c14b80e9008a05f41af838304e201b410d81ad115a11b40bb8f491ec217642f8809181b6399c09e401980d601a414b82610e52120c074805b02060a5c1308033054209cc394801911b2086c16d8069008e050c0488fbb02c737640b1426182060a8400c88d904360b6c02d829701d205f4023814301fe0984316863304e617c421984871d6a14d421a84fb09e6058c37f92fe84c3016c08182a10032011446c81b104a506ae5008490832f4dd4a96411d8be2011c13041038542006446c821b05b6016c0be814308c614f42a088910c660bcc02d817d0c660ba40748297008e1ca401984f504d204f200cc05b05420a5c074817d008e00641af82630c36150400582e902061ca40198c77189a04f403080111b2a06ac05c8f61032e047423880a507ca0b6c151cca50921040e13182e908c6160c02d82a1003204d411680ff02060a8c2488899056e0a1c17882ff227604f215bc05b092205f400c846705b50a8e02d82a1008a05f40a1924d19f20b6a081c05b01fe08b417484630b06002c00c81350612040c0b1426980c23f2a131c0451149095e3108490849709eca22830f08d235ca0f7c6931cf5065614087df0ec505ee20d8f6704ae22da099c69b0fb20a8a085c10b0ec103be0778085026505d63b093a3021710d403640f182ae05aa02dc01906ce0ba402d817501d20a5c023801906ce004c548804505420d7c37f886d05920cd407880330d260e0c0f78093035a2a045d184a506fa032c06d92fb141a11b40bd40f180320d9c074829705420b240ca833480b70a5c00c8367008a0a841af82fb150a004c54888e513c212bc1b4404586be0a8414b80e9008a016c17d810a807703c401d85d084570bec64588e5059d042e023873b23960ab413140e98032478c1d1813480f703a4073804a80b708ac09a804528020064150807b00c6016c0b181a702160014116813703bb22541d4410b80f6018c02d8163112a08ac02281a7003204d41849401027a070c6c6405b84560d7c150804500f6018c00c813506120bfca0088d91376016c1748269035a11c42c180ff084a0bc4248813d1132454a03dc21b05b608ac0a18135008a0bfca00876b00320a8418e836500f6058c03f81a700eb1abc3fd8dd917ea1ac451487470c060adc0ee807480f70a8414b8019008a08ac16d821b02860d7c4dd805b021611b403d410b86ca05f43198c9501fe00cc125813c80f706b4023810b07c617c4219845300f64e1c2e6848487c712440be8ca502790c76150822b05b6050c18e8365911e224c448815b092226ec02d832b835a11b4085431d852e011420f8033027a05f416d80190497316c1a88089026d08ae00c8367008a0cd41748175a9aa2a12085c1491b4605ec12380cb089200aa022c78902ea0a5c39a8019008a0d9c14b80131522105453d91e304560a841af831d1076092c19580331512042c542431d808e0bec64e80ef091606b41f18c148497011400c836700262a440b1883b1d6e2a120bac019008a0d9c00981631522215c3c98971107504c62f8804708a611bc0988011049605d460a40458f261e2418e804508020b6c0b1888f00fe086c45c4045863a0b6c3c481630542006409a83650202310c0d6807f07f2050c10d843b06be11c40be889d008911be0798452808b223c31088b7008a1242229c5f117210c761508793057d0bbe02387351bc508ae00c82a10f2608ac0098367057f310c1fc827084571e4c3b58019052e0a8416d82bf05de050c09a836502021cd43c4816300fe08ac16ec047010e00cc25f85f1091613e416e856f0ffd0bce64a80fe85df1e2415f91e3052e0ba42f3800b0f2620ec00c836705b6058c5bf8a8900663adc54042cf87f20bca15fd49b02f9012646f82fb236a32a402442a3889e1d820ccc69319c1047e0a48484822b10d4243409387f20562040c0f303565544049845f033900660a880811076478c54e8297003200cc550810b9d7e0ba200cc2a102a2478c00c81ad03560a5c023835f02160e0c39a811300da04540cc410b8216054200cc151010220ec53c884f023e2a84151801902a2478c14b804705420d7c2f882619d7a2e42125cd9d0ddd06660a8808110762a8453c884f0545047e00c815123c60a5c1508729023e06561c18482823f05448f182970066042e59c80811076042c08f401982a2020441d8a9d02160ba42f38019023f468c17f407b8be210cc0988f39005634ac75a84f2803305448f18a9d052e0ba42f380811076011c53c884f06be2dfc55081ef02a2478c54e82a1052e0ba42f38081008e215c019832b023239a400c824b1d4e01ea040c15123c60a5c04082a10f26055c472847281030a8414b815123c60d7c39d8081008e0bec13181c12486496408f415781021cec17d82d709161f3c07741338e760bec04385790f82122a08fc081008e0bec39d826303821fc421d82bf0b6211dc0b5928d03563862085c15123c6) (ReplayFast.packedGroup 6 0x44474c8376822304440ae811f0e3e053c9c0805f0016195c0e5411f829e4e041358265023e3a3402f814f270209ac0b28265077a04440ae82d6823f0b3c0a7805f270209ac0be8165022209943168633086638cc2488115065a11b408f432da4c604440ae9034822b118c08a42cf80be053c07f80d504d604dc0a1817d02ca059c088815d04ca002c030813d04e6160401c8bc5055a12cc09a913f06ea27d420881e6829f017c1358265029e0894416414f82221a6c135805f02fa0574132862d0c660e4c1b08893065a1244167814e8727017c0be82650c660594088815d08120b5c2484361844222e2135c26b04ca0574088805f0f46050c3d580ff0d360cb40b2800b06c20e4a196c89111260cb4248439380be09940b2838598ce05421b0c13502861eac07f817d04e618cc45988b505ae12440e590a500660402135c11100be09940be816502ba0bfc156405f82ba044402f899d0dfe002c38f957880bf017c13542d78b8a0b3e236846324c640d202fc11102ba002c02f871f133a0a84abb405f80be0b5c1678ac0865b371c085846d0b890b5e02f85270593535467a8360855b461c236846320ea40d2144c28915c1017e42b811102ba099400582ad0f121c7c606899d114a2a1438e81d71566017c93142ad96162c143868ac700160b220abd1230a0a188c66a41118222056c132807f0615044608882af02ae2b045678ebf1595055e08882af055a0b5c0ab82d10e0e0bb667a8aa082af04440ab82ae85af002c1578d3b15c2295c0c99194855f002c563832d0591080e4488202855b0444135c0a70726314c053808702af5354202411184d60444132909f08b60fa2088c2af00160444156815706760b5c8ca94d506be0a8437f8385234e0dba16bca4f00660b54164cb6f1539055e0058ad91a7629240198a65030e3062088c2af04d6116c0ae826500162c2c1768abb055a215ca8d88bb086618b40ab846308da01b4621811119722e82156c26b05590abe13582af04ca0f4c1dc845b10ae0b5c2f382c887732b1c167cacf13fa2b22164cbe50e1a42841f442af84ca0f4c58582898bce002c1448872855b215c13282d709460ab475b82c8855b116c1dc82cf157509ae0ae826b12760a84156800b055e53642f380f500660b549c142af80162b645708ac1277234ec3898a4900662992135c2ad02ba09ac21b82ae84d70ab478082af07d60c641358545092a01b4219923b28aa2124083869d01990abe132800b055e536401980f4855b05740058b39055a24eca6c42ad9672057400582ad29b210de1f588a6855b10ec780854505590dde930837708da310a156c4371672002ca6c806d055a0c648d2835f16bd10ee59c800b08763284a6c443b9672002c78094d904d70fac135443784ca2b7c56c8ae11d6e2b52118c0ff0d0208c2210c8571356323a20fcc3114c9106e8f48a8685c7011c1714237892211ec0f9871b046d105e55f847b088a1964548440580162a5c1688b6e87f7419407f43f9898631420f3c5bf0abe14cc0f3849f1ee10f8e24e894687a7215c8598c8e855f0a14120950302ca056c15780d485d71a6c18c83eb1d2e0bac2ca8283129103ae486855f081603aa15dc7fd03ce1fea0a7c7db0fb200440a782bb086a1d3c93242eb9d2e0bac2ca905905063b22085c9bb02150f260058b6e876b05246d142db9886227c0a48416820f545caa9911481bb215c16d40bb8176037408343a3967231721cfcb2129c233c204ec16700b2056c3d2809c86cf101487d4365984a1f34675833480ef235c61f87cd18fe0eac03b8798866b235c61f86c718490cce262817e863b070c21b419b833619f433d861f0a66098218bc6770ce616d42b9819a801f003c58c42ff931a0542015c43500560246048814f0f910bc60a48c4285db2cac2048aba82c3058452242e98632052c26c8dc685bb018c24785630aca566216dc6f7116e18cc574426b84d63282043cac7160a2a744258b6e8107018c0438083238654740aa86a485af2acc77b8e32859f433484f88b68593375c55742b7966e03fa157d4a102fd09ae13588a8852f39c4561426b9916057212ac3fb0a1d046613984cd06da04620c3c255169605920c1c1870305098631a85be843b102c10e41eb8fc633aa0e7c1370b0611d20ddc1511162086c8878490832f1bfc391894f02fd058e0a1888f0e82016407f817d02c618b413986330866118c0dd848682c7223c07f885f0e82073c45b4157914a22a41578487090a2f74ab54131841e01ea012c49102b601643a3826b0e8a059c04e8501004a0f4c18b804a823b1cbc27741038d261c6c26182ec81d30e7c08040d78d261c6c26186f903820dbc08083ad05ae07540a88fcd1c4a07ec09a4091829201143c280d680930bec01488df0666012439781a7018d011622486a10ec1006614b82a100320114074815711ca05aa02dc177023900f616e813080330114150801917d622b400c82a1052e03a402d835f012200f416d409180c612540d681771e923d842ec85f101b604f40e182731ce100f608182a10032016c14b80e9008a011c0a1835f04420244236806d05ea00f401985f1032e0ed40f581630c5a087a0b1c297003211b403682a106be03a402382f5020600f4019819700b6050c2f88081052e11b4036804505420ed40f582211162))))) (q (q (q (ReplayFast.packedGroup 6 0xdb435c8a9c8123002c08f877a801f00ec00c800b001e006444880910ef6022c6338c528123002c3198643158e2b6454e8ae908aa0242015c01d005600ee0b2817d05fe1172015c01d0056248c55f951b156500ae043802b0632017c00087831942007408a835f07fa125429b8871007504560158001003a0b1c175803a81232dbc67a8b050e062c1a01dc89104363374981913323e60e7a015c0870002007400586330c862b1c5828a9d15d20db41758248803b000400e805f0016086c015803b012204d400c816508ba12441e781d70e5e11140ea83368123017c000801d005600ec10d86950f06002c0488ba10e5e06d422286cf048e01740fc84a50786051c0a7862d022a4174569411580be00043c1801d005600ec005821b01222e843978445036a091c0fc86950d9e129402e83c3028e053c31683b1082e2aa2048ca9315562ab467a8ab280771cb423d40379bfe05fa00ec03b08ba086c112801d0056338c248402b80be00043c1802b0002017c3c1809124c6368c123816f006e3184140826326d500de93183c704f60534456401d8076054400e81350612006410d80d5026e11740be81670002017c005862d04e618f431f8115086600dc07f868102de1244449815c82df1e0c0489263029e0ad413d84490f9500de02f84550001007601d82250436117402f8001003a00dc248889302de0d7c0c3807902ea22ec08ac62d04e610cc08a4175855a1e0c83a8f8908da01b417b825503ee4dfc1a382b1019a21149ba84491f5e096a0b7c03b08ba017c00080370922224c112821b117600ec22e805f000200dc248889301aa007407f868104ba054410d813702fa059c005863d0c7e057642087870cc100ae2318435005625e4123414f822a12140a6c46d00d900ee000805f001600ec08fc06108aa370a045ca970bce2a7201dc00b29b2007401d841d159100ee00e83a70ede00ec6c981188077057458840378f0602441f58ca11e2a11b42319436803b017c00087830f8a1a6c099914f008a1d8c21a813f20ea3e24236847f08d2042c0ba8279053e09d4218834d00220334a27816f0339000602f801d0f2600dc0be845d02b600ec18280ff166e000201dc03702b611740be8001056e00dc0be8137000218742c1805f003a1e4c0058e0f0161000601b815102b61174447817d02ca007402f830b199e319c000813d0c5a00ea01bc08b00be00743c9803701ea01849b3810919ba22442f38ac7153a05346af408b806e4d9c059805f003a1e4c07a80610212022c21085e7023d02ce56f85e71611022e02f801d0f2600dc07a80610212002c04585e7158e2a745838b6f052a1c2c535408b80be00743c9803701ea0184084800b15822b7454b8b6f052a1c2c5324037806e2c240a78ade807710cc3c9871701620f7c0cc8c35016500de01b808b00762b4a0c2c8451e1e0c82045c00b29b2022c447818515961ed41f4801d00160c641f58b4310e50616005808b023e00dc00e9195032653d208fcac7153a3584583408b803a002c04594d8816723d40e286930f26121c15a846d08c602cc1e183428117017c3c9835b00df002c30040379582002c8b98a96803b00dc0be801d02b61174319821b044a01ba00ec03708ba056c00e938100020c1c22e401d80be007403084330661007601b815b00be0074045813510621174112806f026e160409e857f02ca18b416582a5026d022e01b801d02b611740b2808b02a208942bf81370b0204f4418845d02fa05940b3805f0c5a0c2c20987a30dd6495c0bf87230a1a04fc1374111827e03341a5401d806e056c00e845d0116059200ec03708ba088401b80d502b604dc0be800b003a04d422e8165044a054400c830912b640740c6401d806e09cc22e815b111e069c02f800b003a0d3a045c88f070900de01b808795a62b9401dcb0f19ea2aa201bc00b006e021c01d8ac1158e2b248f985e709722b2c531951b10e6215c54a94f506a200cc14b403b806e021c448808b10ae00ec2f391950c3a224445d843f0ced021e01b8111010e2b346c48aca810f044401b84c1010e057408c411182222b245638ac10bce00dc02f800b152a12e4a7a88730e42298c1af82a1008e55148c1811f14022aaa088c03702222c4c44793028223044401d80370bce017c0058933232a535467a94f514be0d7c15083010dfe011c447954523060f2c08fd29107d60c642fe84630fce0d22088c03715be223c045cc67152d00ee2e58037806e18cc01d8087810e2c1201dc0370c662c143218ac715d22b6419d8933149e00cc5354037807600dc0888ac11592022c5654111806e00ec088811f0bce061420781a929c1061642b815d1d9e2c4a0aec5e71b260bb208fc11f029f0c048ca411f8f6a0bb2088c00b15b62b7438190ba806f044401d80371582179c54a877b12d600cc03c411999ea2a7a01bc1110076017c2198119030e01e439180368233017c219919500162a5c1b68d3b2772292437f8036822300ec31c8ad50232465201dcb050076021e5838703010d00ee0888433160a2b64563862d00be002c08f82a1067624cc43993b9149e29ac2ec86ff0075047e2d78b0910ae00745598a9d1c660db442b87bb0f7a19340c28d6e803b10cca2a801d07d6322c0a491148223215c08c813a80bf09940ae805f02fa09ac0a79381023e) (ReplayFast.packedGroup 6 0x1a203bd561175901a636e80110d4a12fc07b85d680bf0fac2ca81ed1b52380c0bb85468037003c0a8800100c605f406a803f02ca059c02f802900ba1f5c34d81430922100c03b818702fe0a1417384c307f2108c1048523244a1d8c034876b0036216c5cb82b305c2057a00dd20925de006c24640778d361f5c2618d4e80bf00fc0008077001e056c0a8800100c604dc0be861d01aa00fc2c1816502ce050c013849100be05fc470901d00de0f4442a831700fb18c4130406fa2aa124202fc15102ca1244201825d00c6187401981011c2e00cc03c836b098618b409280db00be046c602820906a9017e95388d3176210ba013c4c300020fac18c802700be17c40378b970856470c3f18a052362165429192c480df17c418c83eb0986018c907821f0baa1a7c07992a70dfa148c7e68f151b5205a400b405f8632060412140278632130c019872906d6132c424869d004e175c0f58b96804f0324a2780270bf900fe007813d0002018c09b858302ca05440be827313d2040401f805f046e0004031800f038600fc02f849111320974005815b00de01ee07f8689018d01be007815b0002018c09e81c3007e017c248889902fa04dc30e858302a2059413989e90202002c19a8143016a061c0bf8cd30d1e1a447738d6f0b6a04c202fc00f02fa000403181370b06054409e816504e627a408083eb063205343378143030e05fc173805f0f12033c06581d501fe0844192823480bf003c0be800100c604dc2c18151027a09cc4f4810107d60c64337817f029a050c0ad81c7001e05f40008063026e160c0a8813d04e627a4080831900fa571c043849301a202ac0918494807f003c09e81c302fa0004031813702a2059413981670016035401f817f023e00a40a1828500be03fc34082ab00de03fc30e81670f5e01ec3bc831680f703fc3d7813d05561a0478587ad0462311c03d81d90d6101be18a83130232170c3bc815680bf003c0b2803f0002047c0c38063026e04f4139815100161f5c02f849104ba2264201892880bf0004007817d00c604dc2c18151027a09cc4f4810107d60c64673806f0296124c6d4805f097a033208fc00f0002018c09b81c30b06002c0ad81a7112a0d3c0008063001e056c44a81a700b200fc0bf813d038603540be81370b0605440b2827313d204040b3800b029a050c14281e9093a210408cc3150626170c35881e102ad00fe00780d5027a05f40008063026e160c0a8827313d20404005803f01fe1a040428111892222646694085801e0004031813702fa18742c1800b07d60c64488930a807f003c09e817d0002018c09b858302a209cc4f48101008e0e3c3949183007e1f5c34d809506f61bd46a78085097a0444a13806f045e4a243b18539091900fe007813d02fa000403181370b06054413989e90202011c1c787292306002c0ad81a7112a00fc6698490807f0e3c1f5831903924c2c1a380cd007e081c73591b0801f003c2ec8119023e03d404581f3015204bc0a385e71009051e0058add28522992097c00f01ea07cc005814d025a179c2de412d80162b745328b3115c102a60f983d50e3612a444590750151047e08c800f0bb2215c00080f518a6022c1b6811f029e0ca40a385e71ade3b9c58280db041248c40c4873b071e011c46b825f025a04bc1a28c6e828f003c62980f50bb200040058add028e50a446b8a6524ea32ec1c780470eba01b42a08204829f0464007808b023e314c07a800b029a029c5b74147814e0f2208fc00f18a60db400080f510ae00cc0a38329023e179c58281891dce08243cc411f8066047a0a3c00f18a60db407a81470bce2c141ff814d876e00020a3c00f18a6047e56d893314c90466030800e822b0fac0398e9681971a543eb835b0ec6148c8c7400f801e002c43994f503e6061a05ac35b0f3a0a2a048c03b0002018c2c1800b0b46169c24c80b901223c6c09f842d05ba1e7429b83391159024618d82cd2331021e34983eb063207244248da90636134c01f80b5010e46c201dc69300020fac18c893b109200ec78d84d7113a05dc8cc8541115501f6349800100c60fac18c8ca1039221243cf8c43092617f4276807d010f0eec735403b8d260fac18c8ca110923c6c621879d09ae07d48d480d106d60602007c001007600a4007406f87d6000418c814b00c61a6c5e3809505d2124c100405d87d60c640a584d916ce02349078011178e01744dd807280bf018c5e381c9012a35ac249822280bb0c641f58bc7072e16540e083271b4500ee01d8ac9160a046456d403b8002003c46b802b0002002c01d8a9508ae298c9aa83650e062b2a01dc001001621cc6c9818706da0d94550402ba4ea0fac18c84371916505c0b684d2801f003c5648b0505922b6a007d585001d00761f8874b0b39003e1448b0a8003007401d802b003224040158001001e1a5400e805f0f06002c02785d901ea018404581090e5a017436784a519ba179c583942914d606d41e180cb05c605c40b98668809f00643bd402b803a00ec015805f0002003c632818700160e94abb847a80570004007869500be1e0c01580f500c20ca4396921d030a328420c83730d9e056414184a502da013a015c05f0002003c632806e801f086c00e805f0002003c015808702ca05f435c845c810f3f7410d808701220454a8d8ac6822b)) (q (ReplayFast.packedGroup 6 0xf640a8801510d2070c116882f00b20c246ac8167003a06dc78d8321077639ac01285730cfa19cc221862d18be1ffa012c003061214cc226891f043a16fc0d280ed04260d5200ec15b00b20c2430e8d5902ce0094228801d0936225429985bf0f521d12012c61d0c9100760ad805902ce1774025853f05be1ea42b987fe802b056c184861d02ce1a9c00a9149018a030400e868f0d2217ac3a585b5003616bc029813c803b0c242c1916f02b5005630e816707b207743478691004a16bc3a585b5002a192400e4025861235640b3813d0e960c242c188150ae64092010c00f02f900762f5801b923e16fc07682c0802f003400087d7075900560d280bb01be17742f5859d00fa15c433d400d80020024031800b002a04dc2c1800d01ea018400b802900d2056c0d38dc903fe0b2c42192d0802f05f409b806101ea176406a81650026002c0a18017014e03fc0098151003208b41848d5906ea0c243d780630c3a059c00d85f503ce18c43d687f90cf2321c4008059088212b41ac80db04fe1c142ea401b8612187431a81a1081a357433c83590fee03943dc4017828617a406a8165041600cc261815102fe0a140f182e7046a08ec6ae8209041e00846b588f900b2157c2b88dec801b00540be80d5026e059400080090026018c005801700361fc4014805902b6006407f861d0b06059c0a88309042e35642d1849f072200341ed819a8037005406a80170002018c0be81650012004c0a180ff026e18740b3800b02a2006418487af1ab21d2c2da837503cd005e0048019000200540048013002e000400a8029257a10040d387cd11ae0eac02c8c25026e03540b2800900260544184801b00d212441b283cf006d006e0a8830908d6070c2b38357032e21e200bc14300c605f409b861d02ca002c0a883091ab2005c37f82850036063c01984cb02020a9431683808037160c0be861d02a204f40e18273228e40942db81010ade12b40238d6909e9005e0a8817d0286018c09b861d0b6a1d2c36c80d51162005c00d87410fae00742b9877720e2200c15c87c2803b059c22681a502020fe401983328037160c0b3805902b640741f887fd089a157c0d281df020200cc0bf401782a20c240be814300c604dc30e85b50e961b6406a8167116204f40e18273228e409473390450ae6039c256801b0e8235ac00b8209057603ac89a401b826e18740a185b501aa01640ad81e907c6007200ac0090542000400a80292bbe022c00d85e703122c1200dcc530052002c1ae8b6e802f0b0c3e140158002018c00a80170b060e9a00bc0010012004c007808b0612018c0598895002a4cac42b83e0802b002415080010026003c07a806118a6022c01980150bce2c145358189067e01a41e78328802b018407a8033000200240098adb18d62992007c0092bbd00360f283d91c7d0026000800f02ca002400680f500c200543c48695022a08da00ac00f0012003407a80610bb202a407f81f302fe0544108822d02ca27e4248814d054d003600780d50002018c09b85830016005411680ff0d020d8c00a80090002003403080f50052176403183eb0632052c26c8b67011a483c10f80111b462f9c25f801702da3ad469593f5018613c200ac0090002003403080f50052176402e87d70d36130c01983f9084609fc2918eb51a564894279811701f50036007800100c604dc2c1800b02b6069c44a800d045a0d3c00780ff02b6016406a80090bb20594000806307d60c6407a8061029a01dc0a187a51e1605fc023838f26160d1c86880d103da134c0aa944e801b003c0a8800902ca000407a800d00c205f42618033030e00543e68c25021a12d200ac17f0922100c0ad805901aa059c0a1828500de0b9c47083d102bd0036004802700c10026007816502a2006c248825d0806009407f8009030e3b6c0bf4009801e0004004801500c604dc0be861d0b06002c0fd8e0f00190026007802501fe0004031801b092222640a88137002a05f430e86a70b060594005805902b61a244fc85a302fe12643a585a70076050c3d2809d1cba1d1c02a80bf0a0609b4004403b8f260472012c015000200943c480ca804b003c000801500c604dc0be861d012200fa00dc00f02a20054000803f07d60c6401d80ff00361e240398cb68037003c000803f00d2050c0ad801b27b205fa00dc00100c6003c09b801502fa18742c1800b03f624446d440158002018c007813701aa160c005801b045a03fc3408363003600040128029014e003c0a180d501fe1a040be803f00160fac18c814b09b22d9c046920f11a600442008051044e017c2f88099043e01cc14d801480bf05fc0b2914d02010146000802506320fac0a5803f09b22d9c046920f0022003c031813702fa18740b280850202069436e84bf00a2165423080e10ada15bc33e405187d6368c0f6831e804b003c06a801b01fe08b40a8800100c604dc0be861d007e160c0b2800b00b2056c02f8491011e168c24e85a70e960e4405c802511ae49d402885f1008e0e3c3ae818a80a305440b28167020201e405e84e31dcd0096248840302b6225406a80ff0d02050c05380fd0f4a0854028802480bf003c000801b01fe035402c815b007e059403481430f4a3c2c0bf808500bd01a646b86be80bf0c641f5805f109201dc0348b97238608f40414069a41e) (q (ReplayFast.packedGroup 6 0x3ad40c8811305dd021654c8aef0c422aba02fc00100f20064005805e80f3006401b800b10ae2d9409d8033160d01de1bb8dd912e218b42008078808f0064005804700d301a45854047807600540398019001600dc42b80471742139a039c7890002003c23284630109011e34a800107061cd403b4015802a2c2c57085e7009d005600580150032011c3bd85e71832299202ac6950f121c6c8008ba3088a1f6425484a513e212343b340478032002c02a8015808e00dc42b8019002a080c0058072802b00640238891006e3bdc06e80330029011e01d86950f12000401b800b00320e0c39a8047036a1b3c19184a517660c0a047c69500021cd422281f900ef119403b4055983229aa01bc0551fd600da046c00107ea24ec012831908b20f14aa9814927aa310c23281b0810f04b454b40858d2a092c22784a08107003c236805c80ab00ec000805500fb0fd40874079913a0b6a03bc0930cd101ae219806b00ee07e42324077886600041f283770e6a01ac44e8465036a0bd49d6822902421164a8f406b80020f9424282f11159015600c803680a334d406682010d4201ac3b38495089100ee000803b005e01dc01d8001005e015454f8051156a00ec42b940100322e845b28b1100664c6c500405180760004017805100ef00ec00c8241162a212c4d280a700e700cc18140699cc22b82028c001007600bc028805500e600640344073807601be017800080d32c14000940100bf3984122405d9376000434d81b10266118c125806c80af00041f2832a80ab000401d8b61005e0062029c4330d36212409f81530892132421684e9013501461429054807f00041f28f47007d012e00083e506320ab4007846d08c601b413d8f871e2a1164754403f80020c645c18f872aa6083201dc0f5001600ec5528cad14ad00ee07a800b1c9d008601080310fb6112a01bc0f50ef500c6219836b0d3604ac04a80c9239a112415a40278e52388a012c00107ea0c6465781d319f90086000838907ea1a6c12780f9008a11b409f946b02150076219844900370ebc24b4017802e003e00083e5001e3eec1da8246802f00041f2846d08c626ec036827b05ea5414134400f80020f944568fbb024e1124227875706420c3c8c8400d87ce18cc2cd40098b3e305a001c01928024272000c00d0002003c7398dcf02f2000c004806300c212540348ef4801f000c00680010012004c031801b02ca050c0a880f500c2003c248801d0f121a5400b80ff13f205fc39a8445036a1b3ca3e859503a212a404c848c803b054403181370612160c005815b04ee018407a85d90d260c1426183d505fa0dbc38d83ad0df21b344238fe10fc20e644b6400f8006000403080f502ca002400c85d9001a004c03183a5001e00743c48695032a2e5c17c821f068201cc735801107da0fbc8c980f302b2367425b83dd0ba9007611680ff02a20c2409b8167001601640ad88950d121e943a382171ab2397400e83d9052238fa00ec4ff006214142068915037a0d5a00dc0090032000c006800100260184045801b002e0abc2f382d11469006e03080f50bb2006c34984c30e360eb437c87e11ba60e644b4401b802a179c32e401580162f44585400f8002000c03080f50bb2003434984c305fa042438d83ad0df2211c62187e11ba60fbc4134003801a0004004801300c6003c00180291ce6373c0ad817902a2225418484951dea0ecc03480ff000f1a240504003801e050c0008063026e05940b380090026054400c83090042187400a8007000612441e78403229233fc6b785c706ce111c2da859d0abe0b9449081570c5e027a001c015000e003434a8789000200240098063001e04dc0a8830902ca0064010861d1ab2050c0b3800b032a000c8a480c5018204043a585b50036015c14782e5089a111c0cf840108161674490801d0b5e005c5cb80ed01fe4ac446788d3201e004410880f312ca05fc0a0838c803b018c0a8858302ce04f41399025208a12b400e80ff0372076c71f401d8d2a1f5c38d8d4f0aa1006e00781650002018c09b861d0b6a1d2c3a0800900260c246ac8167001a1a9c00e85af002e006c07f8533042e14942ce92631242009c0768215201d000e00a80070042002400c800f02a2000c0a14007845a005c0e14003801e05940008063026e18742da874b0012004c1ec8741061235640b3800d0d4e00dc0018007003a16bc00b802501fe15cc271867d087a44d201bc00f02ca000403181370c3a002400983d9079a1924013c00f02ca000403181370c3a16d43a5800d0f121d04004801306123564353801d002e01cc07f84d5042e11e4025401d8c3a16d43a5858302ce04f413989e91cce40940ab831701d615cc7b682c3042e0d5c29985430ff6083c4ae8714802b0004004801300c6003c09b81510612059400c80210c3a050c0b3801509220f3c201914919fe030408085c722aa0d9c22385b502fe16742af82e51242055c139862f01da3604019822c802b003c0ad8059000200240098063026e054418481650032008430e814302ce00340058015105e08b40e180272292031406081010e9616d400e82e5088e102c1a9859d006e140c2ee81db04ce06fa01bc8951c7e0a443a4401d803a06dc1b74027801600040318009002600340078165026e0064010874b02ca050c031861d0b6a) (ReplayFast.packedGroup 6 0xd600088e5008d00cea008007002e0084014858916322aa45938a910612010a016d401000e005c01080290b12000c000845d04e6056c09a8151112a0c24030807104560122014c00111ca000c1c380290f062b945488b0f0c3a03c492a4017800e013ca008019002e000c1814021804a001a00bc001000e086406a81a7002e03fc0a88003027a04dc003800111ca09cc01087a30fe608ac8a381008043000c139801701fe001c000821902b6223c02c88e5037600ac010822b01dd005e0018007000208640ad888f00b223943da827303760f5c015822b0041001e0018001002a005c019845d00c608fc15f806704e200b45f583e50a6e150424881ef04b2226407f800702b500ce00a804d002a04dc00b8003027a00043c4817d04e600cc07f871d03de06d40a88089228e036c1be81008067005c0018015027a050c01c808e80470054032813c802f005406a8033014e000c09e801700b2056c01a845d002a05440338135061200640a180ff0f4a1a04000800b026e391435784b1093e3d2c514802327620f341384067802a00041fa8270806b005401980ff002e056c00181b28043054409a80190041005e00a815101aa00cc07f8681000604f4000801708ba018c18685890016044200bc8b1002a00cc07f8003027a050c1398039002e094a019c0150066056c0d38034809b056c0be8003009a04f201ac015000604f4000800b026e1604032845d00c600d40098895063901960be804d9d6e050a019c04d002a11740a8800304e605f406a813d0002002c09b85810112451c0738101015e04d41848033007b00540b381431122210444886c102f500ce00b82a28043223c09e810101c60c2409b9311018a160489b8747030610542a989a927620a4c09c40038006086c0018001000a08b2001c00100422394020804f00061e4c397899d01e200f4019404f800223941fa8c6f1859000e000802111ca000c023c22b01e1000e01e8021008203d4001845d15222c6452d80471641000e0108041007a013c019879b00020bec39d88e5191a2fac0018465115100ce00082fb0e7623946468beb02d61fbc45780d905b2542a001c021009e03d401e94010066000c56d8add0e0632ca001c03d0b06224499594010006106c02d8b0508fa294202dc7031c0e2a82027c00105f61cec4728c8d11f9011e1bf8d5480830194000403d80421c8c00082fb11ca0dac2618c8d0b2a2fac01e8e19103e2ec42bc8010807b341c83b833c806704d409b848102f9009e5828a9f08ce2ad2012c00111ca0da43cd8c8b08ca3432010c015000200cc1c4802107ea09c40a1845d015e0094248812902b5008600a800100660fd4138817d08ba050c01080ff19f2005c22e849101fe1eac15e4021802a000401983f504e205f422e80af0042009c448863319b500ce00a80010066001407f88d901a6056c03188950d1204d40a88309053100ce00a845d044200cc00a845d003e01fc0ad8059026a050c00080410e6a011c1ca8163070601b40d6803c808f00540a8845d0286095c00a817d08ba04dc080847d0286439c0354041802a04dc0a8845d02b6223c03f80010e3a1a4c1b580d709ba1b4c368879f049900ce00a845d044200540a180d508ba007c03f815b2802069c4478059026a05440208015026e035422e817d028600cc1b581010b2a11f4873833d01920ad427e86028083029c03a401f8082005400f845d02fa050c10d800b039601cc448863300aa0bca020c015003e05fc06a845d028605440188015003e500410d81cb026e00041f28019026a05fc06a81e302fa020c07485f1098601043ec8439061e03cc7a385950ba50106261869b050a0fe410485230ed23ad469584f3008208e2018ce4901fd007e00a821b02a2007c00a814308ba03fc0be8cf9002e4194248401f802a04d40198015026e05f4080847d006100560238001002a00dc1ce83f51b2e2364031849500ce05cc327835f003e00dc000801511b2365c1ce8063092a05dc1fa8bfd01a60aa426b805b10921e04027405b908a1b0ca0b404f8002005446c80d3006e0e740318849027e12ec24b84070aca123a023c001002a00dc1ce8d9700c612540008015006e365c46c8bfd07120e6c2138429002210941fa83fd02ee211497a954f1e02286426c88ca806f0054009800b009e0b141818001002a23640698013009e0b1401b8047047e002c031802d00b64654043405b953a2c1c8858ad91612160c777404f809e01ba016c00111b23724212802c809f0054023804f000208fc2ec80f5072a02dc02d8f4880df006416340698bce2fda02fc001014a45c446c80630fae1a6c1d581af1aee0042026c00111b21ca40a24047806e029c00c804c806f006400a8013000200141d14015802a2cac0059367006e028c53b4037806e000403e80150032240201bc015161e1ba459540318d3600c439484c308be225a00ac03700de005201dc001071619ac3ce846303610056005801900d2002c42b805f1742011c00a8037007601dca5583e7010a32d203bc07900be005401b803b06ee01dc44e804f00c2022c2f381090259021621982fc80ef002c42b805f008e006400a803b036201dc60c8a7080f3017c00c800b05aa4ee202fc047002a00dc01d800100f20e0c232805f07ce18b431c8085086617c424284871e72)))) (q (q (ReplayFast.packedGroup 5 0x440308009026a000c0bf800101aa004c46c804101a6001c0a140138022018400480010026006610c801e8023002400080190022008c018828702b500c600481370022018c2c18019000208fc005813502a20c240018895006209c415f8eef17d60fdc07f85410e3600d2018c063112a0004004813502a20c2400180410f2609f403d402380020f941978270802300640048003000211740118219003e050c09e80110072015407f40238012002c0018023039500b6019815a804700240ad845d0032009c0118009003200a4004817d003211740ad802702863dd42198003051900a600181a3004f00044728793005100660048137001604d400181510002035400c806311b2160c013805f01a60c3407f813d1d021242013c00901aa04d40a88309000605fc000815b21ee050c1978f1d0921006600480d5026e002c09a817d000605fc0a8800108ba004c10c801f028604f413981cb2122040400c805700ba00c200cc58106121874324803c8027002422e8137001604d40a8800302b6069c0098025111e0ea2009c15b02fe035487b81428013000401b88e500121e4c0148003002603d403084d10082042401640138016000401b88e500121e4c01480030032004c8d54019801600dc00480010f2600640018027047e39cc5f583f70a820efc01ac6cf012e1b5a013c035004e002c01b8009000223943c98029004a000c01680b10932354c5724035801600d2013c00b006e002400088e50f2600a40128019000629ac54e8ab30a0e2c1c38b869304662c3c1d082090df2130c256893915d1005e0138b188013500401b8019000600040048b39002e00848b880a5257a1f34214846b0ace0efc0e64021a4a621d200bc0170032000c01080091672010a00bc009167200640018016801300640018009008e179c20f8ada808f002401b80410032000c021802185a60082021d401006b00642a74021952201a45724009806e0104a00800111ca00640018b0514d62a745428ad90612002458487831e660082004c1e30e221a0c0048bf6806703fc34481ce805b0b14427802d14ee2c849b38506805b213c3f58a6106522adc3858cb280533ccc0004021858a008458c8a7726ce2652010c7eb156a298419484b8802f2c144ca8a6a8023005400180730016072a003d0f702b5000e00181c30002001c00887930e5e239414e4011802e000400388e50006013c0088af515d22a040318ad508fa011c5254011800e005c0108029000200cc197845b0026000c0168b39003250042c482fb11ca1cec6468d0117d600d4024804322e2029483b801080874cac021404989562c12021c05b2139) (ReplayFast.packedGroup 4 0x44003800300020c6400982ad001e012c44e846508da0e2c88281f100a233f2009c00700120004008813702fa002c001861d0b06004c05c85a701ea0f041f99105137612544a98050802700041fa821904e211743198891063233f41c58ca7007d00460048137000e000c000801100c6019c5fe80410b06322c139806107e601c2008c009034e056c02c80d502a2001c22e80110286095c0018285001600041fa83190d6207548828347069a554c62a84590fd2041c21b4011911e002409b800b000e00940088583069d0026000800707ea000c00a8025001222c45fe80411ce6322c59c8b5707e63fac009801714d6299c6f88a3e802f000c0038015004a0004008800900820fd47398bfd19160fcc7f580131672002c1bc81610622008495e840108ae4e32009cb3914be265454f4009800200540038d2f0002001c009801500220094001800914d629dc52f846714c100260048371132a005a009c02f01e90046000838711ca00aa004ca9d153e28f454b4007801204d40a883090002002c09b801100c2001c03188d9000a034c011858301fe056c22d8eee800f004403080090002006400480070022018407a800b0006004c0e5801f08660bf4014401f828611740ad8f7502f9004e0038011001204d40a883090f260094182802c800f)) (q (ReplayFast.packedGroup 3 0x33f407f835f071608440808105047100360048007001e004c22e815102b60044248800d004a18840a1401380020fd47398066801b0024008845d001a0024008825d005a003c00380030f2623d405881f50932040c26340118012056c007817d000e009c011814308ba3dd401d808c801f002409b817d02a2002c000800707ea0354008821904e21174007825d0922224c23380150aae03fc0098273002d004e2198012802f001c0048011000208641fa8271001e094a00ac00107ea0864138845d028605442bf8581027a0fec009c2ad0006000434d805307820e2c424889d027e054c00e804509d213ac0408438801f) (q (ReplayFast.packedGroup 2 0xc0398465092207f4067813f217e0112001c007001e004c004845d02fa054431981ab0012002c09b815102fa001c007801308ba000400682190c66160c1fa86690c361a543c48319019e07540fa81fd000603d4030838b20de02b42ca85370a82006a001c00302fe00042d185a70cee126405c8ba304a2) (ReplayFast.packedGroup 1 0xc11680070006001400040078436000a002c0050385000e000800707ea00240a8800f0026117400687890cd2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176658 : (runProg 6 (evenMask 217) (s2176658,get4 s2176658 0) p2176658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1340 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h64 h91 h100 h106 h112 h122 h123 h125 h126 h173
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u137 := (R Z3405 u209 209)
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2176658 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2884 u64 64) u184 184),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z894,Z3980,Z894,Z894⟩,Z1534,Z2306⟩,⟨⟨(R u71 Z310 71),Z3098,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1045,Z4053,Z1045,Z1045⟩,(R u1 Z1656 1),(R u57 Z2490 57)⟩,⟨⟨Z528,Z3359,Z528,Z528⟩,⟨Z1213,Z4137,Z1213,Z1213⟩,Z1866,Z2648⟩,⟨⟨(R u7 Z695 7),Z3906,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1392,(R u57 Z2067 57),Z2780⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2911,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,Z3998,Z937,Z937⟩,Z1562,Z2334⟩,⟨⟨(R u1 Z382 1),(R u126 Z3200 126),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1091 70),(R Z4071 u91 91),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1716 u36 36),(R u121 Z2531 121)⟩,⟨⟨Z567,Z3425,Z567,Z567⟩,⟨(R u121 Z1261 121),Z4157,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1902 u69 69),(R u100 Z2679 100)⟩,⟨⟨Z749,(R Z3924 u112 112),Z749,Z749⟩,(R Z1424 u91 91),Z2135,Z2802⟩⟩,⟨⟨⟨Z141,(R (R u57 Z2929 57) u185 185),Z141,Z141⟩,⟨Z980,Z4016,Z980,Z980⟩,Z1595,Z2393⟩,⟨⟨Z431,(R Z3237 u191 191),Z431,Z431⟩,⟨(R u7 Z1127 7),(R Z4091 u106 106),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1778 100),Z2573⟩,⟨⟨Z609,Z3641,Z609,Z609⟩,Z1307,(R u70 Z1949 70),Z2700⟩,⟨⟨(R u65 Z821 65),Z3944,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1471,Z2197,Z2824⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3011 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1002,Z4034,Z1002,Z1002⟩,Z1624,(R Z2430 u112 112)⟩,⟨⟨Z480,(R u126 Z3301 126),Z480,Z480⟩,⟨Z1174,(R Z4119 u106 106),Z1174,Z1174⟩,(R u100 Z1835 100),(R Z2618 u179 179)⟩,⟨⟨(R u6 Z648 6),Z3816,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1376,(R u71 Z1997 71),(R Z2747 u125 125)⟩,⟨⟨Z858,Z3962,Z858,Z858⟩,Z1509,Z2229,Z2849⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2888,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z898,Z3984,Z898,Z898⟩,Z1538,Z2313⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3102 u122 122) u123 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1054 u69 69),Z4057,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1675 65),(R u57 Z2499 57)⟩,⟨⟨(R Z552 u140 140),Z3376,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u57 Z1220 57),(R Z4142 u112 112),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1879,Z2654⟩,⟨⟨(R u71 Z714 71),(R Z3910 u91 91),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1412,(R u57 Z2076 57),(R u126 Z2784 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2917 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z950 u91 91),Z4002,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1570,(R u126 Z2365 126)⟩,⟨⟨(R u65 Z402 65),(R u126 (R (R Z3207 u122 122) u125 125) 126),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),(R Z4076 u91 91),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1731 100),Z2553⟩,⟨⟨Z575,Z3472,Z575,Z575⟩,⟨(R Z1290 u154 154),Z4162,(R Z1290 u154 154),(R Z1290 u154 154)⟩,(R u6 Z1915 6),(R u100 Z2683 100)⟩,⟨⟨Z768,Z3928,Z768,Z768⟩,(R Z1450 u157 157),(R Z2141 u170 170),Z2810⟩⟩,⟨⟨⟨Z188,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z188,Z188⟩,⟨Z985,(R Z4021 u106 106),Z985,Z985⟩,(R (R Z1610 u64 64) u160 160),Z2399⟩,⟨⟨Z442,Z3257,Z442,Z442⟩,⟨(R u71 Z1142 71),Z4095,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1786,Z2580⟩,⟨⟨Z616,Z3651,Z616,Z616⟩,(R Z1318 u122 122),Z1958,(R Z2725 u181 181)⟩,⟨⟨(R u65 Z830 65),Z3948,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1479 u125 125),Z2209,Z2835⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3015 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1013,Z4039,Z1013,Z1013⟩,Z1631,Z2436⟩,⟨⟨Z493,(R Z3315 u112 112),Z493,Z493⟩,⟨Z1190,(R Z4124 u112 112),Z1190,Z1190⟩,(R u100 Z1839 100),Z2626⟩,⟨⟨(R u70 Z664 70),Z3854,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1380,(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨Z868,Z3966,Z868,Z868⟩,Z1513,Z2236,Z2855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2896,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,Z3988,Z907,Z907⟩,Z1543,(R Z2323 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z3117 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),Z4062,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1682 65),(R u57 Z2506 57)⟩,⟨⟨Z556,Z3384,Z556,Z556⟩,⟨(R u57 Z1229 57),Z4147,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1884,Z2662⟩,⟨⟨(R u71 Z723 71),Z3914,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,(R u121 Z2102 121),(R u126 Z2788 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2921 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z4006,Z958,Z958⟩,(R Z1582 u91 91),Z2384⟩,⟨⟨(R u65 Z409 65),Z3211,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1105,Z4081,Z1105,Z1105⟩,Z1760,(R Z2563 u178 178)⟩,⟨⟨Z579,Z3517,Z579,Z579⟩,(R Z1294 u154 154),(R u6 Z1925 6),(R u100 Z2687 100)⟩,⟨⟨(R Z789 u112 112),Z3932,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1456,Z2179,Z2814⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u57 Z2954 57),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z991,Z4025,Z991,Z991⟩,Z1615,Z2419⟩,⟨⟨Z459,(R Z3262 u123 123),Z459,Z459⟩,⟨(R u71 Z1150 71),Z4099,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1827 100),(R Z2589 u122 122)⟩,⟨⟨Z625,Z3670,Z625,Z625⟩,Z1328,(R u7 Z1973 7),Z2730⟩,⟨⟨(R u65 Z837 65),Z3952,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1483,(R Z2219 u123 123),Z2839⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3074 u64 64) u188 188),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1027 u5 5),Z4043,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,Z2453⟩,⟨⟨Z504,Z3320,Z504,Z504⟩,⟨Z1196,Z4128,Z1196,Z1196⟩,(R u100 Z1846 100),Z2639⟩,⟨⟨(R u70 Z673 70),Z3897,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1384,Z2019,Z2757⟩,⟨⟨Z876,Z3970,Z876,Z876⟩,Z1518,(R u100 Z2258 100),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2907,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R Z3994 u106 106),Z921,Z921⟩,Z1550,(R Z2328 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3124 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),(R Z4067 u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,(R u121 Z2523 121)⟩,⟨⟨Z563,Z3390,Z563,Z563⟩,⟨(R u121 Z1249 121),Z4152,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1892,Z2675⟩,⟨⟨(R u71 Z730 71),Z3920,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1420,(R u121 Z2109 121),(R u126 Z2793 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z2925 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u148 148),Z4010,(R Z975 u148 148),(R Z975 u148 148)⟩,(R Z1586 u91 91),Z2388⟩,⟨⟨Z421,(R (R Z3233 u64 64) u191 191),Z421,Z421⟩,⟨(R u7 Z1120 7),Z4085,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1773 100),(R Z2567 u178 178)⟩,⟨⟨Z596,Z3611,Z596,Z596⟩,Z1300,(R u70 Z1941 70),Z2691⟩,⟨⟨(R u1 Z795 1),Z3938,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1462,(R Z2193 u171 171),Z2819⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3001 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z998,Z4029,Z998,Z998⟩,Z1620,Z2424⟩,⟨⟨(R Z473 u106 106),(R u126 Z3294 126),(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R u71 Z1156 71),(R (R Z4115 u106 106) u112 112),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1831 100),Z2594⟩,⟨⟨(R Z631 u69 69),Z3756,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1345 u155 155),(R u71 Z1988 71),Z2738⟩,⟨⟨Z849,(R Z3958 u106 106),Z849,Z849⟩,Z1492,Z2223,Z2844⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3078 u64 64) u188 188),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,(R Z4048 u91 91),Z1037,Z1037⟩,Z1640,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z524 u91 91),Z3351,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1204,Z4133,Z1204,Z1204⟩,(R u100 Z1850 100),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3902,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1388,(R u100 Z2043 100),Z2766⟩,⟨⟨Z884,Z3974,Z884,Z884⟩,(R u126 Z1523 126),Z2276,(R (R Z2880 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2885 u64 64) u184 184),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z3981,Z895,Z895⟩,Z1535,Z2307⟩,⟨⟨(R u71 Z311 71),(R (R Z3099 u122 122) u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1048,Z4054,Z1048,Z1048⟩,(R Z1661 u161 161),(R u57 Z2493 57)⟩,⟨⟨Z534,Z3372,Z534,Z534⟩,⟨Z1214,Z4139,Z1214,Z1214⟩,Z1869,Z2649⟩,⟨⟨(R u7 Z703 7),Z3907,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1393,(R u57 Z2070 57),(R u126 Z2781 126)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z2914 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z945 u91 91),(R Z3999 u112 112),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1563,Z2340⟩,⟨⟨(R Z391 u137 137),(R u126 Z3204 126),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1093 70),(R Z4072 u91 91),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1720 100),(R u121 Z2532 121)⟩,⟨⟨Z568,Z3427,Z568,Z568⟩,⟨(R Z1263 u91 91),Z4158,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R Z1903 u69 69),Z2680⟩,⟨⟨Z755,Z3925,Z755,Z755⟩,(R Z1426 u91 91),(R Z2138 u170 170),Z2806⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u121 Z2942 121),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z981,(R Z4017 u91 91),Z981,Z981⟩,Z1601,Z2394⟩,⟨⟨Z434,Z3245,Z434,Z434⟩,⟨(R u7 Z1129 7),Z4092,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1780 100),Z2574⟩,⟨⟨Z610,Z3642,Z610,Z610⟩,Z1309,(R u70 Z1950 70),Z2701⟩,⟨⟨(R u65 Z824 65),Z3945,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1476 u125 125),Z2198,Z2832⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z3012 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1003,Z4035,Z1003,Z1003⟩,Z1626,(R Z2431 u112 112)⟩,⟨⟨Z484,(R u126 Z3303 126),Z484,Z484⟩,⟨Z1176,(R Z4120 u106 106),Z1176,Z1176⟩,(R u100 Z1836 100),(R Z2619 u179 179)⟩,⟨⟨(R u6 Z650 6),Z3817,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1377,(R u71 Z1999 71),(R Z2748 u125 125)⟩,⟨⟨Z860,(R Z3963 u112 112),Z860,Z860⟩,Z1510,Z2230,Z2850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2889,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z900,(R Z3985 u91 91),Z900,Z900⟩,Z1539,Z2315⟩,⟨⟨Z315,(R Z3103 u123 123),Z315,Z315⟩,⟨(R Z1055 u69 69),Z4058,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1676 65),(R u57 Z2502 57)⟩,⟨⟨(R Z553 u140 140),Z3378,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u57 Z1223 57),(R Z4143 u112 112),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1880,Z2656⟩,⟨⟨(R u71 Z717 71),Z3911,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1413,(R u57 Z2078 57),Z2785⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2918 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,Z4003,Z951,Z951⟩,Z1575,(R (R Z2377 u106 106) u112 112)⟩,⟨⟨(R u65 Z403 65),(R u126 (R Z3208 u125 125) 126),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1100 70),Z4077,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1744 u106 106),Z2557⟩,⟨⟨Z576,Z3488,Z576,Z576⟩,⟨(R Z1291 u154 154),Z4164,(R Z1291 u154 154),(R Z1291 u154 154)⟩,(R u6 Z1918 6),Z2684⟩,⟨⟨Z771,Z3929,Z771,Z771⟩,(R Z1451 u157 157),(R Z2142 u170 170),Z2811⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2948 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z986,Z4022,Z986,Z986⟩,(R (R Z1612 u64 64) u160 160),Z2401⟩,⟨⟨Z448,(R (R Z3258 u123 123) u125 125),Z448,Z448⟩,⟨(R u71 Z1144 71),Z4096,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1789,Z2583⟩,⟨⟨Z618,Z3661,Z618,Z618⟩,(R Z1319 u122 122),(R u7 Z1965 7),(R Z2726 u181 181)⟩,⟨⟨(R u65 Z832 65),(R Z3949 u91 91),(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1480 u125 125),Z2211,Z2836⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3052,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1019,(R Z4040 u112 112),Z1019,Z1019⟩,Z1633,Z2437⟩,⟨⟨Z495,Z3317,Z495,Z495⟩,⟨Z1191,Z4125,Z1191,Z1191⟩,(R u100 Z1841 100),Z2627⟩,⟨⟨(R u70 Z667 70),Z3866,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1381,(R u71 Z2004 71),Z2753⟩,⟨⟨Z872,Z3967,Z872,Z872⟩,(R u126 Z1514 126),Z2239,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2899,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z3989,Z909,Z909⟩,Z1544,(R Z2325 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z3118 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1065 6),(R Z4063 u91 91),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1684 65),(R u121 Z2516 121)⟩,⟨⟨Z557,Z3385,Z557,Z557⟩,⟨(R u57 Z1231 57),Z4148,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1886,Z2665⟩,⟨⟨(R u71 Z726 71),(R Z3917 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,(R u121 Z2104 121),(R u126 Z2790 126)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2922 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z972 u148 148),Z4007,(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1583 u91 91),Z2385⟩,⟨⟨(R u65 Z411 65),Z3228,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1110,(R Z4082 u112 112),Z1110,Z1110⟩,Z1763,(R Z2564 u178 178)⟩,⟨⟨Z580,Z3519,Z580,Z580⟩,(R Z1295 u154 154),(R u70 Z1935 70),Z2688⟩,⟨⟨(R Z790 u112 112),Z3933,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1457,Z2185,Z2815⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z2955 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z4026,Z992,Z992⟩,Z1616,Z2420⟩,⟨⟨(R Z469 u106 106),(R (R Z3263 u123 123) u125 125),(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R u71 Z1152 71),Z4101,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1828 100),(R Z2591 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3690,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1340,(R u7 Z1976 7),Z2732⟩,⟨⟨Z840,Z3953,Z840,Z840⟩,Z1484,(R Z2220 u123 123),Z2840⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3075 u64 64) u188 188),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1032,Z4044,Z1032,Z1032⟩,Z1637,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z507,Z3321,Z507,Z507⟩,⟨Z1198,Z4129,Z1198,Z1198⟩,(R u100 Z1847 100),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3898,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1385,Z2025,Z2759⟩,⟨⟨Z878,Z3971,Z878,Z878⟩,Z1519,Z2259,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2908,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z925,Z3995,Z925,Z925⟩,Z1552,Z2329⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3129 u62 62),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4068 u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1698,(R u121 Z2525 121)⟩,⟨⟨Z564,Z3412,Z564,Z564⟩,⟨(R u121 Z1251 121),Z4153,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1895,(R u100 Z2676 100)⟩,⟨⟨(R u71 Z732 71),Z3921,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1421,(R Z2112 u106 106),(R u126 Z2794 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z2926 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z977 u148 148),Z4013,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1587,Z2389⟩,⟨⟨Z424,(R (R Z3234 u64 64) u191 191),Z424,Z424⟩,⟨(R u7 Z1122 7),Z4086,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1774 100),Z2568⟩,⟨⟨Z599,Z3613,Z599,Z599⟩,Z1301,(R u70 Z1944 70),(R u100 Z2692 100)⟩,⟨⟨(R u1 Z798 1),Z3940,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1465,(R Z2194 u171 171),Z2820⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3002 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z999,Z4031,Z999,Z999⟩,Z1621,Z2425⟩,⟨⟨Z474,Z3295,Z474,Z474⟩,⟨Z1158,(R Z4116 u106 106),Z1158,Z1158⟩,(R u100 Z1832 100),Z2604⟩,⟨⟨Z633,Z3757,Z633,Z633⟩,(R Z1346 u155 155),(R u71 Z1991 71),Z2739⟩,⟨⟨Z850,Z3959,Z850,Z850⟩,Z1493,Z2224,Z2845⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3095,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1039,Z4049,Z1039,Z1039⟩,(R u1 Z1644 1),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z525 u91 91),Z3352,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1207,Z4134,Z1207,Z1207⟩,(R u100 Z1851 100),(R Z2645 u123 123)⟩,⟨⟨Z682,Z3903,Z682,Z682⟩,Z1389,(R u100 Z2049 100),(R Z2777 u62 62)⟩,⟨⟨Z886,Z3977,Z886,Z886⟩,(R u126 Z1525 126),Z2280,(R (R Z2881 u64 64) u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2886,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z896,Z3982,Z896,Z896⟩,Z1536,Z2309⟩,⟨⟨(R u71 Z312 71),(R (R Z3100 u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1051 u69 69),(R Z4055 u112 112),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),(R u57 Z2496 57)⟩,⟨⟨Z538,Z3373,Z538,Z538⟩,⟨Z1215,(R Z4140 u112 112),Z1215,Z1215⟩,(R Z1874 u5 5),Z2651⟩,⟨⟨(R u7 Z704 7),Z3908,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1394,(R u57 Z2072 57),Z2782⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2915 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z948 u91 91),(R Z4000 u112 112),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1564,Z2342⟩,⟨⟨(R u65 Z396 65),(R u126 (R (R Z3205 u122 122) u125 125) 126),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),(R Z4073 u91 91),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1722 100),Z2537⟩,⟨⟨Z569,Z3441,Z569,Z569⟩,⟨Z1269,Z4159,Z1269,Z1269⟩,Z1905,(R u100 Z2681 100)⟩,⟨⟨Z758,Z3926,Z758,Z758⟩,Z1428,(R Z2139 u170 170),Z2807⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u121 Z2943 121),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z982,Z4018,Z982,Z982⟩,(R Z1608 u160 160),Z2396⟩,⟨⟨Z437,Z3246,Z437,Z437⟩,⟨(R u7 Z1130 7),Z4093,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1783,Z2577⟩,⟨⟨Z612,Z3644,Z612,Z612⟩,Z1312,(R u70 Z1951 70),(R Z2721 u181 181)⟩,⟨⟨(R u65 Z826 65),Z3946,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1477 u125 125),Z2201,Z2833⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z3013 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1004,(R Z4037 u106 106),Z1004,Z1004⟩,Z1628,(R Z2432 u112 112)⟩,⟨⟨Z486,(R u126 Z3305 126),Z486,Z486⟩,⟨Z1178,(R Z4122 u106 106),Z1178,Z1178⟩,(R u100 Z1837 100),Z2623⟩,⟨⟨(R u6 Z653 6),Z3823,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1378,(R u71 Z2000 71),(R Z2750 u125 125)⟩,⟨⟨Z863,(R Z3964 u112 112),Z863,Z863⟩,(R u126 Z1511 126),Z2233,Z2853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2890,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z902,(R Z3986 u91 91),Z902,Z902⟩,Z1540,Z2317⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3104 u122 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1056 u69 69),Z4059,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),(R u57 Z2503 57)⟩,⟨⟨Z554,Z3380,Z554,Z554⟩,⟨(R u57 Z1225 57),(R Z4144 u112 112),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1881,Z2658⟩,⟨⟨(R u71 Z720 71),Z3912,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1414,(R u57 Z2081 57),Z2786⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2919 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z4004,Z952,Z952⟩,Z1576,Z2382⟩,⟨⟨(R u65 Z405 65),(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),(R Z4079 u106 106),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,Z2560⟩,⟨⟨Z577,Z3491,Z577,Z577⟩,⟨(R Z1292 u154 154),Z4166,(R Z1292 u154 154),(R Z1292 u154 154)⟩,(R u6 Z1920 6),(R u100 Z2685 100)⟩,⟨⟨Z777,Z3930,Z777,Z777⟩,(R Z1454 u157 157),(R Z2143 u170 170),Z2812⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2949 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z988,Z4023,Z988,Z988⟩,(R (R Z1613 u64 64) u160 160),Z2404⟩,⟨⟨Z450,(R (R Z3259 u123 123) u125 125),Z450,Z450⟩,⟨(R u71 Z1146 71),Z4097,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1798,Z2586⟩,⟨⟨Z619,Z3663,Z619,Z619⟩,(R Z1320 u122 122),(R u7 Z1967 7),Z2727⟩,⟨⟨(R u65 Z834 65),(R Z3950 u91 91),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1481,Z2214,Z2837⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3072,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1022,Z4041,Z1022,Z1022⟩,Z1634,Z2439⟩,⟨⟨Z496,Z3318,Z496,Z496⟩,⟨Z1193,Z4126,Z1193,Z1193⟩,(R u100 Z1842 100),Z2632⟩,⟨⟨(R u70 Z668 70),Z3867,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1382,Z2005,Z2754⟩,⟨⟨Z873,Z3968,Z873,Z873⟩,(R u126 Z1516 126),Z2242,Z2857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2903,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,Z3990,Z913,Z913⟩,Z1547,(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3122 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1067 6),(R Z4064 u91 91),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1685 65),(R u121 Z2519 121)⟩,⟨⟨Z560,Z3386,Z560,Z560⟩,⟨(R u57 Z1232 57),Z4149,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1889,(R Z2671 u36 36)⟩,⟨⟨(R u71 Z727 71),(R Z3918 u106 106),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1418,(R u121 Z2106 121),Z2791⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2923 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z973 u148 148),Z4008,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1584,Z2386⟩,⟨⟨(R u65 Z412 65),Z3231,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1116 7),Z4083,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1768 u36 36),(R Z2565 u178 178)⟩,⟨⟨Z586,Z3524,Z586,Z586⟩,Z1296,(R u70 Z1938 70),(R u100 Z2689 100)⟩,⟨⟨(R Z791 u112 112),Z3934,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1459,Z2188,Z2817⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u57 Z2956 57),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z994,Z4027,Z994,Z994⟩,Z1617,Z2421⟩,⟨⟨(R Z471 u106 106),(R u126 Z3291 126),(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R u71 Z1153 71),(R Z4113 u106 106),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1829 100),(R Z2592 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3696,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1343 u155 155),(R u7 Z1977 7),Z2733⟩,⟨⟨Z845,Z3954,Z845,Z845⟩,Z1486,(R Z2221 u123 123),Z2841⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3076 u188 188),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z4045,Z1034,Z1034⟩,Z1638,(R Z2457 u176 176)⟩,⟨⟨Z513,Z3327,Z513,Z513⟩,⟨Z1200,Z4131,Z1200,Z1200⟩,(R u100 Z1848 100),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3900,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1386,(R Z2034 u36 36),Z2760⟩,⟨⟨Z880,Z3972,Z880,Z880⟩,(R u126 Z1520 126),(R u100 Z2269 100),Z2865⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3996,Z928,Z928⟩,Z1553,Z2330⟩,⟨⟨Z368,(R u126 Z3198 126),Z368,Z368⟩,⟨(R u70 Z1086 70),(R (R Z4069 u91 91) u112 112),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1701,(R u121 Z2528 121)⟩,⟨⟨Z565,Z3422,Z565,Z565⟩,⟨(R u121 Z1252 121),Z4154,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1900 u69 69),Z2677⟩,⟨⟨Z735,Z3922,Z735,Z735⟩,(R Z1422 u91 91),Z2121,(R u126 Z2796 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z2927 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,Z4014,Z978,Z978⟩,Z1590,Z2390⟩,⟨⟨Z425,(R (R Z3235 u64 64) u191 191),Z425,Z425⟩,⟨(R u7 Z1124 7),Z4087,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1775 100),Z2570⟩,⟨⟨(R Z602 u5 5),Z3632,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1303,(R u70 Z1946 70),(R u100 Z2693 100)⟩,⟨⟨(R u1 Z804 1),Z3942,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1466,(R Z2195 u171 171),Z2821⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3003 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1000,Z4032,Z1000,Z1000⟩,Z1622,Z2427⟩,⟨⟨Z477,Z3297,Z477,Z477⟩,⟨Z1163,(R Z4117 u106 106),Z1163,Z1163⟩,(R u100 Z1833 100),(R Z2615 u179 179)⟩,⟨⟨(R u6 Z644 6),Z3794,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1347 u155 155),(R u71 Z1993 71),Z2742⟩,⟨⟨Z854,Z3960,Z854,Z854⟩,(R Z1505 u62 62),Z2226,Z2846⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3096,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z4050,Z1041,Z1041⟩,(R u1 Z1647 1),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z526 u91 91),Z3353,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1210,Z4135,Z1210,Z1210⟩,Z1852,(R Z2646 u123 123)⟩,⟨⟨Z686,Z3904,Z686,Z686⟩,Z1390,(R Z2061 u112 112),(R Z2778 u62 62)⟩,⟨⟨Z889,Z3978,Z889,Z889⟩,(R u126 Z1526 126),Z2303,(R Z2882 u184 184)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2887,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,Z3983,Z897,Z897⟩,Z1537,Z2311⟩,⟨⟨(R u71 Z313 71),(R (R Z3101 u122 122) u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1053 u69 69),Z4056,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),(R u57 Z2497 57)⟩,⟨⟨(R Z550 u140 140),Z3375,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1216,(R Z4141 u112 112),Z1216,Z1216⟩,(R Z1876 u5 5),Z2652⟩,⟨⟨(R u7 Z706 7),(R Z3909 u91 91),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1395,(R u57 Z2074 57),Z2783⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2916 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z949 u91 91),Z4001,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1569,(R u126 Z2363 126)⟩,⟨⟨(R u65 Z399 65),(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),(R Z4074 u91 91),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,Z2541⟩,⟨⟨Z574,Z3469,Z574,Z574⟩,⟨Z1275,Z4161,Z1275,Z1275⟩,(R u6 Z1912 6),Z2682⟩,⟨⟨Z760,Z3927,Z760,Z760⟩,(R Z1449 u157 157),(R Z2140 u170 170),Z2808⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u121 Z2944 121),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z983,Z4019,Z983,Z983⟩,(R (R Z1609 u64 64) u160 160),Z2398⟩,⟨⟨Z440,Z3247,Z440,Z440⟩,⟨(R u71 Z1139 71),(R Z4094 u112 112),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2579⟩,⟨⟨Z613,Z3645,Z613,Z613⟩,(R Z1317 u122 122),Z1952,(R Z2722 u181 181)⟩,⟨⟨(R u65 Z828 65),Z3947,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1478 u125 125),Z2203,Z2834⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3014 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1011,Z4038,Z1011,Z1011⟩,Z1629,(R Z2433 u112 112)⟩,⟨⟨Z490,Z3308,Z490,Z490⟩,⟨Z1181,Z4123,Z1181,Z1181⟩,(R u100 Z1838 100),Z2624⟩,⟨⟨(R u70 Z661 70),Z3825,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1379,(R u71 Z2002 71),(R Z2751 u125 125)⟩,⟨⟨Z866,Z3965,Z866,Z866⟩,Z1512,Z2235,Z2854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2893,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z903,Z3987,Z903,Z903⟩,Z1541,Z2320⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z3116 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,Z4060,Z1057,Z1057⟩,(R u65 Z1681 65),(R u57 Z2505 57)⟩,⟨⟨Z555,Z3382,Z555,Z555⟩,⟨(R u57 Z1226 57),(R Z4146 u112 112),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1883,Z2660⟩,⟨⟨(R u71 Z721 71),Z3913,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R u57 Z2083 57),(R u126 Z2787 126)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2920 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z954,Z4005,Z954,Z954⟩,(R Z1581 u91 91),Z2383⟩,⟨⟨(R u65 Z408 65),(R u126 (R Z3210 u122 122) 126),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1103 70),Z4080,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1758,(R Z2562 u178 178)⟩,⟨⟨Z578,Z3500,Z578,Z578⟩,(R Z1293 u154 154),(R u6 Z1924 6),Z2686⟩,⟨⟨(R Z787 u112 112),Z3931,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1455,Z2170,Z2813⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2950 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z990,(R Z4024 u112 112),Z990,Z990⟩,Z1614,Z2406⟩,⟨⟨Z453,(R (R Z3260 u123 123) u125 125),Z453,Z453⟩,⟨(R u71 Z1148 71),Z4098,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1826 100),(R Z2588 u122 122)⟩,⟨⟨Z622,Z3668,Z622,Z622⟩,(R Z1321 u122 122),(R u7 Z1968 7),Z2729⟩,⟨⟨(R u65 Z835 65),Z3951,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1482,(R Z2217 u123 123),Z2838⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3073 u64 64) u188 188),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1025 u5 5),Z4042,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,Z2444⟩,⟨⟨Z501,Z3319,Z501,Z501⟩,⟨Z1194,Z4127,Z1194,Z1194⟩,(R u100 Z1843 100),Z2636⟩,⟨⟨(R u70 Z670 70),Z3868,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1383,Z2011,Z2756⟩,⟨⟨Z875,Z3969,Z875,Z875⟩,(R u126 Z1517 126),(R u100 Z2257 100),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2906,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,(R Z3993 u106 106),Z916,Z916⟩,Z1549,(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3123 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1069 6),(R (R Z4066 u91 91) u106 106),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1687,(R u121 Z2522 121)⟩,⟨⟨Z561,Z3388,Z561,Z561⟩,⟨(R u57 Z1235 57),Z4150,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1890,Z2674⟩,⟨⟨(R u71 Z729 71),Z3919,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1419,(R u121 Z2107 121),Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2924 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z974 u148 148),Z4009,(R Z974 u148 148),(R Z974 u148 148)⟩,(R Z1585 u91 91),Z2387⟩,⟨⟨Z417,(R (R Z3232 u64 64) u191 191),Z417,Z417⟩,⟨(R u7 Z1118 7),Z4084,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1769 u36 36),(R Z2566 u178 178)⟩,⟨⟨Z590,Z3603,Z590,Z590⟩,Z1297,(R u70 Z1940 70),(R u100 Z2690 100)⟩,⟨⟨Z792,Z3937,Z792,Z792⟩,Z1460,(R Z2191 u171 171),Z2818⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3000 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z997,Z4028,Z997,Z997⟩,Z1618,Z2422⟩,⟨⟨(R Z472 u106 106),(R u126 Z3292 126),(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R u71 Z1155 71),(R Z4114 u106 106),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1830 100),(R Z2593 u122 122)⟩,⟨⟨(R Z630 u69 69),Z3750,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1344 u155 155),(R u7 Z1978 7),Z2736⟩,⟨⟨Z847,(R Z3957 u106 106),Z847,Z847⟩,Z1487,(R Z2222 u123 123),Z2843⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3077 u64 64) u188 188),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z4047,Z1035,Z1035⟩,Z1639,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z521 u91 91),Z3328,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1202,(R Z4132 u112 112),Z1202,Z1202⟩,(R u100 Z1849 100),Z2643⟩,⟨⟨(R u70 Z677 70),Z3901,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1387,(R u100 Z2038 100),Z2765⟩,⟨⟨Z882,Z3973,Z882,Z882⟩,(R u126 Z1522 126),(R (R Z2272 u106 106) u112 112),Z2875⟩⟩⟩,⟨⟨⟨⟨Z35,Z2910,Z35,Z35⟩,⟨Z931,Z3997,Z931,Z931⟩,Z1560,Z2333⟩,⟨⟨(R u1 Z370 1),(R u126 Z3199 126),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1089 70),(R Z4070 u91 91),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1710,(R u121 Z2529 121)⟩,⟨⟨Z566,Z3424,Z566,Z566⟩,⟨(R u121 Z1260 121),Z4155,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1901 u69 69),Z2678⟩,⟨⟨Z739,(R Z3923 u112 112),Z739,Z739⟩,(R Z1423 u91 91),Z2132,(R u126 Z2797 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2928 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z4015,Z979,Z979⟩,Z1593,Z2392⟩,⟨⟨Z428,(R (R Z3236 u64 64) u191 191),Z428,Z428⟩,⟨(R u7 Z1126 7),Z4089,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1777 100),Z2571⟩,⟨⟨(R Z604 u5 5),Z3633,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1306,(R u70 Z1947 70),Z2695⟩,⟨⟨(R Z814 u145 145),Z3943,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1468,(R Z2196 u171 171),Z2823⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3010 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1001,(R Z4033 u91 91),Z1001,Z1001⟩,Z1623,(R Z2429 u112 112)⟩,⟨⟨Z478,Z3299,Z478,Z478⟩,⟨Z1172,(R Z4118 u106 106),Z1172,Z1172⟩,(R u100 Z1834 100),(R Z2616 u179 179)⟩,⟨⟨(R u6 Z647 6),Z3810,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1375,(R u71 Z1994 71),Z2745⟩,⟨⟨Z856,Z3961,Z856,Z856⟩,Z1508,Z2227,Z2847⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3097,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1043,(R Z4052 u106 106),Z1043,Z1043⟩,(R u1 Z1650 1),Z2488⟩,⟨⟨Z527,Z3357,Z527,Z527⟩,⟨Z1212,Z4136,Z1212,Z1212⟩,Z1860,Z2647⟩,⟨⟨(R u7 Z691 7),Z3905,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1391,Z2064,(R Z2779 u62 62)⟩,⟨⟨Z892,Z3979,Z892,Z892⟩,Z1528,Z2304,(R (R Z2883 u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176658 ok2176658)
