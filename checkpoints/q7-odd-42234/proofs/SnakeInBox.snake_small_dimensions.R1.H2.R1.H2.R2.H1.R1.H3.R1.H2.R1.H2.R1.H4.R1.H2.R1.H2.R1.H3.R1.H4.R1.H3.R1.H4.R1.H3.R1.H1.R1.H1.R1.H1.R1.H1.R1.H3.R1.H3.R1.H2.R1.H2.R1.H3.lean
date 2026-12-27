import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s2466246 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1153061708849987774) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 11274616849) (lf 99517413499043) (lf 99517413499043)) (lf 4228341807) (lf 14967070927)) (node (node (lf 647175) (lf 3375401) (lf 647175) (lf 647175)) (node (lf 4094009387) (lf 138550948364346) (lf 4094009387) (lf 4094009387)) (lf 13490512067) (lf 7449894951)) (node (node (lf 1677910035) (lf 3227993) (lf 1677910035) (lf 1677910035)) (lf 417827) (lf 8707854109071898132676) (lf 110016824868412175078228012)) (node (node (lf 8117414157133615939732) (lf 1089543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136351858458776) (lf 16510599318) (lf 132507057856721))) (node (node (node (lf 1089541) (lf 3195139) (lf 1089541) (lf 1089541)) (node (lf 3154436131) (lf 16107044881) (lf 3154436131) (lf 3154436131)) (lf 4094042145) (lf 14967087265)) (node (node (lf 139273) (lf 3391797) (lf 139273) (lf 139273)) (node (lf 15906218149) (lf 139652204838996) (lf 15906218149) (lf 15906218149)) (lf 114912455598217) (lf 132506789159081)) (node (node (lf 101715094462613) (lf 3539301) (lf 101715094462613) (lf 101715094462613)) (lf 11363464594523139899412) (lf 14966972619) (lf 139104127590573)) (node (node (lf 12819095707) (lf 14227767301) (lf 12819095707) (lf 12819095707)) (lf 105015911276715) (lf 52232909905995) (lf 2023603))) (node (node (node (lf 1368199) (lf 3244301) (lf 1368199) (lf 1368199)) (node (lf 101716705222821) (lf 131951596797976) (lf 101716705222821) (lf 101716705222821)) (lf 15235342531) (lf 876643)) (node (node (lf 5570256915) (lf 3408193) (lf 5570256915) (lf 5570256915)) (node (lf 12819243183) (lf 136355548954736) (lf 12819243183) (lf 12819243183)) (lf 120410416455883) (lf 131407546245347)) (node (node (lf 102815008792731) (lf 3441009) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973103820838) (lf 132505178579145) (lf 69826572574767)) (node (node (lf 2885984291) (lf 139271) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 1810525) (lf 2072701))) (node (node (node (lf 630829) (lf 3211543) (lf 630829) (lf 630829)) (node (lf 10994736874783114616866) (lf 109963242962996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125908377182403) (lf 1603336999258325028)) (node (node (lf 83417800140907063963435012) (lf 3424585) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7583703081) (lf 6241787981) (lf 62129722712141)) (node (node (lf 4093911069) (lf 3187075) (lf 4093911069) (lf 4093911069)) (lf 3825639465) (lf 6241820741) (lf 1144046262788374702)) (node (node (lf 15235113123) (lf 14630469639) (lf 15235113123) (lf 15235113123)) (lf 139100905971885) (lf 139103053766861) (lf 2089087)))) (node (node (node (node (lf 548899) (lf 141304359002353) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 12482723857) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 2089183)) (node (node (lf 9961593105864873607174) (lf 3522857) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315267629) (lf 125357748158536) (lf 7315267629) (lf 7315267629)) (lf 1646665) (lf 196819964149798)) (node (node (lf 10268893331) (lf 3490139) (lf 10268893331) (lf 10268893331)) (lf 12550840499) (lf 6376005711) (lf 132507057873069)) (node (node (lf 4228128799) (lf 1089553) (lf 4228128799) (lf 4228128799)) (lf 33539064487963) (lf 8120868937) (lf 132506789224625))) (node (node (node (lf 565253) (lf 3293443) (lf 565253) (lf 565253)) (node (lf 92370185240710) (lf 16912449553) (lf 92370185240710) (lf 92370185240710)) (lf 1441184869865881632) (lf 17248788641)) (node (node (lf 1187977) (lf 3359031) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 136354072559706) (lf 3288719403) (lf 3288719403)) (lf 8560226109437932765320) (lf 1080992018976014504)) (node (node (lf 720660063086346376) (lf 3457383) (lf 720660063086346376) (lf 720660063086346376)) (lf 103916265447573) (lf 16040845519) (lf 9298240007368015970476)) (node (node (lf 14966841503) (lf 15301640197) (lf 14966841503) (lf 14966841503)) (lf 855787295844221098) (lf 12765570287955625000986) (lf 2040055))) (node (node (node (lf 79790579942186610048679940) (lf 3162383) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447385737) (lf 98967321215016) (lf 128104447385737) (lf 128104447385737)) (lf 55530236715075) (lf 7181459491)) (node (node (lf 10403111059) (lf 3547567) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 139654620758136) (lf 16040452267) (lf 16040452267)) (lf 120410416439491) (lf 131407411962059)) (node (node (lf 120409073885339) (lf 3391859) (lf 120409073885339) (lf 120409073885339)) (lf 1396149972701069334) (lf 6107603027) (lf 69826438324303)) (node (node (lf 3422871587) (lf 10200743943) (lf 3422871587) (lf 3422871587)) (lf 4094074909) (lf 68725718605901) (lf 208915598639164))) (node (node (node (lf 1679505) (lf 3195163) (lf 1679505) (lf 1679505)) (node (lf 129204227498147) (lf 128654940913716) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 128108474425541)) (node (node (lf 117108257235091) (lf 3293515) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 7315628109) (lf 59930565189677)) (node (node (lf 6241624093) (lf 3416479) (lf 6241624093) (lf 6241624093)) (lf 66524279119913) (lf 121510330671253) (lf 1974385)) (node (node (lf 55528088969251) (lf 15704342535) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913244) (lf 14832803997) (lf 210015244501054)))) (node (node (node (node (lf 1597573) (lf 17249067249) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 14227767313) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866527) (lf 14967070927)) (node (node (lf 1302663) (lf 3260715) (lf 1302663) (lf 1302663)) (node (lf 11879686315) (lf 138551887888456) (lf 11879686315) (lf 11879686315)) (lf 5436416069) (lf 136905372803301)) (node (node (lf 1253401) (lf 3277151) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 6375989319) (lf 139104127639757)) (node (node (lf 6375596059) (lf 11274616837) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 189121637711896) (lf 9445818464107209818288))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 26940786663461) (lf 92369177608216) (lf 26940786663461) (lf 26940786663461)) (lf 5570601027) (lf 1153043565163184288)) (node (node (lf 1204243) (lf 3522871) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 131956697071716) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 61030211084363)) (node (node (lf 1269787) (lf 3441003) (lf 1269787) (lf 1269787)) (lf 846777897163571348) (lf 62127843434569) (lf 7584211051)) (node (node (lf 2214830105) (lf 16107044869) (lf 2214830105) (lf 2214830105)) (lf 855786745484361882) (lf 122610379350171) (lf 141303956300009))) (node (node (node (lf 7379382255801213173892) (lf 3293455) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 119858042454056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 15772442819)) (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 981897982156300482) (lf 1071986469458690250)) (node (node (lf 120409073868947) (lf 3539315) (lf 120409073868947) (lf 120409073868947)) (lf 3825639449) (lf 6107586579) (lf 140203907735787)) (node (node (lf 11208532131) (lf 12080021511) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 12839352759550854397980) (lf 141304224653533))) (node (node (node (lf 1417373) (lf 3178785) (lf 1417373) (lf 1417373)) (node (lf 129205167055019) (lf 139650057355316) (lf 129205167055019) (lf 129205167055019)) (lf 8412670172895966150788) (lf 130307766132933)) (node (node (lf 99516339658901) (lf 3211601) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026295952) (lf 14832738507) (lf 62129722662989)) (node (node (lf 12684861595) (lf 3359103) (lf 12684861595) (lf 12684861595)) (lf 8120639513) (lf 14295793812) (lf 1657386792662171696)) (node (node (lf 55528894308389) (lf 16643981319) (lf 55528894308389) (lf 55528894308389)) (lf 516155) (lf 139103053717661) (lf 141304358953199)))) (node (node (node (node (lf 1335443) (lf 17249018097) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 15301640209) (lf 2751782947) (lf 2751782947)) (lf 139650795946142) (lf 140202699612319)) (node (node (lf 1695903) (lf 3244337) (lf 1695903) (lf 1695903)) (node (lf 11879686309) (lf 128657088397396) (lf 11879686309) (lf 11879686309)) (lf 128106595147973) (lf 136904835899561)) (node (node (lf 18143619751945) (lf 3375461) (lf 18143619751945) (lf 18143619751945)) (lf 29140480991253) (lf 14027448519) (lf 132507057823917)) (node (node (lf 10805829783) (lf 12482723845) (lf 10805829783) (lf 10805829783)) (lf 105016045559963) (lf 52233044189259) (lf 811059))) (node (node (node (lf 319495) (lf 3211529) (lf 319495) (lf 319495)) (node (lf 10920724719606218129416) (lf 116558433779736) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13356277955) (lf 827491)) (node (node (lf 5570207763) (lf 3522875) (lf 5570207763) (lf 5570207763)) (node (lf 7449468967) (lf 131957099724906) (lf 7449468967) (lf 7449468967)) (lf 58829979607107) (lf 61030076801067)) (node (node (lf 50031738740763) (lf 3342701) (lf 50031738740763) (lf 50031738740763)) (lf 4228325415) (lf 132505178595533) (lf 8523751535)) (node (node (lf 10805813401) (lf 16912449541) (lf 10805813401) (lf 10805813401)) (lf 4094124061) (lf 122060556427418) (lf 1153058410315186360))) (node (node (node (lf 630801) (lf 3195157) (lf 630801) (lf 630801)) (node (lf 58827831877675) (lf 136350717116456) (lf 58827831877675) (lf 58827831877675)) (lf 117111478853827) (lf 59930162520101)) (node (node (lf 29139004497941) (lf 3211591) (lf 29139004497941) (lf 29139004497941)) (lf 7583703087) (lf 5167996997) (lf 1071985919098699946)) (node (node (lf 2214830107) (lf 3424633) (lf 2214830107) (lf 2214830107)) (lf 991289) (lf 5704933397) (lf 140203907735727)) (node (node (lf 11476983971) (lf 13422362631) (lf 11476983971) (lf 11476983971)) (lf 103916399665309) (lf 14832853149) (lf 140754468831420))) (node (node (node (lf 253969) (lf 3195173) (lf 253969) (lf 253969)) (node (lf 1053944579064422562) (lf 125356808634426) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5302198343) (lf 1062977070778040484)) (node (node (lf 6641530511650192507012) (lf 3375445) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959857203) (lf 15906513101) (lf 68726792429645)) (node (node (lf 14832378013) (lf 3473791) (lf 14832378013) (lf 14832378013)) (lf 136901614280857) (lf 16577716375) (lf 141303419363561)) (node (node (lf 88255274414894044026257412) (lf 17046683655) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 516127) (lf 69825364451359) (lf 140204310388927))))) (node (node (node (node (node (lf 286727) (lf 1153061708313116862) (lf 286727) (lf 286727)) (node (lf 125905692565667) (lf 11275477032) (lf 125905692565667) (lf 125905692565667)) (lf 4228341791) (lf 17114587355)) (node (node (lf 385055) (lf 3408169) (lf 385055) (lf 385055)) (node (lf 7315234859) (lf 139650460008506) (lf 7315234859) (lf 7315234859)) (lf 13893181639) (lf 6644359207)) (node (node (lf 2080579607) (lf 3359067) (lf 2080579607) (lf 2080579607)) (lf 417811) (lf 1695823) (lf 132507057873125)) (node (node (lf 1302559) (lf 1106053) (lf 1302559) (lf 1302559)) (lf 136351858360472) (lf 16510402710) (lf 141303419347153))) (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 319523) (lf 16107315312) (lf 319523) (lf 319523)) (lf 1441185969646010416) (lf 17248805073)) (node (node (lf 270353) (lf 3424565) (lf 270353) (lf 270353)) (node (lf 15906349229) (lf 125358956118106) (lf 15906349229) (lf 15906349229)) (lf 128106595131529) (lf 136904835670185)) (node (node (lf 101715631349911) (lf 3359079) (lf 101715631349911) (lf 101715631349911)) (lf 11363464596172608667668) (lf 16040714443) (lf 9298240007368016167116)) (node (node (lf 14966579355) (lf 14228168788) (lf 14966579355) (lf 14966579355)) (lf 105015911276699) (lf 52232909905947) (lf 1859763))) (node (node (node (lf 1630343) (lf 3260685) (lf 1630343) (lf 1630343)) (node (lf 97318121808009) (lf 136349643374616) (lf 97318121808009) (lf 97318121808009)) (lf 15235375299) (lf 811075)) (node (node (lf 82814444134824463330082835) (lf 3440961) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040468655) (lf 138554572243056) (lf 16040468655) (lf 16040468655)) (lf 120410282221763) (lf 131407546245323)) (node (node (lf 120407194837147) (lf 3457393) (lf 120407194837147) (lf 120407194837147)) (lf 1396149973103820822) (lf 16174948557) (lf 8523735147)) (node (node (lf 3422855203) (lf 1187847) (lf 3422855203) (lf 3422855203)) (lf 68723570860077) (lf 51133398294605) (lf 68726792364093))) (node (node (node (lf 9887797121271134814212) (lf 3227927) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 102816082665643) (lf 116560312827956) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 13134568224772871192612)) (node (node (lf 83418980732527781374738436) (lf 3162443) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 91882494582086001678942224) (lf 7315529805) (lf 62129722712109)) (node (node (lf 6241394717) (lf 3219847) (lf 6241394717) (lf 6241394717)) (lf 3825639449) (lf 6241820693) (lf 1080995317913600174)) (node (node (lf 8338730055520019054755) (lf 14630838362) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971869) (lf 139103053766813) (lf 69826438225983)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249067261) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 12483436602) (lf 125906229469349) (lf 125906229469349)) (lf 8523341871) (lf 1826975)) (node (node (lf 1302673) (lf 3162411) (lf 1302673) (lf 1302673)) (node (lf 4094009381) (lf 128656283091016) (lf 4094009381) (lf 4094009381)) (lf 44535120453701) (lf 196819158614054)) (node (node (lf 10671562903) (lf 3277149) (lf 10671562903) (lf 10671562903)) (lf 12148170915) (lf 7449747535) (lf 139104127639781)) (node (node (lf 6375612447) (lf 1187973) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051498) (lf 5704851481) (lf 9445818464107210014928))) (node (node (node (lf 1122437) (lf 3326211) (lf 1122437) (lf 1122437)) (node (lf 95668787273862) (lf 16912621692) (lf 95668787273862) (lf 95668787273862)) (lf 1597507) (lf 140752388325584)) (node (node (lf 1319057) (lf 3408183) (lf 1319057) (lf 1319057)) (node (lf 3288719399) (lf 138553095848026) (lf 3288719399) (lf 3288719399)) (lf 1044945627757707400) (lf 1117020815994978472)) (node (node (lf 828746454143238280) (lf 3539303) (lf 828746454143238280) (lf 828746454143238280)) (lf 101716973625493) (lf 8781650092566125297862) (lf 9298226494919463764140)) (node (node (lf 1318945) (lf 15301910628) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 12765561280206010400794) (lf 2089207))) (node (node (node (lf 79791760533807327459983364) (lf 3211535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521225897) (lf 102265856147496) (lf 128105521225897) (lf 128105521225897)) (lf 55531042021443) (lf 15772459235)) (node (node (lf 12013723795) (lf 3391811) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 139654889193596) (lf 12819226791) (lf 12819226791)) (lf 129206509461699) (lf 131407411962027)) (node (node (lf 102815008776339) (lf 3424627) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 5704933443) (lf 69826438324271)) (node (node (lf 6644097059) (lf 10201653272) (lf 6644097059) (lf 6644097059)) (lf 8389107765) (lf 68725718605853) (lf 1711436585126035516))) (node (node (node (lf 1286277) (lf 3244315) (lf 1286277) (lf 1286277)) (node (lf 129205167038635) (lf 131953475846196) (lf 129205167038635) (lf 129205167038635)) (lf 7822338331541218279556) (lf 128108474425509)) (node (node (lf 99516339626131) (lf 3342667) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833321) (lf 100344827939109294114947140) (lf 68726792478797)) (node (node (lf 85837127663781805736280084) (lf 3441021) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279119897) (lf 14765695172) (lf 62129856946257)) (node (node (lf 55528894275619) (lf 15704580202) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429847708) (lf 16980353229) (lf 1720444884026638398)))) (node (node (node (node (lf 1204359) (lf 141304224751857) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 14228267092) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105015844126878) (lf 17114587355)) (node (node (lf 1433735) (lf 3309867) (lf 1433735) (lf 1433735)) (node (lf 11611234469) (lf 139651399532616) (lf 11611234469) (lf 11611234469)) (lf 44535120437257) (lf 132506789388489)) (node (node (lf 18143619768341) (lf 3318163) (lf 18143619768341) (lf 18143619768341)) (lf 837768498751226002) (lf 7449731143) (lf 139104127639725)) (node (node (lf 6375596055) (lf 11275378728) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 189124053631000) (lf 9445818464106941382832))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218145828) (lf 98966247473176) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5033746499) (lf 140752388227232)) (node (node (lf 1543675923) (lf 3359035) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 136354743648356) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 61030211084331)) (node (node (lf 32437673631771) (lf 3457387) (lf 32437673631771) (lf 32437673631771)) (lf 828761849185206420) (lf 62127843418185) (lf 69826572574827)) (node (node (lf 10625473221738958618640) (lf 16107217008) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1548349) (lf 121510733373595) (lf 136905775456441))) (node (node (node (lf 7379454313395251101828) (lf 3326223) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123400) (lf 125355600674856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 15772442787)) (node (node (lf 29138736029715) (lf 3227973) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 1053955576194228418) (lf 1071986469458690218)) (node (node (lf 837756402579759250) (lf 3252619) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639541) (lf 12470404363979179180050) (lf 132507192090831)) (node (node (lf 11476967587) (lf 12080701492) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 14832853205) (lf 141304224653501))) (node (node (node (lf 1679517) (lf 3211553) (lf 1679517) (lf 1679517)) (node (lf 129205167022243) (lf 109963645616186) (lf 129205167022243) (lf 129205167022243)) (lf 8412670172896167501956) (lf 130307766132901)) (node (node (lf 117108525703317) (lf 3244369) (lf 117108525703317) (lf 117108525703317)) (lf 1080961228892078224) (lf 15906480331) (lf 62129722662957)) (node (node (lf 14832345243) (lf 3383707) (lf 14832345243) (lf 14832345243)) (lf 66524279021593) (lf 120960574849172) (lf 1657386792661942320)) (node (node (lf 55528894341157) (lf 16644104312) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 9298154428528259072156) (lf 141304358953151)))) (node (node (node (node (lf 1597587) (lf 1157564759124410608) (lf 1597587) (lf 1597587)) (node (lf 2751782947) (lf 15302008932) (lf 2751782947) (lf 2751782947)) (lf 1144019321196232862) (lf 17114587343)) (node (node (lf 1695919) (lf 3260721) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 131955623329876) (lf 12685025453) (lf 12685025453)) (lf 110514274869385) (lf 128108474212521)) (node (node (lf 2214797333) (lf 3391845) (lf 2214797333) (lf 2214797333)) (lf 11363464596172608782372) (lf 14966989007) (lf 139104396091597)) (node (node (lf 12819112095) (lf 12483338298) (lf 12819112095) (lf 12819112095)) (lf 103916399648939) (lf 52233044189211) (lf 679987))) (node (node (node (lf 581639) (lf 3227913) (lf 581639) (lf 581639)) (node (lf 128104447402149) (lf 119856968712216) (lf 128104447402149) (lf 128104447402149)) (lf 13624713411) (lf 7181475939)) (node (node (lf 1812127763) (lf 3277117) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 136355146301546) (lf 7449600047) (lf 7449600047)) (lf 12175256455500821782594) (lf 13355938164705535475786)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (lf 4228276263) (lf 14027448521) (lf 7584211023)) (node (node (lf 725166411895472272) (lf 16912523388) (lf 725166411895472272) (lf 725166411895472272)) (lf 8389107771) (lf 999920078253801626) (lf 140754200477880))) (node (node (node (lf 368645) (lf 3227925) (lf 368645) (lf 368645)) (node (lf 58827831894059) (lf 138549740404776) (lf 58827831894059) (lf 58827831894059)) (lf 125907571876035) (lf 59930162274341)) (node (node (lf 46731190542357) (lf 3227975) (lf 46731190542357) (lf 46731190542357)) (lf 3288703017) (lf 6241755211) (lf 1941613)) (node (node (lf 1946378261) (lf 3449251) (lf 1946378261) (lf 1946378261)) (lf 3825541145) (lf 51132995625029) (lf 140203773485263)) (node (node (lf 12013854883) (lf 13422878792) (lf 12013854883) (lf 12013854883)) (lf 139100906021045) (lf 121510733455565) (lf 140754468700348))) (node (node (node (lf 385041) (lf 3227941) (lf 385041) (lf 385041)) (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 5302181955) (lf 1044961022799544484)) (node (node (lf 7822122132367603810436) (lf 3391829) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3557187619) (lf 14832738501) (lf 68726792429613)) (node (node (lf 12684861589) (lf 3506559) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 16577519767) (lf 132507192074449)) (node (node (lf 95119098552483) (lf 17046757502) (lf 95119098552483) (lf 95119098552483)) (lf 1040447) (lf 1576312102422429726) (lf 140203773386943))))) (node (node (node (node (node (lf 286739) (lf 1148553160883421374) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 12080021521) (lf 125906229436579) (lf 125906229436579)) (lf 8523341883) (lf 14967070879)) (node (node (lf 647199) (lf 3424553) (lf 647199) (lf 647199)) (node (lf 3288703013) (lf 116561655005256) (lf 3288703013) (lf 3288703013)) (lf 13893165251) (lf 7449665575)) (node (node (lf 2080563219) (lf 3391835) (lf 2080563219) (lf 2080563219)) (lf 3959840803) (lf 5436465227) (lf 139104396091627)) (node (node (lf 2214846491) (lf 139269) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 135254830006422) (lf 141303419314385))) (node (node (node (lf 172037) (lf 3227907) (lf 172037) (lf 172037)) (node (lf 385063) (lf 16643981329) (lf 385063) (lf 385063)) (lf 1441185969646010400) (lf 17248805025)) (node (node (lf 401425) (lf 3473717) (lf 401425) (lf 401425)) (node (lf 8707709976289488486564) (lf 128657491050586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044949476249747652) (lf 1117024664621449416)) (node (node (lf 88520954912905) (lf 3408231) (lf 88520954912905) (lf 88520954912905)) (lf 103915996995733) (lf 14966972615) (lf 9298240007368016167084)) (node (node (lf 12819095703) (lf 14630469637) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 50033349713947) (lf 16510632114))) (node (node (node (lf 1122313) (lf 3293453) (lf 1122313) (lf 1122313)) (node (lf 128104984289445) (lf 138548666662936) (lf 128104984289445) (lf 128104984289445)) (lf 1017924579749298371) (lf 811043)) (node (node (lf 10134659219) (lf 3473729) (lf 10134659219) (lf 10134659219)) (node (lf 11745452199) (lf 139654083887216) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 131407546245291)) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (lf 1396146674166186006) (lf 16174948553) (lf 7449960527)) (node (node (lf 6644080675) (lf 1105937) (lf 6644080675) (lf 6644080675)) (lf 68723570860061) (lf 68725718605909) (lf 208915598770268))) (node (node (node (lf 1286289) (lf 3277079) (lf 1286289) (lf 1286289)) (node (lf 129204361732267) (lf 119858847760436) (lf 129204361732267) (lf 129204361732267)) (lf 125907840344261) (lf 1603340847750348836)) (node (node (lf 86321931657363) (lf 3195211) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526761) (lf 6241755205) (lf 68726792478821)) (node (node (lf 4093878293) (lf 3375485) (lf 4093878293) (lf 4093878293)) (lf 8120639541) (lf 5704818709) (lf 1144046262788145326)) (node (node (lf 1351717) (lf 15301640199) (lf 1351717) (lf 1351717)) (lf 851282596235411612) (lf 14832804045) (lf 210015244632158)))) (node (node (node (node (lf 1204357) (lf 141304358969585) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 13422362641) (lf 125906229502117) (lf 125906229502117)) (lf 8523341855) (lf 17114587343)) (node (node (lf 1433745) (lf 3195179) (lf 1433745) (lf 1433745)) (node (lf 7315234853) (lf 131954818023496) (lf 7315234853) (lf 7315234853)) (lf 40136939708425) (lf 196819963920422)) (node (node (lf 10671546515) (lf 3342685) (lf 10671546515) (lf 10671546515)) (lf 12148170899) (lf 5302214727) (lf 130307900350669)) (node (node (lf 2080595991) (lf 10200743941) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051482) (lf 8120868889) (lf 9445818464107210014896))) (node (node (node (lf 1220741) (lf 3350935) (lf 1220741) (lf 1220741)) (node (lf 95668720124038) (lf 17046683665) (lf 95668720124038) (lf 95668720124038)) (lf 4765294659) (lf 122060556337312)) (node (node (lf 1450129) (lf 3424567) (lf 1450129) (lf 1450129)) (node (lf 4228259887) (lf 139652607492186) (lf 4228259887) (lf 4228259887)) (lf 1044949476249747592) (lf 1117024664621220008)) (node (node (lf 828750302635278472) (lf 3359083) (lf 828750302635278472) (lf 828750302635278472)) (lf 103915996881045) (lf 1712209) (lf 9298240007367613317292)) (node (node (lf 2214846493) (lf 15704342533) (lf 2214846493) (lf 2214846493)) (lf 855787295844155546) (lf 12765570287405265141786) (lf 2039929))) (node (node (node (lf 110512261243017) (lf 3244303) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 109962437656616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 46734412161093) (lf 15369789635)) (node (node (lf 12013756563) (lf 3424579) (lf 12013756563) (lf 12013756563)) (lf 16040452263) (lf 129207314800843) (lf 131407411765419)) (node (node (lf 120407194820755) (lf 3473779) (lf 120407194820755) (lf 120407194820755)) (lf 466997) (lf 5704933395) (lf 8523735119)) (node (node (lf 3422904355) (lf 11274616839) (lf 3422904355) (lf 3422904355)) (lf 8389107757) (lf 68725718556749) (lf 1711436585126035516))) (node (node (node (lf 1417349) (lf 3277083) (lf 1417349) (lf 1417349)) (node (lf 102816082649251) (lf 136351522422836) (lf 102816082649251) (lf 102816082649251)) (lf 8412634141899923931268) (lf 130307497681093)) (node (node (lf 117108525670547) (lf 3375437) (lf 117108525670547) (lf 117108525670547)) (lf 797232803100295312) (lf 14027432139) (lf 68726792478765)) (node (node (lf 10805813403) (lf 3473789) (lf 10805813403) (lf 10805813403)) (lf 3825541145) (lf 120960574849172) (lf 62129856946225)) (node (node (lf 29140078370853) (lf 16107044871) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 16980353181) (lf 1720444884026638398)))) (node (node (node (node (lf 1335431) (lf 17249050873) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 14630469649) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139650796044462) (lf 14967070879)) (node (node (lf 1695879) (lf 3178801) (lf 1695879) (lf 1695879)) (node (lf 12684992683) (lf 119860995244116) (lf 12684992683) (lf 12684992683)) (lf 12101424440460528091144) (lf 132506789388457)) (node (node (lf 2214797335) (lf 3342687) (lf 2214797335) (lf 2214797335)) (lf 1482805) (lf 7449862223) (lf 139104396091621)) (node (node (lf 6375858207) (lf 12080021509) (lf 6375858207) (lf 6375858207)) (lf 105016045559987) (lf 1794139) (lf 9445818463007429755056))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 10920724715757726105608) (lf 102264782405656) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5570617411) (lf 140752254009504)) (node (node (lf 1812111379) (lf 3391803) (lf 1812111379) (lf 1812111379)) (node (lf 7449468971) (lf 138553766936676) (lf 7449468971) (lf 7449468971)) (lf 58829174300739) (lf 59930565173291)) (node (node (lf 50029859676187) (lf 3178861) (lf 50029859676187) (lf 50029859676187)) (lf 846776247694688404) (lf 12396576851988690042896) (lf 62129856929871)) (node (node (lf 10805829789) (lf 16643981317) (lf 10805829789) (lf 10805829789)) (lf 4094124085) (lf 122610245001371) (lf 141303956185273))) (node (node (node (lf 237585) (lf 3391763) (lf 237585) (lf 237585)) (node (lf 8560118009301034107016) (lf 128654135607336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 97926090784102505085681668) (lf 1053967672365564066)) (node (node (lf 46731190509587) (lf 3342661) (lf 46731190509587) (lf 46731190509587)) (lf 3288719401) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 3375481) (lf 981871590655615122) (lf 981871590655615122)) (lf 466985) (lf 1744981) (lf 132507192090799)) (node (node (lf 12013838499) (lf 12482723847) (lf 12013838499) (lf 12013838499)) (lf 95509714816837451367415836) (lf 14832853197) (lf 141304224522429))) (node (node (node (lf 1679533) (lf 3277089) (lf 1679533) (lf 1679533)) (node (lf 837765199746654370) (lf 116560715481146) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 128108474179749)) (node (node (lf 117110136316053) (lf 3342673) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 14027432133) (lf 68727060930637)) (node (node (lf 10805813397) (lf 3408255) (lf 10805813397) (lf 10805813397)) (lf 101716973658265) (lf 120960574849172) (lf 1657386792527724592)) (node (node (lf 88253503491431971867082756) (lf 16912449543) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341883) (lf 1826911) (lf 141304358887647)))) (node (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 15704342545) (lf 3154452519) (lf 3154452519)) (lf 4228358193) (lf 17114587295)) (node (node (lf 927837191354318982) (lf 3309873) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906250925) (lf 136353669906516) (lf 15906250925) (lf 15906250925)) (lf 128107132035271) (lf 136905372803273)) (node (node (lf 3825410069) (lf 3424613) (lf 3825410069) (lf 3825410069)) (lf 11363464596172608782356) (lf 16040730831) (lf 139104396091565)) (node (node (lf 14966595743) (lf 13422362629) (lf 14966595743) (lf 14966595743)) (lf 103916399648923) (lf 51133398278219) (lf 203416228479026))) (node (node (node (lf 1122439) (lf 3178765) (lf 1122439) (lf 1122439)) (node (lf 128104984289447) (lf 125354526933016) (lf 128104984289447) (lf 128104984289447)) (lf 15235326147) (lf 6778806339)) (node (node (lf 5570224147) (lf 3350935) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 138554169589866) (lf 11879702699) (lf 11879702699)) (lf 12175328513094859710530) (lf 13355938164705535475754)) (node (node (lf 10404224882845128286226) (lf 3375473) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3422871575) (lf 16174948559) (lf 7584210991)) (node (node (lf 1335331) (lf 17046683653) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 120960977551514) (lf 136905708339384))) (node (node (node (lf 368669) (lf 3277077) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 139649252048936) (lf 58827831861283) (lf 58827831861283)) (lf 117111747289283) (lf 1603340847750594628)) (node (node (lf 46732801155093) (lf 3293511) (lf 46732801155093) (lf 46732801155093)) (lf 62125695672361) (lf 7315497035) (lf 62129722712165)) (node (node (lf 6241361947) (lf 3473785) (lf 6241361947) (lf 6241361947)) (lf 8120639529) (lf 51132995624981) (lf 140203773485231)) (node (node (lf 15235080355) (lf 14227767303) (lf 15235080355) (lf 15235080355)) (lf 139100906021037) (lf 139103053766869) (lf 139104060407996))) (node (node (node (lf 647185) (lf 3309861) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 131953878499386) (lf 3288703019) (lf 3288703019)) (lf 12027628456416746422278) (lf 1062975421309026468)) (node (node (lf 7822230220957683957892) (lf 3424597) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187603) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 14832345237) (lf 3539327) (lf 14832345237) (lf 14832345237)) (lf 101716906541208) (lf 16510599366) (lf 132507192074417)) (node (node (lf 99517145063587) (lf 10200743953) (lf 99517145063587) (lf 99517145063587)) (lf 8523341871) (lf 1576329145188204574) (lf 1153061708850118878))))) (node (node (node (node (node (lf 548883) (lf 141304359002361) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 12080783412) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 1827023)) (node (node (lf 647215) (lf 3457321) (lf 647215) (lf 647215)) (node (lf 4094042157) (lf 119860189937736) (lf 4094042157) (lf 4094042157)) (lf 927851487757353094) (lf 196819964149830)) (node (node (lf 10256524826167014998022) (lf 3440987) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3959840787) (lf 5436465223) (lf 132507057873101)) (node (node (lf 2214846487) (lf 1187845) (lf 2214846487) (lf 2214846487)) (lf 34638710399019) (lf 135254830006422) (lf 141303419314353))) (node (node (node (lf 303109) (lf 3260675) (lf 303109) (lf 303109)) (node (lf 96218610196643) (lf 16644186232) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969377509408) (lf 17248788689)) (node (node (lf 663569) (lf 3522869) (lf 663569) (lf 663569)) (node (lf 1433647) (lf 131956025983066) (lf 1433647) (lf 1433647)) (lf 936859236700815496) (lf 1117024664621449384)) (node (node (lf 101715631349909) (lf 3424615) (lf 101715631349909) (lf 101715631349909)) (lf 103916265447589) (lf 16040714439) (lf 8855504637150434525356)) (node (node (lf 14966579351) (lf 14630821978) (lf 14966579351) (lf 14966579351)) (lf 102816351084699) (lf 12765570287955625001034) (lf 17114800375))) (node (node (node (lf 40134926082057) (lf 3326221) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160357) (lf 139648178307096) (lf 128105521160357) (lf 128105521160357)) (lf 1613893) (lf 7181459523)) (node (node (lf 10403094675) (lf 3522881) (lf 10403094675) (lf 10403094675)) (node (lf 12819226795) (lf 138555109113976) (lf 12819226795) (lf 12819226795)) (lf 129207314784459) (lf 130307900137643)) (node (node (lf 120407060603027) (lf 3359091) (lf 120407060603027) (lf 120407060603027)) (lf 1396149973103722518) (lf 8855378520966094717072) (lf 7449960495)) (node (node (lf 2886000675) (lf 1187975) (lf 2886000675) (lf 2886000675)) (lf 4094074925) (lf 51133398294557) (lf 208915598770236))) (node (node (node (lf 1417361) (lf 3162395) (lf 1417361) (lf 1417361)) (node (lf 102815948431523) (lf 125356405981236) (lf 102815948431523) (lf 102815948431523)) (lf 125908377215173) (lf 130307766132963)) (node (node (lf 99516071190675) (lf 3244363) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 7315497029) (lf 59930565189709)) (node (node (lf 6241361941) (lf 3391869) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 12544200348022960848916) (lf 1144045712696787118)) (node (node (lf 29139809902627) (lf 15301927012) (lf 29139809902627) (lf 29139809902627)) (lf 1135011022429913260) (lf 16980353237) (lf 210015244632126)))) (node (node (node (node (lf 1335429) (lf 17249067257) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 13422960712) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866543) (lf 17114587295)) (node (node (lf 1695889) (lf 3244331) (lf 1695889) (lf 1695889)) (node (lf 7315365933) (lf 136352864600136) (lf 7315365933) (lf 7315365933)) (lf 5436416071) (lf 1612349146315407398)) (node (node (lf 711652314142883974) (lf 3211615) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824099) (lf 6375989323) (lf 130307900350637)) (node (node (lf 4228112411) (lf 10201636888) (lf 4228112411) (lf 4228112411)) (lf 11584834534455803985946) (lf 8120770585) (lf 8892402629997261095088))) (node (node (node (lf 1351813) (lf 3416479) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 17046839422) (lf 1384489) (lf 1384489)) (lf 5033730115) (lf 140752388325536)) (node (node (lf 1712273) (lf 3473719) (lf 1712273) (lf 1712273)) (node (lf 7449485359) (lf 128658162139236) (lf 7449485359) (lf 7449485359)) (lf 1044949476249731208) (lf 1925227)) (node (node (lf 828750302635262088) (lf 3391851) (lf 828750302635262088) (lf 828750302635262088)) (lf 846777897163571364) (lf 62127843434573) (lf 1957999)) (node (node (lf 2214846489) (lf 15704563818) (lf 2214846489) (lf 2214846489)) (lf 846779546229620890) (lf 122610379350219) (lf 25233924152))) (node (node (node (lf 6198790635083801870468) (lf 3260687) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 116559507521576) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 15369789603)) (node (node (lf 801725406134829203) (lf 3490115) (lf 801725406134829203) (lf 801725406134829203)) (lf 16040583343) (lf 129207314768067) (lf 129207851638955)) (node (node (lf 120409073901723) (lf 3506547) (lf 120409073901723) (lf 120409073901723)) (lf 3825639465) (lf 6107586627) (lf 8523735087)) (node (node (lf 6644129827) (lf 11275395112) (lf 6644129827) (lf 6644129827)) (lf 8389107741) (lf 68725718556701) (lf 1711436585126035516))) (node (node (node (lf 1679493) (lf 3522845) (lf 1679493) (lf 1679493)) (node (lf 129204361715875) (lf 138550545711156) (lf 129204361715875) (lf 129204361715875)) (lf 8412670170696942895236) (lf 125909316706469)) (node (node (lf 117110136283283) (lf 3178833) (lf 117110136283283) (lf 117110136283283)) (lf 1080961229026328720) (lf 13758980293) (lf 68727060930661)) (node (node (lf 10537361557) (lf 3539325) (lf 10537361557) (lf 10537361557)) (lf 8120639529) (lf 14765695124) (lf 1657386792662171728)) (node (node (lf 55528357437477) (lf 16107233392) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 139103053717709) (lf 1720444884026638398)))) (node (node (node (node (lf 1597575) (lf 17249050865) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 14630920282) (lf 1368103) (lf 1368103)) (lf 139650796044446) (lf 140202699612367)) (node (node (lf 1433759) (lf 3211569) (lf 1433759) (lf 1433759)) (node (lf 15906218155) (lf 125358553464916) (lf 15906218155) (lf 15906218155)) (lf 114912455614661) (lf 136904835899593)) (node (node (lf 3825410071) (lf 3514795) (lf 3825410071) (lf 3825410071)) (lf 33538661834789) (lf 14027448523) (lf 132507057823949)) (node (node (lf 10805829787) (lf 12080685108) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 52233044189267) (lf 811091))) (node (node (node (lf 188423) (lf 3383707) (lf 188423) (lf 188423)) (node (lf 10920724719606218145800) (lf 109961363914776) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97322144410151951708749891) (lf 1859683)) (node (node (lf 3422724115) (lf 3440955) (lf 3422724115) (lf 3422724115)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (lf 58829979639883) (lf 59930564976683)) (node (node (lf 50031738724379) (lf 3309933) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163456660) (lf 12396716465226540220432) (lf 62129856929839)) (node (node (lf 10805829785) (lf 16644087928) (lf 10805829785) (lf 10805829785)) (lf 4094124077) (lf 122060556427466) (lf 140754200477928))) (node (node (node (lf 368657) (lf 3178773) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 131952670539816) (lf 1400875) (lf 1400875)) (lf 97926681079912863791333380) (lf 1876069)) (node (node (lf 46732801122323) (lf 3162439) (lf 46732801122323) (lf 46732801122323)) (lf 62125695688745) (lf 5436448843) (lf 1062978719843958954)) (node (node (lf 1286173) (lf 3408249) (lf 1286173) (lf 1286173)) (lf 466969) (lf 6241820755) (lf 140203907735759)) (node (node (lf 15235063971) (lf 12483354682) (lf 15235063971) (lf 15235063971)) (lf 103916399665325) (lf 16980353243) (lf 140754468831452))) (node (node (node (lf 918828892453732484) (lf 3178789) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053937981860438178) (lf 119859250413626) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4899528771) (lf 1062977070778040516)) (node (node (lf 117110136348821) (lf 3277139) (lf 117110136348821) (lf 117110136348821)) (lf 434227) (lf 14832771277) (lf 68727060930605)) (node (node (lf 12684894365) (lf 3441023) (lf 12684894365) (lf 12684894365)) (lf 136901614280873) (lf 14966907031) (lf 132507192107241)) (node (node (lf 88255274378863047984037892) (lf 16912539772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 516143) (lf 69825364451407) (lf 141304358756543)))) (node (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 335911) (lf 15704662122) (lf 335911) (lf 335911)) (lf 4094107697) (lf 17248805085)) (node (node (lf 1187857) (lf 3375413) (lf 1187857) (lf 1187857)) (node (lf 12684992677) (lf 138552693194836) (lf 12684992677) (lf 12684992677)) (lf 128107132035269) (lf 136905372803241)) (node (node (lf 88520954929301) (lf 3457381) (lf 88520954929301) (lf 88520954929301)) (lf 11363446580124630417428) (lf 13893198023) (lf 139104127590605)) (node (node (lf 10671579287) (lf 13422862408) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 51133398278171) (lf 2023651))) (node (node (node (lf 1237127) (lf 3195149) (lf 1237127) (lf 1237127)) (node (lf 128105521160359) (lf 128653061865496) (lf 128105521160359) (lf 128105521160359)) (lf 13624729795) (lf 6778806307)) (node (node (lf 3422773267) (lf 3375425) (lf 3422773267) (lf 3422773267)) (node (lf 11879702695) (lf 139653681234026) (lf 11879702695) (lf 11879702695)) (lf 12175328519692063703115) (lf 13355938164155175485482)) (node (node (lf 10404368998033204142098) (lf 3408241) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228177943) (lf 14027432137) (lf 69826572574799)) (node (node (lf 2617548835) (lf 17046741118) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 122060489179290) (lf 140754200363192))) (node (node (node (lf 630813) (lf 3162391) (lf 630813) (lf 630813)) (node (lf 10994520702001000833058) (lf 102266661453876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907840311491) (lf 1603340847750594596)) (node (node (lf 46732801187861) (lf 3342663) (lf 46732801187861) (lf 46732801187861)) (lf 7583703085) (lf 5436448837) (lf 68727060930667)) (node (node (lf 2214830101) (lf 3539321) (lf 2214830101) (lf 2214830101)) (lf 8120639513) (lf 46734814781461) (lf 1144046262788374734)) (node (node (lf 12013887651) (lf 14228185172) (lf 12013887651) (lf 12013887651)) (lf 139100906021021) (lf 121510733455517) (lf 1153060608667254972))) (node (node (node (lf 253959) (lf 3326245) (lf 253959) (lf 253959)) (node (lf 3020251173) (lf 136351925076026) (lf 3020251173) (lf 3020251173)) (lf 113812943986883) (lf 1062977070777794724)) (node (node (lf 1237015) (lf 3178841) (lf 1237015) (lf 1237015)) (lf 483379) (lf 15906611405) (lf 110016824881924623630434348)) (node (node (lf 14832607389) (lf 1105925) (lf 14832607389) (lf 14832607389)) (lf 136351858458792) (lf 14899789974) (lf 141303419347177)) (node (node (lf 125905424130211) (lf 10201735192) (lf 125905424130211) (lf 125905424130211)) (lf 8523341855) (lf 1827035) (lf 1153061708850118846))))))
set_option maxRecDepth 524288 in
private def p2466246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x314e312812c98a3119c2ba4c4f935a1b944d44c4d853e01da625c3fb0fcd31264178c4792ae1eba622c3790f7530e63d48c3786961eea5cfc8330f89247e1a587bc90672e044b24117936a1ea408b433f8e722e4a08bc9b5022e0d2c3de834b06aa264434f89b1067e30da08bc9b5173e30e44ca8117131a009c0128c4505ee0c7c45088a5105e20cc441891f0f7e30544d4869918462642622c027004a0dec4c882f7063e228441788831845310e4b587c4987f25a44414b9f936a30fc3d48b9f0f7931064b98918987f045c4c68c39132a009c012837b13220bdc18f88a1105e230440a8819101e26e44d889bd07960b841fd8422987b0fec3f44c23804e008c10f823497370b8411c433f8d32308c4d4833f0c721ce45cd8c1498772d3c48c4c398f52045c4c683790f7a1eec5cfcb9f186f2d1c4de4c238d3226a460a8739183f247c5e8c7e7106625e25cfc3fb004e008c5cf899117a226c41708239184622025e8c02700462f443488235183e26a25cfc699135230545e18b9e986b1e7c619c20b0d2a19e2618c64b0f4930be105869517ff192c381867890a714245ff482d811220b44294c2d87820e32615c7a30da530a60a885be984f30544d44c258f521eea611c83712e22e7a610c439090d307e6038c1496e71c5c03b411796e626d407f8b95137a163c4ce8117022a0fec3d78955106e25c43f387391362151460f4889906a222260fc7af12aa255c4ac8837105e20c44b8891b11861f9c60a84270e5e1d0c4d482d3135a1a4c381878e98371d343f2488592b622125e1cb8112312dce3d48bc316e60fbc1fd89bd17cb18244004b7381fe2dcc5ca89bc96e7045c07f8be5067a2dca5e1c117022a03fc5e183fb1835307660887c897872f0c60dc80f13792f0e60d899505ee1ea401380250b0217d45e14c1b8f52306c4c88b9f103225c44d8883705c222fc2134c1b8052009c5c4869f0d3226c44d487390c721f9c60cc971106e24643304c17915220dc4408234982b00a40138b749827119c33b4bf38e362fca608cadd1145303e39c8c0d8c721a1a605c6390d15302631c87390d11301e5fa8882980b0b2c04e4c038d221eda600cbfd11812ffe28587e497fb25a44504bfb8bea2fe65ec87e497ef17fc2c04bf592d2246a5f9c71d00ed2fc63d4858097df1ebc39c8b8497db2d943f34beb8e721f9a5f4cbd90fd12f9e34e87b697cb1ea42c087bb0bea1fa4013802312e225dc41b8831110222b411a834113220bdc1bb899497c71d0c3474be188c615aa5efc8a912e622fa5b9c7a90b021eec2fa8bbf16e52f76418895890cf25844334bdb8fce2f664b88bd7906e2f564aa87ae97a725644ad88c297a31a7c5e84b73804e009444f8b7297a3087c4c84bcf91862f3641889590f5d2f2e3518b88979306a420c4bc78fd214543f3484b811204fc425886992c621a25b9c21f13220ddc5b94bc58dde2d225e1c31f177e227a5e0cb830fd12efe41b89710fd12ef61ed83aa977725c441b893d0ee12ee64438423106623125dbc20b0d3619e25dac46900ed2ece1dd87c8976320cc4434baf8f3a227c4b98946975b184426685be975717fc2dc4ba988ba15aa5d3c72100ed2e563d58b94974b255c5d1c96912cd2e865968970973f20643f3873913612e76579889e9737246c3448b99905e24925cbc5f50b012e563048580972720dc4b887e697230ed41c54b8f8ba616e2453c835114d2e364b488a1063d2e2e40a87ba91f725a447d4b8986ee1ef25c3cb0f11492e163f38b8392aa2e064b9897096ff1bbc4d44b7d969e25525bdc95912b625025bcc6130b0d2dde23c868696eb18e43304b73863e26525b8c38b116720dc4594b6f85f22db60138025063d2dae23a858296d3119c2574b678e161f625b2c95b12ed2d8e305863296c3213446dc95311b52d7e320879c96bb11d43434b21964222825adc54913412d6640c87b696af21b4448c93b11212d5617c83c106352d4e17b834f043e0c7c5a8c68b113e2d3e4b98922969b13ec03b4b4b88a219825a4c6390cbd2d1e3d3880f0f752d16077856e968715243ce4b2b89e22caa5a0c2f712e225dc41b8831113e22fc456831d084a044c1a14b3f8552097a59ec67b0cf213f438c8076967719ec33c84fd08d52cbe2938b2e967309cc36c4b378c761b7435e4b358c761b9435d4b3392ca2cc64b9892c965f0b3c04e4b2d92e62202595c4f30fad2ca61ce85b8964f193c3d24b258eae20243fe4b2392362c864b48956963f0d043448b1d915e2c6e4a289289633079433e4b178f56104430e8804962b0eac0d485b8962705442dc4b118cba2c3e419891e961b087c1a04b0b8cfa19dc34c820e95f3002c0f98af89613178403b4b0787be2bba582c6d30db20a8c2798076907f212c411c063104620fa581c7310d112c0640e800a95ff194426786d695fb1944329801e95f7002c57cc063103a258441e4af786822bd64aa8af392e622a2578c4bb0a6a238c4b088ee95df1c4c388807695db1334575c6170b6d2ba620287e695cf1bbc264c3cb0f8d11fe23f84c908892b96111822515c7002c044882112c6212a570c84b01112b7e3e28add906225aa56dc79d0f5e251c4b9895495b310f421d86d095af03bc2b84ad588c215c2569c1fd06652b4607a8570959f082c33d4acd81ee03d403b835713fd) (q (ReplayFast.packedGroup 6 0x280c39c836f17b5369605780ab015212bc22387390b1a27fc3f3897712b623f44ac85670f5e03441a5812e9b471fac05780ab1b2136866ce8a270bce16245094d9f815e02ac3194d9d8fd602bc0558d989b3725e43b98943928a250a6ccc8150c65365e3d48d95902a1eda6c9c4930471364640586329b1f0c343d24d8d8d26304a6c5c8170c65362638a80af015a204c34887949b0f1eac2be4d858f561ff26c1c6dd197d36063cc8340909b21340444d7f928a24a43434cbb8e2a32ea6bec72f0f2135ee66e8342905f022c4e380f501de043a365c6cb0fe61704515880f1022289c511835915be286c3d78957105e259c6bccd6f18ee287c5038d778c9635d618487a49adf1b7c3e24d658036054465e46cb901e1b2a418c831114635ac18e46cb9aca1fac51386cb101228ac6b787510f5620126b9c475193935be2e08d6f07520c245038d7186b235b26b7c08d00ce09dc0f081df1abf1eac3d246cb8f561b2a599cb330d791b2e6b287eb011a022c0338065100a35bc1d483ab1abe055400c86cb0f49357e0a88d5f0f4935be51385c10612281c1a9880b145635b669d8c769ad703442b84d6988b21a926b3c4cf15fe0e9c2df4d658faa28ac1d985c1101e289c6b1c35911593586377865c9abf023c04689c713162bf43b14d5d8f5616026adc5c111591b2e36582769ab302ac05483791a85355e2e087c89aab0f043e44d53905e259c63b4d5198ee281a5b4c0af01522da269cc69f0f6d2cb641789670f89251e3498639143520de3ce8235165a251a3f5c61f106e1fac6128a268fd7182451787eb0bea351467648378c3e182469c8a2b145e1fac2fa85c1069620dc6768a2695bf1ebc3778ade9a670ecc456cd3b0f9120de3d487b7115a160c23a883714361a4434c8a2314061ce410f87e51a021a3241bcc3d12e225dc41b883112ca249c3e286ef14461a7c5018d038c723272456c7a90f6e0d2c07f88ad1436340c6998c45140e30f41e58d409a071a7451186ef0e721f146818b4f12c922b634886991446280c39c821f0fca25dc41888ad124e0d143cc86889a9f25bc453831a9a9b1dbc6a5c9711a9325cc49e4d4786120eaa6a2c0ab01520d2c1a9835f140e27fc6a1c0f5025d350641987c89a7f20cc3f24d3d95be1eba69dcbcd12d5344e3d78d1312a934e62f387ea9a6f1cc469ac6410d0d2ce63298b389a67022c4e380691316043c00d80c508da15c2698c0ff16d534be17b831a999f11d46674d2d81a23482695c3ef0e5e1ffa694c36f0f5e348c4aa4d2781ea27fa692c37f01ea0e0a691c837124633ca690c4470ae1347e0f88b489a3b1e9422084869883310445447eb8c121faa68dc6cb076134663d487b69a2f28bc2fa8d109a2b249c41889770fc9344e41b89711a231ce43f24d0f8eca1b42685c6db0cb92d8623e8b610111342606e831e9a071a5c3518a1b140618e4679c21f0d111fae5178a130bea187c2ff8a170a9233cc51387a90f761edc3f58a071a12342c501837b0d46340c4ff4d0b943618e40f88d0b14461a745078b4b1a1b33a448c4d0b943618e439c82f71733087c3ce868917322522684c69914060d2c17b821f1a0f0fec61e8d05868233764bb8ba192b622b23f5c34b188a0ddc4ff8a0307f61fac50d86970d22283c51180470e7233745d087ee8fd7087c1fd86390fd6288c34e8d038b16283a3f5c7390fd61a24680c97719ff256c4934cfd83e20c6c5c38b4a99f70d4c3d74cf98f3a251c41b889f12320c7c2b2866099ef1cbc3688a1e99eb1ce45114cf3945e33c61ac8cef8bea33b65ea883712e230f2675c3b50719324e6498341129225a44554ce985ee339e41b89470f39339600c801b0ca9338e345821f1405338609689fe99bf0ecc3e44cdd8d22288c66dc21f19b30b8411b4cd7811a022c1ed841299ab0b843b84cd38e5e1e3a668c3b30635333e3978686999b2e741a14ccb8e661f92664c3b30fb9331e1bb87b8998b2c8c32f4cc38bae1f6a660c7430fc932fe31d865e997b134c2df4cbb90121f625bcc7ab16f132e640487d6996f19543d24cb592fa231e2128835906a231a659c7430d0d32c656e8c96995f0bfc1a14cad84621dc256ecadd123932ae3a1868899531cbc3444ca78b8215ca652c44f0cb9328e1f883429943205c3ef4c9f8db61f7264ec21f0d15326e57a8342993318ec37384530cb9325e37287c6992b1e9c3d24c9385fe1e72648c63b191f1b7432e482192c6208241fc83f0111323617b834299171afc35e84dd097532263a18c4a990f0ed42124c8586ca0be41da831a99070be45054c81907a018a63fc78f14452b7e56f895898fb114432e4c7b85fa207a580c3ef0751207e40f8b0098f31b943e24c7787961f2263ac0dd063931ce32e8c7195be2472578c25904ba16a42d38137027612e42598afa925b0fd43f5491b8c761b9432e89191236247441b882f106224b449f896b166a1dbc3e284db0a0a2bc2471c96111c50fa621d84ef08e10f9e1f4807107cd31be3ed87d90be22fca636c7c918d72594634c83712e22ba2633c0cb021d319627c84f50ced318e59584d098c313fc03b85ed0e55317e27d846a98bb13ec2384b098bc62c2261fc7cd12ca20dc49689470d7616843ce48a1987e228262dc205003d31664ae87ae98af17d461e4c55844e0942624cc491141) (ReplayFast.packedGroup 6 0x1da6fbc07300ea0f926fac7af16fa1a2a6f9c3bb14f52cee59d8df1806219ea6f7c3551bdb0bfc6f5c3f1068137a634f8cc69bcf25a42a48de592921e726f1c641163d37860ff8678980b01046024ddf8eb2103c3ff4b258c362c926eec2e90eb21e4a637cc6f19af00b4018857097cf1ea45f34777901a1ddc66b87570eb237743d4809d0c3a20040d285809bbb1ea401f80430b053626348867e99af20345a1c6091b092c462288b1116851dde40687a9015a02bc04f8d8919721f6c50d86db0766377c50587770ffe1e4c34f8a0319ae281c17c8ddc99af027c66b87da8eef20343d487769bbf203404f87db076632e436d87a907b6281c6ef87778eee1eda6efcd89143602bc056880d0f261a7c50182f71bbb0d346ebc1f11bae347a6edc1a50b0d37666038234909325844244b11962225326ebcb870635375621d84d298771a1c61d865c9ba700b40bd8bf29ba300b401885729b9f0d641a14dcd85f20c6a5e8c80717a1372e3d3880d0f6d372617087749b7f17045d94d9d8c7235825e8c7a70ff923f64ad88fc923b256c48e4afd92660fd45e8409f813e289c6ce8afc9aff35fc4bc4d9183e22d4a699c3fb138534761be87bc99ef10945ef834299c71b3c2df4afd8fd6027c51387a90b0203fc51580af015617043198819101e288c51783fb1386281c67a87e712ea25a44b38d6f0f8a2ecc50f86ef141635dc50d49c385ee31dc1a68dc692b3075c32a49478dde270a470c95b11c1027e6dc809e92530234033898b138e2bf204fc3591b7e28bc1fd809e907b19043a18cf2813f33dc07f8a2b1a3a1e7c6df8a2f013e288c41e87eb015e02b44e3808f0b821ebc4ab895d12b225a44a2895b12ce24a44bb87c50fce1b6c39787430f1e287c36884cf0afe11d424386a1128e338a68ec7eb0b0133de6df8a2b013e288c3f5808d0116170467b841906b216042be8d3b06b2372450587c918ee0ecc5038d91061234745ebc34711532f5c4544d1d815a02a44e3808f042e087c501837504a61a8468e4cf79b7e28ac046808b0b8210641ac8dc9141634cc67b4dc997660bfc6e3c96b1b8b2e841a14cf786b21e843cf8dbf145e20f42e083ab0b6633dc3d748b1919222c26e1c9770fcd370632586769b7f027c51187eb015e02ac40886329b7b006c0648cbc9acf1b3c1d84afd83c22bf413b4d51819a054a670c7310d0d2cb631c86ef18f91b2e39786d2813f338407f8db9145620f43f585c1013e15f45968a2f06b21ebc4aa8d5112e61cbc45488051b0a0fbc1a182ff0d96282a6a8c4750116271c4ab895d12d225144b389291ade1a1c3468a1f0c6e18e410b821f0f8a286c50186db1aa2319c3d24d51815a02a44e3808f0212359c1ba8d509acf094c126869b041607fc24387a51ace0c4a596c739165a36ee4ac895b12ee312a596c73908ea02b4054898b138e1ebc1a58d4506ba0d7c1a98a13140627fc50385890212283c240801f03fa093412a82170d361a3450d891b924a1bbc596409f99c236e45158769107a165405780a9013e0234033898b011e01a43cf87a10f5615ec51787650e7236ec3d78d4506ba284c5018589141e129c25684470d36286c238872d08562b6448d8a1e99c336e451587690fd602ac054808d011e16043cf87a10f561d9451787391b761ebc1a5835f19c136ee41e85c112ae25644b4895b12ce25dc6b787c50f921f9c5748a1f0db60ecc1f78a0b0da216cc1d54db98bae20f24c3c637130d36de1f787e69b23022c4e3810f18ce03241d5483d8fd602bc055806500d220f42f98633102e36446cc8a23145e289c6dac3fb0e7236ce3f38db192ee36be4ad89591b5b0d643d7483d8bce20f26d5c35917d136864ac895b12ee30f26bcc743143d2d963ce87e516ca252a443ca030d4612b241ec88714361fac05780ab0b8228ac319883d18b6288c37787c512d6256c4938da1144e203c51787a91af136866a2883c9af315f46b6c475181d316e40c8359144d20f63f580af015618cc51588871436170441e8a271032203c3d48a23145e15f4377847513871f144b5895b124e303a4c3c7390d0d20f63f58887143628ac2e080af015618cc50b89c3013e261c3d78adf12ae2564511896912b620444b38977145e1f143e486fb0df20f3c031883d12c20fec42487e70fd214542fc874f0111221e3f580af015617046d08a2b0c66221c517880f0d96289c505835916d334ec5d948879b42019403485f314561fac2e08d79144e221c5038d451ad9221e51385c10fd628ac05780a91316271c6d5879f0f4235143d7895712ba25a44a28967110e1f143e486db07662da45078467094e15c433e848101de316a5b4c7eb16d236b42b480f50cfa27fc0f2820b1406087c02382349b5b15c433a833496d3262c4e38b690cee19e42bf846103ca082c1028a03003e087c0848235008e27fa67bc3fb12ae25644b4895b12ce25dc3e28c890fce1b6c67b4dab944e15f42c08dab087212042b88a0f01ea163c4ff4dab938e023c2438467105e15c26d4c3fb191935e605780ab0c6620643d48d7896d3271c0478b69184219da6bcca231b4a282c6bc8a2312e325944b989711b4f0fec5f54da587ea2ecc19f89649b471a5c5b44da18fd602bc0558da11b16288a6d0cd9d144e285c2e08da1141e368c51785e7142615241fd8da50d36))) (q (q (ReplayFast.packedGroup 6 0x3a961398e590da53a8e72c86d09d43026c29086d9137609d274fc043007e160a655c64119553a7604c8525021e160a749ce931d372afc3728ab69d332afc5628e978e621aea74ac1a302a53a4e55f8e8f156d3a4631c86e50cb93a3e31d865c9ceb39d455c86e5156137c60178df09d1b10143f44e8b956e340c52e4e89812e1d92743c02f005a0cca742c6531d070c2c3d24e818ef21dfc3684e7f8ca21e9273ec30b0f4a075c19740538152014a73bc35506ae28c273ac6df0dde2aba6f2c1530b792f7e00e81df09a21b624fdc6510ca6007a4fbc57102fa15aa4f9c43b08ba278a4f7cc110f8d27ae039815293cf00bc016833693c71b444dd872c93bf1b4c4edc67d134f074c4d349d783e22d524e9c33306620a7c10849cf85f20d844e5c1f10635271e1f883550845271634b87bc93771b4414b86d8934f0a4c107498385fe0fc41aa821f068225fe5ef842292e72b64325846909a21b424b4c1ef1691258e17b8e76803f26cc00f495b9346256a4a9c9bb12a525464db8950929f26fc4a7494d935e25324a5c99f129524ee4cb893a922f263c48b49139356244a484c993121124164cd89049207269c481409d93160272480c98b120123de4c488f6807b00ac01e4033930200ca45ec0211179258615e8e7480a700ac029404f8056013a028c02b00a1012e050804a80930284024404b806a012a024c035009102764c1809c802f005c04e4015802a0272009c0130139007e4f7801e92b7277c00f495393ee007a4a8c9f3003d253e4fd801e929b27ac00f494b93b6007a49dc9d3003d245e4e5801e9227279c00f4909939e007a482c9d7003d240e4f1801e9203271c00f48f7938a007a049c093003d0246048801e8087010c00f40418082007a01ec03d003d00ce019801e917b25fc00f4095812a007a01fc03f003d018e45e8062801722f4005487f917a21fa044c913011120a6489882891d3244c47448dd92262372421c93b108520ae49d882a904f24ec413489b9276226a412c953104923b64a9890090f7254c43d486392a6218a42dc95310b520ee4a9883a91cb258c472488d92c6223243cc96310f121664b1885891172584445485f92c2217a42ac95b10a9213e4ad884e919f25a46f2443792d210da061c969018523364b48904916b25a445a48c992e6240a0b5c8c902d522e646488b8908f245c42348cb922e24223cec9510f3921be4a7879c90ab252c3ce4851929a1e722a9c8f70aa513ae47684ea886f232c21b484f919a10da423c8cf086d05ae437816a81872154061408990a20222421c84f0111018e423806290832104031482b9086018a005c82b001520a6414800a904f209c0054825904a002a73dc63b16212d061a88b40987718e461d4ae580722b92566c02d15992076013881c9beb18e46fa4be38c822f8a5dec3091779041e01b810685c7029417141b3814606ca071c02501c507e601381f883eb009c0fa41f7804e07da23ec03b08f9115e014845688ab00a422a4535814e14d2025c0230095012601180488a6f029c29b40e1804a038273cc6971c51380e3d48e029ceb02b473a4c218086308262fc03118bd31760188c5c98cf00fc63344878086121a237c03108dd014e01e80528a8f02bc2a340f9805a03e207dc02d01f503f601680fc85db02b417642f1815a0bc2179c0ad05e506ee05581ba809f00f40274051807a014259fc27d167d2cbe0218b2e821f00fc087422b808208aa235c03108d50bbe05682ee84530104114422d808208b2238c03108e111b6018846c88e700c42394215805e0852108c02f0421084e0178212841f00bc1074e3d805a38f26eac4ef1ba90fa601883e8903b18e43218645001607dc40e896110ed39de3cc830103ea197a73ac29105dd39ce03a83ec9ce313342db4e6f899a1b5a736c6110b6d2d7e6a587e6929325a44a48b5e8917122c3b749458d321ef2499c945126539ae2fa862c9cd3013409746c78d8e16f2733c31b1147256c4514e6592ae24be4b4892e9cc71e9c3ff4e6184c60b4272fc4650cfd39764b389569cb7068c1d54e598e0e1c2403b4e5795de1f6272ac26b0751212642480889ca70a5c13b4be58f562f92728c3d30f91393e15d82b9068139360b3831c908b018c48988449c971b7c3e34e49906635ba723c6991c51391631c8a969c8717fc2be48219042002a615cc2b0751234e4a988d29c830ab415583409c7f034418e48d192c6234271ec0c702de03f271dc1db03b20ea271cc8330f8d259e4b489670f8d38de14983a89c6b1cbc4024e33842e0d12718c2230c8a1a22717c273075138b624085829c570c241d44e298f521ef2713c45b0ced38962fa857c9c4712042be4e1f8cbe1dc434481e51c3d388630988049c3f0b4c10b824c9c3b0d4c5314e138f52384a70dc5c11add386634c87b89c2f0ecc3e34e158dde1f1a6a4c6ef1c21248e6a489229c271a8c3de44cb89961112708c7710f8e2e8c49f4e0f88ca19da706c3b1075205c45824b738db61b4a392c71916e51c8e39180750e49235e4b088d6924f256c49386889c170bfc202838c9c1301cc03887269c0f17743ed8e058b7216dc1518171165601da701c1a5082f06a42c04415882e025c20a4d4d9a9a2ba2700c7991afe1f9a6ffc68d17db2fb44934dfd96420c6a6fdc5f10bde01da6fcc5eb0bda) (ReplayFast.packedGroup 6 0x1c7c5d3502f88a23242816c1750c691fae3f58d9ea05700b401889a32053179c2ba47eb815602bc3f58634a04f162454d50258bce15ba811c5e70fb5408639987e69e4714d403188f48b5b16b42d3813b026e170c57d4f159e462b0277cc58d15353b9e7738f15204227c451283f51df140863d7895f106a101480f4f1586c20be456089ed136228841fa83b50f5e255c4aa8bfd116a2e041de8c85063a0e341c58bc70fce079c0c880b502b60ad4044884315c22084449886d04c23c2409f4ee786c23c541fa901f1dce1fa278acf1515813be677c83b51ff3230c46088bf114622d45c083bd1b9a0e347fc838aa03f0ed477b501d939e2a8a80dc5d31ef93be61da8ef89b371d0416b8d9aa0330f0c80bc6f70f8d32b660486ef195a2d2280ac28d0f8d404e37687c69b37366c3f35011860e0e32807c64504361a22806c56b201710ec804c4ef08d9401e2ee856aa00b03442b950038166041a800c40315c13ffe079856e9f933f240d94ffd90da224c3258aff0dae131c7f981e50642035c2ae813f10aa020c7c1c1cf1f053e6617c85c10b3615bc1c680d11f313fee451831c9f3f211444983c105f23e7a7fccbc70fce079c0c882b51fef2b843998fbc9feb2e8c4554ff38cf219f434b846a982330446aa4fe586ce31d27cfcb551f3e3f926bfc74d08f235fc60d4ff197fa2e5a7f7cba3172d3fb616e86f70ee13fae012802706413fa605287729fcf03447d14fe58722079c1304fe391b211f27f0c3f51dc70ed47714fdf8c72215246bc8d708f93a5674a85bc9fbb15bc7e385b89f973f2c2db4fdb8e0619da7eccba51aa93f5e33e8fd5934e1b5a7e9c88b04c13f4655d863b15653f3e29986e10edd3f3632987a49f97068c2de4fc9908621d27e3c16f018e03e27e2c8b511812bd610f87af15ea3ada7e0c2f91f81212e17c831d071a0e2c06b819110953f0e38587dc9f830efc7264fbf89d2208a7dec88d04c13eee21f851f090d3ee6385867c9f6f095c3694fb587861f1c141838a9f671bec4b44edf85fe3b7a7d8c38b071e0c1c09f4ebd9d7a25aa7d7c40515ef087c57b87ae9f5b0bfc5cb4fab940e004c00b801512753ea634b8d189f4f119c2b84fa59a7635527d1c5c10add3e8610f868c9f3f063c7ba4f9d85f23cd27cdc2f9078235543e384e916e23e540ae8167071a3e6618e8f97914622da7cac5d11056242a7c9c1671f23312418e4f8f802a24227c6c01512a1333608b8ccd16d93e2e45588b507192dc617c8b709f132b743e34f878c9619f27c2c74315753e0e35a82609f03119c33f4f7f8ade2a727bec4670ad53dee6e683bd1ef3079c57d4f7788c215aa7bac2f9077a0c7441580b510da04fa2a9c0050012154a7b7c2f907823dcc5e3897712ea228c5d188b51e8a0ef46aa838d0b9a3dbc4338c809ee70be41e08843109221b47b98d550f8e17342e78c8116e30ef41418b71113d3dce17c896b12ca228c4598f6f07193dc635c82609edf0be47a2831d01ae04fa7b6c63919f93dae13083909af703fc6bd4f698e7229aa7b3c7db0fb21c845844f65905a24542fd4f639d96064c1a14f618a9615344104f5f8c9619e25cbc8ab12ea0d0c3f480ff172d3d7615782b904653d6e1d9813107193b2e1a18e4f1d96041a7acc3b30fb53d5e7a682609eab04c42dc4f5385f20ed46eb4b57827e2d5c1304f518d2e1eda7a7c10706853d362a58f4b8c8e21527a4cc0106393d1e32982690da53d1617c83bf1e87037c18e4f41802e004c0204f3f808e08da79ec6bd09ba1afa79dc64b0e1e19f2788c1f10c72347c3a78f109e7307c46248dcc9e6f07c43324f35863a3cce068856e9e631ce4561484b856a212a702c7db1c0a1f5a797c5211ba93cb6793838c9c0f17743ed87d7054637447038f2b02f601dc59585bd018e3a52795c5dd0add3ca6321864515c53c9e45c897c9daf0be476b4f2586d20ef617c83bc8abf0c7c3cb855f0cc13c8e1b48f0c9e431ce45744b9d973a273a78fc1d30cf93c762a5854d103d3c6e2fa8f1981fe2fc278bc55110493c561fa8be986de2fa2789c21f1d6d3c463308ae109ce208a787c6ff00c624e2786c7af17063a32785c1f11a5b2fd45fe86611a5a0c7a634cc6912a93c263238f078a9e233a782c21d04362b8a781c1e519093c063a18bf89dff3afc3f24efd83ca19e277dc67b0cee0a841074ef994b23b8c5604ef785c2108a1dec3bd1deb07b418d4ef3963625e45744c638e16318c6fd87d69de315442a7813915c53bbe170877298c71c8432587d9053e0a5433e86d30dae11842918c629ddb238c6404eeb8ade15ac0688671063a0ecc3ef4ee9916e241c578838a9dcf20d44be4ee59d1a10141a7821f19ba3ada771c2e106c2108a770c85b10d53b7e202834296cb19043a18b649dbb19045574edb8e862aba76cc2ff1d8d3b5e4e7889f0c72339a76ac13b15f5285e50b8017002600544814ed385c2260a46ac45700162352768c8b106813b3e17c88ce9d9b1e9c4004ecb90c62132764ce8d1d8f233c4ba4ec58c722e62761c82511cd3b0631c88ce9d7f25dc75ecbdd1d771ebc75cc35d06a629224e7c3b5139d3ade17f83409d6b099436a4eb39d3e11042c14eb187e20eec2114e0d84e63832757c3f107193ab61af835d14613aae0d181549d531c9403b84690cf93a9e16482cd03c5)) (q (ReplayFast.packedGroup 6 0x24fc49e891d17462e045a4865d182a1f143e387e70516113c0b48f9f1fcb208c7ba4fbd8c721bbc7f48941127e24745d1865d165a1f142238a111f4b17042b54f9f8e721bbc15b82ad18123e6e49187709f33067c0874f758a223dce0ca8ae088930d0c15b834481b30f2c1b188a3123a0c8c18d80d901a61e6417d865f0cc21be437d844915f52ed62b7857102fe2ed27b7cabf160719045814f6b8ce619d42804f578bce18aa7a7c015002e00fa79cc5f718353cb62c58a8e9e2b0da479c4eeb8b0614946104ee58b1e2a1275ec4470ad5371640b87d6999b163451e4beb8a9216a25c9c0c501f10cfe40b87da81030cfc0018a57080a02021dec9830715020604083bd14b22fac2aa899114020f0417c897712ea228c5d188b51aaa1f1c80c838b071a17142e685cf0db61bbc36f825714a220ac4228a531ffa29521dec081077a3af44e6899114020f0417c8d55203217342e788231726228c75c8d9a972722dc4bb838d20662f1c0c88ae096432c8418e43bd9d7e1fa2040c9cd132228041de808116e325d45f54983838209fc13043bd932228041e082f90fd225dc4ba88a3174622d46aa87c720320e2c1c6815d0dea1bbc7ca882b108a167c42e887d10aa073c0fb8b55064204744c142d7a07625b2043c1c503ed000e19f82d71dca2dc42028002810b2e4c4b24003869e000a040c3c105f22e8c45a8d550f8e4064796838d0dea05747ca40039e2a371466683c105f202041de8dc5199a000c44f8084800735542e790190b9a211444983c10f8e1b7c2e282f911662e047b5838b2066000c13040859b8a3bac6aa4081810a020404385f71edd37166668f151b8933363d682f919993c5639c8b5f1fd137161e082f91b8a3c541dec96b12ca228c5d088b317022d541de838b071a40cc3f381e703221ccc1308893011200dc1a14f15878235547cd8f2d1f3227726e2c5f7178e20cc7cd4b719dca101451089b113da37141a783c105f22dc44b58965114622cc5c08b55063a0ef41c5838d0fce2f1c0f380d703220ad44268089104a224c7ab4b7187820be46aa87c70b9a173c5b88845104624dc78a86fd13ae227c4598b8107160e343f38bc71e97064415a8ae09e2b0be478a88a31e9a0c7406b8f7a9e2b22dc4bb8f149b8b0d3c54d8a21136227b41e082f91b8a25ac4b288a311662e045aa831d077a0e2c1c687e7178e079c06880b503220ad44268089104a41144498aa704c2168c7a54dc5953628844d883c11aaa3e647cd46b98c86215216bc33f05ae0d3c20286b91e9e28944f889b507820be46e285f70bf23cb44b58965114622cc5c08b55077a0e2c81987e703ce3fda796c5f90bee0f0417c8d552032166c2e485cb071a208c45c8ae112fa40ca6e2c6b91e9e28944f889b507820be45548dc512d625944518f6b063a2a7406890449b8b1ae47a78a2513e226d41e082f91aaa1f1c7cd86f50b9e3dac44f8f2d0322064c1c68dc5116d3cb61e082f91ede3dd479690329ed70f0417c88b317020e348198bc703223dca7b1c6ef0edd3d3e1e082f906d21ebc4ab895d12aa2e8c5fe88b512862e046aa87c720320c6c81986f50dbe079c5f58fc105f20f047f587e31fd232047cf888b0b363daa78ac38b0d661f9a35ccac106d228844d889ed07820be420286b9113e229c4598b8112de0e2c1c687e71aaa0ad40c8859b1ede3e6a35ccac1080a0da41e08a2113da0be418e80d10d722a6c1b48bd907820da417c831d01ae3f943f38bc71e2a35544b58ba11ec53c561b48eeb85f20f046cdc56306391ae61b486b885af0cfc1e082f91e2a10143f4897712ea22144518bdd174622d46aa87c720320e2c1c686f50dbe0d3c0ae82f907823fac5aa831d0f5e079c5128823190220ac478888b10ba0984041808705ae366c1588f750a6a08dc2e2804713053b9e13082a70ec931d645c896e930704ec09b80e28d7315bc2e08fa4867f3b9c19f8a5b14ae1ae42fa8815139a280417c8385209e0fd41da834d14a217dc2fc8983149e152463a889f17fa22cc5c08ce711820e2c81987e7039e108c570873305be3ef263ac3b507ea273450082f9063a3d1406e80d718ea2e8476583430fce041c4be8865106a210c16c842298eb0fd44618977084a40cc7e4485f86c631d235cc3b507ea0be43f48975116a0e344be883512ee2e84451834d063a1094068815b016a06148128a4f01ba06cc438885f1e9d0cfe77382f91dca0cfc4fa8a2915860fd41da83611ff10cfe35c881518720cfa4c1c8150bce40945f88983023e18ba4c1c8150bce40945f8862f018a05d407c433f87ea407c19f88be8d730d841da83f5144227b440a85f505f20e148278aa70bee17e44c1889f17fa22cc5c088c107160e343f384230b460ad416d8ce715c21ae40e78fbc930720543d487b706c20ed451089b113da0be44e78dcd063a2ac40f38eeb1536152406b8983043e0b5475b8ae11156208432188cea09f175c31787d70fb605dc826c2a307c9412e2b785710bca412624c9047887211b2822c5d30add410e31786350a36151a775c5e71dd541062f2846c9b0707c46c14ee79dce296452b8eb907ea2fba81fcc911786332a773c36105f23b9a7fccff9203d40f65878850a077250c3b75039951240de2c48a969fd3029c7f450359516162454c5033880e40c63a087e6974f) (ReplayFast.packedGroup 6 0x42661fd8340a12f266c1a58ddb8022003c006891f1b771ebc4a849af93360d2c008800f001a247c4a887af135e26fc3978dba964b2e0462549af8e5e266c1a58011001e003448f89510f421d643ab8751013a26bc32087af12ba2c6c34384750c3a376c40049e78ab6233a4cdc011001e00346338011001e003448f8951133624ec1b289e707660f2c1da8953120a1f6438289af164a26fc84ac7af205325545c08c8899ef07c4662ccc50f5d2c963ec87050f4201b40078ddf04ee2c9404e84111002068c1d649e7801e0034008899b1276279c4df8011001e003448f89510f42262c018802d005616242c6894b131e15140978be50c12129c0db8b2f0ff9279e008800f001a247c4a883650b1a263c17a83fb005a00ac67b499b8022003c006891f12a20bd4036806b005a00ac18489e70766266c1f583592052268c2c6898f19ef04bc09581ab01fe33da814c031005a40a2633ccd712b5266e184899b0f420fbc20289bf0ffe20043ac87570c3a027248fc91f132e319c4f383090f4201b40358b8b07d5421e78e8df190ee07d2633cdf10f6a247c4cb8011001e00341bc8c67003e247c4cb8011001e00341bb890905c237c43da830913360fc41bc891706961e8417a821f068222bc5d88b1b046e011c4a58697135618e46048689137e1cbc841c6090ff9319e3d0801117ce319a6f8c91f132e0c244cd83f106961e8417a87a30022003c0068df10f6e26ac4078815103226fc4a9801f07761bbc5a8c967172d247e008800f001a247c4a9881516a118f631e863f103d2d463d087b7001a003c008891f12a6335c3d1806f005e2d444d58ff30d321a4438586db1212007c4d7907f8c82375e3988d2385c2087c7cd8688986f250c3b84b5196a2267c66b89a308a200340078011123e254c17a8c371bae26cc3bb90910d3e26fc1d989090fb218e40f8870516ea26bc48c87431a4530de3d08c369baf2d444cf8cd71346003400780111bae425c3d08e9d86f61eea6ebc76916a2195c3544b51801a003c008891f12a61e8417a86970d461a743dd89ab1212007c1a581f116a2248468f86db0fb20ecc18d88a5043e2ec46c8c2e104652d461a5888905c2087c119491f85ea0044007800d123e0d345a8894b0d2e1a8c34e89ab1212007c3778dd696a32d444d58d910022003c006880f1032421a6c8c7a10f760f2c66b89a316a226ac1a6891f05ea420c5a88489123e42643544b51923e335c3d087a30022003c037800d005e3fcc34c86910db6242400f8b511b221eea633ce9d0b0215f46338099090d3a763d08011001a3a74305848718ce160a6c8c011001e003448483150f42262c1e582e1139626fc5f286090b0215f46c2837d02162cba5a8c80f137e0f2c17089cb8e72384248fc7a1123e1e8c6f889ab19ae268c3d082f5006200ac008800f001a272c25587bd08ea18e46c880dd131e0dec48481f10796087c5a8831a9b2318e4008800f001a41fc6c88908a0ff335c4d187a105ea0044007800d06f60f2c18e88a312d641fc2e085c5120617fc2dc8f9917ed272e3d0899f13962294587909513261ef484cccd713460044007800d06f6425e2c58916a12b1e8c6f889ab19ae268c4cf845103e22dd24e5c7a31be226ac66b89a30f420bd4008800f001a425406e898f0f7a0dec48483cb1395425617a83cb0639424e0d5862c93df27bc18e50918d22420c4d5508f85c2271a846c70b1fe5422e10f8908a1131bbc00f5087937e4216227801ea1070044007800d0d3e1a744848f6d133d4206229844b15f541fe008800f001a2ecc482830918ee24ea83ec6db0dde19f44d5507b99ce259283cc5210b7941de2438586a0eb1e843dd47cf8df60f343e74cbf83e632fa839c70f0e1a01da838c0f5066141be1f083e300ed2d363ec87d707c20f8c5a64c4d8fb21f5c33c817f189941ae1ee83df20d541b61f89065068541ae6fd807709fa1f5a703ce070bba1f6c3eb83dd07be13f403b5063853e418a834c1490b79419e4b5891d0cb9419646788aaa0c705c41f65061852e0eba82fc7a107560ec414a83eca0bb0eac14a83b0a0b70bdc6ebc3cb1bad41661dd8ed296f71dbc5bd87aea0af065c31650558562071c12f4e539a8e0ebc1638e52a0a7082c33c50518c6e3af432e4dc787f60bdc6e384c8a07b33545fa893ea0770f3c0d884289ffb1f1c3e283cf079a13847914ff9923a228c32f8ff78f320c6a7f1c5e70fae1f6c1518fe300ee3f9627c819d8c5618d40ce81ba9fc705ec8124f9fa07a197257cc20b0e1e1c34197833302f601da4a3c1eb15f123461e884918df61f1a245c63f05f6233a227c6ef0c721ce4245844f0d0e30ec4a3892519fe00a42728bf5174625045a487c71fd21dbc0b4828b00c6214c47a84910a69113e39c848b0fca18e4377844f0a223e7c4a0893f123a2e8c32e87c5085a3f8c27288d10ac211527dec03b1fc93e7e39c848b0fca1444227803b0fce3e7c0ca86390dde3fa43b78849105a23bc46f8fbd0cba2c3c4b687c51fd7138429a4fbd8a2232b6216847c89171ce431c86ef12ee25d44bc891d19fe2e8c4a18b490cba30546048cad0f8a1f1c7f4828b037e13940b4884510fa13240fa444f8e7218e4377844f0fca25dc4bc891d1286122c32e444f8e723ef439c86ef089e123c3b7444f80761ce431c86ef1282)))) (q (q (ReplayFast.packedGroup 6 0x40ae006800f002200ac4cb82ff120a3d644a98c670f8e109437781ab136620443174f59923e00b40178e8787b60cd266bc02b132e247c016802f2152183e633802b132e247c016802f12d625bc5d08bdd106a1ebc4db860f066a3aac1d99097068d263e4c783fb137e0034008800f19ae202c4088953003e385e008800f001a385c4d7c6df0dde26bc4a6864b1355385e008800f001a183c4a88c670f5e255c5d1802b132e247c016802f1c2e0cd266bc98f07f626fc1f78be48c1f0fec4df87a7101e183a4c7c98f18cf00ac4cb891f06963a1a4c7c02b132e247c0168011001e0034017898f115622bc5d088b117ea23ec58d88c312be1ebc4db8333066a0ddc1bc83b31212245c212842305aa0b8416d81af036226cc755881919ae26ac31c8c6713122604010868b0d12144c570882308a62dd432e81e909d23d8408d856699af00c401786912185263e008800f001a0d047ac89510056265c48f802d0022003c006802f0666335c4c7837521153d6675583409deb17143e44eab8056265c48f802d0022003c006802f06660ddc8454dbb878e3bd26cdc40f075122a61e3831b0c4b0a14211409d90f607da036c5110d0d00ae036806b062a18941f688a9137e1eac304902b131e00ac6cd891f00da0044007800d07de0fc448283a9013a2012015c02d005606dc08581289b370bdc1a6800d001e00443128953079622a44df8b9501fe0d0c4e188ab0b822ff46e88d9b134535ee6a988c09153003400780110c4a254c1e5902b131e0bdc1a68989130200b401583fb11520d0c07f81290356109446188bf11462e0418e87e7178e42f40598eca91530f2c4c48981004222ac5d08ba317fa230c4bb84c918ee0c6c86884250fd21f9c5e3828d09d2058c157818b107d1896815898f05ee0d34016802b115226fc1fd8dbb0bea3aac3128c3d1af604a2768c79d043e3b42755c8a9137e36ec2fa83fb2056263c17b834d005a00ac61e897712fa2e8441a834301fe04a40d586211eb210926ddc8a9137e0fec0068011001e0d346dd8815102e25445f7801e9b7722a44df83fb2056263c0068011001e0bdc1a6802d005636ec3d489510f5e25744aa895f16362e04579883519120d0c4a680ff025215fc0d58475084a0ecc3ec8b670e0a26ac607801e9b7722a44df83fb2056263c0068011001e0bdc1a6858101fe0d0c45788b11636257c2be84751b76247c008800f001a1eec1bd87a5121218dc64e4dc3906a321a58fc3431742370a4c5c2cf083122a6815898f001a0044007802d204a0bdc3d5860910161ff4400860f059e2c7c4a888a91316048c08590cb0c65262e4c5802d005604a42c281b7165d22a6815898f05ee0d34016802b025603fc4548342963f0044007806f001a00bc5a3837b12122c7c31b86390c8226ac846894c8c1f247c0358011001e00341f783f110021ffc482860d0c1e180c75550d784e2103c1d84b1f901e1e9c3fe872f163d43561e583fb05ee0d344bb897d21a7228c5d0883506360d0411890d18796108a7bcc1ed1ef13d0e1e48f42990f0d341f88c86813b0b2404e875b04ed42ae3f48bc71ec940ae008800f001a40ac4a88cd799ae42aa867c0ff1729432e28e809c9d573aac04e82c90761424634f837ca057335c4d1902b0b8203743d4811105ee0d3418a90cb063a2ff484889ab219a203c4df83fb172d43363dd87b70d320df2865c011001e00341d983cb12a6431640a87daa123335c4d187a902220c54008800f001a22944518b0f12d643144a9909110322b9c00f50c582222054862502b801a003c008902b12a60f2c17b834d01ba432618e88a3218f25ac63b509187960bdc1a683150022003c00687bb0f6e0df484886990d46007c4d58b2d133d40ae3d48111062a205481590c58f761edc1be86a30b16267a861c67b21831e7c3db50bf8766355a3a4c749109142f620683432177064c3f450b989ca1f1285bc0b50279405e1e89016a16b1034859c103068542c636d8d3c917720ac45d50af8b9a1f12856c42f097542ae2c689a2a153337c19a50a79636316258fc21f163e247c1a5834f1d0e265a84fc76f091e1a1a84dc34b04992e6639886411731425e84d842482c3109c0b084229bb7202c3fe491fa13e0bd484b8ddb12aa2bcc48f834301fe42963d08580923f0fec4df891f213e1e841f7880b1001427e30489bf0bea425c6d08dda93370b647278770923f0034008800f12a6427c48283091276247c4a883531bb6255c5d1899b0991428e169852d0ee942863018800a13f425c84f896b17ba376a84fc99b213b0eec3e3507d81fe16024cdc011001e00344cd801f0f4626be018802f20f9266e008800f001a266c4d7881712a53d2e0f983c7063526be008800f001a319c84f909d12be20d44aa8af31702255c45a8bfd1746425c4d789bf0022003c00682f5131226040108f4b120a0c2449d83cb18ee13241fd834306820c6c21281630b9a1f9c5e3818705720a3441f4f4b9312260401083f507762ba45d98fb5178e0e341c5842502c617344118f4aa13f42744aa8b81135e30f44df509d9bb6425e008800f001a247c1ac8950a107102c72787e698af09c436949af9022266e4d787a11336420c4df499b9336425c4aa8af317020d2c17a83fb068603fc3d08c570b01426e0d580ff005a00ac08a8129131d) (q (ReplayFast.packedGroup 6 0x3eac8a18a2f226a34444bb891d114633fc1b1911f181e07c44435143900e28ac377865d22832c3c4b68ae6930f44fc50d913b144601a404f912f142615ac21e846d088e1fac3cf8a1f0dba1cc44c38a2f100e28ac7488b0f17ea25b449f8ae719aa281c5e58a02930f44ec5118731227e286c36e8069013e44bc509856b087a11b405780a9226a332c4bb897919fe250c4c38cd5110f11d4443513f813e44bc509856b087a15bc3cf808f0c9e3df42438901227b03142c1513b90321faa899c903084944be3f59133225e286c3f59139902a203c515844f145d35b689a8d6d163625e46885137887a11c26b6c0af015235b42535135815e02ac735512f8fd644bc899c819144544be327864d120201a4047864b09a6287c3f5809f015e02ac046808b225e28ac36f862d101e17d45178ccb12ea2e8c3e287c70b8a0eec50b8a0b226305442de512f902a1faa896ccff19e544ae511844f143544a621e846ca24f15ac5095125964631f2891c6091b3d448607a856ea23f19843cc831e9c570f6c715511d8dba1aea804cad92011446e541883d14f53f160be8c5f003603ea4e3c3f105fe271c7e2838aa23309cc36b511186660cbc0bd9110a22f0c24197911587ae0f6403b51138616193c199832f0cf219ec0bd84fd22230a8c03b510f84e20ea416786d2a0630ab4818510d8f8a1f2437a83c51901442e3d083ab076205fc14a807692f70ddc1bc804e91970ea41d783ef02621fbc5f588cb12f54426327867ca20f13fc0bf80769e2f153c78b510582da054a881d0ff0bda37e45f9910187ba1f6287fc7db0fae0f7c5f950fd95de0f8c3ed50fb8a8a18aa652c6f9194943e6185830d205543de3f38bc7131e0abc5704deb9bd62a0287ac029004e1992879c02106022092878c06312721bf2877c6591fed32463d78b23192143b607780f702a941e683c85b8a1d70bdc1a68340a1d31cc45344b4d85be20fa006c00d1699381e0068e06a0d70034835506f801a41ba7a7c00d1e9d2e9e0068ba6a0e700348394e57801a395a57cc00d15f131360068c4c976b00345da4fe3801a3f8a702c00d1c093d9e0068f669e8300347a04ea9801a3aa2631c00d18c53a960068ea49c1b00347064093801a024a751c00d1d4502460068090807f003401f4095801a0252020c00d0081010e00680429d6700347594dfb801a37ea392c00d0e4937e60068df89cb3003472c4c61801a31825f9c00d17e52c260068b08967b003459e4b0b801a2c2a03bc00d00ed2c160068b0495df00345774b07801a2c1a873c17f02e60eb282dc34f20b5439627e846ca1c71e842c150e189de134286fc17102a543762f38dc4a1b71e842c350d9852609d2865c71d0fb143160b98154a1870d4c17b8dfd9bfa1eba7b9c5091ee5425e1ac9094a11700344808713212e37e48455097801a24043898df9001a24048618aeea117422c4a8894f06b2425c5edc3fb17b5425e006890115de425c861c3e32153202c3ed50978e0a007c39c894ea11b0cc419a83770421422e006890115de0f8c389870b205642348458330a11b0f8c1bb8211066a422e0be90c4a0571e8474fc00d1d3d3ee640587d6928f114c22589469ebb18e47558e171eb23d7270bcb4912d2385a7aecf0515c208cc14488229eb308747ae86889d5707bc70bc1e915f537460f582fb063d30466088b5499af20243ff4c67878e07cc191416b85b607bc11940db8362036c0b549bf879e172c3e449b78bf21fa24d9c7430fcd26be169878e8a6f214c29b49ab87fe20fa4d1c8091001267e32186451049265e2db89938a521b424c7c18903161fa24c4c8050ef220024c0c2e10796384248fc4230f8e240e5d188c080df0bf4467406b8b821f12018ce5d0f5d00b615b802c805f07240df831a805b0aac211402b8c963ee2010c30300231534467400f81662bea006c00d001e00440158997131e0bfc4828f5912a6247c016802f06660cd41d98021003e00c44d787c6806300c44df83fb18ce00ac4cb896b12de2f7441a87af084626dc1708377132500860158997123e00b40178335076600c44df83fb001a003c008898f05fe24147ac895306020c0c3cc8c6713122604010806b0f9225ac4b2896f19fe2f745c088350f5e2f1c3f387e9084a108c4db82af0bea062c0d588191d562b8431988210a8a1a2c23b899e80d700ac4cb891f005a00bc19a83b3066600340078011131e0bfc4828f5912a617046e889a30b8a240c03789b706f220642ff8011001a003c17f890500d618bc0dd860f829e16e2037c00d001e00440158997131e0bfc4828f5912a617046e889a30b9a173c01889bf07f6319c4c4898100421ebc4ab895512be2e8c5c088350f8e1f9c5e387e9084a108c157818b051220fa018c00d001e00440158997131e0bfc4828f5912a61e64633806b19ae17046e889a30b8a183c481860321160ecc03789510f5e25744af8b1b106a00c41f7833b135626cc4088ca9100526ae4c7800d001e0044015899705fe24147ac895319ae17046e889a30c1e1714481908b0766319c035860300de25443d7895f106a385c018406f8f4e203c62288010c5e10440dd4031801a003c008802b132e0bfc4828f5912a61f1c36d860318ce00c4037802f205610944d581ab0cfa18b432585b70a2e134a845c02b132e247c016802f0669) (ReplayFast.packedGroup 6 0x39761ba83329b730f043e34da386f638a26bcc3fb21d50a1e1458287046535665d184c899eb074c10848bb87b61f721eac8bb07a92d765ae84a699df03d42b94caf83e2430a62cc2730da5305e07f8b7897f739746d64b5f961e3162566c3f1195d28be1a9831c94571bbc82d42ad884a10a415682e2944f1a8c2574a2386ee1eea50fc4590ad5286e17b8344942f0f343e34a138c7e06fc32f44918e9e1f9c15b811487870f0c2484a0f8ad618e4223865c94172fd432e4a03982e0d124ffc01b01f125ce6a087e691971a7c3de482f85120a3c21447f5850e0b8a3f5c3ff0fd119b641c804a822b18e434440af86de1eba055c6f31901027e1fd809e81531ccc5af8cd4813f1f9c4bb808f8c7244b2046c7a90f49022e38287d680cb19b45158a1714261fac0328a0f0116289c40788191b4644ac517408b86b2027c05580af0c5a44e46778a2e80d31b6c58c406782c61092032c66d145602a450583bb0fd6027c50b8a1300ca02bc055808d00ce023c31685f500d225ac4bb87c70db63a3451788110fea180c51186df0dde287c50d86d312e63c7c13a406980d236bc51340698cda28ac0548a0b07761fac04f8a17142602bc055880f0c5a28bc2fa83f50ade3a3417f897712fa228c5d0883500d233d41a18115084901a6046808b00ce023c0348acd069a3eaa054d14d0fd6285c509866d14560234045808f17f6289c40c8a23105e0d2c05489ff1ab21ea47d587bd06c2280a417c0ab013e02bc50b8a1317f6289c31685f50cda28ac4658489011a022c047856f01a21f944bb88a3105e316c7d5482f813e285c509856f0f5215ac047882f1842160a501ca030d3236e267ac08f011a022c50b8a1313fe35647d5809f0ade0bdc71f4bfb9196027c05780ab06b22fec3164c5b8796281e17b831c9197232c50f87eb140e28bc40887311445281e6bc88cb8fd633d462d8cf50fd62064513866d1456204450b8a13013e023404587af12ae2e8c89386db09921f1c50383b3061215bc20c88cb21da0eaa893c72f229e122403286d12012027c50b9126a29f33d450b8a130e5e027c0478703119625cc2b54cf599ea453689c8a2e93e711844f9514b879e45262e787c8a28f20d42145145888e159a50bd139145e0fec0559139145e027c057862d0bea1fa44ba88cd1746285a8a1d0d51879285e055809f015e18b42fa91390cda28ac046808b011e17fc20c8a170b8a3bd463b8bb317d60ecc5038a0b0262351a89fc359068d2d3616c8b4ca2771bdc16f8770a27302bc055809f1b3f182431642478cee19f412386ac815b169c3e284b11b3d02a605680a906960db41b18a03140e113c50d820b0d32095289ac74108161f9a897c6f70f8e0a1c3b85123840a0cd2735c3fd0e9e1f9a6dcd13914352e6e023836d1735367e36d86d09adb0f342114d458a1214543b7466d815e02ac6dc87eb102a205c4058a271cd619b264fc4cf0b6d31fe3b286d297b70d645ed490190e206ca465c0af015617fc316466d945e19b4511476787b6327a336c3591a2501963368a1b00d21d9c89b80651456027c48087eb0c12205c5178a231ada232a480c09f015e02ac31648878882121a3c9c28908451d9e04f879f0ece10f42b787930ca6240406285830cda286c047808d0116027c2b78767087a1e4c329890101de3eac31b8887144e111c07489ff06d61ebc4ab8bf50cc207c45018067042a01a489480ad015211d424c8df5042e093a3c9ca1f00d219b43b39129088e286c05780a918fe12b423a879314461cc436e8c3a8f2719b44438a2700d21d9c89480af015212b423a87931a4f2c6c68bc95d1b591e4e0328a2b0c6e02bc0568cb30d0e28bc39788090f2531fe50f866d013e15bc0348767225210f42238887144e1e7c24c8583018a24040eb81dd18fe1a845018d17161e25743d7836906e6349c5034d178ece111c3368a1b00ca28ac04f86370cba1b6c6e24c7f8cda286c4438a27015a02a451186a7213632423b3c09f0ad519b6336897700ca28ac3258c7f0ece288c04f864b143e01945158d17101628bc89a8cca9a2f367c8918d168ecf02bc056808d011e1c543c7879510121d9a670c1af084931fe33689770cce019451580af0156027c46587d70d26288c316880b1a2d19b63258a1f0c6e02bc0548cff0cda19a404f88cb0d26129c511847519c119b667f864b143e18dc05780ad0152027c46584af095a19b423a86870e5e1cc463f4065813e0192641c151075d019605780ab00ca18b2494c6e50cbd0196032912e9197283c4438a2700d216242c78a1313fe15ac2b780e9087a44a4327890080cb01945078887144e182451785f51a2225dc5ee87af0b1235145094065a276287c4438a270c1228bc2fa808d0116023c2ff87eb142e01942b58f7d088e286c372903f1446316c3d78b2320a101964438a27143e284c2a485c50f4616344ff806512521d0c3f2897517461f245d983b31196282a032ca1f0f821e8c05580a9011a022c0338065011e006413b81090252039c71e8fab07da0ebc6418b64a2771824517864b1436113c897ca230fd618245178887144e17d462d8cec98e71bbc639511f8b8a1f124c3c3b30645221e034809f225e284c2b5843d227e11b450d913b144615bc06884470fd618dc05780a9011a022c04789870ca6240407480ef13fe))) (q (q (ReplayFast.packedGroup 6 0x201292cc07708d215aa92bd1db0add495610691110cf9494e241857ea39318148e452518eaa0ba43c7524f83b60754127474b861a0c2c4a747498e961d22926c0f10661492e2e285aaa493026c04c807702aa13343c382f10e460a923c3c7870efe0a92923c56f0ad605ec27e8076a48b16e42db8149098e01da7dfc2f707960d3446188a3063a03444608ba3106a31dc2e0879d0aba15bc54b400f87f61a04321800e85130f2c461896b12ee434421284c918ee0a2487b81631f7d30062118c010635490e3d4857c9cab0f7472a50a98bce42a2920c80b17c948ce6379233247f1f643eb85ef20dd003e1e5834d05ee1f9c4bb897512fa228c5d08ba3106a0d041a18c77099222a418e802f02ce13a4007523d83fe19ea68ac7431a2a32aa91dcfb7071548e65d18bb2a46f07f419752358fb61f5c919c71b20dd3f4e1f88fd2a46309bc00a522f8bce3ee2624c36518923212916c64115b548ae5d387dca45318b43c2862ea44f0ebc0d08154a44b06ec31652238fba48861ef921f87ba01da90ec7db0fae0f7c5d3521b896620fa90cc0991d11485e404921718de0f746fd5217901243fa692c32f1a4a0cd2881c81722051e4e14787928c4b0a2c312421986aa0c0410c9098a42b099c1d4521386960ccc75c52118ea61d54009510781d215ba032c065220d25ee032897aa2170194885511180ca444288bc065222d440e0329102a1ff019487f511380ca444a006c0650019381e0328e06a0d70194835506f80ca41ba5d3c065174d41ce03290729caf019472b4af980ca2be2626c06518992ed60328bb49fc701947f14e0580ca38127b3c0651ecd3aa60328ea898c701946314ea580ca3a92706c0651c193a8e0328ea2802b019400a401380ca004a00bc065002d37ee0328dfa8e4b01943924df980ca37e272cc0651cb1374e0328dd298df01946374c6180ca31825f9c06517e52c260328b08967b019459e404f80ca013a028c06500a12cbe0328b2e80ef019403b4b0580ca2c12577c06515dd2c1e0328b06a18b0ebc1d481a12189483e2a5854d15c948360f98b49051e0c6a905c0650bbe176c03b520981ea05e42b7520785f20d9456d5205908204cc42649298c7624a2901c29f042948064088be4a3ff19343278950a3fb019483787d923f70a8419a4f8d80ca005c7c651f989fa13fc2b951f780ca082c829867b09fa44428fac3fb158947ce5a78af3193a47c63cc8344a3df0fec1a151ed8f3e47327e9c3591fa547ae317863309ee151a7e9cfd30f5d16163048be51b0a0b3c20991830336161424e8632a3d320645f3511580ca44528f3c2a305420cda479c9032139216642c887281ab23bc47888f31092208c11080d5104947960328aef0da53e3e03280171f1d478e29185bf16f216dc8f0c17322f9477e2c091dd818a043a72dc40f07520b24402441d8352396a119c34f043e18e40f88661123224845798889114e0d04119841d0635476e03285e50bd201da3f6c7ed23b3340408a51d78bb616f2845c0650026005c84551d58dae1b441648274a3a7019400a8013002e24128e8c6d10daa194c8e7c2c704e943f603290fd0fad473603284671efa19dc33d89f709fe0a8403b51cb8a3e10fc26851c980ca131c03b85d9028616e28e3c311061e24ea8bec19f22f91e0e31787830c59471608f91c382ea06ea8e0c6df14d146fe0a483aea37b09ac36951bb82ea18b28dcc607236f120c2be51658d4245928dac3bb1de946ce026824c93370f3416f842292c73204420884910f6258c4cd4fd392be20d44aa8af312ae22d45d183bb05fe2ecc84e90191d6e0e341c584e902ba1b7c640802d038e3f4a85bc5ab0b4e064485b51b18d421e528d7c6070c163eaa8d6c10d012146ae0d280cea353233c5cb51a792ea2ba28d2c40505fe0d22882c19f019244128d1c5470c5520ce3e28833187946862278a6aa33f02fc09e519d95d220cc84e519b88ea32ca61dc451187534fe69f8c78839b0734130519994e2465e3a18a68a32b42748c9c8331d1946463a1809ea31f0bfc52f518d89e2134a8c5c34d1945462683d87c4a30f29f453c8a2b1495461653c81f11495460e0d28412a30316fc2db817302a545fe53e86ef14f1453e06e914ea2fb03240a9516780ca20048b387fca2f71bbc63b8a66a2f331dc535517794d6298c5968a609e9f01940098f4ea2eb07c469751738c721972874d0e914d545c60858580a2df05ec1f6516d8c361d6c3fe516b80ca005400b801312a512ae25584ad09ea11c28b4c6db0da239d2129c2c104a5459e0d28b2ea2cb01341295163859a3d060328f40800708bc0014cbf8dd232fa759c79f1d651d86032816f00ed1d7e3af809b0ec116b62a485aca1e71e648794eab804e3aaa4a3c027128d020618a80809e0b00e47824dc7869a371a67bc36919ed27ce21e89f297bf1e8c5ef511d8c7644727a9c3611ea536ee1b08dba9d4314a47504cb38c8232ca7b9c0a71ee53dd601d8f74a233194c88c4f8385063e0a86cc1d321b13e660648f98980b01946024f41802a3d028b0c20f0cf9457e60e8d2ea2bb101475b515b86f239e28acc3cb1a5f0d3469751578766430a8aac30f0f49454e18d832305fa038a8a8c01901f1453e1e089eea29b0eec847513986f238a2895c3511a11449e34c8da2a1db2d0461e4f1f81ea) (ReplayFast.packedGroup 6 0x2e8c5c087e715062afc562927314e14ca69948414a66729fc53682f907194cc65408acb010229ba997ca7b0dbe29f2996cabf0dbe2b12994c613265133ae17c8ceaa657190476389b296df2dbc4cc53298b7216dc0d08dd5264f026c2095325a52e054499092f8a6471d0c3f753219baa10ec04a531fa5b63caa8c2d18514bd4c761a98a70a63715bc96d9296a6331d0c55e531794f629e453f8c9114f94c561ba8330a6274b6c2b7531192a642144a7530f9e9e2de2986c21f16054c2e3d887a493d7005c00989eb08e14c0e0b8917ca5b7031c96b4c8f956a2af46478ac2a28339d43e3505b889e2b0273ece931595379624f84f508e52efe039807507d52c9e24c843908dd075e0eb9307002a4b6c5df9303164d2efe327867526012c9e96d81d71bca4c1c00a840f252e0e643ee8dd50b6e17d40a4830f05820b1c16783ef088e2efc73e8edd20b61a7c8a08ab515962af456187e90dba2c9a8a0ce7522821fa44bb8975123a2e8c32e87c726130f2c5335141956e29c456291411d25416e95e905b0fd24bcc4bb891d2585416e55b8a7114ba3a6c82d4e7d803a36ac73e92370d52118c03b92e184020a9273ec69d0f2213d42364dab8f6a1ec473e4bbfa5b64a5c1cc87dd03ae37542db85f5260e005420783ef088e4b8c5df8dab15952efe1ac8dad25c225545df8e92a5b7075c98392db00294c1e0d49305834216e297ace7525ea2ad296dd2db2607194c97552db812e379400c92db252d37960eb801d1bca4bec327867525fa4c0400a814f035216ec6ea84c704e611ac36986930ec94c0618782cb25ff09b40f152fd881e104400a52fb87d24be62ff85b6a5ef17d476e92df25e61fa44bb891d0cba39d497acabd0dba2b0a957cab7157e4abc56252c995964b2474a52f394a62abc4d992e99a0220f296fca5d15962afc5628e93043e24645a78b029d2b02bc52e4de5803a00646f2866908e20fa40398e950b6d37960eb92df0932379433a869b0d2e1a4c9748dd525d600540d492eb002a4bc60d2857ea5df29fc53a92ed8b1a28d2975c2cf058e1b4a974c3ef0b6e17d40d48015180a0b1c0f182f50616184c97387e912ee2f7475d8a5914fe000c53652e794ba2b24538836914ba2bdc5644de5803a11c41f492dd00e63792972ca5d15962adc5418abf158a0b8439883bb1a914b8e9658ac8a5c324645878b8112ba1fa43d78ac8a5bf0074235807309de379496ec1a9034216ea6f2c0191bc94b6e96b856ea5b32a0c53c844f14f94b5e0b78152a58f2e044d94c2d85f230b20ebc1d701360264963851f0a42361c20d52d58c821a22969c64115314b465638ac3157a296c967c731259b190469452c783ae026404d8aeb08351fce24c857c83af026c18781d720f20e943f9864f0cea1a5495c47f383ae00743f9869d08da13bc73652c39dba19847488a6903e229523f9c61103ae1fcc83c839925860e9400e85b70982147c266846d0d42007423687dd061e111c96352cb95762acc56389b317863a42964cb231d254b1e76e809b013200641f791b70afe15bc3cf810f045603d40f192c103ca4b1c55d8ab30cc22f0c4d952c79dba3ae43d7895712aa2fd45c08661258b3b6c3f352c38c2e2bac28f8d86a56f204431547f38c224adc3f952c195962b2452e8ab71d3633dc53852bf843e345291bc377246d4af655a8a5b14de08ce17b8232a5772b1468a8ab89dbb18e476e52b98456078a95bc6750c9e4ada0ebc1d72493026c04c8418964f2f0c32e47f387d239b211ec32f066a0dd407d41d7861e185c3f9823d0f4e2c9c30b87f3047a1e9c187801920f20e941cc81490b6e1e94260852303ae44a43fe86a324911fce3f984c124451fce2dd83990fb908f618787f30c9e19d495c907908ce11a41d2839902921ab40f18077047a0a9295cc7f30cea193c30b92b7861e026c95b869b0456078c1d285b8a56f007423584ef0b6d4ad61b292b385ee2bda958c2f717311fce3f9839920f11fce30b87f30d4a4ab624f862a9f7f4ac453647f38c2e16dc3f98617061e02641f784470982133428b83e920f241141d287a50c5a470c3b080f503ae06ac15282d3255a4ac47df905195862af455a836519213efe73a863725662c3c8288fbf06ca109a959c95d19f54ac65358a6914ce4abe1ac8c90a55b29b455d8ab315822b1c1e587311a914aae1ef8076a55305245d55085a10a244a953c077098e3a8a8dfd115237d4a960d2819f07614a8e1658418a5431b7431d8f9ea53f04bc4a28052a14f07c41b08234a003429c08a44018802400294ec5830b021494443529b843a4a663a38688a4cf005493350cb87c2432a743c3091d0d4a5e83c8dd50b794a563a58334a52717747b387d70e162e9c0b8817b252341e42de8dd50ae54a3e3a987551e9d4a361b28d3b15cd1d8e04b80990ec54a2e2a28632a5131a548fb52878f460cca942cad101ea15bc27d8dfb20de4a0e1038336a503042c7a74ed5826e3b5293fc36f1ded49f64049232a4f71b7c4c052799b061b7481e5277878236e493acc750719335e3ac8cd6a4e70f047255271913a0ab207cc57113ee03e2937c61f0ad549b62c68589146d49ae1e58424a4d30b043c852678026005c4a7526590f62102931c4cf23a949861708e10986f1b7c61b525f97660e342e08f54a4bb470c319525b8eb6)) (q (ReplayFast.packedGroup 6 0x29ea5b8ca7f080a4b8a57ac1f114dd25662ee8c5c8ff3004c0a9443d95022b1c52d835d07e22bd220dc49926b50e569ae87c918f237ca0ebc1d709f6106c3fc8959087610f45b89307258a19d46b4936b072a106297bc7390e862ae21cac2c1072a0232962c1d70ba6106c4ac8b71260e10f421d87f903ae13ec22384730d3a1a8c6b492f70b820fbc9a492c4a5bf180429552c5a5be4bd476e92c5220e249499e534987ba10643ec937704264c2a97bc3ef161201dc0a492f70b7d35a69c387a7270925663fc841b03ae13ec4f589591ad219a433a86991fe6482c17893689ad3075c65bc4fb0ba611c24acc1d709f61fe44f5841b07de256433486750d323fcc90582f1011a0c44187934885e3103c3d382f1072a1e924acc1d709f61fe44f5841b0b82111c238846d0ad2177490586a325ea32dc6b48959257a12c43e293639dba25ac4b6891d126619745578e97156132de18491151ce20cc410087b3196d35a697a83ef258a4af24acc40f0f4e0bc46b4821312b21e92109c309042535a61ca87a50caa099c97e82a50c2e0e642df49eb8d221a7423647f993d61fe433a841b16e24c1c21e843b03ae13ec2ec80771ad24d8a9bbc2c705820a929b1c5ff0b7e0e941cc82a5058210626b4d3870b7e0e8c6af47f9883627ac5b893771ad21fe25b8c43d08761b5c9758ad9074a16fc0d493628ff3075c2eb841b13d64c1c0eb8de526ee10f421c843b0b820fbc22392f50bfe1fe476e92c5220e2b0c5b88aca8ff316fc1d1840f002e1fe429553898cba2c3c5fa896d127e1dc45618c7915714e1e2078617002d4e162df83a30f494dde0eb85d326ed4e0e13586d6a6ef4ddc2eb81d6a6ff464452c537783ae13ec239841b13d610ec21c8de526fe1a842e084470bfe16fc2ec83a500ee2bfc9bb53818a56005a9bbc399074a0fbc97192c91dba0fbc9bb92f305820a940f2866112322c3c5a7895d12da4cf40578c7914a94dfe2078411002e185c3ab852a9ac32adc5628d6115954df634a86a108d94c1e0d49306a5674acc52a52e794e20bdc97352c392ae2fd4961537b9f3215fa109c30f04254d7e3d1865326bd4de636b86d3099a1cbc3f39266a6ef10640d281a90afd27ae0eb85d313d54c96309935b165e3612738c3091ce127ae0eb841b09f6317462f86690cea127c34d8693264a176403b89eb26d34bac13586d30dae13343b249eb8bae17044f5936925a13a867508ac693d7175c1849115222e17fc19a881b13d60e0a9bac1a51e9d4d1e5648abb14b24d1c56053699d423aec4ab935797464d4663b9368a69b2c241ee8f66a64b1fec0eb4ea1957629645608a6d1cdf1b7c3988980872b0e841ca82a493d7049c31947fb8c264c9220dc1d7269a19a49a892eb083600744f58ea10352005a20dc7fb26a24d3433492eb1cde06a420d4e6f8ff64d449a6866925d6075c737846726ae106c0d284870afd39be62f849925e2106a3fdd351269a19a40eb87fb1cdd4d861dd93608ff716bc3fd86d0a6e729fc6aa8a6ca6e30d7457b536f8f4a3a1418680909cdf4d449a6866925d6075c3d587a513d64c949058581034a032c737803e93d7006c26789eaa64b4c9462f536b8bb201da997d36b265e1f129a8d3510c2610529acc61100294d460eb935126b14db654c89b315414dae6aa936994d635bc534536782fa05fc19a5359a69a075c9b393690bbe119c9ab848726b14d5e04c9356a6d3075c9b385df269a119c33493071b0e3eec6af8d510b7d4d9e0eb8c5f0932361c2ec9358a6cb078c04953638a52005a97dcab30c724bea737c269002a194c73753619aaa31d663a838aa6bf033c0484af595022b1c57a8a5aa6bb2ecc53c4f1397422f743d78a7f1e2629629adc7ab0c2615f29a6d34d082949a61679268a6b34d542bf8dd5034a4d5e04d841aa6ab15fc8be85bea69b184c9a6535386ee1aa29a6c1d7269a4d4600d843b13d54d360eb84fb08da4c9624c8d86a20f4bd48835307813206846ea85bea5f72acc5638c73158127ae4f585bea58b3b743e2896b12ca24745c08e7d0cba4b12883cbf517461f1464749eb82e606840a941d7a64a075c33492eb13d62f249a84e71a22a0cd20ebc9eb260e075c20c49eb8c264d420ebd2fb260e27ac99281d7059e4bac738934d0f3e402c24c91070ade47742c1535193d64c940eb8c9f16264d3e01f80430afd1fe63fc87a4a69b1b541d285bc9ce30b3c56c809293d727ac98393250cd24bac20d8e71260e4d2e30990089ce34c944f5866925d639c40d48613083539c699289eb0cd24bac0eb8c9f261e12649828e71007e15fa738ce7100254c3e99c934d08d527ae4f593070836075c992930713d62bb489ec0170026010c9875009a62616e24f5c1d7264a27ac16792eb26962b64804879f0126126489e856ea5bb3fec4bb51d1950629c4590c7af05f22c8282dcab31592416c56349eb87d24b749a589eb0b6e3a84294913700ea47424f5c3e913d616f29a6c07523a94d2e1678eb523a14d264a7894d003e24249a3d30d265334044d94f9ba61a0b8439886df1f354c960eb932526514d1658993210b6d4d0e0098521226149ce53f8abb158e2b049398a6ca6832b2498e87aea67f1acc1c5533d957a20f452d533b9532392c54d511ba236292a99cc4ef087611aa99bcf4f1842161a99ac95712aa) (ReplayFast.packedGroup 6 0x2b2c5628a5d1ea629c2a0ec1db2836411407780f70b7632dc8908463093e2c9c0ce87b1281e4e4c7368e8501264212a0dc5bb07d2317497c50a192d6259467f8b8115d2446a2ddc1db0b76428440a9292a83325dca0bcba1231516ee85085d30b7550568c78a811586296c53792e3043e1ce4574834f1a09504e525821f07f637fa9f8c7a10f660cca9d1ccf3149116ee2dd81db0d2e1a643488669164e4e8c9f893fd15954fc682c93f101020eec53594119da62922a07d395252e3754a05c09925b54fc65258a8314fa297c53d873924f54e8e4cb84870f52390a98dc0811bde29222ddd0a103b61a443348b270b76343c7e5931a9a1f4f144cb8d0e8b77076c334869121421a649d185bb1ba941665418ac520b229729d1c7a91b1e3a14a0550a183b619d43348ff30d2e4ce462f866900e642840464b27964e4fc420d93a2a30f461c52f53a3a01611b427d93a2a81b416452953f183b6075c34b93f0a8172424482801f20b2254a593d40b164d3d4e3778f52a817076c34b87a70cd2317c99c86751fe601cc85087a4a8130cd4197837901f542862de8fcb1aa11fee3d3880f2141076e0ed85d70ff5500e07f857ea01320d477147fb83b640243fd86932805501e5d9896b28032e846f75193a3262eca3fdc7fb03b650045648ac10e722b1c53f85c118d5501653f8c6b98d62ecaa00c7fb03b64024a0094038ba6317a9dbc72f276d500633a84670d36127c24c85c11036500c2ff94010afe05f406280fb023e18caa01ceb90f5e255c5d1938b2661500624f84990bfe1fcc2bf87a106660e0c09186328ff7075c0ed90090ff6119c9f84def843e37ba9f8c7ab26b638842938486a7171f249a5c3bb0796297a98fc7c90f8a37cc36f8bb314f916ee04c931a83b74d2c0ed87dd0b764fc494b938b0b6e375404c931ea7ff3ae49cb87af12be20d4a0093ff149550060408a4907ea49fa9ffc3fb24fd4d2e80481db0fba16ec3348997090e4c0a2ddc4992605076e0ed85bb26364d2a9fed33d1a024e1a9a5d00926961a4c9f853fb94fe2aec52c87431de620f27d7ca7b1f5e29529f8c5ff27e14fe63a18cb319561f9401d93f7856e14440ca8f64a7eb0fd453953f382c610a29b7c7e90e8635a29a5c5bb03b64d2c98d936ea7d7149424353e7a7d62b229b7d3e726de11aa9f8d3390b6d4fbe36f8770a6df13d49b753eb945a26f45418ac51fa62b2a9f4d17d0b714f7e53f8405268d4f6e5628ac9157e4b3c52e51c3a38618ba9d0d2f717f14e5e53e808114d54c3e53d808114d14706064803ea1c74704535507987e22a0a2ddc1db013237547e541dba1c6402433485bb2696076c34a867520f1438e80486690b7611a40ed86950d2619d49d0809704563f2c4cb84870d9a4e7c0a6819f0122438c0f145798af2033a83cc99720f21b4c9d28bab27aa3aa413287f8a0f31cbc3aa921123a6499c7c78f8d15d20dbc5ec4b458c0a16e49c881970ef21dec31845bba012076c349866926724c3c36886d70ea63f2c91841dba6962d1480486750cd24fa435685bb08d2265c9c98487272e1e8483c81db0196160a0edc31327b6077c0ed93a505860a949ef8fff00ed4e5e9f580130ade4f14076939700ee1b3416182a4a7d74f4c9f553ed81e6495a4cbc4cd132d3ebe17f835d1f5d4f4e9189364932713344c9536f903617fc31545bba67211ac98786d10dae4f1403980190b7602643b253038bfe4c0a4e3c2e1138d41e63d0830b061a4dbc9f54b4587ce2efc9a590090cea19a49f4846b168a1e84185830d26de02549f54b4587ce2efc9c98b4521be41e49e953eb81264f6a9f4d34b27cf206c9f353038b724c0c2bf53e78bfe4ab29c9ce6d0c0a4e4c2dc4e6d899a39b29e9d36524620a549e953658da6458c9b28764a7cb16e42de86171ba94f8e1c5818f027d4f8644593cea7bf01441c0824ca28f0b848a3895ea79f0e441c682b304c14d2e9a586190b7240240cf8099279e119c2438b78a6974d2c9e753dd8026051c9d98076a7b73e3400a91d322d6007c45e88f71fa54f665b68994a7af4b5455e53d580e2051c9e9c09304e94f4653f8a5920b22b029e7c6130f5616dc3f99338a79b49940fa53cb85c2294a9e4c2ff119d4f1e062803ea0af0e0c4e945bb82a648c429485baa01332dc8048605260e16e424f9056a01317fc8045397a78a131c9d286d304ca4e5a9e2c6d105921b5a804ccb70b6e40241f453c395d229e29e0c7391d1a29f2842c0132109358655b86391ac142168b58015210a499a9dfc22703c54ef65178a6a9b3b004c6ce53bba74a024a6ced16b002a244c6ce801ea773255c6d653b795022ba45655393812e1d949c84e898b6e13342b790091d124e4a9dac41b0d494ece3ae82650da54ec656e8db8a75f081c19753ad869a3efa593cb2726b54eae2918dd4a7530f041c853a78b06031474f53a58ca648c436953a3a72a15ba9d0d391273f18142dc5391828605349c88076a73b45f42bf539b843e40029cccb2316e94e5e03b827501da024a9cac5b7034616f29c9c5b920121d8406393919e8e02429c7c909120a25449c6c35907e22bda8c7c2f7231d4e2e94b8f2b0347068c96d4e7d956e2afc5658e7d15ba31e29c3ca81258a2af29c2c3f514f14d2676d8ae8a60f402c23684fb0b6d4b8e1fa8a80a58b1d0c5744d6987ea))))) (q (q (q (ReplayFast.packedGroup 6 0x194c9e94d6789de27ac26680930eca1b4c334931088df343c01881db03ae38bc23783df07ba1f5c03b87b109de44c474f446f83ae076c717846f1a1e184c0eb81db1c5e3eac9b28fab03ae076c71789170a4216d46b383e90ade0e6c0bd905f0f493eae0eb81db1c5e00c448b86690d2e265c9609339073616d41d88c3104d6417c0bd8bb488df343c01881db0d221a74805846f0b7a0e7c36a87510ef2381c7d54d0f83b6075c63f87dd1a1e2c4c922803f008609ac86d83a89a1f184c68743a7874e1b5a687d33703ae076c63f8d0f26864d968989310a68716d41d583112621343e99b81d703b631fc3348d0f0b6a0eac188902aa66f075c0ed8c7f00621f747d587a7101a1d443ff4fab80621a440ed869d201644c434f8917012a024c9838fcb1f5538be88c85b512b1359e3d185b51acd31fe1878e2e96bf4b042da8959132e17d41cd83b104d609c403b817b18fe2d7c9a14c7f92a24cdc49d439b86220e6c0498c7ea38f17d4a1285b507560c448e38951266f007c4a78d1386a6344a018c5ff00614b062de839f0dad256618789589a234aa403b4b5f834e033a018c03103b6245c0eb8447162616dc2dc9245228613bc266814f04d6344482492c126fa4cdc1d4830f238e2544049835316bd4cde135814f16262ca414f935b26ca194c9884b5f96be3672960cd11122e00c40ed924504d616e40a785b7099a075c22386a725820ea461582130efa0a92960cb1316520a7c96086531c1a3a9c00a52c192a224ec48989091d7607c49cc4d118062076c922826b0b72053c2db84cd03ae19a433a8d110d2a1a6c96083a9054a1e841729336a58316dc26685b9029e49141358b131652357c9b24d1183b600c4922826b1626075c68883a90f420c3c8b1c043007e161a688c03103b616dc26685b9029e491413586690da6458c33a891716262ca4618943f12a23aec4aa8b811a221a4c9b287f12559344604986690da61ab43a8894f07f64de2113c22705a100c62ff8030964f1d0c52a4aeb956e2afc6588aca806300c457581db164e0c3c6888edd122e075c22393071ede1a8413383a907660f7496092f3257a32c4657403183b6075c48b8d11164e2bac2ff8030a6b30ea41369358a6c74bdc3f24031861e111c7b7826707520ecc1ee905b1f7e4eb40184aeb964e34440ed81d727ca053c9b193b50d42402c57580150eb209b411382e905a14ed6688841b0d554d8e68893b4a0a32aec5638cb1156500c697a803120a13bfe9b191409b43368475d4d118cd219d45938d110d2a076c77f8f2f25f14b3e0a483eca5772a847a0c58d148d3bfe18785b71ede3754133809b257134460ed8b27122e075c9678d110fba0f742ff8f6e9a2319a418786751dfe34447b78f2f1f963d0430892fe9e83089c3088f409edf16dc2dc84ef029201da688c30f04ce50fc1d48217076645ac1ac942f0f5e4aec4ae895516362e046888f6ea85f0d643d7895712ba25545ee8ba316362e04a17943ba5ee312aa17ca2d137a27e45388abf159650ec96a4eff8cd20c3c33a86ad08ca51042fa8f2f0b7a052403b826707520ecca1792f71dfe3a82a20c30f0b6e16e46ea8149013601dc115943ea59f076c3348b27061e357a8b5cabb15824b3c5634b2783b6245c9a285f51e5e44c44a8893b129a0d4c593514383b649141ee87dc9f5717d49a18fab24ce45ac8a18f8e995f2aec5578a69195e29525ddcccb0e662eeaa1fc26703c550f655b8a5d046629c2958cac525622972599c6df1666392a11dc23b05a12bd657a8a5aa87750ec71b8ac4a8771f8c1445439925e1af271bc3cb1c95256613983b0922f076c0eb830912b2245c27d85692416445471b8e70922f25642b7912103b6245ca1c88bb03ae50ec805846d260e475c3d48611090e3e642c152f387f64bcaa1dc0ef01ee50e418484632876445403b87a707521e94133826b0ca950ee18484630d3a445403b9215262150e618486690cea11a43d287b3222d4ade2348e70922f25640ed88bb03ae15bca1c891720164be248bc56f287603bc07b91210612127c23186a1256e445403b83a904d6099c4a8894d268a245c484894f0bea0dcc780543ba87203bc07b83090d4a118c88a8077075209ac13393110c064d12a1cc0ef01ee0c2433a8469222e445403b834b075209ac1338951129a4d142fa8b278c063c044a7495983b6075c4ac84fb18ba317c88a86970d26351c0a88b26a86f1cc466a543597464502658ccb11d2150ce248883ea863293c8c88a98a5970fec96552c9a5922b22a17cacb158a50b652e8abf265a1cc493052ffa5fe00524acc1db03ae256497c52b78c064adaa15c5b70bea50a61ac8bf8a84f446404a94258da24f143b25423958e508654f941f8b122a42967ce4b12d633fc5814b278cea0c2434d8465222a39c41d48d470ec209ac133895112122534967801e92b30c2427783e9222a19d41d48d471ce205443b0826b04ce4c820edc1db0b762c9c4ac941d902a1f5aa0dca790466292a98dd38525e5461e55a8ac314b63d4e39c809e9d131e843d993f1053e0cc265bd05915952c9e0ed941b208a16ec65b8b270d3a3a22593d41b208a16ec65b8b271d13402c9ca4b278b76506c8228cb7281e2c9c2dd81db0d4650747a9941b08c632dc74485f5187a50544bb8ba12636461a7a9cab71506) (q (ReplayFast.packedGroup 6 0x4b9c1ac87af12aa2e043f3919713664aca20dc29f07d90b96349942300621a5434985d50bb201dc172841b222a0c2410687a5066a193432793c70b0e3eec6148042883700c434a86930baa176403b82e50b8215f423a8fbb0af625ac4bb936f0ff60fbc20d47fb8b7611d42bd896b0f920ecc9b785bf02a20ea43d1830f0cfa010c1148f3d053212140eb82d10e5e34d22ddc5bf02a2099c1318043090a075a2bdccff17ba3aec1ca8ac88a570a7c1d6446f8c9a193c01f42e58b821e7c3d0867d040608344d3829f075e0ea40a885b3034238f41f782e5157a2b1c56585bb1d750b9602982e4883726cc63b8a7085cb0fbc3cf837f08324b9c79e8093088a11d42bd812b1cee0b948cb83950e864aca1caccb315750b9679e92e726fa32cc9b741d7802e053c2df403183ae17fc7e5803109f6106c3f9847284774c6c55b41d7883600c427d904926b63f2c20d83e9006213ec2ff83950bc641249aa8fcb08360fa401884fb08e217fc1ca85bf1612379489b904903ae0f749c1814f08de1a9c3af852b002e0b9411d446f9f96106c1f4803109f611c42ff83950b7e053c58483dd08e6379482481d70d421f643bc933708dd0e560eb88db0ff6245c7e5803109f6106c23988db0d464ae4238801b226e0fa42ff85c1088e16fc2ec81530132509473e93fd25ee42841ca47f38f521fca48bcfcb006213ec20d88db257211c46f2913707d241242ff85c103ae111c2df85d9029e01dc9c1875f0a56005c131875f25ea3b7473e910725ee249449f8689042e0b4416993890ee22ac246dc41b006213ec824935b006213ec7e5841b0bfe17641f4904911b64d5248ac3cb14d9236e01884fb1f96106c89b83e908e217fc2ec807727063b7423990490b82075c223857f11b6416c88393b891b716fc7cc801d0d424b2411492cb25e64b7c3bc928b023e185c95e92c31d751e1e20290788f0b29ec6448a828b771d0c5c24503974a36b220dc41b0b7610ec2ff80310872140a3bed4051591140e2df81732739106e281841b0a063f2c01884fb08d610e49ad45038cea19a47e585ff006213ec2818ff30872490a281c0310bae17fc01884fb03ae140c03b814902fe442c1d5830f062216fc99084cf1d3d140e3be86690bfe00c40eb85030932127c22d839b0ebe1e1429585b3257d1e160eb80310cd21df4281845b0736245c2ff84fb0b82359434d845b0fe64d3c3d092d127b6099c97b83a907664df43e4450383ae00c42ff8fcb09f601c499c846b0efa19a49c192bf029e006c21c88db0b821654356942326a2140c4b592f717ba4d02281c75f26a225ac4b6896517ba250c5c09341187a1f9c8fa8503002e098c17282d10476085c1d9942f22d5140e7f487e7032a140c295852d0ee61dbc2fd90310dbe24544f4882c8efb3f2c2ff803109f6075c34886950d261df499c846b1312007421c910b1f5608a40b9814f002e01dc3ac82e71cc11df633a8fcb0bfe00c427d8693267211ac00d84390b7e05cc0a7807711b61df41ee8f670f0a1de499b878691b719d4738911701f604842bf477d9f9600c427d8693267217fc23585bf02e619a403b9383029e10e400e86950cea17040eb859504524b7c397877d11b62b2c99e8d012685236e9be87c90766236c152537d92d625945ee8b8118964d0246dcf3d0856095c13188db0a06005a79ec92516362e8c4ae8ebb18ee29b246dc8db1592296441e8aba91b73aec4ab8ba3125e4dbc32092d51e7a1a1c35f84bb11ce236c9bc858908f94de610f8a4ea6df31dc53452df8b7e053c9b792df1cc2005a96fc53d25bd4dbe3c482e727014d9682492428c2f39c418482930c2d4d661f88a809f571d5c40187850a550e6e9c1826b0b6613347d5905d07360eb29a1cc8915794cde1319380a58316cc7dd910b0af94afe2df8fab20ba0c4499052b98d221a74239521f852a1b5a90ac21f14a9450e52e8abf15064c3458e8deea283409c54650dba6fe2aca7e5c5d300613eae187826707613dbe66a8a5a84270e7410982a49dff2a2454b858b147938be27487c69a1f0fc453c4c95a5ee50a2575d36f0fc927ae53181f1149d265e3ee845d243d11be23787868c2f44541d4446f84260ea2018c03108764be211dc26304760a920edcfcb132e4f1400b40318062076c48b844708de38bc1d986170b6e16e49a28f6f165212c42778dd5073e0f7414f89eb01362bac98392f50d463bfc95e4aeb8cd21a6495c4617806250740ed8e2f08de3cbc2de839f073a05247e58031122e075c6878aeb0f4e185c00a8d67192a07746478fab1ce611c27d5cedd25ea0ecc2238fab0d46118c03b829b05a24af4397914112d6247467f865d20bf33cc5294fab9ce611b26b3c6690f49323e3d3880d1bbd2bae0ed80311c5e11bc79785bd073a0ecc2fa84471ace3eac76e8aeb25ee1f944bb8975123a2e8c8a08c8e9f5719a40464d6788de076c48b80311c5e3cbc2de81491ce627aa687c6131e5e17d46b38d0e9c5f11bc01881db03ae1f7471793451ede0c3c90a4e2f8c263cbc7e58fab1c5e343e79791310bea25349889131129e1a646874fab9e5e3f2c2fa8d671c5f0c3c9ac4d678d3e44c44a6894f1a1f4afc484446f8062076c0eb8d0f08de2c4c2db85b9248a450c594814f073e0a7c6b387a710022014364930a9acf13bc4f584cd1ace) (ReplayFast.packedGroup 6 0x2454725457986b215e43d78acb17064d0a2bcc3590f5e255c4aa8bdd0af22e041fd8b8491b725ac4b28bdd17024d0497b87e71b5a264a2bdc1a90ce61c0c34a86930e2e1c9446d857b1ce2445c07883828af717d436d857b13263ae43d78da112ae2b2c6ac8a7093270fec56448db8292236c18493670b71236e46d89929a23482c2dc4993829216e40a492c10b7d0e6e2df8fbb26b5083e1848d5e83a31d5c40141a9806206a40e8864b0cfa0b9410789931bca0e6c5848fc307be01dc2639131284d0e6e325829f26d20e6c7e149938c961a543bc89a70da5083e9a687d683a306a40e889930c9a193c4a7820f0d3636dc5498ac90bba2d7e2c48aa09327074456481a9006219f40f282e514e2083c1048b0922ae1f72107c1d11a224f6a0e8c1a903a2083c8ff85d71b6d083e0e881a90bae22ec6db864f0c9a24ec1a98b5f0bea3afa0e8c1a9006219f40e8899303fe082458487d70fba0f7c03b820f1b6e25424c9c1d1157606a4018867d14b20b944c941d1835200c433e82e503ca07440ff820916121f5c3ee83b307be01dc10792bf1b6f17fc589420fa586130c3118f6a83a306a4018867d05ca344497b875f0d5a269c107820303a22c243ee83df1d720bcc03b87af0a7e25542808b81098236dc2d7420f8cfa0b94107829f1d33175c3ee4d11a20606a2641d3c725392d7e780894c932729b4335c361043e20f417b8b1d213116be18783b105a2053c00a447f8622320a172c8bb041a2c220d4c03105ca11fc325866b1a2216bc6f2894f0622054474c8993284a131c5af92eb0352499a688cd111326509426385b5099e25441888e4916bf2d7c88a83aa9c934bac0d489da8cd7192c187911904e619ac26384cd0da6080c03b876502924bac4ac4d119bca3a644a845af88fe192c17280311c9219f4106928b1326509426385af1a2139262ff8e4896bf264ca1284cf0b6a16bc263895916be471a724ce4905ca11fc32580311bca3a647c3934f03fe3aea724c47f0c960b94018895517023e1c6f28e991c92254ca138ac304e6080c2638739248a01dc3f383ef21cd392601882e508fe3e1c4ab8ba30c96379474c94271c92131c266827304061b4c92280770eca4bac8734e99862205447508b130b7e4da497584c7099a01dc95a80129c9300c46f2893b012a024c3b286d304d649142e08c769bcb133c22286d10a4e5092335d11904e6078c26686d3059a1d9223fc5ff08fe0b945648acb192a29c4724864d0c9e19ac2bc894f12ae37943d780750696445a724c47f05ca2b245658c9514e200c496f867c992b2afc56287310c824cb464a8ba31c6d3256492893f12ae1a1c3b787af091e0da4549869b14b915e655f8641265a2b145d1892f1ade398474c447f85ca165497b847f0af218dc72485f526c625dc4ba897919fe24bc4a18c95136a27c45608ac7157647fc1ca8d150dbe02c435d86bd0ede141426b84330976071c7614c958bea3252724c30925ee4b9c7244b9f973e1f9a973c66b0c9e0c24973834b222e01d46f28ebea5cf4bdc3d7895517023afc3f383ef1d4115e623f933705ca00c433e820b0d5a081410683090f4a44dc97381511aca0cb42bc52e7861200c49b58d650b7a4b9c88a536b806205242da80770a7e140299bc47f006219f417292df84161ab4102820d1bca4b7a990d20b0ae5379618481511bca2c4a96fd2df0b7216dc0a4807725cf130c2768043007a129a96fc3091bca16cc9a789898902111223fc47f0d3626242ff92de9c932b045638abb23fe3a8458983ef0b8239243f352df8f3e3afc0a885bf25973eec2be4ebf8c9e19343cf846f0086161a4c4c47f006217fc75f867d03fe44dc58985b90b6e05244c452c38b7216dc0a484c300ed4afe861893aa21716e42df84f1221541de04a9076a57344dc2db4f8f957a34dc5614ebf841219f2730c5c1096216da295d2f717b511fe17292f71cc211fc31b87a30a56054475083b1075617d412b83b326c625dc5ee8ebb15822b1c5998aba8a5714ac8ff4ea182a22c4c82e91368a57193c32686371a52242223fc2e51cc200c423f814f0cfa269c295830f0761398697b8ebf257111fe95f803105ca1ab423f820f061e269c1d49063076111fe4d392f70ebe0a6414f82031d423afc1d4831104523aec168895d163611fc00b8e611f1d11fe23f8094a57f00c433e52bd9746392a95cc3ef268d3afe1f78ebf0fcd14ae4d3852b041d0b962ff82e4a56b069495a49db80263e32172c2e50c9600c44ed867d041a4a2a95ac17d019d276e4ed82e4a51f1cbc7a3528ba26e49124edc64b0d261a5401889db22d7428457f86d3090e15f42bf87a1254a4a3a62bc75518ad44de2ea936aa20f0fbc1d65077802e3d3c83b50a1899a1d4c368501387a2404a7e5c7e50e8640d2172c5ff05c93eae1068e7085cb0b947b3c0311e7b174c2b54e61907a253271ec7a10af937962df84f1222a35966a383af058e09da69ac825111d30a69fc89b2970b1f9c8cb89b3122f28744f489ad05122af2172c2e516261a4c01892f90b723eec0a4891706122e142c38ba588de1e925c2c79f0cfa0834102898980ee130c9a7491785ca16e40a4869325f23eec34a80310afa1e7c3d0867d134e106c1d488db87de15ee2bd87fb94b62b1c95a8a6e8af74b9c2bd8a59157629b486a89b28af7))) (q (q (ReplayFast.packedGroup 6 0x101434d864115d22a3c4bb897512f22e8467f88b5125e250c1ca86891c623f3c23b8479044a3cc47ec86db174e1aec2f184b125f13f661058ac1144a27c44da85950cfa47fc058882511ce12ec35d86e3240a0e341d98e989e6329fc51289b514da3b9e17f8ceb2316063405d8ae49d872f746fe4e4395d229f270ec5791bca386e97b835917b21e1657487849bcb091c0d48ba70bc64aa26e2c93312f115eea0089768af3091c38a85d71b89091e2bd82470af24f9a634c5cf0b9a3202614c5ff0afd2be61dd9260848f091c2bd8ac10e7215e453f8ac70d8e1014574897712ea33fc5d188b51c622be4614820b18d2192c33e86db213931a653f873915d225d44978ba3158e2aec32086df0d7612c470d92f8985329fc5638ac1144a26d49398a6d26e64064357864b1b7230b458c84e90db6057412b86d30dae211426688931dcd2be6123857b0af24f4456346678416192c57c867c848f15e42bd824709121a6c3338dad12aa2e0463493c10fc60bfc39c937114ad199e53e8a4b18521ce469487af0f3225744aa8b1b17022bcc3334c839a8a14444a08cff1965280e52592cd14f5091e12385790af61b1c356820b1406192c79d867d20e63ebc5b094210416192c33e8dad0db6255c5d1909c96c329cc2c48a749407280c5b086db0cfa193c326879f25ee2ba44bb8bdd0f5e0d2c641928696c3280c97b8b61157a2a4456193871a9a25dc67f848f19652d8650192f71c3a1ebc1a58ae912ea2e8c3e387c50766170419b832f272a1e847dd8e42940729cc2c4858f14ea2b4451a42478af215ec12384890d364e5c8c78eb91d7625744aa8b1b17022bcc33380810d973da4574466793aa282452587391a52087c89a90bd0fca190c346851116c101a65fe8ba31b7201a45aa42478af6199c2bc86c7048e463c3258dfd080a25545c087e71ed23cc44ab8ba317ba0f046dc86db0d95091e2bc918f0af615e452f83530f5e255c5fe8a7d0e722fe42fa86ad0cce192c363824714ea280c33e8f3b0e1a482c6888d098ec215ca501c1e504120c7c9059004848f15e42bd8a7d0e72297c1a987af12aa2e0457990bd226a25744a18bf9141227543338595048e1b6c6a28f64848f15ec1a987af12ae2ff4356864b0af21b1c6f282470cfa07940ff8249063e342448280d1146a042409546678af215ec33386c70d3616545018dfd1c3b4bdc6344dfd8f5e37f42c48f3d1c3937f61a98a6094074bdc4ea8a09150229cc53e8a7b14be1b7c1a987af16f62fe499a8531081a102c7b249df8b1a28ca2bdc5790d8e1a54349857b0c961c0c4ef8a8314ba2a4c6fe867d03ca083410291d5098e133c03b874b129e051c07580cf01fe2b2417f821f06ba04245018047148d37f65658a830d2a1c0c32586c714e20be41e0867d15922974538836903ca37f24efc57b0e06192c34986950af21b1c4ef867d03ca083410291d5098e133c03b8ec314b22a3c53f8951061a051c07580cf01fe0bfc10f81091486011c1ad8a029d871b1c4ef857b0e06192c33e820d0af2081434986951d853c4e17f93709d87475426380771f5e3b0c527858914993b0e1ae91d5098e01dc26781e51d8610147894faf81ee4c827c3c1470b713c4e8ea84c700ee133c78989770fce1fa439785f50da64f547b5d1370b713b0e5398a4b120a30a4186814701d6087c3d780cf12ba2ec40848235008e28d24efc5790af61c0c34a89df158e29b453f82f90782192c20286cb14b20d3c78946cb916e25dc1c587e704ae1b2a4efc5790af61c0c34a86c713bd2c661e082f907152bde2c78a3293bf3aec4aa8b8115ee192c4ef8ae895ef463c75c8ebb12ae2ff49ec895515e6257458d864b13aa28245258a5f043e2bdc1a2840b1632277e39789de96332fe4344900f0d1a3dd4321882101662c6418f457b8af21a542bd8ec315053c060d8883e9d8729745648db785fe4e322d8c58f148915ee2bd85790d261a542d84da189aa01da2d8d3fb0b621ebc756835d149a16245278c958ba64482614c35d14951b1e33880308af715e434a85950af628b44de8ac915062b2c55f8a5d14e20be41e083691f221ebc4ab8ba317fa25246aa8db91e4a15747e084e91f2915ee2ca857b14522b1c55e8a5b14de0da436387ae8af715ec3338abb14da29fc20283c1136617fc4ba85b9116a04c499946c792ba255458d8b811851199e75d85b192ba255458d8b8122364b147d7457b8b8215ec5418acb14e23f649a0457ba7fa15ec75d8abb14da29fc3a183c118d915ee4ab895d12aa2e8c58d8b810f92446c57483c1232d15e60d486730af21c34839857b02920c2488a93670d8e0eba2bdc1a90af21c3c2bd86db0b622b045648ac714da1ce45648993010a13222d8c6db06b21ebc4ab8ba30b622b2c2648a708b630d6489b87af12aa2e0461e85f5248915e62bc857b035219c433385b10d3632544c99346992b325439484f309fe4f6c97b942a992b0c2403a925507ae0a5c1a583a907de4f6c5c1c7af17062e122d8c5790af606a433986710cce1ab42d8872909e613fc97c45b1861201d4038925507ae0a5c738837508fe0ea41d780fb029e106404d8547192a16c42b54c95903649725c2d2f70fcd236e49786ba8af315ec46d85790bea2e141ac87af12aa2e0461e8acb192a29c22bcc8db0af22e165608ac71576) (ReplayFast.packedGroup 6 0x16ce2a28eed222a4afc2d986050c02276c72482710ca6194423f8950a5c32b1c01885f525c2131c2a085010b820d242df813125ce29fc1fa83bb176631ac4b2872f11661b5412b838ea5cf44640a88950a5c32b1c54e85f50b6629fc7c685cf0b9a15ec962c3bb07ea1abc51289f1136a2f1c3f3874f258a22ac6f74add9f662b7450b52c597ea22d47d988451046224c5708191039b0e3c0e6838c9f1b501c53f45b3a22a0c242d98b13193e16dc4a884cd0ca609cc62b83af029e3e322d9d13704d62bfc23f83af12a216cc88c4d598f5e35644ab52b5a41649124c4c26925c10d2632884cf131101be0378349256a1c243bf87811cb2482c96252dfa4164b5e07b856ea58b18d40ba9044a56b3d9c1a44faf9f5e01da955c0a3014a109a61bc5b9193e37942b9939125ad15b62e98b8f21f648a47368c9f0efe1de40b68197006230dc0dd93a50ada03a4021434980de3e841a452078a0e1a1a676d2071caa4aaa5f4d06f0fb90d261a480d519da2fa45294ced869233b452d8a4f140227344c883590f5e2fe44ab89550e9a1d3c5d18b81142e4ad43f452c1818e0cd2676c35d069233b295fd1150612481e1d583a90292481a95acba32172407a1a4c06f1f420d22930c2e302c13bb6383803123fd0d261a48eed14b6293c1ac8a01139a26443b485951eb31ebc4aa8b8112ba2c6c248895f106a255c85c8ba32296285c7ac884510462f1c44e8ae105c6062c2134a178df6285a776c0af069225745d892611dd94ace10e874f02294aa6274865ca4db1634522526186de497605280a124ab087c11b4eed92aa2e044ae8b1b092216547ac8bc706ba18e44ae8b1b2236255457985951dd9481e1358076a3ff1c1c26385d50a01019e4af883512ae2e8c1e780670f9142e65d18bf50df242e48b9511b807600e43454f598c7225545c0895d163612443f18195022a1a1c01c8f58869303541a48a529f7b2c249224fa18bae205c0454349815e25545c0895d12aa2c6c5798fbd1cd616541a4911b0a2a3e821a4c799032a064c3f386810691446e4f28a191ec93ef61b785951432279488d8fbca38f131c2804d6d85b635b27dec5f51f79446e4ae8b1b223545261e991489f4314447d051578c561c2489b511b8fc606543448687043a3d62807c7e307fa06543438f598a223d92037c0d51dba01bc84b8aaf1eb2446c807895717ea44c679e8d0b888e342c018511b94aa2abc76e8e1d223533d61498cf4a23702bc4aa8b8115322af43f487e50e9e306c4d689e9143a255c5fa8ba31f663c1480fd14b13553d6684b80d51dba3d64807c0af14a93d6652a835d0bea257458d8a551eb229547dec95515e6257458d821f0d160d1c7aec47528053d663f18cf29e0b114c37c865c9ddb087c1a381931ec92fa61fd8be89c3b175c40b9234930f143c85649358fca25d44978ba312ee247469f89291d22325c59a84e5051605a42868eed215910364ab895d12aa2fd45d18b1b170224a47488c79192e32cc24889b3051613940b48fbc80df035476e8769081a1f0470e8a1d13d226b45578a6914aa33dc0f883690db61ebc018895717fa261c54c81f106d21ebc4ab8bf50cc2112c67b84e712ba2c6c5d88f5912be20d44aa8b8117fa01bc3a6893507fe3c1249ac369109224d437f805d241a0bf47ae4f058f261bfc49a8937109221144c783c9084901be0f883690f5e255c5fa86610896257458d8bb11eb20da43d7895d1636403c343868912aa2e044ab8bf90fce14440ca8f751e0a3d8403749878bba15cc3ee80d1130d40260cb900582da06ea7ecc81721f53c4617b88ce9c3b40a475d440d81aa103455a8a5b263229bc1b4939a881b035470e840c9dcb174c87d4cafa26e18aa206ca5514d20da43d7895d1636255c5fa8aaf1dba33dc37d89ad13d2287465792b307a633cc206874d1e21387675d895d1636255c75c8edd0e862fe42fa905f189324bc5d18c791cc22cd261bcb8f0a8a174c87d92290efe065c0b680310376129c092856c88072ba41708c3712f1091e9368ee5147106a63a18a7a81ab387456482470d8e0354325870b035219f454181e51e62312453840d59c3a2b2412386c701aa1a6c549840304163f645d387211f5e2d7a7eccac91d3219f4837864d0c9e17844a785791bcb03bc2b9457996be2a4a201ce1d01aa1a6c5498abf0c8215e45628ac913f226f45168a71263a33ec4ab895d12aa257c5fe88b516362bcc41a8d37160611dc23c8de51506321490382f9076a06fc7c8802d0172208457084031dcd035670e8579158a03548a18e1d1592091c36381a9174e1c7c33987211f5e39c455080f11e81035670e8579158a29741708ac906de1ab42448abf0c821cc44fc89bd145a091c5388cfb12ba257c4a18b1b106a3bbc3b88d371606138c28386db0dc606a474c8a830766481c17c901f203610d47c883f30a6a03545504f319e62401270ec2470d8e15e46f28e1d0c961c2c33e8fd915821ce488d8a5914fe2b043858e9915d20fd4798897d201229b27ecc6c7048e3874385864b0cfa37947ec911b83fe08248ea8b091f86131c03b817116122eaa7ecc6c7048e3874385864b0cfa15e46f28fd8a00b08345848fc29fb31c2c74c83b327fe3cc614f870b0c96081483784c723a938762bc92f71bca091c3638e1d158229fc9ef8abb05fe)) (q (ReplayFast.packedGroup 6 0x4c426384cd00ee050c0a389db12a21d54174826f044e09141f786db24ed01262fa8048836b29b45638a2513e226d42fa92b50e120bac0188e49036a0ecc17b8993069a20c41444041807a17d403786a101aa01049058c9f0b6e4c1c2638fae808301bc2fa803d00820126384814c8083092c95a403d80662b1c06a8ab30c7201bc3508a8f045e1da454e845104fe00f4536804111a21bec8334041936a27c45128a7f05f20f0422886af0c721654020896b12ca24744708855170222cc6528b4b0a9a152c0f588211052209441c88f1121e224c4208537279e04cc2c585fb009211e424a404194fe0be41e084510c721f242e085cd0082198448c892119ce229c2ae8320808328948a489b51902222c17c83c10d5e18e44f885f503d63c7442a88b71eaa4f3a01ec5f50c6200cc13f85f5007a1fe40189137008100f6019827f158e00c403786a101aa2acc54e86390bea00f44b5896519fe2e04103807114fe2a3c2c58a430d563a049478ae8807b09ec18a8a7f0d422a3c54e8451144a26d41178dbf193e00f484e914b12a21be442281bd1e8e21f439781f518322ba213fc033158e17d413f856d0c631dfc3c091568adb4a2c7248a6d00de1a84175826b036a15b463b8ba314da45ac4c9834d0f3e0bdc5cb456d9c9217045898b2912a23d1c12287790ef6053c318819b20b909fe03785f52516092e384856c836b09ac23f81fb12a10106125807700823e1c4a8403381aa165401981b5143227945578dad12ba255458d8b81195632cc9fb89b2836b00cc06a8edd00de1a842ca81b514522af454893191b5a255c4ae895517ea24bc58d8b81195632cc4d982b70a223dd423b888d11ca322c20290550dd209fc32f41b5836a00cc06a8b71241615ac01884fd0e552dc606a8edd0bea01bc350807500e23cf401890e52092342c80586db003a2c3c4b687c50b824d149aa4b45836e4b6a4adc3d7040e0c24197494b8bea10363a18c48836b035403786a120720354019806f0d4236b4a108edd036a255c5fa894b0dca43d463e8a0d0819252e2c48a8a836b2a6450889a1081900ce01987090f021dfc2fa8cae806700cc01885f5036a24169058d110b6e131c68448f791a23202122c6532142091400a47f9803a194493141b580de00cc01885f5049644dc03b8f870bea44dc64f8031049601dc350894b0083010432990a1274a06d491442458eaa4e92019c2450bea035403780330d422a240a69036806709142fa814d00651aae32884cf088a333c751414d80ea174c5c78c9f168a4c4a019c06f00661a84a104033920a0914037803300e217d435086ab0b7216dc736917d029a1fe47dd921104ca1b4c3cf85868d5717d464f82eb0ed2165411783e703f61aaa45eca61047f162453141fb83f609a415240338bea327c17587690b2a081c01e80331e8e01063bc877b0c5500f610382eb0b7239b4063814d0026484413286d3250e08fc20a82d0806708bc01e895b006623dc45e804121363d62482c031048a01bc35085c1120a50845b885c12715241612285f500de1a84103890512ca2e045b0824715d21cbc7a38e811f43194426789ba9d034d3c87c8d7181ce3972482c06f0d420914a10820705d601c42fa8cdf120a0a9432884cf04ca428474085bf1d46005c3bd81970c65241610382eb0bea337c152826904ca24146b885bf099a3eec009810d0afd3e365d98b609ae30c34960490597662412122c5f5048a1c2494542458bea03541228f8d256a01d472485d3168a2c4c7368d7112253e3606a824500de1a8481c493b82fa01da122c06f048a15542fa8e490b2a174c5c78e6d162649140a7827b0ada35c401988bd127623dc4a983651a7618e4264836518ee1be43d78f9512ba019c58d900e9d870fbc1d84ea186223a848d580129c93194426790a118ae075a2bdc309237e01da122c0310bea01bc35082450af64a2a4a5c94b0b12256a2bdc5f5045e1da42ca826b05d62bfc2bd8b130d56194c0fd830f1e8e078c397821706b240026b8c65318ae00522bdc26b15fe1704a10857b1ae2298a2bdc57b07661f245b8cec312d515ee152847f03f616244a5424580620914125c54323fd09162bd82450496445a2b6c3d705d615b2355c93b006622f447b895312b60d947ac457b86124afc88a856d00ee44dc0a483af058e4c1420c456d84d6081c152406f8ada15ec382806f01aa3e822b6c06f14b203545598ac7264215b47249335088e2dc22b6c06f264229fc56380d50af61b6c55986ab1cb246540ab8a590bea15b45638a9d14fe42747c689650b9a2e04962532180de2b1c06a8a5915664c842bd870921b717fc945457b81aa01bc2bd8fa1a1b62aea2bdcfa1006201bc52c80d515662b1c2bd8e49266b2aec2b585c118f225ac67f883ca643165449a85f515761d0c6248925107924d655d8743144a26d449a87e51a020e52724ca9d01aa2acc5638a59136a27c45128abb0dca18e441e892517ea2e8c0108e911e0a31e422585cf1c2d15ee2bd8e48975b05441888ea1175a0ec430a827100253836329830f1c19392606a806f14b2392455952e786223a82724ca6d03e22b1c48a83611c914b864b58289203f0ff480f4e49944a27c44da89931a5e228c144457b80623cf403780d5156615ec35545b385fe21522bdca5925c216cc53f857b1d19) (ReplayFast.packedGroup 6 0x1a9c026837509322b0439c86390082239455d86dd120a243c1ed8a7f15d225dc4bc891d19fe250c70f490f86ea1f7497c85ff09e61dfc9d78726920b175c02048e591c220e22bdc5d700e62fa4038830919da15ec92282c704e61804302908a9073175c577803110721f72470c37501e206e473448398bae43f483787d3106314fc8e344998082035401986a509321a9a24fca4115720dc484a44998bae17fc2dc849f192a3cf424c86ab9f3230a224fc5d725f20fa4295823d8bfe1dfc2eb85b925f20d24263906f17d21c4c5778761028e0cd40fe934e80d71aac54d40418066035482d8dad01aa010455b863912ae2fd45658033158a2f146b086ef137a28b42ca806b14e207cc5d187c70f8a0f4c18b84e513ce3e52035c0d500661a942ff8041156e2b2c5628ba30dde1a9c40d909d093e2a0c035823c829b448407a8ad1029a482a3c2cccd152d1de6296876e8e970d4c64646cd86be2902355c58d148117ee13981e2808300cc40d80d520b61a9435385fb0d5617d424f80411562344c53340418aaa08bc2ca80411586344c5374041889e28844d889ed14d60d943d78bf912ae257c5ee874d0e9e2e8c85c88350512285c020449f8ba63254822856b01ee127c0ce46ab8ba64ab479e45fb8bfe17ec01980d520b61aac4d48a1913ca2ad45338cfb06ca2f741fd82888d5717ec019860f01aa00cc35286ab1036416c353822f0b2a18ac24e8c2906b203fc3d7895517022bcc61e87791b5229ba355c5c120b636b431c859512ae25744aa8ba316362e0488d86ab158628a439c8c0f18121f9c9fb87e48d57113c8bc423d96260c2436685b90d56052488a823c8bf700cc40d80d50d4a17ec3a58ab1156a29e439c8c6b0b821e123fccac31e422a023a5c0330c1e17ec40d80d520b61a943c2858d0e951e16317862b093a30a488285b88eff1e8471190f88ef318e44ae8b1b2236255c5fa8c15089e28847ac474b81aa00cc31c905b1b5a44dc2e080d500661a9440d86ab0d4e255c4aa8bf517462e04685872b0e964bdc3c2474b86ea081c1a490f91d020cbc8888cdf276e3d1a395ca35176629122fdc0331036035482d86a50d4e17ec54b86cd0d56445c1ba8ccc8bf70354019905b0d4e1a9440d860f0bf61ebc1a586ab222e1b3610381fd226e4b0c58993108d57175429f862a8c1f2a6c2278a9e8bf718e44ab8bf51a1625545c08ba30bf64bd48b985610f8a4d0a2fdc3490bf62c4c31785b9248a39b4988819707ae081c8428653260231fa2fdc3090bb2175489b9115040e09ac23f823c8adb374c3eb40338bfe00ca122cca718ed05368f380308093163c54940338066035455b86390092053412285d715060ecc564856d14e24c7417c8f150f5e3e4452e895701a22fd468585730d4215e22b6ce1d009109168818048829b012440b8cc2809300cc06a8ab715922b2c024896b029a0ecc64b8abf048a2efc2fd83e70f921f1c2e086db193e16dc018874b186e15cc6f2872f0d9a1b2407a832d129e291c0f18371042e4002122cacb0766325c55f856d048a0a8c945424595960ecc64b8abf193e2c4c4a7860f048915b685f8aca829b01244b58033159603542b68a83213a1b6c74d85fb0062053448245fb80662a0c5648aa10bf6162454945fb8d42297474a895515e637ba2b6c0d5006601244b5856d0d5617ec3bf87810c5517ee06a8033006215ac2fd8ab70c722a843958aa115963a6c55b8ac90d422a4c8928dac8e57158496446ab9626327c4a78273061e31fc1d781a102923964122456d959617042fd8bb30ada2a0a024c0d500662adc31c8ac917ba3a543508a9300922d7a2fdcac91cfa17ec2238f3d154115b62ec91371cb215b41358e490ea61d5423f9267129e053c318c30f075d17ee5658ab71d3639f43e2845112d62a4c5ee86a11d2915b61358e491e8e11fc4a7455f8cc22e1c6974537858e0eaa25fc2f919cd125613183a888e70bfc76844378bba31bc04587d717e6374c0b89290881b39643aa8eb485d32fd45fe855f119d09fe00c80fa84df339418887a4844f222c82a40338bfe00cc2eb88171c0901be1ee826b27061e8c1d7403d876a0d94211403381aa1654019803d00de2acc49a8ac6836b058c156406f807a00cc03786a101aa06d481c94211f9625d481a85ff081900f601e806f0d4203540dac5d325f2402c79e4049923a44c2020c3cb036900f6357803301aa01bc3508595007a26d44f88a2515662a3c5638a9d0c7235fc0208a6d009225d44c987e88093114431c8bf517462d2c78288d1229207ac640884111c63c7425f88cf05fa209423b843680832b1c31c8a9d008229fc74682ff12ea233c2ab91928083092c86d403d80660354037803d0d4240e435094210c721a8411787690b2a01042398dfd12ae25744aa895f17ea2e8c85c8b1b170220d42488c1b0fd2012460a911b0b12284453188d107960d940dacc7707fe3e54044816324e101265428a61141a27644ce8ba3217223448a489aa807b00f4019806f0d4236c47468b608083150c776403d8bfe01bc12580330d4236b44aa8b810fca1fa439783ef1c1a4afc0398707098e4a9c72486d50f3e09c4973809120ed00ce06a8033156600f455d8743158e252c4ba89930fcd00f60198ac70bea01bc01e804114da06d453f82f90092482c6888c9f0b6e)))) (q (q (ReplayFast.packedGroup 6 0x16da671c011093a1b1c65e869b226e327c736848726b503260648dbd0b7e13c42dc439b9aa20e6a66fc52723c53336363864b069216043d28f4f033e043401f85bf03aa1b0c33e4cbd84123cea501ca0314fa1cc453d4cb589064d6a4a8c64b12a132be9d293dd0125329e3208e96937713344dd4c8ba0e626aa60cc7ab1832200261bc47526b530a61da8f9098330b3c4188581165e478c7a7449d9b5a127455a863900222a044aa8af312ba2c6c3d5935b0b0211d407f86870e5e20141f782ff1b9d2ca65d18b29263e12c42e092f8893b00443d5849c87d72c1414a83ea982b26a450c8ab11fa629e224ec4990d4a00442c0935b093a2e1c2e08dad12ae2e8c5b84b878b7244143164b718f8a1f241dd917e96bf4a042c0491380260054844891296bb16049ad917d090232f2594cba3125e1f1c6f986bb0e62427453e4b218f5646da57ecdef163a32724f3c41125ce02424ebca7526f23ada4d5c64b25d6254636990d90cf9252e27e856a928f1eac710490f86d2275a19ec68b067a339a482c7ab11cb4b2c2db48d78132026c3ab84131005126624c801126b6184c3d58839a2ce1602418c613034a35723bccdef14a518062078e0d0125127e4ab8ba3213a255c5d184c914bd076e32884cf03b511fe0a88ce308fd12664088010886b1e8419842b18f4203c498a40d5821200fa02fd34f02121602020cb1b12861cf408a82ab0ee100ce06b89468023035402f8033008200445628abf0e62175c55b8ac925f212c488e8e651b59060646b85348023017c06a8ab70c7200cc56489f9145a010435281810db62bbc0ab82b114e233ec4ab8bf51a163cf4550843505fa0042158c04101aa00cc352805f159206043898aef0d4e239496f92ba847b163455041818bae00c479e883115422fa4538931d0302291c11e80dd15060ed48e84181958a175c018883117d229c467d895f106a2554579895717fa2fd498e8f3d15422adc4fc89bd145a044411e8a8305f20ed47a2920d23a2035c21a86f1104621cc643918b030e06ca02fc05f01aa00cc35386a500822acc0c09097155d0606558818114ce175c39c8cfb12aa2e045748a79047a1c4c24c423d8bae00c44189222830320e403888e125be1e1202fc18100be01042eb803301aa0ac411e8e0915822aec39c849e894732d44d9449fa5f2127c2588a7f15fa447211ec03300be2b041588181047a29b4020803114863cf454e80dd0e720d8c2518a7f05f20ed496e8ae88947175c55d87390bfe127c0a485b8893f1b7497c85ff096216e488e814f125e06ec49f87790c5910d631c8b49128e1972158c05f00662b0411e80410c021c4c3578a6d0bfe3ef453f83b50561017e01980d50d4a010411e8181091210d42eb84a325ee241436d849f19f6255c4ae890f17ea250c58d805f22e61dbc6078507085b14d421688d791ae23ba482c905126b411479e8fc7252d128e01980d50d4a010411e8181086a1b6c57781570946122449a8cfb121f1ce44ab895d17ea250c58d8c15169245cc7f4876f181e07cc26f890e926b18e4520836b0f5e255c5fa8d0b1e7a3be2251ca6b146616345318f3d094624d4490c3710f5d243e2838f22886b060411e80310c023cf421a890593be298a21ac43506d6163484a8a98886b10d451f460181aa00cc352890503021802355c5b90b02032486f460180620d2441885ff272616e4802862d093a1aaa162c5e124421f620ecc2c503b208b22bdc15101290606019857b1582060455d86dd25ee035435286a7009a18044c989b28af7035401986a512421a9c11e81810af64bdc026804112961b745348cfb12ae25744aa8bf516362e044878ae90a7e488453d492192a21b6c019823d0302252c2bdca6b157210d61b290948303010406a80330d4a15ec560892103010ac639c863914da27c44da8a7f07ea0be4574897712ea228c67f8855116a3024607843526660e2c06081c7056220a444989831a5d248639c85d712421b6c3e98aef160e06e453f86350a5a3532490c5d70e7200c4418922114fe2ba44bb8cff13cd06062bd803315821ce406a86a50d4e013402085d712a21b6c5778713030229fc574860192ee25e448e8cff128624820c0c1b9029249140c086010c0a03944ed8271075e0c3c2de84cf0125254674c80408af726ac4a880d500661a944d5857b120a01040188831244236b44ae8b1b13cf303c23a9302935715ec482823d0082035401986a514d618e41b287af12ae25545fa88b51702342c4d549d9898e48824d5c9ab0fa62bbc58381b914fa18bc2fa8e8c93570ecc418922114fa0fd417c8e8d071a17d47aa457b920a08f402080330af61f744a8c6db1297035401986a50d4e01346d689358e72255c4ae8bf512862c6c490c76f0a5a243e31c87391a162d72425c365076a2c822bdc595144227b453583650f5e255c4aa8bfd116a2e041ca81570af629f41fa83b505f22ba47468bc7071a212c2fa8131171e2a6a2bdc071093317fc922439595de1f7211ec499121e290c0198ac1062a0354353822f0b2a08f455d86dd0e7218e44c98357136625dc4ba897912fa247467f892f128620d432e865f072a38c435d876f09be189428381f5215a23a443e423d893200cc56087390c72010406a86a50d4e20e42bd8a7f15d225dc48e8d0b0479243e06a80330d4a) (q (ReplayFast.packedGroup 6 0x3aba741c34d06ae28ca736c94912e92cee1028b3a9ccb4ce46fed3c521b21b5a681c379138932be1bd89c4839b073470e87a90afa11d455a8a81019a2d64489cacb1586373c7798c0e839b387474187a90afa16046fe8d0313522ac450c8a9707762adc6de938518d6467457485c10b9e173436d8e750dbe1bdc4ba8c9f1cda32bc42288b52726244c2dc8893054e04c40e64dfd9bfa4b62681cb090f5215f42c080ff08ea3a0c066810d101e3aec681844f0dde416484e8b8905fe25aca0b8a709a072b144d889ed14420fc46818a411cca29ac1bc87bc9ccb0bfc1a68e649a0728844f689b11d5e0d5c5358edf179622bc52b8b1b1a053aee3078aa09d5f0eec17c8e489d471e9c40787b69d3318cc31581791d2f06640dd4e8390320432740c2ff20ca37ba73ec60f152d39a642a82889ccb505c1444e4986c60374721cffb051135261a68b9681f7031c0b780fa98330dec3de4bd19dbe297211dc367148d043668c80cd819a08ec086880718322f425ceca5714fa2ac45358b9d19d9274e53386dd14d1178666a8a48821b03346a480cd0476043440a904e88630ed45a0410d93a6033411d810d0f521604218857d087e147c26980730bc24fa2054c6dd015130061708c009c431a640404da98a5a424a4bfc97f21d508ee06687a91b5208ea70fc3f11dcd08ee066823b1c3b1e9c702c5811b0e37f640791669be7104c0cd91ea9bcb37942278dab154230ec5494de5958a2a6c54692f718751f364b287cc9ba74e5c562423b93a608ea6e7cac30e722b2a6decab10e722ada645d17714cd08ee645823b196e4e5ca0a844f1b7908ee0668d4904751b263278e8284770334364823a93a71b24066423b93a608ea6ded40d14f108ee645810d047535469e18ab684774b9411d92f7230e113c6a84daba5ee1cc455f410d991604326d4c697106135862c58a449aa32ae452b92e91c85353628b84ed0a8d352634b8b0894070de407881b9253d274e06687a913a61a8c41849d3819a1ea464586a90b02361c3bf8431090612048b387a50f6a1fcc3298a031b551fce9e389d28d931a8c58442f388a22a4a086c6a9019a1ea42be848109061dfc2c087f31d0a1e94218810d04524f1c36486cf082a0b441798cbd85320a6c19a4caf898e17542db42d785ae1f1264dccdd068d322e066869d16112e9600d810e96bb101453a4b098f5220c65fb857d1f7610c2355ca8b0e862a4a24ccedb156d10be54c874315410d262ee8e04819b004424c80cd085e0d245608abb158e1b7c39886410f5629fc84e896d12661aec25886a788622fda2f1ccff261910c62db91e10b7d10be21786c7019a29fc24c8ac10c9610c4385867d1e6229b41da85e31da629622f1c64b0e1619f465e81ff161247542638ba48863004406684310eb61d744ed80cd158e10bc24c80110f564d6c5fb819f27a216fc34d8fba88630334563842f0c9629fc0088431193e2bb42dc85b70262131c68986db195d10c621780cd0c96004441891370e1e26ec9d989da885f004424c84310d561a946458595019a12645608a7f0d4e08bc218842f0bc6178400886ab19361a92019c0df00651aae0088499019a29fc2ca8ac10d4e08bc218842f0d560334008859509322b0453f86a7045e10c421786a50bc2178c5ae80110f56127c710442f95662aec36e87310c7228944f889b5158e42741dd8d4912d625b48288b331a220b7c48e8943126609745e2876f194e137c2178505215a23ac43f8063105a002c0fa83f302660bf493b4cafa72232bc4ed4d35916e0e32218c349019a2acc24c8ac1158e1bbc53f84310b7204c4689c2ff077642741f8927488630334559849915822b1c37785c10f8a4bec4b5896511662b1c5598ac1123a2f1453f86af0c720eec68889f1136a0bfc1f8838d071621540e089830862030469a4d1185b21cf46a44d0b8e42080c33e4d09841a19f2676cdef14ad338e6f78a54999b222c43b4c8b8b7216dc29187ab1915326e66f8b5c991716048be80730afa12042694bbf87e2326a355c5b90f561604418917d0d5638243ee4b5d8f562d72418c7ab106238825d2cfc30b720a7c5abc17100ed033606683498022175c4058e04821b16041a4810d1e9d26ae2118425055206145ab43498692458a4a8c4e52551127631c8a6687370ed453540cd893203341cd92d1093a12641cd86ad019a00444d587ab12a1280e5df84d2935712641cd80cd14063aec4ab8ba3116a4cbc2e085b902620eec8c78eae92a32c842c0877f01922e921cdc0110f560e6a339cc371a6d0e6e0088499019a25443b186730f4a127434d839a8ce7033424e869b0022254475f8cdf0ce5254600887ab002220144a888310021254624e869b0022127c4a887a5073724142ec839a92a312740668ebf0ce7221c0648586893f026499340cd80221eac00880cd0eba1274325849919c61ab46768ccc819b1274671849f019a10f224fc6c7012e25443878ce4819b004424e864b19c633b436380cd0f4226ac36d867320e617642dc92db02e2484c19a849f0f5d26ae325867d0da21b4c4a884c7099e0a4c6578f6a819b004424e864b0932338c363880507de26ac64586db0bb2342464f87a50b720bd40668e85271d342675d895712be2e8c41a909d14fa292c52f83cb24fd33b63ad84cd13764ae2672d1372392) (ReplayFast.packedGroup 6 0x11bc3d488e50b8230ec97a911119164b9c6f28ab699172b2c98c91c6987717fc08692431f7616fc0a887a911ca44dc2dd82c508de444423a8fcd26224a0457f86d90db61cbc8e38c8b152630ec55b4c8b87f6322a8e3ca9118762ad2237c5ff24861ea48aa846f0f1612048e3929f008511be3d491550bfe0b14921858111ca3eec2e085d9226e4b742df8151269e11bc21c92a90d324bfc8b592e787f64b9a982d2b914894c0e227809f14ad4c0632086bca5ff2b2c5618a5b157a50ec680930ca5fb2b2c55a8ac314b602a455e497f958a29c452e83cb05c2087c4bf52fb959629bc52d8dcf23c60bdc974c21f1a094b9e5c2935712e9178697a92f725ce1f9c4ba89791746250c3e383cb0bc229aa973cab5158629bc81e8a5aa3571ca48d552e5843e4b0e39c8d049c7338e43f44b13953e3584548421585420852136cb1304da098c9618092a5bf29e45418a7d089e2a0296ec64b04d641cc36b52cb9d3a4b2635487b6a58b3a7435452c1a55219dc2798076a5632afc9588a70a57f0bdc42f52b99482113c51e4c8b8fce25dc4ba891d1746132464552b58dbe4dba956c98f08494aa633d82a10ced4a9e17b834d21914a7e1888c3099870dec4a242c5902a175c66182c524424a6e27c862a9baf375c561491b958a2adc48d8e8aa5272b143778ab6a34329c453791a114cd4a463d48c02907f26b44f48a1d107d48564d489e5143220fa659c68b19664852947ca6f05ee29bc8958a449de73bcc54052858f52232a30ac69f1b4515de18487a51f9a010c0a8847f0c2a15dc00980cf065214da8aac64f22a914de29b83ae8f1716042be8109090211bc8aa8e9e85871e543c582c305d94a062209242a4f32a24355809f149949de3f38d01195549d674f81090b0549c63728a689c5b3a7c0878e2c9f9b0c3c7e6526394722a7c531920d87962d028e3c57d0b02471c241920ca37f15f42c08fbb237d392617b8e48a4971c9433b524788ea47f2922cced14f948de525809f14f148d63518da2a4270d5c51c52118d320ddc15f520d9f3246362df918d0b71482e3d4918aa3ff4bdc9b1897719fe30328fed329196547ce36e8cd4a3cf027c52a51e3869a0d5452451e19b5649e24e9c9d314d547461a68c8ca3932e848f751c78afa160421f91bf9f3216fa8dbcd41187946ae15183eca32b1ea474e518b8d461eda8bfc7a91d3d341668287e69baf2af46eb8a5aa2fb0c0c4124f6f9ede2b0a7cdcb81170925369798ab688ff054423f894d0b7d232e1bb88ca83af180400a92fd03ad254e8c38aca929b131c88a49098e2e383a00fc64f0c9a007c4a689531f362422394c07300e21ca28bcc64b061208142fd517780e2083459e516b95962b1455f8a5d265a36ac986892319a9459e1bc80f0a2af1a641bb91f681e30c2488a911706620834078807685cb192c38582e5229f19f4018867885b30fdc16c8426a1b70bdc1a690db1cd1186630c913188222002892ca4f06c24de417b9098a07b40f468f50d785b21dc2162c2c50fad279e20881d68c031804188815121ad075e0a78959012e18640eb89e698331a8c60c41d7899e075a300c75d04e218043289113899e1b62734c2f707f60d347344c49989225d2888ce7d154144361aa9098a20b1a648294ec985fe3b2215fc20b1dda094612a8251057e08b27edc64b1fb543de1bb8944a1c313a485650df956e1c2c55f50db801e426275dc69f1d75432e42f8a469c330dec70c50bf8e622a62856cc811082207c43d80d7063a0c841b081f6a1430fcc675509b8de607cc5a44e49879639222c2c7ab0b09425e80c910c88071ccc2014fe3902a3f8a037c71300dd4256328935ea1170dd494250898a92492a6d5c7691b553ef60328fbca10f1eac8b64c63a526318a842c817219637e491a4963a1ea258a70bd0f51c2d3ff60538ffc9b3b005c6ce4ea182a23a82007c039001d41de05290f692ff0d344bf506585f24d8282cc027210d35961848d64a0a3271494f504f80ea47f281bc21f23e5394e1848e5280070c5400142218c8a088230bc0750c2d403e2b4940ea00b0c3c97f4ffb8c824a6a7eac2f723151036038840c8c031d743004fcb85f24ea27e2c30b246d3ef615192469d4b1e7c94e4e1d8ca63a923c3c3850f0d342e2ff8e1c930f193c68544d989b2261a7d7c4d921593e1e2b48fc49eeb10ec8704065854601927b5c0a3014a10a27acc70b1ebd088639e82210d113c9e39d8ae08e8f1d1c11292d49da31c543eb4e65816a4f3a0e6c64b0e1619dc7328678821b073440a810c9cbf0fd45748f2719d533f63e98e5f20dd2c2618e84bf113d125e5578a8b19fa29520e6c0cd039a1ea42be8e1d08ea1edc3de858110320d2c07f849706ee3b443258b090efe1e92768ccb725ee504c5c3cef915d1125e3d4858101fe073406687b710321ef470e857d1da2192c58487a501960c4c0ea867b0cf2125c3879137170d3b468c7834b1eb20dec65b93311ba64c3c76886df1b8e297a7accf59150229bc56592e3148a10c43fc4f59a31e3d647688a5f14fa29ec36f8dc69da34bdc57494191da13d665508a711506291c996914e9eab2c7441e4ef999ba3b7a779cdef14b53bb610291129b03087c1aa8d8119e53b9e1bc87be9da329ac53890e914d21b7c8ce4ebf8cee19e499c8fd49d770dec3df4eaf87ea))) (q (q (ReplayFast.packedGroup 6 0x2044560935b08ea19cc4928d368c33224c12f4349830a05647e4426d8a0609b430189db0c320d245f2461984da140c4ed860310221eac8848b3c8a07180c2818619209a337c6c2504d8a0609b430187ab17ca0d24137501b946a4afc52f4b238c062c8a30cc5030c3232d69928be496f31bac37688408a072de4136860310221eac59e8503196a204455c803115322cf43d5860302a2053c137935b06b2149c242848300861ebc4a38a8b12ae25541f78bf515e6160459680ff155e1d2c3648a688a072cf43d5881104da180c2818cb5a21209bc3d58603196a20c2281c6030f5609b459e814f04de4d6c2418b79102200c48a0935b0a3e4be42e085031add398637a90ae9a4f3ff46e44c378366109a5bcc60316f22f941a493248c33180c208814f221618625bcc811101630dc5bc426d8c0609b43f8cbe5059e3612339c6df0c062e8c4978d6f1cc2329a136c81110161fc455d8ac715821b7c59e81312502202c3f88ac710222b0455d826d12d633fc3394b3d8f56180c59e4b2999fe34da136c26d1c960c2448a47f19016204469387f115da2ca44d68a1d1fa629ea576c7ab14fa0bfc1ac8aed1156328c07f8bf695db29f41f88ba3116a2bb2594c6df0c822ca449286729dc326845088fd314e92bb63018aed14f91fc655e8a8115860bfc1f883590fe21eba693c7ab0062202c408840f128e1cbc9ad847516f2349c54c89ad13d2287455c83590f5e255c4ae8b7d17462ff44a186370f3218e43218645229644ec6ba8a69079631dc87084c89a4f103c9ad8475128e1cbc3208b7d9a4e1a1a5bccabd158636b45be8d3684db180c6b78e4b0b820ecc13649bba6ce5022396cee101c10d260d281a106922de2137c01304dd09d6266879f13761b64396801904e931a680c8c69212d327e39e8c9e9e8f04fc1c84ee5852609da6cec20b1a170dd419748dd91ba21f2672c2df0dc61dc264fc22502290b7637182dd0ee1305e1f88a7a971f2a3c2288ab2967b4d042df4aed85fe2bb2591cba3116a2bb61dd925e8fe325744aa8b1b15e634dc1a18475182d1b0e59e820900ed0ede1db88228c270f3490a453b8fb641343eb40318c2600c430188111dc9128612b9064869346342df41fb809a093a018c603171e00c4063904482a71de453c40318062180c2e985b7098e342c309901b06922e3c0988c9f15da07ec79e844702a6279c04881971d0a18bc3f893910db64a7c1bfcdad12ae2fd48b9934282a7054c4ed8d9d164636b20fdc0310c062e3c309901b0692174c5768c9f02a63cf422393130122065c31684a10c060d2401885d315da279c3098b8f032e0f9c316852d1a16406c91e819f19ca16dc2b780d11f8e463c1ac812d0f5e0dfc4ab895d17ea2e8c5fe89431e8e1cbc36181fb05a61dcc99793bc82a7025c3ae81530126194c29d5343982a2ad2983c49d274548f65608ab3158e1bbc91e4f478ca63d1c36d917314ce29e49838ab4a47b29b453f8ab3158e4ec48b951fb80ca47ea8c0cc0d15691cb604c84cd2301054e04b860102a51c8e1a6835914d914ee039807113c61cb426793ba824b1a6c91e40318c26174c3018b8f20360d242db87231e7a375401880990a76147c31684ad02da06ec0929044a68346342be5337957a329c5615335a01e3caa8c6c51f087e4632884c763034220126cdc205221109b61368d9a988736bc621532f958629ac1e08a7ca6532af431d8ab4a64f29a45358e4b14dd4c864f389daa6273d3c5ca5311841a3cea987c6db20a54c1e6dc8d550db617043688c9f0b72131c9c84903a032240c4cd490582f64b3a309c6130ba6241297ec2eb040e0952973d1e714dd080e32782030cf14b3e5d380770fba0a7c33c52a986ca46fa8fbc37523ed4136704904ca54f50d44ab506ba0d61f6a952cab514de33dc52d529f958e4a066898a7ea4f73ae47c8434990160d228f3cceb150140ae187902aa38f2aec55986e5158d46fe1e58f90a2c70c2473883d705260eba86ac3611461432e5358ef787964a9a750c64b23990c4e00d801d062639fa129c49f082630141294e7381d215c24b3c3bb12ce22aa4adc37712b5381e70390069bcb118407c4dc594fa292c53d8a8124f6297a6a0ceb714f9322e5d091d09893371435f4c3b9a821f925d6ccf5075d254e30f87b68f132b1466a8a5c8f0309ac38486d28ebf2b2c1fd92fc8bc301cc73945bba1aa1f9a2d7c63b0e660b1223fc267075d11be77b8a5c88831ccc36e863b058b1aec6e287e684df005c00a916284270bdc53341e18b16291a0eec3fb1a0904362329220803f342c00f40c986f22d1a00fc5ff021a1ea42c09243058a07840ee83090f4a110410984831796007c4a980c922d6253497b943b1892479a064c3090f4a3a1423f9310803f1e9461880c9003d084e2ff810d0612490c3d488e51f7617542ec91370b7e44540a894090402010a0f0c7a90bfe1604921881923d21edc3dd88e51f761a4434f91370b7e16ec8df81230c6614f43c08789110e084c3d241dd8bfe043416287a90b02490c2379111234230ec2418481175a1d7c1378043061e1e940f081dd254a16bc1f7810f246a17848b545af861e16bc1d483b105364b3a5d6c0ff1f9a4c449e38bad062205440848ea1069a0bdc1f7853706860ecc4558bfd257e4c148654c3b8bfe0434162924308ea) (ReplayFast.packedGroup 6 0x3664009537f83322fc26ccc7a90c164a2c9bf81991b314dfe40a877b0f6d4d9e36a8b050f22110c29e84d082a72e8442a863902a542fe85f8a9aa18b127c3ff85291001413e8a18ac49d67026c26849bb8ad615bc27e8760812b20541ed87db137602542ee801e93770f6c3ec87db09fe05cc18480191376395c03b8e53018e413a4ddc07102fa423204ac3db0fb21f6c27f81730612431414b8dfb00ee26ec0be81d32119024e18481550a6e10646a34091812a024c04880129acb0c243d28eb30ca2042c0aa8d64a44f0c241ed9226944f01345135227a44e38aa0b9c30907b61f643ed8b67174e1c840b99367040a35929bec3e10fb14dce2e686eb0f892cf64058fb9167a1f627ebc70b0c963f5a9b5c1eb1e2e233a177c29d05dd1c4e3898f00a6d316ac26e87c4a6c30d94144535f8b8a22b29adc5450d4212b2389cb070e2544b610f87e71a0a25dc3cc912ca69f271434b934f0f6d4d5e673896518ed45fe2f3808a802f0fec1a682f71c0900565ef89c48027005c009801522fe010a9a7c7b50c4612b24edd0a90bce0a8c7dc4043802a005c00980431e9e4d3c2c187ab13b532e638a8cb8a4cf179c7be51bd80e209ac8f24cf18e1e46f24edd26719e2276a9aac4750afd4d3614d824ea68f15c427d856ea68b2fcc07b9024895701341ba810b021212ac0214deb9bd60bfc54053438f523112479c8f31d614d06315863302f206ea3a2c4b70e8a1aea90fc06502fe194490f532f80ca05fc328867d243f13ec21d921f00ed4c96230857300ca19f2003c007016a42245f5850f09791b266c786c91aea3a7c23082bf1eed1b1e3638f3ca643096c1c543b787720eda5d6c309102643fc1ed87d917e64d9c0b98baca6270ebc1d481a1131541e61fd90789d373a6c56552f995462aac3728aa4a5db2a442288ab4a53f17145cf47878f0e3ada3e5c3bb0f954a2e3058580a5031824315525f9dd6308404c91dc990f0bdc6435253843e11e439d868c909729bc0688ac710962a028b7d05d22de0eaa91fc5e720d548f688a846315a1322e61e83fb191625da904ca7118b62b2a885c8bf1702230c5d08c3d1e3647ba7a4c5830afa069c8854c87876a3d2464351d5a44240ac1d551c9834e47728c6d1c912ed44f689e80c4964b2c9449e447f861e11fa8bac81522e944f689e8eeb8f523baa8bac7a9231634643dd8e9d0d320ddc062913d1dd73bac5f8513da21602640d38c212485442e8ee810f0ade006c2f7846c81f3204c68c40c58f5215c407c80c500362fc49f58582965b2a845968589159102ae37880aaa2132a842a490e1803e2ab2596c91d21c244245968acaa2132a842c58a47156e228c884910a965b2a8455b8b2d1589442e3d488151d3a45d452e5109956e2a842c48ac9123a0ecc1e583b515962a0c8708ac5205e2afc40a8fa10e271f6c3898df8a1c343845508ab7114624740f0861514ba0d840f88ff7169543861e583b51596440c54150d3840601da857c12901fe425e10f8a1aa0570c44815506591464afc550505388ee11e4571428596921dc4509828504624f32826c60724a53e8640a8f018fb21f5c1ee8df89c8719244674e058796390a6bdc065247d352e66a8d4b15d10b56211842505aa3c0266fcac116062aea008c031002112ae00e81fd1dda315400a8483095531e65fa892903d632fc5d1863b18f2325c4a8831707a6233c4208f171f2932d63eb84f90c692bee05b816515f532a607b807124ad328e0bf856e97bf1a5c8f6412f81ee0de4904812e977f15245564b8b902a1f643eb8b3d8bd641ba59cc5890b162b245238b238f520de45c54aed803e0ddc53887a915420bdc1bd8a47155a15246ca8acb0796217c44f8ce70f522e241bd834b15da433431c8ab695db29c417b8aa1148e037440a8acb0796171486448f586120cc488b80f7054201da43fc555003d20c63d086a78c123812301c3cb05c235ec211457b87960fec63b828921a625ba281cba1051100fe6c385830c361874065803f1e9e1d745ef42f38eb6121a15fc64b20e619f4106820523aa13c403b4275809a1a6c15f426f8312061c1a1426d8a6a07d443f88f483af2a841798ab6819b2e3c54e40318062007c301826d019a026c3ad84cd0af61a9a066c26f0f56075c4058ac704ea29fc1f882ff019a276c2818b2301fe042c4558ca30c030d5c52142538c96414a066c1d7101609d453f82ff07e22b1c4088ac104da180c04b875d100a2c8c45588c1229a2964066850301fe328c1a5835704a6290c026883084eb075c13686012641075e136860303ae2bb404d875b0af609d43fe4aed83ae09ba4f3c20d0cf109be30187ab17ca1fc413781a517ed075e13681d7099a15ec301809b0eb61a9e13a86030d4d15ee266875b0c062ce494585bf1f4215ea4a3c2df051a1dc20ebc80b102209b40eb894715da2b0a4a3c80b03ae140c07f835913ce251c17f83f119462c8c45549478062204440581d70a0603fc4f38ee106b21eac4cc8a090f5e255c4ae895512be2fd45d18b1b15e620d459e82f505ee0c04730914b128e0d1c4cd821f279a2f146188c14928f1e641f7833b1952251a59ec35901fe0d0c1f789470eba474c08592ec93cf0d6454087af0ce70bfc5df45038f562fda0ebc60103ae279c89e426d84da140c04c8cb48a07140c55d880b158e)) (q (ReplayFast.packedGroup 6 0x50f286fc2f70f5203e434f83fb23a22c3407f91031496366452a82c312ee33fc8cd8582a1a703e434f8a491bde43068818a5ea03718e407c87770d3e22bc58d901b14e24e8c6cc9196a037204c12080f90d3e1a743bb8c41174225dc3bb80f90d3e334452e83fb0fde1d0c6cc8a5499a322bc58d8bb111562fd431c821f193a07c4853848d16e931065448a61149a2a4c17b81f1069e087c1fd9099188222ac36d8bfd19a21f62743ca71156e2a0c76b8a5c9b132a245308a731dae293221bc813086e007a2b6cc6f0bce15b48124af190262bc46374cd7950e28ec2c58a9498cb29942a48a62989b0fd453b40cf819e02424d1ccd722da268a5dfd01b14e91ee654182f914e11e565df8aa0858710149914153a31e054a120c8130d221c543ca8c4d0f3e1ee43eb87d902fe0a6c03b84fb09ee362412082c2989b1c543488813270d1e5638a869110261e547438c6518993a1e3488813218105be18483db1d0e0ebc063816f244d42be1fd86dd19aa4b1c49e4ff394c240bc53148e98a1e097c44988e9011217e426c4fd7a3d601cc0bc91a292131a4c4844f2394aa1b945294ca18bce3282473c5051e45019687e938100ca2e2a24fc8070f52365434b849e88df11bc4734b3b803a193c59d4cc78d32331a7dcc2ed0f1d0afe15f83e107c62e9c0b94045808a129a796caa10e72421454d42bf90163ad20b9cdf91f7100360b9870b21fa2d9c006817f057d3ad63ec87db0e4237e2075c0eb0121398e39089e69bcb293c9bc910c98ff0fbc7314c118f3e1e848ab4bb986da0b841dd83f517722e6a4a7c7a91ae924161bc924c91cf192c3858b670fae05fc03b829f265e3fca237c7110fae2cac27d8fd68477206468c40ed95060be432b86af01da297423786db21be41cc3878acb078236e44b588a324ae0344079823b063911be076864b062a19dc23488e7159611bc2ee8f2b120a3f0a473c64b0cf207940768a5d1506253c5238361182217042b780f301d2239a4a7ca830782192c33c81e501da297468c8ea115260be41b3831b114a2ec41a8c81917362b12076ca830c96155463f86770cf211a423081e5041207fc03b809101da15bc2e085f1159630444a7835098ff2a0c32b86af0db6437c3878acb1b7231fc4b5435186a2291a63fc8a30f522b2c4a28a8307820be41a5831d01a2495a237c64b0cee19e46fe89a71eea148c3694311862a1ea455b83110ea905c61e586db0e0641cc56284c912de20d423783ef18fe05c44ac4311862a1ea455b8cc31f9a30c41888de501211d563258fcd18623bec188846101211d4e3a9875500253a7e39d92070edd38563b4878914ba142c6e44d1f8fce25cc4ba85c517462a9c70a8aa298830bdc68f8c411619364618483ae99270bfc64945778da6148c36b4417882e1ea418482710a6e0ea41678f991b220cd4198809b06123f343d2858304223cb4328857700ea134475a4d91861214dc3d480c71cfe3f3474f44178f520c248578cf504e60cd43d2865101224f1c06383ab1b22105c0094d918f5202646c88418a15f1ea41d483af27ce06847cc80131b23186c2c04c07978a301c6c84ca3a22a0ca49a34bbb89f615c259fc0f319452bc691088130bde43fa4a7caa1195229c44fb846702f205f41a68c7712d62e848938a5d00a642ba473c56b1eee11a483990d3129d07260e49175154107262aa86a315da384a05fc6390896114c0148cff0a92302439c8c0f10aa446c3f281c912ea25e4466892f12862fac2d38fe9017e1434412888f11ce12f436e8bbb166e2bc459f509b839218e42e185c7050a42049fd8660850b426c3798284a7f7072417b93cc98f71524228822f0ed2195c4078815159626e451489f5148a1ce431c8c4b12ee247467f88550cba19848c081c30de61bc423b93fb0b8e02ac63d93cca7f7215417a84510cae4fa48d0891d11fa19842b381e501a239729fcca8d1522113c54453f79c2601429f4c91d11fa21545a583190acd4f9e1d783a9034210629f2cd3715494f7e208840f00254f763ae916ca7b749642b78f7727ab03b4048512b85ee44aa9e9cc3d278729746f78a828c6309cc31853c18e9e101c3f34f078c863c1a9dec46702494eee4b0824e8efb1df45634ad788da2b5c0485259a3b649629dcc1990c594ede33c8677041a11a403b53b59bf218ac87e87d709f21c9a796c2a10421091e1238a431e5a2a729d9c7c5159543d687a89a8a7631e8419753af8e662b02158c07320de0ac24b3c9670f0d4eb62e28aa0a7532a842e28aaca73b2a742e28aa8a7372b8485c8822a73313846e45395815e292a859c0f700ed390617f876f0ee214c4720840121662b829c9c8110c12200a9adc04d26b540b6816819ca72303d4812538f8a924622255c4810955469617f8af3234a1a041118f1719cd09d61ba8274a39f00c49c786d30da2473c03a91caa71f00c4386870f2396473c36c538d80620b1c97586d90e1a472a8b6c61d0c36004a773c0370072286a6f9d16d00251fc6305810e893f3a2492086090fe2127c6f94e899e022e9c2f683df0fb525ee773912101ea3a248ed46278d2e00542338bdf1ea225ec25786271ef94e26325870b270f1f5c33b84fb18994e163b68428a7031f6c2f68e56a03b40745284d99902a022c38285eb0bda37e42eb87d905360a549b387550ea6) (ReplayFast.packedGroup 6 0x295c0978a6b144227b44d88ac5061a17047f0430d825e29ac51089ed136215d40688016849315ac2b880d10b8209248ba8ac28493432c097c0f50ae20114281830d01ea0de4223860f0f420c2c83a91211712024427d812f066e0ecc3ea921f15862ae46588945156104be1038249025e01da307c0f506f23c7c8388ad3040e024422e8b3f00ed0c3600c801b061a39cc6b89121041613ec56b450380a6350c9a1416b85ee18e41a78f0a8127087c8534045a46a024c02283ef17c90116022809314ae087c0b58a6b079643ac4558bfd1a5e07c455886971d4505ae064809394ae087c1aa8045144227b44d88ac523ea024c34b814d227229aa0a6c50321d5024e8fa80450f822b1452b816b09121eb40888a2113da26c4558809f0e9a1d3c4508a6b06120de4714814d154e2c8c3078b9d07660cc4197890501ce33d40498d2d812e4f9a5cec5c5236e17e442488ff0b252c8e184923d20e122861aa82f7234505ae0b58ac501923a8c34b8b9c829b053400f416b808a29f41dd811114fa0fd452b8a2113da491417f8355043e34144558ba10e9a1d3c45a88c3071a0d242124045958601145918a6a808b2b0c40a8ac3246a295c1b083150f5204443dd8f5115622e7417b821f0c7207c41198e07088e2a9c022866b0a922a6c6968571124a04845b58c0a808b0bdc10f816b0466111c56181f10c720d8424486af240e2a6c22988a102ae3d0c06f8e5715de22945a992210fae2ec423a84f7008a429a450ca2113622104787883b1692012c6ec416b86c236ec450816aa40f47841ee8b071bf61f5a8f0c7db0be2395a8d1c1f122bd350e1bc91210c52350a60ecc1d0635457e14483cb1ccd44f663b8fe7002d44b630a928501893f762e987a90bfe368c5c48fdca00f0fec5384d4f89920f2c7418d4e99172b146458a6a926b24d400f4f2b958a2adc0eb92a0978701cc7048be895a70ddc5694b8d82f60a7c19683e4926b24d499a9006926b177404a8031178629a455f89350ad63cac06880f3225a2abc3d4917514aa0d840f883fb05ee2e345cb4bc3978603e489e8ab1012a29ac2ee917514ae15ac2238232a27b177449a856b1e5603cc8964935812a177449a4bc3a27a177407c80310ad6111c94b8149225a45d44a686dd07f645cc5e18b84a27b02542ee803114e215ac94b8149225a2adc8ba91e114b944b62348ba72445381e703801ea20310440094d2b875e14dc13b4721a43a37ec39091008cd703e45358a571572478c17b8949043e19ac32088ab124a2b145868689100e34aa86fc8151d110b2e165822a97cb203c5f250d58ed20774040821f149543063db846f0d51077639c81dca03729245388f69203542465248a711ed2478c80dc3fb22593fce17b834d07f64bec68283cb26f2087c4b985c514a13f261fd896512de2e0441a8c3d178e1f9c21381610bf21d047e44b438ea22d0a7f0c2f70af70d842bd4f2d90322eb2301c5c50c0538b64608fe09bcb162c9fc4d99a60a291a6c4c58b14c1272e37b83cd1395335e66b90d51465335e1b1836d1491310631c8b10975b1edc84887ba95e3186c3ab8d84946f149c2bf486f8796457a423c75b0eba004a41bca6b1fe6299a409ca9b149e2e6454c4777803a006c3d484810afa160c0d38e2c892f1ea434c8d94883b1a641b3cda324220ddc9fb42418282107497883aa82a712dc90d40f9a1be0d9c0a980f90d3a1a7c1208813152e2a14527877726862a845318cd122490d9e1b3881324660d9c04a815319ae03e434f8241152e293c51c8a7526f218e41ad8c930eee434a1b3c15319ae03e434e869f092e211c5788a85149e28e453189eb26f218e41b3804705ee20da423d18f092e054c66b80f90d3a1a7c31c886f150a293c51c8a6313d64de41b3884690df03e434e82412279211e0238836892f054c07c869d048244f454b447387e2324a0a9c77701f21a7c34e8153149a125c51b836d15260904544863919ae440c53993f508e5125e07c869d02a6090434f8cd71026125c5d68c40892f4d0c6c44153a10a054a21bc58b1475054e3d4824101f21a7c21b8de5203617d466b8813092e299c1098a53156e0d3c10f910307f619ac0a98a790f762abc45b83b519260df4045838b0c6e17b412b91e50ef61d4c0db8d8a892f18e407c8cd70d3e478c24b8a7114920fec10f8c932181125e07c869f23c618e42288cd70d3a090417b8f2d1322280452e85f707f61e7443788b11172440c1a0941b076a387c6cc849708ee12e44234f2d85ee478c10f8cd1213250f26f2caa314a22ab453282f7043e379266bc43701f21a7434f824110261e6c86f87770f2a44348ab919b043e335c9a18c651bcb0d54668909899af37942a480f90d3a10dc86f8cd69bcb03e421b90df0d3a466c12091570eee1a7c88687950f361e5c6f288af19a22c6c6328f2d19e5466e54385491509455e5518549152d44365288549149d43fe51c85491475437e86f80f90482204c3d493430f76406c2fa8bf10afa04842b785710bde412286fc81301f21a74120923322793d262be85831e92069c8ee8570a1a72d74550501b886e03e434f824110261ddc80d8a6714a62adc10f866b07f643ac5578ba101161c144bb87d90fde05fc3978df90bd60a5414d9366a037406c86980f90d3e0d343bb869d0482437c9e18af103ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2122724c61b0c3a474a71cc2091bf11d268a593731902407c3a487e69c4b42e4a194df3a69622b2174c7970f360ba26ecd16d1001375e83993b688030bfc4128821109a10049904dc78ade3ddc0744d8f8a8e1464303857c9ae3329c2cc87c49ad711d471242d586da0b52142c0610509359607c90c0829b0d340a64d4f8c72375a6a1c7e124f1348e31c8e9e95f7009457d4cdd862a49ea643c6391a451fce1a68c868e8b43e43f9449f81f2127a353c6410e89054618586a681df179c7ec409181de02420a2c1450121052e0a5809081cb039404840e981d20242073c0e7012103f60a880908197032c04840c7818e0242058c0b10121006e00d80fc82ab006c0aa401980320552087c019021d322e51c8a3b1dea2912179ca510b8a293a097d34b26bd00fe33a870f20e61c3438587030db62b1c01f8a9f06b21ebc2c6858912ba25545228a9112862e0457982f31ede373c0ef83ef025e1fea179c8e114de0bcc4258cb10c12322a658c75d0eb6010a645c7ab100a0fbc83e91d090972b2c6e78b230fcd1d8632587ab271a2012179c1b9009a2384305810b0afe04a424080e502f61d84645884a83bf373c3d586091c6904be3d5870b0cea2b1c1ac812f155600fc54f85490c9635d44aa8af312ba2c6c5408deb159a1a14340833c807f19d409790730e1a1c2c381864b13ee119c2308cb10f56357c01f8b51090e0bcc0ef4cb1903617a42b78175208516c62d88a9083bf077c30d925a83bf04bc386864b2396473c0ef86d8991718c40484c5181e617a4628486f955a2a842e2886e8fe32d043f3467582e21a647518be50e161c0c7148aed1b461ea418686750eee2d4483c87f115021fe4537843114891fc618681710f521a646d186750eee2d448c78be51d4638a4576834b0db61fc25a8d02b18611fc683c934b16a119d60b8869917ca3a8c38587031c522bb41a5812f1b461ea4186870d0db6192c3f8867b03ca32c433a8c8b186132c65378a9f16464a3c17b8ff099170bd46a74675a00e19d23f8c7a908d6006c21c92430fe2160a5f2c1710d320c348398bab1b46031477585e90ade497c188d1dd0c16490a076c31101d92eae34c8ea082db05dc0b68630973b01145204b6ba5ca294233aca651ed24a7c53141718e1604bc33a830d0e1e41cc38186db069e2b5c83c900716462dac52e836102e224125b5c70b0cea1b6c381830d167f0fec56bd2fb12fe478c80d86039b8e0f2c07f8e390bea2fc21a7ca0315ae4bec59f8a71155a2974550834f0c052cfe39c91e31fe6406a56bcad716470fec5654ad787f62b5a50dc0b314352b5e4fc89bd145a29c45568a5d0f2a2a842e282f71dee0fe44c083f72312035c39d8f2895a740ac046c64b0119280e4d889ed14422b0c562804514d629048fa8e49153527ee3d38721a2da44c400946758cea203c3d390730e0643147a886091fad0c3618688310e4124162f493da8e430c343d38c308ceb1e9c40786750822103c6f946a7840a078a33ac80f0f4e3b349ee87fe8cd7363c73f8090861b192c4a7830d195241ca186c7a90e1604bc83987030db641e435386970d3232dc2ad866b140619d42e2921306191a9e87b87bd069641e465b855b0cd60c342e28674861b4de41864675954e294453b87391a9519ae3e28b9f12d62e8439c92448ab73bcc66e87f8828f051c04840eb9dda03ac198439b8a0e1a32186ca7515362a8486982ff258504be097870f226e00c4839870b0e0617fc2dc816d103618ba178c1ff277d04be097870f0e1a1d84822801e825f1c3c89b8baa81db03b453841098f2e1f142ad865c808b042440a87a9021204bc54d801f154e15240228e9d188a43043354109821209263d386a682132b14097801f154e2a6c56185c50a920114546824914d60de48fa87a905e2042461e91b7232625d41d98a7d119a0c245f58331120a04c40738d910c6209ac6b2809082130114546812f1536007c5538549158617148fa82f1158a1ea41248a6b144227b44d885f50bee17e42c080ff021227ec6ba8a7d18d60c343a7884c861b2ecc63591a512c90bc65628a2113da26c455c92f7170a47f49958973173e25d423b83cf21e62de2124cac5025e007c5538a9b158617142a48a2113da26c463b896b1742436a097c2f1025e29ac1a68249008a3bac7148da31a32048452b88150ade087c56185c10736431a178c30d158a0bc41bd8b4685e30c345628249008a1aa433886750cd2203c178439b9dd62e8407f8a1a85e3092423487a71d3a01141cd91db05e23084306c6090af90bc630687a7218a0bc4400439b8f4e1eec12480450736048c775439b8c5e18d43068546861b0924097804507f61f84535834d05ee28844f689b10f523bac5cb80ff1746322c89e85f5158615f46108519102a3d5a124c30d15860924022839b0ae203cc40a87bf0f761aa43cf8ba70e4219f45c687d887370c345618249025e29ac0228ad311562ff41cd4ad394ae087c92290eb23ea1ea4403872125910e6e1868ac3025e29ac1248a57069e0bdc4fb857101a20c7418f839b03ca07c453e8ab10e422e9c3da867e8c1f0ecc1ca430d9ad615c4186812f14d6092452b834f043e0bdc30787a70f7604841e5831d114a227c58d8af321d60fbc3ff872f16d61a32307c9ed025e29ac4d88a21002e2b12186c80f0492) (q (ReplayFast.packedGroup 6 0x20d44ae8b1b12ae2e8c76e86db079e1f242e085cb02c64be421482d30f1e1cbc5fc86870bea11d42db93ab094908d61ac822f1b5a25545c0895d16363b7403683fb1b5a25545c08e6b12be20d46278c7f1cea1da495580670f26208c7eb8897131e3f62021c48109060134255812b025a039c0db81fd18aa010a03fc7c1046a471c6d687c1046a471c2c48f6d0b1e3c6c41c8e9b189e25545ee8af1170201e403f83ff26c21fa479485f919292bc63e088391d3625545c08e6b1dba257458d8b772236255c5d18c7f1fae01541e787c90b963d9461e48398c121eac73a8811101b20e46c3465b89f644a2306c3ff255908d62448e750f821ea47b392f90cb63c6c1ab82351e520f2c17b8af10a923db43068bad182e203474d4af19e520bdc1e58f1b1dba407c42a8f6d12d6183463b42358f82196c78d83571ece4be43d484891cea232c7918b530c1a2bc43cd8235079e305c74d89fb019237bc1f881371f15305e1fd8fef0f912bc624487c10cb62d4c3068f23043e3c6c1ab8edd1cea323c57883cf0362305c4fd8e9b07f61b9689987c88c1b1704188c56f0ad6497c1888eea846b196c78d8f23008e1f041ab8f6725f21ea476e8e750f36153c2a882351d3627ec0648afd08ea183211acf23043e31fc97990990dca22bc4f48a1d17623aac11a4c8f8f823c8c10f865b1e360d5c7b392f91dba31fc73a8af1155e1bec60b89fb1d36027c1fd874f0e9a20fc2fc81031b95305e0648c1719252bc679187c11ece4be43d48edd189e39d437289e514324bcc74d89fb0192343c6f783bb05fe2bf45d08d6b1dd127ee4068c8f15e227ea5a9c65b1ff63c6a32dc7a91cea196c79488191889196e24c84891dba39d4838844708a2196c7b69159225a15c44528f2301a22ec45a9848d012541c61e584991dba39d42af81f10c2a3c8a7fdc58b1ed93d9e36d8e75003e1ea47b38b5886770cec4674fc99dba446c6278c7f1fae3f247fd8aaea08b476c87d50438a8a46c2728c5cb1ca1407e17b8baf257d3fce4088ddf22da1ff2463c3cf0fce25cc4be8163118d3f661718426992b325497c4c7f8df21bac55744998f5a12641bd8fd889333c8c10f87c1238e2abc73a849917fa3fcc1a5837b06f24c247948213063a4bcc4a480d11d361ea4018880d22ae34642b8856f09f6412430644998f82471c7f9892511563b7473a837b06f2417c794872f093243ac4068c7e9fe71f048e38fd98f5239d43e087bb0f7a203434f92f31d35390e1808e429faf3f5c55786fb107d3f5e37686e524293f2637286fb143a38927b6ca990dca2a5a7abca8b0dca2a227a8cf5106aa296a7a8c3551e453ca69388a669e3728fc3728a3c9d9b3b340cf80189d9b47040cf81549c9b1c646c64e4989f611b2036cc1b0e9a01b2723c81722fd37fe1a982f721792dde3a68b7697330bdc1a983d31c9a22b25a3c3fb26c11fae2fc87ea862f18e45fa8ba3119e2f1418b87c6901f0f2c77a47f183ca30722c2c679276e0834102890486cf0fe40d7842686273a1404840c9901e28d4189858501921a5c7518a830e721fc483c8c4b06ae25dc5d08cff10620d9c5254831961a1e6467947f1901e1ea43f8480f86262d1c52580c90b0a1a5c7518a83093e44e452f4313819247a453e40c99c8e2d1c5258355062629d400f8a770a9216143d48dc514fa032452f918f21aa2e645418a7b106230c2064ce47168e292c2c287a91b8a29f41708355043e29cc0888313003e29dc53a8999141227549a180c9102a2a0c83c8a810e7207747e489cb1bfe0c0c180914b1cc2320423b881e8fe316146e28a7d146a297c8668815101e1fc49a58a809c8f28d453983130b1629d2609c697182537163488b5886273c6c53e8e4714960d54189821f0b0a189c5398503146a011c66c88810f522d3c654930d14f6187632586c88627391c5258f1b14fa297c1898a83093f1ce47664313901e3ca42c28bdf0f4e3c6c723849f02e2421c18984871b0e160c724861d01aa1d749d2449f94fa161453d8731093e3712794c5850f4e433278dc819252216125efcbdf1ea1391e7238ef314f9391e723837714be45d4540934b0b0a1a6468c837b146a203c3f8ca8320f21ce43f84e479c8e1612785c64d0121161612485849ddb3bac2b84d7ba3c235ec87e45858b0a3bcc7768a4a9de71ea434f8b589ddb1ea42c28a79043e3bb42fa924317e211d407f881918161eec495834b116241e41a34eed843e1ea45418a791dda03fc2c1847518162c6c4bc8c3c9ddb087c5419079187a0d5464d4dcb993630f25dfc3471e3630f22c2c58515064b645408a7d0e7245d491b45859b9628d400f8585150629d453b854914f218e42c58a730f523bb452f918f19ce227c8958bbf230a1a8c9a58d9515013bb63d48bcb23d2292c7a98a7c9b97007c2c28a8314ea29dc2a48a790f5218e44cc8a0913aa2d1c5258f5314fa03e440c8a81188a39a452f45859b961e9c40785850f6d372e53a8dcb14e61e9c2c58a351d46203c9624dcb94e629d453c858b146a03e4540880d0f4e372c3dd869f06960de45258a5f2696463c7b64b47968e2a0440a9194968f1f0430a8a8106f62d1c89392d88a37151c04c851b23853b361b082f707f64ba2174c1eb05d2122a74fd18f2459362e0cd8d8a9ce740949c087d702f62bba72bc515055e) (ReplayFast.packedGroup 6 0x106c3aa8a6e883703fc61884750836401c8fe8a688837308404d9249045a1d7c83c91f502fa1a6420d820927760eb220dc41b26991d7e5c28977174232323aacb2305ee0d0c5d0897710951466091824d0a321d5430f85e50bd22fc49218b93208e15c23aac24d024615ac2b78755087211b40399151278e3baa3aac1230ade1ea492191c90b051ca65658ab7158a28ac52e451982461ea428c92430b06182c17791dd268d18a64ff9151274d146668c904b0246497c1268123018909363d4824d1a324d4c3dd42ef8f52490c2c1860b23ba2e942368570849b048c3d4824d2486160c305861f23ba15ba126c8150f52048c124824d0f7a2e241a582ef0b82179428c86290d8f445420b4629849220543d48b89062a4bd45788edd0ebe45ac310d43b0c0726fc4ba45198f52032483c8cb70ab60bfc91c8b9685df15ac92f856e849b048c28c926f0ae215ac79e85e523962fc407f91db102a09243da87a900a2477c04c80970d523664243895b040e0074064822d049a0b4c301876505de258436a4603a5ea180c565835711e5180e97b8357170d146609190490872179427a93eb19522fc474b862c82471ea40298c4506f244e4091912115a203d4314861f0bca41449b2412380a61ea46228815008a09240918cc3003e14640649079196e1ce42ad8c4b12fa20d41dd8973229a0bca28cc7a91986311440a80450492007c046849925fd0236184808c893345ac97b817d05e60b8424c85c525a64de454c83fb1a2a1b7c2cc82c489332a949f78923107905f61fd92f7170a2e7c4bb86df174233fc6c08a548247048c00f8053061244e43d48c45102a011408882490d5244441a793f907f605f428c8aa31b7a171468f8b9f076612647e2931501ce19449854519889e01121a7cacb156e075c55686390b8a31ca091c0530f52311440a80450492032400f911105fe048c5658ab715262ab43778c408247032412487a900a6311440a91390d52444400f804502224fe4091817d902a2ad463d8aaa82470fd41dd87391a3d014e3d4801b00a6205496540538036011412491a105ee014c5658ab715260f2c1a686ef02461322029c01b0492468417b87a9069a0fec5cb801b0492014c1fd91a1069a01143d48ba302fa490c2c084751f7603fc08591d1115e2e8458d89772042245c7e680d50ca212140098271278a1b6436d872f099246020bec249069a2ff417b8b6d17460fec02287a90bea30f44bb897d1a0e2e840be883500724aac63b90db227a005c2ae911082fb33fc5d08ab5181e11d42c180ff16464742029c01b0492468402280c900a62b2c55a89b914522a443fc891312ee25d423c8477174233fc45a8e1f1811014e00d824923424d2c06482f9008a1ea483c817d069a014c5cb86ef174628644f289a9227a36f400f8d1f152d05f617c8ab71526313c1a686ef024718e44b589ef123a2cb40688d210cb9014e17b83fb1fde132200dc0450f52330c00d87a90f7a0d2c6ca824912fe014c2ff88e50ba6007a029c053069e1b6c28c864b1d7d014e3aa916b0a322cfa00dc7a91986014c0228249003620543da812301fe18840be86c70db605c47de872915ae3b3492c83ef20f20a5c1d6417d8f5209244e18621212205f4301916b0c962d441e5834d05ee3ddc23087f08c07092484887a90c051fc62e087f10cf9180e4e1817d07f6180c69985190b823ddc5a846218492270c3d4801f069e146461882f50c42240453846218492007c3108a5d155a2a841e5834d0b8a1f247fa909693872c8c97d49019492478c10f81dc8c43007c1fd89c3093e0bca28cd2ff22d6438c36f849f14a905f60648cb7266202041dd94108247314c2c0401b8f52330c029804504921eec1a5812317ee160494585831d4a17d43038fbb1842121c009801d0a32006c0dc81270c4205542b8817d0cfa2c2c4d3829f0fbe0d3c4bf9383075a4bfc8b5936321c60fbc36f897705ee29545d08b0c82fb1b6c5d3834e8037011412481290c6a17040be81550036179c8ed897f04c6240436d81712356441c56b49018cfa106c480497f996a0322480d383075a4bfc8b5936307de25d456b8ba3256914662a384f900ea2c2a091c7a90f76048c48085f523d618cc28c924292031ea43dd834b1986092480d8249008a1ea466180ff0f76048468790df0696044417b8d65159627e45168a9314ba425c1e5897f05c222ac4578ba107f20fdc5fe8b1b1186482492984291092057c4804d65a31a30f2687c2490f521eec1a580c920f232d48128d6522864bdc77c87ee996b32dc040901a992b172c4204c8f8e7a3c9a63fc2cf26e931565d28486989f1bbc84e45758ffe1ff4207916c88df48842ba812719690036006846e982f28ec06e8a9497cf087c2394b5f87664f9a5a9c01f14c6447c5324af18f52299c5c4894c937f2fd45d1865d0f8a111c7d248398f8220e48e38e75103201fe3e08839238e39d403f8be71ead20e63e0823510723a6a4d7c811101b1eac304880c894b45b45908b5e846b1eb403f8f571dba39d43e08dad12ae25744aa8ba316362e0411a80110d4201b497c8f230fd626fc7e4423580fe3d5c73a85451b5a257c41a89551702257458d89571dba1b6c3e082351e463d44252806d1f920ffc4c787e7084e1cbc4d744a5846a1f047a8807f1eae39d42a28dad12be))) (q (q (ReplayFast.packedGroup 6 0x2e6c0918a46835b195c3e081330ed21464550801f069d04ce0f18819158a2d4c55b881515961bbc52e8489137a04cc5878bf512da24fc70a8d2682672d4c0f18819102a1ca453889f9137a28b452e8489156e2b2c56280530d5e04cc18486ef0c722f147d9865d03ca06b43e383b3065e0de420b41ad94ba2b141708acb0dde28b44de89f912da25bc4a1883516721dd470a873d09be14d447788f11092208c0d683cf06aa10a2099c2e10dde18e406483bb213a2be4688896b12da259439d891d128622cc5e28fb30cba1dd40f484df0a6a23bc478888b1092208c13083f302660e3a0f1cd190d3a2b145a98ab7049a29c4029806515961bbc52e821f196e0d546438c070e5e07940f1879f0f664fc488b93b102f614fc58282730cd625ec3c4c5e5033919ae5658053158a297455b8639003e2a84556866b0b8a291c639891b01ce111c23a84c50889078e5658a5d043e2adc5628355180e07943778c870e5e32dc0298c450f76291c0f1801f0cd72a841aa82e115961bbc31c8a2d13f22ab43ca85c5276631cc8c4896b12de114c2258303123a20d481d8e1683c70c2473f87890cd609cc70682cb03c51e2618486531946024419a424d9a321a740298b53062a1ca4703895b01921e241264b538d2e346434b881510322b2c029864b02e2304c33c801f03ca32dc437894f14e12cb636986d70a4613423c4d1e90492014c53887890d2e119c0b88dc08f1309240298729102a179c739424d849a1e5474345e39d4e1d9229dc0c9049b02043aa40c58f52371200ac0150aaa03141268053008a00542aa80c515ae14ec2ddc01f093114ee6578c11003e29940428aa4849b007c5554015849a2a7c313801506f6270a126c05315ae0934313801506f614ec1fd8a690b76295229dc01506f601140298ad70a7602161fd80851c6d14ee313875500a509360228ad715321b7c1fd87e712ea2e8c264915b16a5031602980c50b8a1ea40228c1902f903168ad8053018a152456b8a6f05ee2c8c73687e6818b011456b8abd0b8a0fec4b983cb14d2340c608817c80a72b1455f824d12d624743c48a7100a6031454981c914ba360c55b80cb8d2e365a062cabf049a25ac56280c50bc62972062c0c500a61e24538824d12d614ec59640c5892e014e3c48b8b157e09344b5891d11462ed40298a4714e22b5c28c836315960f2c0288ac50dbe25b44998ba1018a4c047758e11285a095c07f82d30d323f74065864f03fe493c0f182f71c652ed65628a7115962ed452386df06c6482406885711f4e111c8b98ab6976b1ea460c8e6f14b92e2e3d48abf0f1229c4126896b123a2e2c5498bb517ee2adc661916a97ef1ea45628d83183229725dacacb14e2291c1e5906497172a845388489165a006c0f04b3999aa2b123c4c78914ba09344b58cff157e4c345624789883a0ddc126896b123a2afc5628ab71c262a4c8178519154109363d48bf7176a2ce45508789179609323c4cb8b15962b145da8abf1c960f3455b86dd0f8a05a431d8b39145a26f44fc8ad714ba1e244a0893f123a24bc4948951166a07a46408f950972167440f830310a92fde5c58acb157e2fdc5624b8b976a2ce45508b8b0a77179c40a856b20d614ea5c5cb391542179c40a856b20462e2c27e906e976b2ed440a8c211a312ed655f8ac515962ed45fbce3714e12ed65da90f722d52ed6608916a967315545fb8bb515961e546cb8b391843437c34c904e9673155455f8ac5167229c461082f71e5530865628b390d464ac259cc09516722a4c351914297ef2afc56286df0aaa1f142e290e0976b00c449a8aca9727039c0674b8781220cc232dc56f0cb615c259fc54912912ca609880ce963b2e8c77a4b15822649aa237c8150f76179c91f902308de3f8a578caaf0e622ac2334c8f30cd215c256bd2f715ae09245624ad7a5ee1cc41248abe94572b0c3988abc930f36ac562495b902a1c4a4a9c7a92486160c3058ba49203240429b85b90b7a14840094901829e2c5220dc73322390f461e890151fed032e20d80cb1eee4f1c2b7441b8836119c775441b8f5216042b589530d2e0312065c0cb0ae227dc4ff93c681971ea423080cb1ace1f0423084670f52170412491db0bd2254c20d9242866f0ccc1068bb50ae20cc423090f886670ccc48083369247038c0028e64922f1cfc2fb8bf892270ecc6ad49018f464c9487c45f19bf60f842f848f38c9e3c2a440c46917d117c62f88dfb174e083444083350f4643e4472c4610cf922066fd820d0be22e9c2b4867d130e3c2a3fcc0750e3e4582354c7ab0ae90d9e524836714da478c6d6895517021aa42fa8609187a29c2354c95d1636255457986a901fe087c3fc83410f324d5434547f987de401c3d588050e5e4d5434646a9843e0d1c1a283ef200e1e643d586091c6a33ca1b3c37d0d520d9c73c8a6086cf28cc1b387f18b16298a354c36714c628cc6c4837d0fe229221b3ca4906fa478c1b386a90fe31ea453387bd0d3a29ac7a9824914e11aa652491e306fa0d9c3d487bd0f7620643544367843e28cc502899513a200545308047018a38a4775869101fe29ac1708cd911022ec45799037118a0d1c1a2836707ee0c0c18090528ebf2c7458647558fc2424220dc47500a21ea40658e8308362b2c5388ac518ee30c44b58b29157d106e76680ff0f52) (ReplayFast.packedGroup 6 0x346dc86ef1de62b123d2caed0f7d0e3e1b18bfd17460f0417c87a50f4e34643de834b1b721f245aa831d0db617040f280d10cf2192c2b7801f071e1b7c124881915891e9e1b18699049200323d2c36317fa2e8c3cf87a7001a1a646dc86db0cf207948ac4795810604fa1b1c2f9174631dc26488b507ea0d8c3d286570f622ff44e78c2d02ba13a47da87290f2a16543d989911f29220e3de856f069638fa3cacba318ee22d41fa87a5185a1ecc32b8bfd05f21e5480e47b39de60d8a3d8cbfd17460f0417c855510be3bd400f8bfd17460f043e0901d0c2a322a3d2c3630ed22e8c63b88b507ea30b40ae84c909d20be47da872917fa0f041a68b6d063a211449b86fd0f4a157499547a5974613241b1876905f222d41fa8fb518ee13a43948c2d02ba2ff41a68b6d108a24dc37e8b190d6a018c4868523974631dc45a83f5185a057426484e905f2233c2cf85d086c72e8c63b88b507ea30b40ae84c909d22c6417c8fb50e522ff41e08523004a02d44228841190221f4449885b10ce1e943d98ae70f6237341b180e3236a157409f80831f06233a3d8c1c10f6207da3d9ca9b10be2e723d8cc7702ba0fd418a8385045e4e5c71b8ee3130622fc0418741170204fc2cd892c8f4b2e8c2648c7709d222d41fa8c2d02ba0be47da872907822ff458c8fe70a470c74190836106c6009c0e08b9d108a2b9c29147298e5228440518ba318ee17042b780d10fe51e5631c859f119d1e26068832103ca453c33f864b201d1d965fe8f9c8e532e8c6aa85550b8a2854394801f14491ca65fe83c105f21ca42ae8a2e8e530be41e085c517fa1ca406b8a2e8e530be44678ba31b7201ec03c8055116a1ca4435888f027e3e0c7e5472985f2233c4e08985133d021e32c80868cd7172c45645bb80ea01c42f94585a16e159a2afc34d14e1156e0068a5d06d22b2229fc569066d078e568856b0ae227dc027809100ee12040f1452788fa143428885a68a4721f40fb45078e162d9c9c4802b0fae4cbc34d8c5e89ef174c0a7939e894f03a42b8449981fa16f44ec890082e30054244800d003e44440b884990e721f944bb897512f233fc5d188cd1286129c4dc89f51452296c55a8aab23020b8466a848d0ee61bc437985070a6a23bc47888491046171c09a8bea894f452c730844f14322a8c4d493cb22ae17144e5877311ce169a24cd111001a007c0228aa7158617148c980c909324bdc20b83b3236d1266561800d232603245588045187634fc1d98417157105c600a9111001a007c0b889ed1362288452b8ab1173a2a9c5618add0c720db42fc85f70b8a0d442468849190247d4194448da5661d3c1fe8bec86a31be46388f04865306c41e786e482e305c400a800d0e72113c52983fb06aa087c3f381dd12ee1e6467f905e82e300548c3800c8197113c55540158196005419440cb803e00340b892f70196005402787a925fe123424c85c502fa0d4452b91f5157211d43f3821f1a022f8a24cd2ff0b762a9a246d2ff09322a6a1c7caa50b8a2a62179c53f08ca12ba0b8c64b02e21a5c33c8677041a08141c7846500ee116c92482f3222a05146a342f3802a032c32581710d2e19dc1c7804f05e61b4c293851d09590e3e00f8f7528490bce064801f001a095c2ad83bb05e6491454d8aa7163a22aa179c3bb138e0bcc6d24351a69e15f200ac0cb0d2e0054325835102e2007c33c867708ca116c8b38b2d1bfa436404d8f7486a3032c00a864b0d2e05c400f86790cee269c232845b16590ca61be8e788527192c7ac870b1bfa19dc7ba846508b6026c86c8b2c849b40ac3d241e99946105a0f1c4f7094d075e2b7856b01e62bbc4cb41ad81ea0cda099c56b0ade024e0908eea801b2974099800d158a03e440c8acb035a024c28187a91a3237143dd8ca9156e18e40ea82ef08ea412c7458afd065224940648417107226fa0eac5430f11024e53881ad001a2b1411d8691156e18e452e81f102662a4c07c8acb079605ac2af8883124a024c2468e8a835b06b4538801f0f2a0034562813314ba1ea46e28ab703ae07c431c8d0d16e906b6550800d158a20640998a9326860782006c76900a606b455b817103aa07a40f1801d0ed2014c0d68ab7001a192c126801f061e09cc88c86d3165a148c2f0910f0ec907563b48053035a2adc00681e903c6192c0b88293134e32dc0ea91190da6148c3b282cf221e418c4ac429383c600743b48053035a2adc325914f0cfa11a41268273165909360d68ab70ed2014c0068cb683d3078c00e824d0ed2014c0d68ab7001a192c14982050cf21ec45a88cb683c709343b48053035a2adc32581e90526078c654858524b21ed410683370cfa118404842938ed2014c0d68171156d07a63b48053035a2adc0b881e884c303a42b741e98ed204cc091876900a606b455b800d1596093453883cb14ba0d84170864b02662a4c52381e9161619f414f829303ca0d444418bb117fa01a4462831b0192108c17a8b0083d3291c3b48053035a2adc0998a9304c207a42308ad284c3297453883610ed2014c0d68ab7001a25fa126c1ad156e1da4029800d0266048c3d4876900a6192c866894f196d07a62c58aa083c704cc5498aa103c21da40998122801b2054631800c835b1da40298133152629740d68acb102a256c03280c914e207c44e788a51762)) (q (ReplayFast.packedGroup 6 0x3f02043c0c102ba2e8c1e087c917fa0c5475c8087033103065d183c10f922ff411780c1069a3f02060cba31b720f043e484e90022009c39482f90f62233c1fa8ba307821f2400888b5163230b40e0859f018105765d187a71b720f043e484e900220a3401380030e5222d417c89f107ea2c6461681c102ba21144158c81126e242c19088cf1e3a148a190c28d0cb21ad437e42838c16004a0c7c011004e2e8c6dc83c10f9213a4146872919020be41e888cf1e3a3e52060c011174636e414683c10f9213a43948027108a224c420887b105621b445a82f903ee325c9e780c1027e020c0c7894e83333f04034c2f90e5200440138ba307821f246dc84e90f62233c1468bfd063a15747ca806908022772043c011174636e414683c10f9213a401380030e5222d45fe82f9121e10141b48c2d063a3f0487881990aba021a034c011174636e414683c10f9213a4013872900d23252069d1c10b0d021e2cf8f9480230be4043872900062e8c1e087c91b7213a45fe8321004a004432b816701a624b20cccba31b7222d417c88cf080a1ad458c40d397fa0f046e6835317461e9c17c88b51f6a018c2028ac8810f2ff417c83c106422e8c3e481670b8236e40688dcd0f4e1ca445a855d0172034c1418fb50722063c2cf813f10d6216c04340d3817215740b385c109d20344012882b10ba021e071836b1efd00465fe82f907820c845d187c902ce00946e680110aba02e4043811d01c5021e5d183c10f9236e427480630e5222d417c885710ba219c41588d105063ed455b83910812167c09f401197fa0be41e0832117461f240b38db909d200946e687a70e52233c008836b01a627c4559863d11ed004617c88cf174636e441c86af17fa0f0419087c902ce13a4012800300c61ca445a801113ca2adc87882831f6a0e4405a86450c86209c414886d10ba224c2038ef501c500465d183c10f92059c6dc84e9004a1ca445a82f911a2122c415884510da21744498923279e17143ca40038e5222d45fe8ba307820be46dc87c91c96405c27481990aaa00442e580031b9a0c84012882b108a2174449811d1245000e00888b517460f0403187691c96405c3e48db909d21ca42e58027108a224c473859f10fa06642e08bfd05f2233c043822f0006156c79a4011833215545d183c10f9236e427490170e522ff400887b3004e1e241b48fc11f291e2600887b3174636e437783c10f92405c72588b512f500461c28ba30f4e36e436d86ef07821f242e081990aaa2ff417c8aa9156600443c48f7e83332e8c39487a7114a26d40318769153a31a4445886722922b240cc83c10f9236e445a8bfd05f2000c3df83210aba035c3ca88cf080e0e32452c1991746018c3b48db90dde405c1e08e4b0f9222d43d988a51542000c4bdc7bf02ba3f2c47381c1013a223a3dfc027174636e437783c10f9213a480b8e4b0e5222d417c882b108a1ec4436887d1126233c0fb88e701821efa452c7b3004e2e8c6dc86ef07821f2427490171c961ca445a8bfd05f24524634884510ce222c43e88e70f2a0c741b481f7000a1efe0e093e28f2b2e8c8a483c10f9236e445a82f90aba035c467813f031e1e523d9cba30782018c3e48db909d2405c7258729116a2ff417c8dcd06420dac012816710562114420886d10ba224c491855d01ae233c3ca840713f2267a203c40708123e0c7a34795963230b43ca8f8283332e8c1e087a700c61da43e48db909d2405c7258729116a2ff417c85951dea172c9ce8aa113422774415884510822174449800300d23734190836b124501a65d183c10f92172c6dc84e90e5222d417c88a50f7d018e39488b517fa2e8c1e082f9006206646dc87c909d201a41b28b6d16aa0c747e0828d10562114436887d1126018c3d98e4b11ce02d44bd813f1dea167c4ee88cf010e190c7bd497b81060fcc4a7c98316311ece5538ef51535018e5fe82f917460664034836516da0f043e48fc10e5236e42748b55051a018c49c88410aaa3e544a789ed07a21ecc37e494f97460f043e48bfd00d20d947e0872905f22db46dc84e916aa0a342aa8f95108a224c43e882b10ba0c7445a8e4b1246239c2cf88cf0236021c8a387ae91cf0f0417c838d1f960acc4c1406987e201a23dfc7b1119d01a65d181990f821e9c0188db915821bbc5598315070a49cc32586db116a2c6412b86d30dae1d6c7ba834d00d11d9654d86ef152d0f463948ba3078236e43e485cb07a22de2200cba307821f242e0876487a313a439488b507820be43df88a5119d06665d18db900621e9c1e8819915761bb43d38729116a0f0417c83f1163230b412e8400833306645d18db90db61d4447343d183322e8c1e087c91b7213a43b4872917fa0be41b288cf16da3f041e890ef125b252487847bf8c921bb43df419997460f043e48db909d200c43d38729116a2ff417c8199273a0d946428b6d063a3f04146855d1f2a21044ee88a483332e8c1e087c90b8220443048b950c5e06648e2856e92372a5c2e28aa2921b27c44da8ae2880324bc45a89f1136a2aa4784813902763b5420086eb0d4d239e45a82f9119e0fc431b8fb7163120063cf88008f7f22d478486b50f7d22962cf8f1703823f2a3dfced507211ece5fe83c105f20d9464290ef26d51e9e12487a68f630a3493280868f4f0e3c1b18ba3156e) (ReplayFast.packedGroup 6 0x1c8601a805510591bf601a80551085022601a80550111196602a882a8c7b015442245d180aa21022bdc055104515d602a8c808ab700d440e452380aa2b92245ca53089e295a209c055006a2984548899d1fc22932204c055006a299c10989a914a615ec55a43d1956618e41e84407a3b61006859856e87a329fc7408a5886a70bfc53f434f959229fc55986391d910a0e5c08af327a502f676685828177015401a88b505fe2ba474684051dbe420c85e85151d96022405e80bb1126233c705839305023dc2075caa70b8a2a6a01dc607050500e687c80ea806f0f6c854403586a61ea41a78039007600d431b86410c7227a44f2867508021a34397803713f21ce460189ec806f1ffc6c292eb22d900d601a83d1223500d61a987a9069e274451189d1223624ac4e6834f06a64d0c4e488b1111200e401a803706b6101a200c92b116222241a987a9069e00e401a803707a2274466389cd0802101e1a2834705fe032466c83fb13da27ec4fc4401869e30e41a943d1925622c41a9834f184a0d2c773435386a627c20e8c61b03a10d4e1ac8352869f0d3c4f88359069e27c41a9c039006e1ebc4ae895516360d4a1a7c3d104920d3c4f289f9007200ec605892b116235e21e8c9d107a220644f643d1849227e41a789e50072113c39c8c0913ea2c6c04a897915d227521bdcb0504e60faa1a7c34f049227e21a9caf323e2446a1a7c34f139a00e401a803b103227b439c868d125622241aa8cd8869f1ea41a790f713a10d3e24b89f5069e27e41a989dd003e27842e2849713ea00dc6994353892e27d434c87a9006e38a41a58ee705ee34cc45583cb0b822ff4441434f8d323a8a0ffcf81041237ea0c7c8151c0d0296327864d094d028e180917c811f1d0c8fe8433058901f6262807680f72a9c07c8aa880f3472c4f1405980b22b9c48d4059a2f61f1202bc18f23422f2c9fc405580f201ec02b807d00aa01640528a25011e2804051834f06ee0dec50289fd05ee07fc514849722ea4854508801f01ba28543f98a0912b63e8440a883f0db6482c73d8a0c83ff023c50080a5144a0d3c1bb8a0505ee0dec4fe834b079607fc46188c111462e8c18e885f01a228446ab856e869f0d3c0528a250f5201e403d805700fa015402c808f1402092440a8819145a28a45108945089e48521a7c0a5184a289211ec73116f5029e23389f6814b0d4c0528a0d0b1e27f41a783d114420fbc1ac87ad00fa01ec03c805900aa029c02b83fb145a18245ca9241100a042c514872f196208f45bd43d187f60fc451683911411094e36e8b7a814b0d3c0528a2d07f60d4a052c253011e28043508545014a28a440b89a31bba0e44209916d1b1502961ac8bcf01490e46408836b9fe6377c3ab8720814b0d6405280a3084e3ac41f783fb141228b44088ddf1bb1094e1ac808f140202940538a2106d628a43d7895d12be250c41a87730eea07fc39886db0dde094c502436b86b2029405383530f5e0fc41fd895d141228b44a1880b0ee61cbc2ba436991e615ca129ca1d14321a6c129434f869e0d4e1ac8dad17a64aaa1a7c3fb0f5628b2190d22121510c3634d91ec85cb202c7804293a4ae03cc92c425583ea198211ec6df107d079e2e084ff1afa25ca050c0f51e3e081c92b408f811e28941ae808f144a029405087af12ba2ec492a408f811e0924516408f83ce28a407c8a210e72023c7f48a19127a2e0457490df1411023e0f38a2901f2288439c8fe9011e25020f3c1e7144209245168739164a3fa20ffc3cb1ed5079e1aa81e71ed64aac1dd8a0907f627ec51641e79186221492e41e19eb20784731870b0cee37f414984ef267237ec5f441e185ca3cc20e4c2951bf10666523800d047a2b220aec64b13cd0306048856e810f0dd47a0406980d2172c2e4884480d31f243e283cf0df22112029c07723b62f82006c00d010e1a8c0e48acb02ba0f2c0608aa1003e01a48848aad00a63bd44b2818f0f3e21bc67481e50c722adc33a8678831f021c00680c103922b2c0ae83cb00d22a8400f8aad1dea25ac8328a47009a25b44a1891d158a1a8c57689c5156e1bbc8b98bc5088e079451390a304a903060ae800d010e072456580c1158a014c5d58ab70dde13244b5891d05ee0d341e589ef01a234848b9415d801a021c3518a7106ee38a2043c00d02ba063c40c80530c96021c538830d2209021e0ae818f1032014c3258087001a1a640cc8acb003e21bc33a8efc831f0574043800d0d32063a0ccc00d0d32205407c938900a505763d4808700d22b140ae87bb010e2a84549800d06f607820c7c7a500190576043801f154220541a740878f52021a076c6770cf211a40ff8209120a01da043c18f102a2b2c0608053158a00340ae8b8914e2021c57380ed156d021e006815d171229c40c7881515960304029808712d6228c8ac81e51ebe030428c415d81820574006418f818200343d487b702bb1a6428c40c19de60032043c0870cae1462043cab7018a19d40294069801a1a7c5768e2880c7133c81540118e4a1c649f640038f4e018c0438ac900d22ff41e082f90ab60c740088a5d03ce3c9448789f9004e000c3948ba31b721f242748167105643c448583d1031e174432390ac80d3018c3d3808715920c5411780c1263a01a2060c063010e1e9c5648bfd17460f0418a87c9263a)))) (q (q (ReplayFast.packedGroup 6 0x17741ca814920d2018c4804485890a132a418cab7157e324456247d988ce02946c643b78d421504257419f8c7a22720cbc827119d04b60cb819f025909161e583231fee0344330844704890dee39c8830852f267c213416f934a1f6c3ec93811bf21b6c55282a1052e33546e4902f19321cd40b7853514ee23c41db908e85db194c1bd41e787660eec20b80c88197092403dc1e7019200340658a5114422a8c3d689a5138a01ec5558c4d05da29940f882f906c22612176c0cb138a2a9c8f4881903ce03245288a2115461ea4622863905da2a5457e831108ea179417742ed938a2a9c40c87a9188a28ec8f4858b150d079e0068a1d155628945118a21019628a41bc8417001a28a451080cb14460fec1bc834b143a2aac5518a5107660f5c1ec9115123e2a9c40c8e590a86067404f81e709e21cbc17682710da9247e37782e1123d28a65108a1d1556003455187a9089e2a9c40c87ba94472a94511800c943b00343d6807b12b62872512ca6514422a8c0658a51134a0fec4504a2381962944510919115451cfe39f8794943b1da40658a5114422a8c5528ad7215d271600680cb14a20d5451240cb94421ea40658a95138a462c28c87a91a72271640c80cb152a27148ba8aaa938b2a9c5108aa3089e2872065c9c514761ea406588151d39032e4e28a3b0c2a2a9c124800d1442032c55149c5944627145324a27a3b21f9a4e2c7a90b162712511c7a9134a03742c58a870d4609246ca800d002e2aaa50cc43f143128861ab8a1d849200324e2cbcb150d0d5e4e28aa70d2228841ab8a51143a2aac89c8a22938b28843d48769144e0d2c4e28122944f0d5c5124a2194420d5c5288a3b06da20645538a258e7229441fd821f16d6028e05187e6944729944d2843787f6087c0a643578f52330c1ab8a95144610dc543435794461ea46618051143a2aac1ab921114c90d5e51d835707f61ea44d282f712ff3fbc4bf4a23943a2aac3d489a518321074532801701a23e9c60b4a21849200345108a1d892e2872510c7a91442300c5534a21849200345558a2114760d5c1fd87a90e721f9c4bb8ba119fe20c45288cc7241a2992510c7a91c322944124800d07f6269410f8a1d155605349a18a64943b29441aa87ad00f603e450e849f019202543aa4a1d85fe10145b54a19890a50923efc19d0376367c40d475fa68a328238dc71b0fbd054e12d825902a5135e07f8d650bea3a620d6c379035907fe3af930c814f1a6c7be80a7174e07fa0c0c4330a1a250c39c876f09ae060230dc61b164128563258dd694230dd494147d18fa23ffc5774495a6ee1252506c0f506ea082c199471788d21c5a4f2c0d502510d261a48424897703dc4798d0900ed107e5c6867c86731a4c7c042818ca61b5a000c2ab0c821ce4140833919960004498892f19fe24fc84f433992ee25e467f8943213d0aae320873919061f944bb897519fe24bc343850d194d0a0639c89e5141a332c0008933125e25b449f87c51fd61dba000c2ab083e065439088eb0f2a1ce46539301000225ac67f8bdd19560ce43d740018f8e1f140b4828109b616642bd8001097528364ba8979174624bc4a187c5194e1dbc26d853493cb107c15588ef07fe1ca220fc7390fce2fbc4ba89791746250c3e3841f0ee10aae3208739055625e48109031056627949f742ab8e72250c58d8771055632aa4f7cad713dd2826326864f01cd1c5e38b867e940b26f43a189ac9403445429b44e589ca27f60b4881c93f304842b849f590721f124f8cac920022ada4f7d3af15751cf639e90d693db376c920875d0eb644024f4c35319cd279e37686eb0ae92796a1c893e93c7004c60282c702a105ae0b588aa93c31e9c3c449dd961a156a4eccb4f15e620c24eac34d05122e8444449d18f4a15d24e7c92516362e8c4bc914b0fd6273639485749397294c24f8a669237246c2044927a3b6252c03b40a392ee1e644934069889e294a01ac0350145015602a8068921b015448647b180aa1ec24e4c05521e1271e01a8055168d270601a80552155268e01a8055191d054e02a803502a5267e02a80351cad265e02a80351c49228602a80351141053601a80550299261602a803522bd1d2601a80550e9125fe01a8055227923a601a805511d10a1602a8284876f01541db497b806a015484d40ab80aa02aa4b1c055006a3de24a7c03500aa414a4a2c03500aa4e6a4a0c055006a390249ec03500aa2bea49bc055006a4d82496c03500aa420200bc03500aa005a491c03500aa381216ac03500aa0b52487c055006a31e21a4c03500aa0d22485c0552799241602a8b7891ef00d402a90ac91ab00d446a48e780aa3c3a452c055006a39a2444c03500aa436a441c03500aa2d32437c03500aa3aba019c055006a00ca42bc0551c3d213601a805525c1212601a9058908b015401a8f64801f01540074843806a015476a428980aa00d4144484180aa3f4a416c055006a4812415c055006a258a414c055241d0f5602a83d4904f00d478b4825806a41da411c0351ee5036601a805501b116b601a80550b59208601a8f60903f00d478e481d80aa3e523ffc03500aa3b2a3f9c0351051002e01a800a8f7f00d441047b780aa00d477447b3806a015477847a7806a20923d2c035103d1e5601a805515c11e2601a805510991ca602a80351091) (q (ReplayFast.packedGroup 6 0x1554124800d10323aec00f8edd1a86246c06582f71621045e0b88555059a10242e281168813092400692f710720fec5cf42cd8f523cb20b8c7c10aaa092400687a910fe032c2e28dc5140605c4166896507272e04a1d4171802a1ea46e281231d0621fc06585c5049200340b8938b231e41e47f742cd9ade4dba0b8c7a91b8a09243258675049a28644a940459482162c54640158aaa045c3e08249008a1ea46e2855502e200545018c190b8a1ddc166938b1ade2d449b742cd8f52092400687c10aaa01146e2817112e2280a0b8c7a9179605c2022d1e90f8215541be801f019617141248045234231dc1e5896b11460b321c4c2f707f63522166d235257e3662165c22904560b2c1668e0c808b1f042aa837d0492468400f80cb0a920114124800d0f8215541be801f019617142278408808b0bdc0228a411562295c0f88639175e44aa1bec2490f522f2c8f4817086ef03448a242dd805200942b3423391061dd20ffc13f10d21e520c7c97517461f244bb838507123f7c9ae4181a066270208bc01f019502564ff90e480cb03740c08233012a063c1be8fe300c901ee81684f50a350196124800d01920fd440a807b14c2019449a8a8b2336190476c89b280f708cc03d87f1146501ee40a87a90f761eb4124800d0696032407c881500ca2b5c574897717422b3408b8979128625d446688b507ea0bfc6828377126a01ec11981ff10aa072c2818a3f147228c47848d4b05ba3f3c1c945038492003406480f9102a019456b8ae912ee2e841bb8ce3049200341a580c901f220540328ad715d225dc5d08acd02021eb408b893500f625d417f8f0906ee07fc42a86490f7e25e44a188cd116a25046728fcf0726204a0ffc249126a01ec00680f903fd063e04a80dd031e0924064800d01f21ea47108d94831f025406e818104660df47f18233031e3bfa275c2f915d2397c4bb897510aa24bc2a485a508362a620c7c0c904920034119818f14720ed41fa846f96823c820c7c8150f521eec1a58233049200341da82f907ea11bc42f818f172e43fc31c8ece88df20543d487bb0696092400682f907ea3fc21bec0dd030208cc07c8b9d151a3f8c275409581ba06041198249001a205407c87a9012a256c7d08e0721be11bc56b86db00f63a0c1fd844d06fa2e7454684eb8b162a6a1bec2f707f61f9c4bb88a327b20df45458a3f0b162a621bec3fb12ee2e848e882f712fa20d445188a912f2250c48e8b8112ea0df454b8a39015216bc5a090b5096e12cc1e4882a86fb0bdc78485491e86233c31d8649147a2a24080837d13a111365348c1f106d07fe2a48a9916ba44340ff8a9a8727092400680c910860e4c35b825b0b5a16ac2fc85f70b8e27321c9c249019241e41c9437d8b86113429984b309d508ce11988150f52092407c8e9d188a0034744853a846720543d480f925950606124800d01ba205407c87a91b2a1a5c3518181188a01144e580f9049200343aa82330492003407c80810192256c7d08ad70db640f2119c249031e003407c87a914a60fec17b86390e7202043f3923712ee11bc88688548303060406e41e98f4e223a0c0c249102a1ea43dd834b1b2a1a8c34b8489001a03e41be809500ca032483c8ad7030217d40f48ab919da3d5452b41e9a0f22ba44bb931b174233fc6078ce308ea02a42bf80ff17a106063f7897712ea25e45d0892f248a338c98d91ff08361b740c040dd846647a411987a90a062f2c53781e9153e092400f807b0a92037455a82f70c723b1c425450383d22a7c1248233003e01ec2a480dd156a296c0b88a6f05ee373c762435b82960eaa11dc69d036508ce11d80dd03d22a7c9768ab50f520d6c52d823314de0de6622881902450d6e11d8615024508ee58981e983d247a428141e98a0608ec34f80dd06f2092428183110bca0bbc23a87a910321eec591823b156a18e45228acb14b60d6c10f86c90cd20bfc54081e9193a4c6449587ed116217d478c83468d93087c1bc8a4506b60c4406e8ab50c72092456590990bca22bc1778b1b1ae51a7637e88748a07092456580dd230e092406e8ab51b9e1ea4281848900ae2c8c4258977174233fc8e88d311819140e06e851886f30de43d48da30d3e3064091437986f203741248acb0cd2140c34e91868cd3296c10f82491596037455a8a6f138635e434e8cd1152105ae17b816a86f31ea43de837914de0bdc06e834b04922c8c52d8ab502d705ac58640dd8f5237143348a9f01ba2a440918d608cd3037412487a9024628a434c831113864bfc2f486690d9128a606e81230f521ef41a58249164628b45f8924301fe11d45144a2d9a32187c1884a2984922b2c6e78e01163d037634b8fa901ba119c8e6857124de19343278357a78e2fc206ec24914521a5c714834b0cae2b2c4dc87a9153e00541178caf06ee2c8c53782f7003e0d5c06e85490b8e170c51688bf113e22a494785d110f607dc0e291a881bb1a5c7148a29049200541bb8a6f05ee2b2c54f87a9195e291406e8b2306960d5c2a48a2d11f2227c2b3928f088e079433d8637235128b65c0884a94531ea434b8b588fb31c943ec4a2589a21b52511c7a922a928865638abb158219043988b32841f1934107430b8616448a50ec88d0f29271636f893112d635c2480c0d701be2742265d09d1a2625ac2d1885480c7) (ReplayFast.packedGroup 6 0xed417c80cb15520d942fd83f10c2a255c4aa895f04de2ff45798835190a0c746f68acd1152108c01682310166044c2ee4615819633ec55446078006311a2fdc0cb15520d943d78dc312bd177608382e3113621922e1c6450f4d16ee4e388a31742316c2ac88888b67032c3d78aa88b5f032c1ac8aa88b5b163451d45a5819636b4554453d8062032c55489a51081104e1dd80cb15522694170836f115a1ebc011895712ba257c2aa8ba3128620d480c840908262072284caa300622ada187c30f0bf5126632793bc834f069c9dc44638ad615bc23193d500ed018e90385dd00c640ac24c41db8b921422031c5dd00c61f4c0ed453b9eee15bc2b580e901e611a432792ce815b2e8c46680ac8a6721543db436b8f560daa296cb3f1539146e528803114b91426483896b26d1140e5ad882688a308941fb834084df257c41a895515e60fe41378424889b46fc2ae8ada88931db44d18189884606242144415a2761a2404ec5d1037e02721c4c09d0ba10aee3c4830310c6041a15cc36f043e2f5a011c2b906de0b843d7895f106a104c4ae894308122ec401182bb1fda3bbc66a857b0f8621cc21481890366105447888230a120adc1c48534882b0dbc17087af12be20d44ae894308260aec66a87c3085206ac7778bf9275214b42e08d9e88270f3c9f942bb86de1ebc4ae894308120b845d8802307f20aea204c6f52731008e011802704710aee15d836f0f5e25744a18957174610246e486f70af6268a15cc36f0f5e257c41a895515e625744a1895717460b84211899b02c2109c3e18cd51b92138428584131342349c2bd88730572061c10f834688270dbc3d7895d1286257c41a82e108461f0c66a8dc90a16255c5d185c5134a162469342b986de1ebc4ae8bb112ae2e8c17081b308120ae41c444098ed6142c3e38729079a15d21c7c1b308510a1e37b82870f8d0e261b98f3e86c328249434327818a0192168c2f708910a6634984670a8a0a0c2578209009d0a0e8ed8f7c845348847e18e391eb1084625985c30b4d05c62c486aa829b08247c04133963633fc4bc89c526c503ae56a8b50818b03148f480450f5220643dd8249001a0c5416680eb0b8204ca075c7a902e103160628045049200343d4834d05ee0fec0758b970b82354a062c249001a03141e58045062a1ea4779814d18324ae474182f707f62d043f38739136225fa0a6c0451de61464062c045029a0314076c69917ca192c07640c5849205343d48cc3018a0f2c0068211148247d40f34211849200341e580c5029a1ea4661821125ee0212108c3fb147e079e5a08b8482fb0e3c716414d8492003402280c50f5205342e08171871231da0a6c00d069a03ae1e582f707f6036401389b11802264206ccf33002d0116124800d002a268400f804501b203ac08bd379021f0fec0a640eb8492003434c80c501d61ce400a83150f820fec3f38da324c503660228249001a005400f8a95079626843e08a97222218e406c8615147222941fd859721d9036600a87c10492444454b801f152a01142e485cb001a0f2c4d08315149e27ac8f48361091a2b7454286590aea217404c8977114603648a940998fd63ce439440458492005400f87c1008a195c8888249001a31dc4b7883512d62e8400a89a1224a22246998ef707f60d3430a8b1521fd0116124800d18ee25945c080150f522a5c6e28da71535005600a80990246011400a8099022d01660598342808b005404c8123002a026402282490aaa007c06585c500b2026420e800d02fa02346d280c881331ea46e287a900b22064622801502e24a740f3810f0132182c443924283cf0164124881902e21e8c2aa801f01961ea46228de9002a1f040068f990422079c04d8097110e47745d2857d066a19542fa83b31dea25945c082830fd209c476141e79032063c29e81e6842320643d48c451f3237a411487bb16b21e8c00f8249064e33d410883af00e20a642dd8415033a1dec29e82d103cf221c0098953235905c600a805910321ea46f48c45049200340b8854303ce247420484130d8e3b749798c7d1a85104e124800d0aaa007c065881902e2150c3d48409223e2e8c3dd834b019241e47d6440980b21ea440c8c451bd220e436381e70f52016440c8de91742155400f80cb0a9203243bc86390b65079e02c8555003e032c2e287a9103231146f4896b1dea079c4fa417182e2016440c87a9188a063e0c7860b26fe18ca0c7c0130c0e4d020b8c097013601643d48819188a00540b885f5248631542c041718492003461e8555003e032c2e2854900b21ea44ba88cd0b5235d40c780c8822f092400687c11bca4ae202cc7a900b220645d680591032045c0b880150f821554124800d1d76007c48d80cb0c7215242e283cb0f92104c4b5845127d1016608b81710f8209242aa8a03003e1554124800d0f5201641c4cba30711045e0b887c104924684124800d02e2299c4ca81170aaa1ea440c84090e5e0b3475d801f093a29248f180cb18ca2b74246874d0b8a2f9c1a880c9139e32747e684752486160c2fa91af01aa20cc138865116e5102640c8249001a401c0b887a90fce25dc67f8bad10323aec983411782e2092400681170812299c803844d10323aec8cc809f1491113600a8249001a155497b844c8813045c00a8123022e05c441c80150f82))) (q (q (ReplayFast.packedGroup 6 0x2c6c9868aa506121eac2978aab004630c4551416f81962aa401b819314a20dbc03f87af12be20d44ae894312ae2fd453b81810826423c55583b302dd14be0658aa9006e064c528836f00fe1ebc4af883512ba250c4ab8bf507b605be40582bf02de2a8a0c0ca7701962aa41b7807f0f5e257c41a895517020b845568c4d0302263c213419380fe064c29782bf0eea2ab2297c19301962aa403f8aa30a5e29dc29886db1b5a25545c08f21167a2ab2298caa30a5e29dc31c822f062a032c554803706b20fc46d682ff198a255c4aa895f17ea2bcc41a85dd0c4a2124467452f8c72064c0658aa9006e0c241ed85a512ae2fd4190832f06ea16b2200c26b1bf10c860f282070cbe37e43b3419380fe2aac0c980231545064e0658aa9006e16bc3d7895d16361aac0c98a870d361dfc19091f70b590c8603f86ab0f3e192c200857c8327032c5548589006d0636298873b0edd05b60688a10827f15149a0407f954e01fc53280cb155200dc2c48a870a8a16944ab8ba3210a2aac09f8aad0c9220449408dbf14ed04fe01b80cb15521624543858d147616944af883512aa2bcc5c0835907f630f473589c1131e064c21382b9227e0b4c528821706ea4592075c3f1076a0bdc4ab895517fa22d45798f431faa37b418e802f071a035c0c6813f119e21ac2a587a680ff2a9c0598a7700fe440c555407f816629dc0658aa906b22a9c01b89a50b76192201bc07f155a00dc53280b314ee03ac30a8aa681d700dc53280cb02da2aac0598a7715522a542d787af12ae2e8c5fe8e37154a008c62d8aa301a20c843d080ea864305b4555803714ca16bc0658aa90f5e255c5d18e37154a008c551864b00fe357c556416d806e299454a807f155a1aac2f3922f101602cc53b929b064100de54a807f155a1aac0b68aa70d1a00dc53b853d1556276c40593b4806f1a345518a950b5e05b455385b312ae2e8c5fa80cb155201fc55689a5006e2aac3778adf0f8e0f3431c852e8d1b16bc0b68aa70b66257458d807f155a1aac15f8aab0a7a29dc18487ab0afa30c4200c47527c905b62d780cb15521ebc03f816d0c9229da0b6c957174616bc8428aab134a0eec5d983f102d90aa643c81f6846b253c34540ef85c23cdc0f88d931b9101fe0658aa91b6a2a9c03f8aab220629dc05986b680ff032c5548a9506b22a9c03f91db01de16cc4ab8ba307f6019c4ae8955170226945ee893714ca1f9c39782a908021f1436d83cd16361a3411a856f23b603dc03b8e1d0a8602442628ad90a011a3636d8aa7134a195c92b80f711e601dc61984d514a220f44e44401879a2a548ed89a513fa135420042a981962aa41fd8359134a0aa40b6c95712be1a345d188350f261f1a077c0cb15520fec1ac89a514ee05b417f83bb0f5e255c3468ba3116a3ed203fc0ef077601fc53b40ef81de09ec0658aa907f60d644d287af0d1b255c0338ba31c5e207203fc0ef04f6032c55483590fc201fc5438a95134a0ecc1e589fd14ca0c243468aa30f5e08d44ab870904d62fd498986d30c6e3292077c0cb15520d643f08a9502da0aa41d983cb14ca0c24346823501de09ac989468d861201c403a8725041a349473888f318650aa60658d63155105b60658aa906b22da453b40ef8e1201d413587810daa1e8c32884d101362d7c456407f952a1aac0658aa9134a0d641548aa701de2aac03f8aad07f616cc4ab895512be2f745d18b81106a24dc64487e714ca2a94397816d0b8217948ed87c917661c241d98a77061209ac3c093e70daa1944759416d8d5603bc55585450e6a18b40d58425077629dc0b68e1c80ff1aac0778aab01961514554881121f6411431985c10d1a1d643ab87510026066c4008e4d00fe34f2346c6ab102218cc0d585c110060fbc0cd86e526820eec1e58a7714ca0c2407a8cbd23f61e42154c0cb15520d643d7895515e61dd455682a90e5e1a323bbd1db08c51a360658aa906b21aac3d58b952372201407f81a5159a3d3c2078a7685532ab40658aa906b21ebc4ae8b1b0d561de41548a51043e1ddc346477981962aa455686ab16fa1dde23a8d868eeb032c6da8aa889cb0fec5f74463943e118a0a6c69b029908d62d780cb15522a8c3d7895717ea2e8c50b80cb15522a8c4d28aa5046a27d464b84e51d1d1dae0f882448e6b287c06046c983ae03a2311c78d0c461e3a35bd08514c91aae3048aad07f617d45e085a48d470fbc810469f9dbe42d40808522856f065415b88448d3b42f472789c08ceb1be42bd42818bca01d4493856b09de0a02334cba90181195631c806d132d1926556861590220daa011c0230dde032c5548615161e2d240e18a13089e2ab42d2895515e60d6486783448c2b032c68b8aa88bf70fe43ca402381962aa46d6895717ea0d6456f80230c722542011c9a501962aa44208a771b5a255c5d186ef0992299418487c7079a0ecc1ac8adf02d22fd40118b488bbb284c18083408047242c0f2822f1a4a008a297c95113f90ad634d8ea0855318dc31c8aa304a71a6c8e640b387e20ed40658aa906ca18544af8835084a0be44ab8bfd063a057c0598ee3084622a464288b5134a0e2c67581c1030a02d415489ab027e21ac436887b0cb21bf40fb852f0e6a094a0ffc3b505f2230c46088a3116a0c741c58ceb056a064405a815b03fd044e1b28bd88167) (ReplayFast.packedGroup 6 0x1b2a049c819184a1ea48f4801b01920194124800d05fe10145cb80931746170400d8bb30191024e2b7856b01260c42046c1d31dc9018e50e825e80af09240329303001901161138be28037018c00d8045011a27ec00692f3008a018c04689fb001a04cc5938057003603e406e88391dba087c1fd89bf06aa22ac4ba8bbe8267023407c80dd00ae018c00d883913f6003476e83fb0c061f9a046c057008a018c00d8edd04920194006894d1072188202bc0450036018c1248065001a253400a9430808b006c022917501ba1ea41248ef30a3212240628056808b006c3d4808d0492019402287c114c6232c888408d802a019200dc01b003e008c03187a9011a0924032800d002a371454c92d3149e2a6c217813319e5023600d8497083a051406e407981aa3a9200dc7a900f200743268461011a06b46618efb0d2e1a4400d408d80f211842b889f70c9a1ea46ba89fe80f31ea48aa80792056018c04693c70ade052c038817f1a55052e04693c7268e01dc7d5808d278e15c406a902b0f52052c6b387a91a39052e2b785c100c61ea48ba869901ba03141248b592332401c00690e3173d02363d48bf10b0614942438bdf08ce49ba03cca23018e47047d38eec80c701e4046806300ca051600a85b280f3019400a895b0492018c3d480792222011440c8de914c501e6032801500c6293c54b8249001a256c3d48e7d10320114531809f188a1cbc20b86c707b21c1c2a1819d0f22063c15e82c680df14a428e862c80c701bc03187a91f9a01e40a581450499052e4fb807100e61164230843927da0bba03cc0790f523f340378063029601dc9a382cd06ae09368158d1b04990d5e0a5807708ba476c2b542cd818e39fc32884c5074d052e03c87a91f9a018c135814b0ad615bc1ab87a3205610ec9c1414b8f52018c03c80bd029641743d1902b2706487c21f85830afa254c4fc861f0f75052e3d4806300f202f41ee83d71f9a01bc1ce8e7f1862052c42382cc817b09ac1d483ad0f4640ac9c18aff087e02f203cc7a900de018c36086c51f7a35d412683ad00f22bbc72c907301ba0e842e083990ae203441248ef723410e862b5839988b2146203cc07121ce26ea037c7a900de09ac13880790f4640ac130839700ee27dc21c803b0af90e5e27f894a84c31b4456c84c513ee01da03cc7a900c63834037826b1cfe01e41308463062101e60318079075601bc135817f00ee13ec2b8806f0f52018c1358dfb00f239fc189916e80f301bc3d480631c1a39fc1358145018e01dc5dd87a900c6383473f80c70add01be0318e0d0f5201bc03c87a3222640aa03cce7f01fa0ec2037c0631c1a1ea4037807906af39fc06383b080f301e43d1902b0db210ec2b5407980de018c3d490e7058e01dc1ab82a315de396483983a9075a1e8c76680790b050d5e7068c2b0da6445491087a30ca2031c8b7406f8ade01bc163c4ff09e21b52037c0630ade439c3d4807700de09348f2878113e615c2037c06300ee185c70687a30ca2192c72a82490599018e3d4806307460e940d08e7f00de03f4063814509ee15bc1ab82c715de17bc9248a2486af0d5c124924886af018c1d287a9074639fc03780fd018e05140d084f718620e649ef83570daa47e403b82a1066a0b321abc4d11eea13c42b9406380c601be3d48fcc80c710643d480631cfe19441d08e0309ee1b6421d843f0ad627dc2b892430b0618a430f812120e9018e81587a9049a01bc36783af00c6481c91087d509de15aa031d02b0f52093403786cf075e106403184a70bc2103c8b691cb1b0d01be3d4824d16a201bc208840f00260e5c3fb83570c36196a1cbc06f0c921aa2163c807240d01be32487a9049a40ac92484a700de37ec1638013034a42549ea8aef072a0e5c36a42c7858e14dc58386d4894f1ea45a88419059b037406291a1059a47a41309041094d192670184f688331ea41848e7f1f9a35d46bb8313019e069420c84f70c9209ac1cb908c8c93364436a91f9222913de423898a88331b3c6c8911509e213bc2b94063806213dc20c8063058e364488a84c723ad018e3d48fcd00c6037401885d30b7a133c5a88261018a0b348d043ed82fe0fb2187c653061d16ee88a88f48b67031453145af864e298a2d6c2f90272215469a45a5804a009c191453d819229fa298c00d159114be25c84b313a114866fd8462889b1b242b74421a21e4f9a209c3651e950dee17582a486bb1cdc86b427d8ca6316205bc4e711cd016605b805881770fd4412842110d215ec13e8fb0800b2f1c17f80bb000a1ffa0c9c8f30cde4ada0c0c5f108d20da20b7c64d11c9034e17e87a681971bf448840b39c46035203fc6530ca21b3c290851f01a6364201bc95515e6257458d821f193a0d7423b87a5060604141a2402381962aa403f802314ca02cc53b816f0f560d943d7895515e6255c5d187690d56060451d8193155638dc5528037100a45c44234037806e008c53280cb15520d9403f87af12ae2ff43558769016629dc4aa8af302de064c5558c5b01ae45641e582f712be20d45d183ef1336277422687c883271eac4f692411bb61d8c1f78b2f280647420c0c0cb1552163401b416f955a1dd403f402381962aa403f819314a20dbc3d7895d12aa2c6c5798023155a0fec1bd402382de064c0658aa914a20dbc03f87af12ba)) (q (ReplayFast.packedGroup 6 0x190430d87af047a34f41e783cd12ae2574270892f12862c6c31e86bd06ba38c430c40c98d4a297c2838a6f0c1e074c5358657132a00c435784970f5e255c4ae88fb174623344a18b1b227638c421f8a630a92171477a914b1cc234f41d985750ba21eac30486db11c6234c8aa86ad100a211c064842b0f4a001c2b3858908ad1ab63d593df16a21d6c56c8484887f1eac304857d16a23ddc21f85bd23b51a96535850714de265442081d28c3729bc0e98e4b092e34ea283ca6b10163a2475a850714d21a945d3817b204a00c430d81d28d4b141c534803110163a240e9922f0c37298c2a484971d3d141e4058eb507663a2452f870b18c605cc14f8ed30a0e2922307d0e90e5e1a943d58609100a186c2be8b9527be183c8c140ad8b8a152405646ab8cee19f434d89a68d4b43a439786a50c961b447dd86a98c12361a352ca6121d2074c38790730e1a1eac304823f23b6495c6c791ba8d33152483d8ef486ab0d641aa82d48d2f0be458444e38ee2138c3b946118372175c3164605899e16da02dc05d00b50986328826082a71e6c0a945f38abe4822000c6df000116f603892dc8b2b16542f940198b2a00620aac59502a913462ca84d0804716f401145b78b6e008a2dcc5b9004503f607e8022828f051c01145db8bb6008a2efc5df004516d62da80228287050c01141498292008a0a7c14f0045130e26180228bff181401145d98bfe008a2ebc5d9004517562eb80228ba7175401144cf8ba6008a266c4cd0045131e3088022898313040114415899e008a142c4c70045009e013841480b7016c142469187f62752021c37500850cf65a7833c80f73e1c03d468d8f322772003c5c5000d075603981d48adb205c2b6466f9b5a07e232dd2a50491192660a817e8c534abc298400f801e043a313c6950d8508462a482108c430094480460f8eba1d82301c02712c500a6014892c8c03009c48545e180ea458a2dfc02911a916ce74a8530890b194424245af8c9e278a0f0c64b03c116ae1a68c5a8b07009c3d842f18c9e0bc2092c64f024914fe1ac824c8a5b17bc5f0415d8e1e05720a8c64f02a11496035824c8a3b2d8429e4519a06a0b1a27fc5bf00450d965378365049113c60e389aa818b035406244d78446207a006c00d1f09129e006852c892f00343914463801a27c221ec00d13d110ee0069056883b00345104419801a1f7a1a9c00d06a5105e006890c869f00341a7440f801a3f42021c00d00851026006877c848f00341234403801a337a066c00d01990f460068b8e875b00348e343a7801a1fea1d1c00d13250e8600689148733003482d4383801a4cca1c0c00d08790df6006931686f300349774363801a4f421adc00d1a490d5e00692d0864f00347df4311801a0e0a177c00d10350b560068a58859b00344da42c7801a2aea15ec00d070109360068ac0849300345634227801a2a3a0fcc00d1539074e0068a6c83a3003452141ad801a1ab20c7c00d0d4905fe0068ab282fb07f49df41538b4e16ac0c8919e829702440608e490ae1051600683d08267233c7838b0d0aa21e946f84123801a0d6430040f990222d0a076c00d19fe2f743d78cde81cb3b743d78957125e1af452a8aaf19ee29a206ec44714150326815835a818b03940674093a72607443ac801280d300344da8a7f157604ec09b852e80cb2b2c0329103158901965238acb0a624e4453882f7263a019455b90250bce03440798f91174e3322032ca710cae1da45238acb05ee179c298856f0ad6034407984471f22183c4184057801a206c03d404785fe41b2018c0310045007e35e81530d75006e461897702c2109c5e387eb0475005631c907b189d0036032801500ae00341938a6300ca00543e082490f523bcc87b9110801b019400a80570b5e015c0328015149e006c06483bb049200341fa89a10f820c541be8a8500d228e41b6804701262a6c48f82e112062ee421188c3118223144428ba3128633645d98409037e07e400f887d0046172c31e409380ae019400a8a4f0f820df40348a3906da006c06483bb049200341fa89a10f52371400f8a970046275c04f821f15ba2e843a68967118625dc37c87eb05a901a63d4837880af1ea402b88190f760d2c049405780ae01a4032801b0192092400680c5231e41e43d48cc31d062e5c1b1934b17461f040769326818b015c06280698f522f2c87b851880af03e400d8249001a4e5c02b83271491015e00d80c900ca0924006806900ae05f40918cd704920034032801b0192100c06e8a6881f301a40d6801b0192092400683f500ae39dc17f80f914ae037456b92e881f301a400d80c90492003417f81ad1cee01941dd83f500ae1ea407c80dd172e4af452a40f980360324124800d05fe01a40d68e7700ca0eec885908e80d3146402bc0650492003407c805702660d540344133973a0db452b40578266006c06482ff049241e407c8065001a1ea45ce89b114ae2ac41dd910b172e10946b68ba300ae06bc84e8b710e9a13a416a41338036032417f80f900ca0924006910b229a01a2062c0650f82092406291a081f30194124800d0c4e03143aa40dd81260924006801b01921ea428c81230c960374654925900ea363c6eb93111dd60bfc18884d70f6a14fa06ec01b01920924006806501024d2c5248a6b05c20fd421188bf1702) (ReplayFast.packedGroup 6 0x125406893e70ace099c223867d0f3e19349e38580820b40844be88350a9225d472189771742228c37086e305ee0d346bc91d1119e3c247a1862109c215ec18f87a510e6160c1188105020230da148c0b10182440c124428d85220b9c9f340cf91fa057c2b340c1818214c400680c1013a07e42e2854901620e1416385310dda0b341d189730fce0f3c4ba89e710ce0d72060c1330c2a02c61a9853d013a07e416382cd07e203040e98497076a02c40b9824d0cae1b8c37080cf0a6227bc8108d0512ee228c7a68f4502b300bc47b40cf8cae14f40e983b507e207e416680310a92190474084bf0d2e324c44f80df04460e2469740b18182125c0e9853d07e202740fc82c7019e0eb4124800312ea02c40188549000622ac3768657076a0fc416690eb1bde190411184bf0d2e227c06f815922b1033e36d8817019e17543eb42798bb20afa067c53d0182074c1da849707e20d4c04e81f9058e0b3436d854904f21904253843d0b5a1a5c42a80471926249444f80d101be22dc07f8225044634bc1c1838b03ca0a3409886b3019e1b9c31085750d0e11ec39440cf82fe1a5435286790f4619340674279813a07e42a4853d058e0b540dec6411d01030606083ad210a05ca060c53d07e20d4c04e81f9058e0b3436d81bd04f2030432082d50d2a30cc8428c350d4a19fc3d1864d0492111c1dd83330062204486285c50a9214cc21e88550bea23e445b88010ffa159c1c68c7f08a90cce12483bb058e19041f88531001a26cc636869912ea170445a85d9071a0afe09885b884f314f41f88353013a0b1c36d8133049a092415f8531204225d445a84a70baa17643ee8f5b0b7106f610582d50a7a02740fc82c701830fc46f786411d022e842a48977006202c64d98530813b09e404e86c30db602c417a8353037a083410291db1eee03020dec60f06b644541eb83d90bca11a41b48ea881630b1c13c86db0d86027486e82490dd61bb43608227059a0ccc29e83bb0d6a1a546198a0d0416186c35288f300a2048c0de80b10672085c12782eb24ad0ce61f886411bda22ac45788b516360e341c586b304b61a3c23c847706711ad61f882d506aa37bc10f88ab1bc622d499f43338c1e0b541aa821f0c2a0b1c29883a3001a378a0dec3f1037a088c12e809107160ccc45b834b174237b213cc2c70db61b0c04e90dd04921bac3768657059a074c1d0849705ee1b1429880311022185429e83e707e2000c45586b522b207946f78ded05aa088c34a827903ee1c5c03b887d02ae18f235ac53d059a227c459838d071604dc35a825d120a209c21e46c585ee1bb432b82cd07f6043c00b8985051206fc5d084a3161a057c0acc1f710f6241204ec6c30db604cc12485e70ad611a45f486c30db604cc12485e7058e48bc298824d074640844bb88a3174215ac234897d106a25d445a86e10dc6195c0e984971af2409406887dd03a60b341d99221084a108c1c1832305c2056404e46c38db61b0a360c6db0d821b0e1d690dd02e51b06141813324ce092235bc331066a082c18846ad8d2a1a92354c003234d1a963278de080c70acc031461b8c9a118433b460f8d2a183a30cc3b307961f74124460f841630cc0c9867e816702cc2c0450790ce054a270c6e30dc215d2235c16f0121115e25885b6811b364429b808c88ab0344594437b8bfe131c00943398f4e20b2164c56f0347068c164856a834716dc0d1802285933cbc6ea940b0b710ab60e98497140d0a6641385d0847b233411e84b90b4d08f646688cf17d60c14421422194822a6c064c3bb019105ce163824d0dba05fa099c2c70dbe0932064c37126bd030e23e88d911be1efc1108720806f0d041118625026500260e984970f5e2554579800914be00b68678acc8013002440587130059002624b80c914ce00b407c8a6b14de1bbc0e9849d132a00c43d78adf198a255c4ae85c50b92172c5fa8ba312862c6c020865d0f8e348c1e6857b0aea1e5400480c3006e1802061c0c903a6299c01680f914d629bc37787af12ae2fd45098df508ea1aa2004c5d111a6349c22a80090c0100b60e980c914ce00c45348497005a29bc41c87af1a7a255c2e085c517ea298c75e8e90805b00c40648497018620243b48a6903a626543d7895712ba25544af88b516362bcc41a81730f361524531921718de297c1d9802d07e237bc6f682230716108c413825911320b8a0b9c1d30192125c3d7895714d200c44a480c3101205cc1b58a5e82e70e148c740c394d2074c533849d132a29ac87489d30f5e4004662895712ba25540df8bf5125e250c0208af300b6447459b86a719aa07d425c887711161ca43d2825f02720fcc2a8830300b2041406140c983a6265401880c90ed203e4534823d14be05cc53784972696115c531828314c21ebc456895712aa257c2e485cb17462bcc41a909d0dda15ec14c8af6805b190401692988533225c43981111bde0ab40d9808305c6062213cc69505d6080c3c6827904120dea13cc2c904f10a0e1418c510fb10a0e14c82830e320ce222bca6f03a6297c018829b8b8a2da20b9c81114be03e4534864100621c5465d8cb902e643746fb85ed05360a7c53185491d02292434a90430c4e19fc326846a86bb23347218949060614bc0a9423d8c2a03260e9899514d6183c2838a6f0d4a0324534849721c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1414eca7118522a0a0b9c5e70ad611a47bb91d52056492429b8172812b01bc24b85e7204a03442b58095088e0c9c3ee83b305ee3e4204ace09012908b6037809b8bce40942ec8fc70b71018e0318b3680df026c83785ef224201ba0eacac507ea29f20ddc423084a06bc23b418187e229f2037c06f013641bc2f783e310163f9459e406f813641bc296809b0376391c83787110bde06041f183db00de40920ddc09b20de075404d83db20f241bc2f78181076606ec243856b088e13d4314822d170a17d44be862d106a06ac212409b8bce0c94854809a83472ac45298af119a9026e9c8902501ee026c29680770bce15ac39a845921f2068c146875f090e06ec04d92670bce15ac2238e1b10610a36133847f1a5a00620d1c5e70ad614b403b85d9034611fc2db8f99209a375204dc5e7064a42a404d422d9e1a0df204dc1bb090e1d7c2b58447066220c40dd9121066215ac81280f70ebe014424387dd072e439422a801d08720a8414e8f490f420d6c0c7824f045a4e8404d80970bea0a349124331a04a03dc9154325a5ae0e520c0d06f07b61c7c2348181083e15ca0ddc5e7224212dc2f381bb0e6a0c941f083e300a50c9600e90f9072a03dc19a833103fa0c420ddc4b71af6202c2f384c7096a409407b839515de0f6c837806f864a2e342b586692016194c36885e3243206ec03744d59cfe0c4c19a44c79c8e12de25a84b70a6249f42f3922f2152202c5e1906f09fa13e4677819c896f0b1c25a83fb210a09348108977123a179c0468a0f02fd12d62f8902501ee15ac5d3888083ab205c0ea44998cd201da243c12321160d5223dc3e1142111e61d992210846109426a84778362220a1fbc3f70bf51156393825c858708041ad425d80ee37ec2b7817b0fb9054600f881708aa0b0c2fa90fa803f1d0c32085d50bce07e42a48df904f61704357808d059a11dc42a88b712621aec98084b9220614f41fa815104ba17e400f44779bf21c7440b8f011bf214f417c937d03a511560bf86af011a19047cf84470ad60332151c7d70fb60a8c2db85b916562d5a12dc4cd0b6d007e29e82c7011a1af412d86bb059a007c25b80690772404420b442b8f46194c3288b8688170a1436b43ad8b8a4e3a1d2c1490712387407e4389882a1944368436988161d3c1128a2686bb1e8c32880fd075d0d36138875d0da50ce671886890d0e08944a74333827204dc09d857b0ba2268c71887a70c8611dc343431f904e1ae43d3430da78a004c2ff85b6846313342de823086171d0439f405f9c3a0b9c3cf865100bd0b9e3688781050a01da15ac2b5014d0afe15f8e0a85cb1974332863f05161802153c2f7119e339c4288f9f127e25d448c89330ee2332c574865f197e1af420d903103d623a2148c04d0d3612ba146c4f90a8d09fe03b823d829216e2118c0b10423133426385b6840b0a142db41c78f4a02aa0a6c4cf1ef9029e18684991f4e1a6c8e6864d278e16042fa80a711e6119c2b585c1029a4bdc3f2897517464d44124836517f1053605384991f4e1a6c8e6864d278e119c479856b0b8205345ca85310abe34f4565414d88ce15ac36d814d23b505ce01d84870a8e004c9dc857e82b303f42dc41518a920fd43f78975119a084411e40c180ea01c42ca40b18ba6175c03b409d8f2e15342a585b709621afc82a81c703d10236058808d075a440c0b9408d811a074c17b8497018200c41d182c70a6202c404e81f9059a1b6c32b8151049217548818619049a27bc81086e30dc234144bb88a31e9a3d0c0ac415183a60bdc16686ed0dd60e84144810f002e228c7a6802f01be23da046c0c100620e8c1638531016202740fc82cd0db60c2408283ad049202342e085d30bae445403b820d066a0cbc00680d1069625cc14683cf0f36279c26b8d04811b1b6c05880c1020a00c412483a3058e14c404e81f9059a023400689b312ee25d467f8ba32296279c718881e811b1b6c05880c1020a092409983ad0612054410280d1066a0c2c10682910119054616386db0162030408282490dda04cc1d6803106120e8c2988385013a07e416683b3222a150c13f81511b361404118800d09864cac4b980fd0602173c1d885b913ce2f2444582a704bd054601883a30a620b1c277845f004603f40a88217001a49da13fd1150a8600c42988257073e08c4277802284630b1c280800d0962190462489b2840b1b6c05880c1020a092409983ad00620e8c1638531013a07e416682310b9e24141728257001a190499589b3006a25d4215892f040a1afc2588022840b0c241d2814901fa053c3278205061609fc71d8267200a0cbc09380770a72131c31642e5861200c41d18531059a0ea469683af249216bc07e842b006a4caa118c6db01620304082824902660eb41848031051a08c41d48d2d075e49242d78291829203f403b84c30a86117c28042318db602c4060810504ae0304018824907460b1c298809d03f20b34118428d8db602c40608105049204cc01883ad06120e8c1638531013a07e4166828d041a0a9412b8231801a190499589b312e60c04181897712ea0f3c47e892f13ce159c35f88e30f4a12d47d741058baa22ea060c0b1013a07e416382cd0db615240608249052205cc1268e8905ca14c41d1902112ee23f408281d311760c241ed85c11bf217ac30f820d1ce2) (q (ReplayFast.packedGroup 6 0x11f467f892f1286236420186bd19ca223482a41058a560932031c8ef046500ae00e8063033a14c412681050e16192c39c825d0a7a0fd4574897712ea228c45a802b03a60be41da838b04ae1b5c99c81e68057067412685310e72097429e8ae912ea22d44bb88fd07ea041400e8063039a06b438581f904f2082c2a4802b088e4ce41408fc30b8237e42b3816d048d0a06385864b0dae095c29e83b306a60e2a12ec19d003a018c2988105049a1ce4325870b022a074c140825d12ee0e8c3f342819d12192c3858df90faa187c13585bd08423eec71e425d91461c2c7e186192442079c140824683cf00ac0f28d2e822b0c241ed88bb08021082082c19d074606740bf801d03f20f441268531044e0b340318739020a074c08a85d50bb216e40988e5f0a7a0a340f341158c721ce42a487e712ee25e448e88fd19fe21544a18b4b022a0bf418c81f112f6159a0f3c5d5045a09742ec85b904b610541ee826b029e004c07e902b07520b3c9d24105833a05fc31c824d0a621ce400e81f907a2018c08287e712ee24748b986db04f215241a98854820b0c241ed828d020a22ec0f38df904d63644210879f0ca2470494e428d8e721b6c60f9172833b00740ce85788503192c99c845f0da24f14a12911901aa00ec51b42798baa08b41428be8833b0fec0ce425d9bf2176411685b9050a052403b4251828e16e20cecdb30e720672119c0ab0a6a08ca118c20b0359063e325870b046217540c7830d050a488211ec7eb038b17642ea822d0b720a140a492210729018e00e8519003a018c2bc8530831f17543ee406380c6063c399801d038a14f45748975011a0d4c10ac92f094e329c0ebc4b10459063e00e91410499018e00e81d7011a0b1c298824d13de018c0c78215058e08f4126424199fe123c69b423d83a614c41d1902105ee129c4ba421586120f6c00e8531074640844bc894319aa0b546ce824680c7075c29889ef003a07e412682c7011a0e141e8817f081e3a3c48c8bf5166224fc20d8ce5096208540e9822d0a923a3c5fa893f12322cc45c08f9f05f6018a116c5d90baa16da10ac1d7058e09340bf853113de023400e81f907a23a3c48c8b31166e095c5c086a31c55075e00e81d70a31079e3ee8df90bda0a320c7c5d90baa063c3ee85b70b7248841ef839d073e4ce40a784c10986004c0ac864f05e206b496041d7803a15e40ce81c58e662f6a0ceca8d003a409a0c7c23d174d018e66590210e6635140ca806281e722ac39788b5247503a6445857481a70bec06940cb8272428204dc1c50ab6002c3df82e11272268c3b884e30e01025606a8d5c8103032c2fe406f83d6209a034c651098a1b42032c285004601461d2814f0ea5007600e802f9016203200ec5e7003a00bc02888170a8a18d40dc8bf30fad0146017801d0bce01bc2b7852d0ad63df4079844708b203a402883270c5201a40329079012a0b22028c5e70ade15ac22c80e901e614b403b805115de194c13486d70da615dc26885d90b72486496d406980ee40ac9108267051a0ea42ec924909a616da028d20717c21f44911402f8ada007403784970bce026c1d1853103a600bc028853d0ade15ac079839515de0f946fb829502f63ddc32586d30aee1b5c39784d104f2397a028c5e703ae15bc2b5805101e603a4040846c805f0bdc12682c7011a27bc8108d0512ee25d44be88a3125e20d4454818f059214f41da8e5f005e01a4653418f849a0b1c8108977123a02342b58051088e3a3c0bf409b803a179c037856f0ad603cc032839515de026c6fb83e5052a05ec7bb864b0dae15dc26885470bb218b45a285b882f7402c89486d680cb179c2b780d100de125c032918f053a019483c806f02e7125c5c14065803a044403784970f8201940b5c7af07262552077c5d9201a16da04dc5e7072a4884226808184e60a02028c56b0a7611a43389222803b179c00e8051102e15140ce863502ee0cfa028c01d00de179c04d83a30a62074412681d3204a3f1c04080510a7a0ed4237408180de3df42b58459088e14b424b8081170a10c41be409b803a01bc24b85e7204a03447e3809b00a2463c6d78977053a463c24b8c4b1ed23e441da8da714f9026e0378f7d0ad61164223852d092e20c4040907917050206910902b08aa41843ee40519f8e01440bd83dd22a21482028c3950c6201c4290401d8ada179c0378081074614c4812809b1f8e15ac00e8f7708d201440b58fc30c961c2c077825c82d7074c0f381d080a301bc0e983b3076a05cc29e401d8ad6034403781d3049a074416682bd092e00743ee83b302f62d0415689ff0fd62f1c5fe846d118211e46fb401d82fe074c028849721ca007410a818f02d6094416a409582fe0934163808d13de103c220903f0b420a9a040c5e7045a0254812856b01023f0c325870b1eee11a40bd807701df0a5436b857709a10206068805100de0af46d6895712ba25545fa894317622e0404083b302f64544901818f04a20d9c17b8cdc810301bc2b5844700a20af424b83950fba1b6c872801d087208547a487a1031e09441b38081156e2a4c56280ef14b9020661e80810bea506c2bf824123b9025603784970bce025481280d10ad611a415083b32442463c83c8dad1f2225547cd8a708543025403790251f8e05cc83c806f231e409406884971b62) (ReplayFast.packedGroup 6 0x22e40b808b03924e02019c019003a00ac83c80bf00662a8455f8a8306b2152417f81bd0c82339c3ce8a5d1926011c44f88b90446018c32b908514e20ed464280cb10be1a5c1c5900304b20aa44304063803a2a8400c88170b122a4c2c685450d42291c9ad804d0902010c257847118ba02a2019c019017a018c38a80bf0056007401987af20f2255c4aa809d01562ff45c086370d2a312c33c81a91e064662055d07912ae25540558b8115e61e643f58c4b178e47bc1a090830352281400281cb0f12338c08086470f4d02f600c80bf0056007401984971dba02f205fc8170baa176415140bd8f5e02ae83c895712aa2e049b68c4b0a924f240d440a99bee1c6a04ec95712aa2e049b687e70a923c448cc4087853e15dc36b932f09a101ae40b85d50115018e842849680b7053c2ff85b88067421400c402ba206006600c824d0a6200cc015801d07461ce402d81d3092e0bdc24f82d50d36018c385864b0fce3d6405f897703ca0ecc7334063811a0b1c810821512e9016e00c824d0a621ce41d180330056016c385864b0fce04544bb853d03c22e846f7869b05a9016e00c83a3049a14c40158033003a0234163902112ee25d467f8215261a0d4c04382d48033006483c8063231e016c6e9806b26e22972035c49717dd016e0318497003200ac019805b0c961c2c00e869b0d4a02fc7ac93890cee0ecc6fb87d5171a079422d92cf02ee02741bc806b0f5e25548618b811e4229c204ec04d13c9018e01580330032016c83c81e10d360d543d7895515e64f0c5f7924480b7006483c801d00c6016c8c7849702e626f45508abf150629c4320922d0f5e15240754063a0f2413c1aa8b8280b700ac019801920f2007413a812300b62e0c5508abf1506152417f922c80b7082c13a869b003a17542ec85b905461dfc07d8cfd0d6d0066019802b013a1c2c325811500b6486427b8063031e1c2c00c8fc31bf217b472a87a101790066325922107be11943fc801912b102760158033013a125c0438354813b02a405580330056007434d809d15422afc4c38a710c821ebc17b8b7d12ae11d459f85d50bb208b404085b90f3e05249608465259d0276272809c817f1f7471c8678813b4bdc0558385003a26c455c8a9b23ea29ac32087e705ee25dc4ba897d1a0a228c42a892f106a22a42a485d50bb20272055c02b0066021c054c52b157e29744c392cc810f0c241ed801d0d3609d410586b701f62ef46c8853724922f244b081d90026093c0d2857f09360494729867e80c7192c385869b1c1e08a202dc64b0e1646f43698df90d5604347e1403380b60d2c031817f003a07e41268531006600ac24b835501522bbc13c80870e7218e42a483531d8e312a02dc06302fe00740fc824d0a62016c29e83530c723c844bb8ba119fe21545668c0f0a9203fc23a85d90afd016e03183a302fe00740fc824d0a620b340158033091207142a480ab0fce25dc4ba8979123a33fc46689430c723d4c1b48c0f181238c442a802112f6016c17b808f018617e42d38beb017e10cc09a81c70cb9030e31c8729018621dc225825481571ce4298406386b2018a047c5f70a1a169a043c30907b622ec055832e810317642be406380c604145418ab7003a2a843d7895515e6257458d895705fe2b3407f80810c72303423a857f1bce1762040c033003a1ebc4aa8af300c604145418ded159a2adc550808f278618e439d80ff15060bfc4de895515e6255c45a88cf0a96152441488570baa176411685b90306040c5388581050a4b6c52382b108f601da031c105156e18e401981c5003a2a843d7895d1636018c6798a5d12ae2fd431c8549119e0bd417b858d14e2291c1ed83211a15018e0828ab7005600cc00e808f1542071424487af12ba2c6c64f86390a9226f44af883512ae233c01082f505ee0c04538806307f2020452e82e10572061c213408187b6255c5fa8321010e0cba031c73b0a9225744a18957119a23ec5fa89a30102018c3df85c7089616a40ad8566820b1394047c53f15622b143d7810512aa07545c08bc7003a2a6c3d7895712aa2e04579863914fa26c46a082ff217a023a082c033038a1ebc08289550bee2e0460d4105820a1ebc4aa8b8123ea1f9a082d1f51562007454d80330f5e25744aa895f16362e0441a823d0e9e0224394889d10e204142c6816d03660174930416d884e1fd421241058572087c07f8c0b187a11d42fa857e811f20a446740638e52023c03080628157081c6fc40a9824623841aa408f8f2a1ca42bd80ab08a645ca019c02b003a023c01982c70a6209344f7817f081e14f405481d307ea110427581d681530074015808f006614c429e840f02fe27bc0fc824d058e0234244831507ea2ba422080a912ee25d44bc891d125e250c64c816d0cbd00ce2958abf15422b1455b8a830dba18ec08287b914e2157c1da8831198a00cc7c8416d966e1dbc6728505038209b2047c02b091200740478531157e2a845628ab70dba18ec0b6855f0f5e20c44ae845312862c6c6d5876f0d0e348c216416d811e14c4015810589120c541ac8ac51b562afc55b863b0dba14c43d78cc51062118c4ab895d037e2fd44a18b1b00b647cc3438d2303ea2374656408fa5ee023c5ed808c811f00ac97b8edd020a0e142448bdb058e0aac1d1902123fa023c4bb897512f2))) (q (q (ReplayFast.packedGroup 6 0x1da405b80e5099e17640b9805c81cb006431c806d092229bc4dc87eb0f12030e4138f10816f006431c89b905f607ac6e8841306362d243308165016d024e00c8acb0f5e25545c0895d163601b44ab89b926322fe43f381950f12211417b8e31032d014608c805100561ebc4ab8bf517462ff4049876b14b9024e02881190f5e255c5d188d117ea309c4aa8b8112ba2c6c5fe80e500561554061844f092242e452b81f118ee059c04940c38f5e255c5d188d117ea309c4af883512aa2e044ae8b1b000600ac0c78a4b01860f2c3068654831f2e8c5fe8bf50ed5046600c80e500a200ac8d0899514e2127452487af12ae25744aa8bf521722c6c5c08fb3092204640b384cf01dd059e3d78955170202642ba83cf0cd5046653887af12ba2c6c4aa8b8100da1244524895717ea3ecc5798995200e0d9c61e806700be17e44a240e580a200ac2aa80e510723b743d78cf712ae26444878a5481cb20e45388a691492465c3d7900117f203944ab8955043a086c5fa8ba3125e2e048b989690f8e2cd43f3838711d1014600c86391596296c01587af0cb6255c4ae895512be2fd45fe8bb116362e0441a818f00a2373c694405180321abc52d8af516ea139c31c806d09221b6c53785550ed2059c54081190fd6133c2ec80510b71046639089390dfe0f1c16d882f18ce038c08c823882cf00644dc81671e4a239a0c7c0190c722b2c98c8cf282f30be45c84167877e3c52089c01915024b8c00e40bb8dea172469e406187f60a2202ec01913722a0497182f9076a044c5748e8d178e07fc01e860d084a0abc4cf889505c6017403088a91f2e02ea0abc5df017d047e08f92288127024c40e40e380ba07b416d8dbb064610a417e81b310b2038a049c16702d20c8a015c019012600ac0bf8399049a006412481f9006218e437781d30032055c12441778f2a0c2c4298f6280570064049802b14c62a5c54f928d153500ae00c802b13522ad45339309092e22b43d785c517ba271c284402b812600ac00484970f5e255401885490c7233a2015c0192342125c3d7895712ba25545ee8bf516362e04613802b251a2e8c4688ac5217218e4036884c8057125c00c87af12ae2fd461389551702257458d8dcf159640043f391810fca18e40ca85110055055e17b83ac8127125c0494107803209247c486628127024c0bf863903f2074c17b801903a609241d08107063a432444f855719cd041e2b1855926ad04062e6835081bf0f4c2e780df2191024e00c809314c62a5c54f8e450202041c5508811092e0dac0a8c6070a39041e531849700322a7c4d087af12ae25744aa8ba30006243c58d8b8115e6234453a8a9900da0544061c1571ca20f4c72c85d9115a014406141018032024c54b8e45153e298c2a2849702022a84408836b250229d42e08b688203006454f89a10f5e255c4ae895517462c6c5c08af311a201b40c7879b02a202a61e98f931159024e00c80a9006203e476e8093156a20e410983ac812702a407c8edd0062152440880090126053c41c836b092e463c28e8f9f0782159434b4093803202a407c8101107200c42e285451dba152440880090b1a18241b590fb0c6603046308107036e235c04992690025041e0838a34820300642a280a90062204407c8009157a05dc304836b21f618cc540817905f216342ca8101148a13ec52d804d076d063e3d781879e22255a0bbc01906c905ce2dc81258292396402840a981522adc0928019156a26a424b815b8f5e2f744e341598bb2151431690090b71053e00c941e815304940a780a9092e056431c89bd0f5e255c5fa8ba305d23c1446891490aea207c7884159892e1ebc4ab8bdd17ea309c4e341519bfe265a054c0191596006431c89b9092e04443d7895712ba25541748b1b17022bcc03682f7119e15344108dff0151053e0928497026a3d043d7895712ba25545fa8ba316362e045798c2711a245246ff8654826b00649364125824a162453041258032299c5388a6f132a125c3d7836912ae25545d190b917022bcc4ef812500be3bd488f828f229602642ba405f892e151453885d90c22401c72c87e713821cbc85e805f231d049600c8ba317ea29bc24e8a67107227d408ac5610cb9043600c853104920b341d188a0820f0f0425f87cc820b16dc20a8158820315240f8863b19f103ae3c48827108902fe1bd80be818717042dc40bf84b616e40a78012817b16dc2dc8fbb26f502ae53582f71d8102a64308795020e0b42045c65108ea49d2017c7891e0e170c4674019805e0062043c763162d01ae52792d3217e34a2031c0210051011e4328106806718ec37481ef0cbd00ae414833a803f1214009401d85f20ed41de8c848033006440b80330746007c382801d0fae021c2ea401da10a074c17b84970d5e00740fc817f0c72440c29e83b500d6152442a879d08e6011c80f85ad116e229c11283830716373409d810713062244432401f806614c400c8817058e007c7688033058e00740fc8531003200ac29e8353017e1524253897502a100ce00c801d0066421405f808701522a845388ab70a92440c5418ed700c62972043d0850e0a205c881864b16ce1f5c0458df7010e37e2054c019017e421424b801d220641e48c7809d092e2f5204ecb8115e6312c5e387eb1cd647bc1a0878904461a1434085030679) (ReplayFast.packedGroup 6 0x15d43819257054a1724250400f808a003c0cb81b502261ebc4ab895517fa22d45c093c11e7201bc3f58a1c801f003c2e08df282a31a4c5ff400f808a043432b8769001e265453881b514be032e1fa87af16d2255c4aa895f00ce172401ecba3170220d4151909c801f003c0cb802f8c0e2a0a007c045001e071c08981cd05f21ebc4ab8955116a2e0410d80cb1e724f0474685a3027600ba007c03d02a24d2c022856f01a2463c83c831d2192227c4538b81116630f42cd8597185a1e744cc800e825f16240cf405d8b1e069201ec10d05061514022803d14e206d452f8a63269617141fa919300ba1b9201ec10d0506011401e819715060a6c550403d821a0114097819905f20a0c3498545039a067c1da8549179e00f421282d3035618b42fa8b65037e1c0c3a9862283330114303812f821a0a0c089812f14e901762fa9092808b01140de83a10a62074c02e810d0bb20664163808d001a1904264811f12da23044ba89330c1a1f9c3f286bb07fa08ea08fcba3125e1f1435d85c108ad011602e811f008a2a8462385d9032e29c45d18c770b8216e40928abf17fa29c411e82f70aba2522022c04500ba04340cc91970f5e25545c080dfa00e1f9a022c1fb023e01140cf81e7037e053c2ec810d0a8a1a4c814858d015e06940b98611009a093c17982f700ee037c68240458f5e047c02e81fb04120e144ab8ba32292257c41a89551702257458d892f17fa2f7461e83cb099239ac30685a51382211414c87e30a1e1444320901313ce011435f4209885e4b4c54c83cb04122a143d78bf912ba25544af8b1b170220d45bb8e6b0c1a2112104c5d90a8a0fec150897283f7017408681998e06049432585d90b7213fc2e085d30bae02c420a82e704d640ac397842107620ecc1f789730c4e07b202ec11f021a017455081970a6229c454180031156255c2c48a930a8a1a4c0cc80af14ba1764026861105e601dc6f680df84120bac10b81fa80bb017406f423b8a1e211206fc1d30a7a06f4001897511560be4202869d0d51017e0de800312ea23041e082f9059a037c43783f515d218342128bc70e9e08ea02ec11f0ed2017402f829f11790a8e3c989b313910a7e3b4811f00ba017c0a8405d836a017411781ec80bf15142ec811f26960a7c5318a5f07ea017c8cb8a6918d60a8625185c12125017e52f82a1149202bc5b489550b822e0457981592782017a150c10d0c9615142ec858d14660a4430884650c4d0a7e3d7895717ba2ff45b789c682eb053c0cf411f821a133c141856f0bb202f414f85b702ea0a4c7dd8203023e15fa05ec4cf0bb202f2008c0110d5a371a0bac72502ea1e0a14fc4cf0bb2371c05e41ed849e07b214ec08d001a0e8c5cf4299938e29a203cc6950e4a189c3528078852b170485840a5814a27dc925410d935e014408681e083e71944268410d80a206f40bf81d307421da40158531037a0b341d1810d05ee0da408780170d22261411180b903e60a542a788270f4a226417190d111822e8c3e38e510df215d214ac4cf01b103060c885a680330064060428d80324b7a145c01926b10a0600c85b080af006402b427980320fb2136c01905d9097600c841c84b7006420c4259803228aa12ac0191b31077e00c81de849f0064591424980321022122c01927f108f600c85f2847300647c7423380324f5a116c019265108a600c837e844b006499b421d8032479a10dc01925cd085600c8f6e842700646a741ff803244420f8c0190e5507be00c83ea83db00641d341e780324c620f0c0190731076600c933c83af006497a41d580320e020e6c01925c5072e00c8356839300646f541c7803226e20e2c01905dd06fe00c8abc837b006412441b5803229ba0d2c0191489067e00c8a9e833b0064561419780322b2a0cac0191521063e00c83e68313006455a41738032296a089c0191501030e37d8674812706241c740518032014455a809315621ebc4af883514ce255c5d190171352030c01880bb1ca215ec2649309089225545798bfd172a18246c380ff042611d41a2915916fa087c2c14093803201445338ab50126030e00c8051156a299c55b89a902b502ae3d78bf91a7a255c2cc88da80df006497189b3022501962ed870700c9014601580510062002406187af12ae2fd45d18bfd184e05cc72888d109921be42e8824500de02aa0b9c01900a2002406187af12aa2bcc4ae8b1b0c122e546c380ff08ea30340ef83ef0e9502ae05586ef062d030e4d78050812703e441c8d5880a30064015855500a208bc04980c323421ebc4ab8bf5184e05cc0b28ac482e718e43d78957174623445fa86ef15be0c5c5e287c712a207ac0b4829913f9030e04980510056155431c87af12ae2fd45d18bfd184e04640b98a71099231dc37c80c317322072061c7af12ae2e8c26486f90c722fd408c8bfd1ca2174412281eb018505ce3b4822f02cb1ebc4aa8b8112ba2c6c2488957217218e45fa8ba30232257c41a8165131e0ffc033819f02d9059631c806d0922195404483cf113a06d445641198df61f1c145865e81cb1ebc4aa8b8112ba2c6c4ab80e5078a19aa072cba3078618e40368997016f10144db4093803218e45658a6f00a208bc01587af12ba255458d8b810922024c05b84e5158502de00c86af0f5e25545c0895d1636255c5fe8bf514de)) (q (ReplayFast.packedGroup 6 0x97426486410e6225ac42a8e1119fe03b42a882df1c62415418f888e8007005c004801d000606f2013c0170012007417b800f049a06f41d082cd092e00c40bf8b950c721bbc57380ff12d625b45d08cff1ff221544a191d103d615442a78d230f7e0fda00ec017092e0144013800f033a00c400e819f0a92002467d80790c9600fc32b82f7245a255c78388cf00b20ed4089834d0f5616240ca858d094a069202cc64519f625744a182f7038e430c1378f9101ae1efc04d89a3128d009e00b80090796007424b80510cae00c402c8cfb017622b44ab895d12aa257c2e285cb17462ff44a18b1b15e620d44d09017099245642d582f701a6009c7838603043e286a02cc01d002e00241e5849700dd007600780a9033a005c0048cfb12ba2c6c17b803112ae3c1c49781c7092e014400e83b5078e0f24089843f04b206fc03c8e310aa214bc3d284e10449007624b80a9002e002417b800f19f62554579845112ba2c6c0e380511f2209bc0688fa7032a007412c823900f238c405c894e803b125c054801700120bdc67d895515e6114401889571e0e22d45fe81c700a21abc21f81130516072400e8059044607a2013c583004d02a600b800905ee0f2c24b88ad1fce4aa2052c7310dbe4c043a38e3104bd02162e485cb0aea210c9f0407992ba2c6c00b8009001e096411c82330d06061a037c031001e4d7c54d4017801e01bc0de82cd03a60e84126853103c21ce424b83a305ee1a4400b810f010a1aa43f38973130a157410b82c70a7a2d042e081e503f207441878dc680df003c24b80510cae01bc0cb8a71158a26f467d83cb05ee255c4ae895512be09bc45690c301522e8c4a18b1b15e620d480b84c908a21bd406985d10af638c443d879503ee087c1cd8eee80df01bc24b84e480df125c0528079001e26c45e6806e81a74e1422481630af502960078097849e006203cc00f200e2fbc535406f801e47d414440618bb202c4102827e80bf245c05d89cc80bb16340cf4045817e09ac0584025844638c41a28103134500665f7819c801f125c00740038a7a000c1f888ab219e4742008c545027e2d8c0cd9200801f26bc022810d001e06f40e985310742004432582cd037a00640af81f880330b340de843701b20b542f285e90c4d004616681bd058e02340068641099225b44b2893317024c0435386bb0fd633044d982b3097216643c480d3187d003e022805d0032003c45e800f003201140ba87af12ae2e8c407805e801f003c0868011200e1ebc4aa8b8113661f9c534872f0c961c0c13e878101c500460308019021a004405282808033043414186930a8a0094022801903da067c06f81348033043414186930a8a0094007804500de01e400c836680f3298c06f89de80df04341418045079601bc9af811680330a0c34985450c16025c0db810b214a18b42bf801904f201e4696849b134e3f6c33d864f04ed01be14186930a8a0f2c3d788ad0b8a01ba06fc60b036e042c026862d003201e6179893b02510096022802500bb065c53883cb0f5e22b44ab85c10b8a2ff4550856f01a208f2012c00f004a0174530823f0f5e25545c0810d00f2466406f405d80ba01860f687af12ae2ff45ee83cb0b4a018203cc7030ea601e413e80e3a4ae496413093d480f3192c3a9878080bb0094022810d00f206543d7895712aa257c5fe8b81106a39ac3f5809910e2225402e822f0ed20444008824f033e05b417b8f43036501e603c824700f20296052858f133a056a052c3cb131a356c06c4079821a004402f85490b122674348405f979a017a008c695002202942f285e908c201e2012c00f070a01140868283004a26540da8a630b8a15240718a49015e04ee4568d3d12ae25541e683cf11f623345c08e6b1e721fac0b3879509ce1374434858481c70434141802514c604ec8cc8a6913be1904022810d0506298c2a481b50b8a26542a2935b0522401c23a844719124cac4b988c7173e25dc1818301079a24143d3852f109d00960868045004a05440f6810d0506038c08bc9a1022d05461418151026a067a0a8c1510a9216344c6869082a304ec1418a3915320f2c1fd8b41191104ee34985450c961c0c0a8875324a21b443c780130a3e090c256406f9342255c4aa895f17462e0441a8e5118ee132473580990b82172436d89e70aea2a644179251035600ec3164025821a011401281ed021a01140128111050601bc071c7af0b8a354c4ab406f9342293c1e580af115a255c4aa895f0b922ff45c088351cd61fac0718166804b044414186930a8a12249ad8483002601bc012819f049e06fc2a489b305ee39b2012c13b0b8a057c0128ef682bf1524348413b93421644348810f11fe15442a782230f4901be381925080bf26844e3402f8b1e0652007c0450ed2003c0de82cd03a614c429e82f900060f0445588c112ea2ba41fa89850e9e108c3128099112a37bc171400f801e065c0178a70801f003c0c1804500be01bc0e381b5039a0be43d7895712aa2ff445a8f07170232140bc821d27823ce40e080cb82762782037c05f008a043432b876900de2654065406f8c0e017e0898a5f13321ebc5ee90790511003e022810d001e06f416681d30a6214f417c8003078223044ba818f00be0fd474687eb15d207e4491898524d6108c312800d01a207940af82d3133e) (ReplayFast.packedGroup 6 0x17a042c5c50f864cea02bd1410dbe1462024c003224215bc02b856a806f172c2e48575006e0212016cb7f21e9005e001838921f21b4414286d3002e01dc0f78269018e0cd200bc38902864e940a34005805a005c0d2811300920012036c1370b8e0ee406d4049972a03fc3398920802f005c002802d0092065409780030c121eac07a8b9515a244842be92570872179487c80d508da02848fd81ad0405012600180050c1200b408980310efe0bfc024819f0f5e07542a4895704ea233c31c81888093000c05081d4805b01240028031005a1ebc4ab8ba300da17147c6406d802e00b40248ee1228101260028031002e00b402480a9019201b434d8ee10b8a34ec001931f0f8a192c98740a9844229f2036c0050c1200b4018806d0f5e255c4ae895f1746250c41a80a90b8a16340f840a98152001401880bb005a268453a909d07760b845b4901901a610a42e08da91ddd02a60168017000a00c454d85c50151012600180c904ea04442448017005a001401887ab0c121dfc3d789571746034402485c518624c7a068c01701a21ebc4ae8bb112ae2e8c016899914ea292c8a58e6119b6087c14380df8af619b2068ca7d03023c4c52b40c9805a005c00280310f5e255c5d18b710b8a29d454b8c4f153500b600b8005005a03243d789571746034406cc0030f562e54654925900ea363c06b931f0b82069c12d40d780061eac30e40d1800600b450680170f5e255c5d19121007a170498f40c9805a005c23387af12ae2e8c7be80030b82476c988931e805b005c00287af12ae25545d18af316e21704324802d0dde005c75e8228817b4484001402d805a29f205cd2a70f5d02de5db800281532da453e409d800603d47d3406f85fe3adc1a181030a4501b65188a4f0192292a024cdb7149d00be94480028023091c30488110021005e4d78005802e065c0e68005003100ae141802e800b000c00b8197000a0754617801d83ce2f6a00bc017017201bc00bc00300da001400b8a83077641e417f937114ba30bc55f86410d322a845068a470506012200bd07900da001401580a9002e000c1dd87690cae1abc617801d015e293c17f8ef5013a2592054c003000a00ac0548c2f017900ae83c806d000a02dc00b80030cae30bc3d7802b12ba26445d88c22816f02dc05ec1a917b502de001899920f201b4002864b0e0630bc6c69395149629cc4aa9371057227645c087990f360c04181833d0e9e1fac4a740178f5e0fd44ab895512be005c5d18b81106a42745d98f39136602dc9e0879309d220fa00ec3f50776255c4af8017174620d477a909d1766268400e40a980da266453a93950b8a152409d406d80da02a405cc9bd1506210456240a980da01be83c80050cae2fbc53e89b1005501b6001800500de01b45418aa120f20bfc9b88a5d0b1216345498275148d026e1f98ce080db01b483c80050c961c0c5ec80798bb2312c61e8bc70e5e1d3c1c486d30da2211414284cd0306004c91882650162094403b406d800a195c3d7895d12aa2c6c5c08aeb00f2190465589b300da0ada03ccd6914f626b4015406f800601bc002403d800632a450a8059007a06b2037c14d099e448405e405988d201d4325870d00a6000c9db82310cf90146073812a807f1a4c23289090a823f6c31b84a908ea32ca01ec00308ce3df47d38295097500de18387a480572fbc3d78b6912ae25544af801717462e0441a909d136600763c984e91391005e1fa8066801f1cd40014005802e00ac83c8005156e29e44d4801c800b00ac83c8017000a2a84541863907760bfc34c87af12ae25544af806717ea2e8c45a802115e620d408c8c9707160e342788eb6800b00ac00787af12ae25545fa8b8115e6309c0028036801f41e44cc800f0f5e2b7415c895712ba25540338b1b170242ec32a4037880a0bfc5c08af31d1a420c5e390bd1089007654b8bef0f5e2da44ab895512be019c2e6803c802f007400b8113032e05cc0e68f12802f00743d7895515e64f0c00e87af12ae2fd4613895515e62e044ae8b1b20f2005c0028036802f000c625872f187a17d465484cf224215ac223803f002e1814102900b080e1cd43bf826d058500fe5258a79146a124415c8103138100de4ab8bf5184e25545c0895d1636292c53c90b909223ecc0b3401d803a00ae0cb81890c72044c0e387af12ae25744aa8b1b17022bcc9e0806d05fe3a348ae90bd119e088c07540278006081c0fe91db093100760048027003a1ebc4ab895512be2fd45d188b515e620d4613802b156e0bfc31c8f07023241e43c3803704460eec5d98929010900ae3d7895717ea309c4aa8af31702009c00e8005816e039479c8d5105fe10148ae80051e0e1a7a013c22f001d0076117800f0006133c2b58447224217643d7895712aa257c5fa8b81106a007428491730dde18145628159201500761dd8e8d0c1a2ba41fa84230a2a0abc422401790723b7432e9348801f0a344cc8a8314f21da40b24009862a000e00780170062002424b801d037a0b341d0824d05ee000c01581f90cae203c2e2869912d625b44b78ef7183a190c3228ba1128620d406b87a50f7e21dc013864500a207dc346803f130101464cd913b007f1cec1fb40278dea1bdc3104003802e002400e82f7001e09340de83a1059a125c018802700060e1421f8133058e)))) (q (q (q (ReplayFast.packedGroup 6 0xcc28d40fd820a03f41874155805e02bc8d940e1806204bc36d81d700c209ac0958205084101fe0118005025e03d406880a10ade15c492b85c10bca04ac0c2815119ea310c0eb818102aa05ec0d084f708b21b4c36a879f00fe1342003c00701c10816329835c8047001430a80228013002417240039b36000a101c60f0005080626a800283fb10ac00141fb8d6e000a0bec17d000507de61780028327064c00141f59b3a000a0f8c361000501fe03f800283df19a400141ed84ea000a0f5c313000507a6567800283cf083c00141e3941a000a0edd31100050766504800283ab284400141d38876000a0e6c1e3000503c60788002807300e4001415d82ba000a0e4c8f3000506de19b8002836b35d400141b3942a000a048c0910005039e0738002835743e400141a99952000a0d3d3b10005066e59d800283333644001418f8b76000a0c5c0090c01061e65e8002830b47ec00141818bc2000a0bcd179000505c6470800282cf10d400141638e8a000a0afc24b0005056e333800282ab185c00141539cba000a0a8ce710005053e1ad8002829b4a54001414b80120f520a3d1150005050e88b800282833a14001413f9a8e000a07bc0f7000503d607a800282770cbc0014137801207d209ac335000504be184800281c30024070412b87ae000a094c3d90005045e1968002822b0cac001410f841a000a07ec201000502be1038002813b082c001404583fa000a017c3750005008e0228005004602d40ba8003000a0c24011802f008a05cc0cb8545015e257458d81d90e060312022c0050046011404e8a930b1202d4550409d8006027402280050612008c01786570ed202d41ac87af12aa2bcc5c0895d163601444d08a4f150a0fec3f58e6b043e08645868799060608d205ac00301ea2b4414984691f550276002804500460d643d78955170202841fd87e70e5e02740b8842e813b192c3c08060805f000c1ba820b06c200ba022c003004600141c28275013a0d642a28045016a26f452e8aa1043e15242e280af115a34f44ab895d079e1b6c4668b1b018a2afc4a492d513ce1ac428340d38366062c0c28bea818b000c34982750612192c0ae82cb01a6242406391790ea601dc0a080c481a7000c381864b18ae05747dc4047801217142a48005070a255c4aa8bdd11f62e8c4668b8105ba447c77a914b0fd60a3c02340b58006008c13a83590f5e25545798b81008a027432b87690222014408a8a4e80a300243d789551702255c4668ba311f62f740888005070a15242e282dd223e3bd414787eb22960fec023cbc70e9227240ed84e709ba159c85b80b50e59011600280230006151434985d90c221e2c3cf890922ee01da011c023008a067c0a78023008a067c0c4805101a605cc3d789551702255c0cb8111049e2f1c07e87eb1cd618e415c86fd0042011a07ec0d30f5e25545c087e90bea1f9c397854512ba2c6c308800302e6001418481d90572043c72c8125071203fc5c940458006008c0c4805101a61ebc4aa8b8112ae2fd40cb800501ea011412787e70ade1cbc56892570bca111c738912903ca1e041168660808b000c07a802300a2034c3d789551702257458d8197000a093c3f387e90e5e17d492b8ca903b21e0470e879f0165008e02281170af2045c028804506b21ebc4af883512aa2e044ae8b1b12ae2e8c0118129115a34f4147903917ea309c07e4129822217142e585c913422a5c50b87eb0cb215d41fd8c3d10ea1f9c0d98296822f000c02283590f5e255c5d1800501ea02f400183090b82476c4fa83d723f632f4135898927ce10840a584430819028600184cf224101160288005070a12240228359014204244de8ab70b662a844ab895d0a9217145d188cd16361f3c69e914b0df2030c745865911b218e44368527119e10cc0a9410986b204443d7806312ae25744aa8d3d17ea2c6c5c08af3184e04245298115843e1fac7358f3907f6426415d913e82130d64456828f01fb1fac07e40a18006011407a800306b2001418487af12ae2e8c2b785c123b617a42f289f507ae09ac1d493e71a5a0ebc924840d02aa1342031c5c50b9226845278a9706b22b74246816680672adc5d18bf510722afc74981090c7600cc7218062808b0014050805106b201144de8ab714ba16cc550895712ba2fd45d18b1b22961764745821f0c723ecc23a84631e0a15fc289857b01fe0fdc15c4045800a0284011c00306b2001418487af12ae2fd45d180230f9227d41d981250a6e01146c8402380060c242e08115024a008a08ad2f310723b7408a943081fb0f3c32a40a1800603d489085710bbe176c22c80771ce2080407e85e080a3000c0028309025202840cf814f0006001418480a102520dd402686a10a8a23849ad811725fa12bc03b8439037e0fa427e911909560142094c003000a0c2405081290af2000c0028309014208bc3b4835920721ebc4ab8bf5184e0592094c003000a0c240508042822f065c9ad824f248d008e01180bf050a2802089c5d90b6d043e001812504e618c432991150e0e102a016c02d13610436235800281c7032407192b906e6122a076c245152503ae2c681fe81cb0d7c12a40e382e60dcc0d2404380064d6c3508042800b0d6400240db86e228f2069c36f02e503460508002819329741b98a46818f1a4c71340a98fd6) (ReplayFast.packedGroup 6 0x9cc62b811727cd0066004801306223ab4002812f1a7a22b436d83b303fa443c9f38cf5029d003e0f7800f00ee09ac0bd4009802600141c28009003200c400d88390246009405c8dad1a7a05a44ab895d0b8a17244978b1b13422a6c54c83cd0c7a224c05240258012006400980108037002400c803101f2006c2e280130a4a16340918adf1479006e004801901f200c41178013134228e454d8765152e3914490837101762b7c662895712ba25542e58bf517462c6c57981190af6062c0e1802480330024009801901d6095200cc009045e004c3b481231b5a255c5fa8c270032004c2c68a4702ca28f200cc01314722a840258a968013006c00480190026001409187ab1a7a170430483910ade021c8ef40198f5600140978d5f0026194409181eb1f4634f2004c01b002600640048edd01ca019c000cab1156e000455740098032004c07280091562139455b40098036004c00c80e51a7a17043d7895717461f1c0b48bf5184e1554117805f0b92002202fcba30f8e0ecc2e08005045e04bc05f805f0a6e09c431b93130db205f42da81048033006c00980191dba0194034812300cd01a676e8013156e2abc76d80db0155019e69e87af0b82255c06e856a80cb3b7400d8555045e004c6d6812312ae255469e8bf51702309c02f850919122aba02fcba30f8e05a45fa865f023225440c586590aa6070c4674019803608bc0098005003236b4091895712aa34f45fa8ba3170217242e587c700be2adc79c87eb1cd6184a02fcd3d0b9617242e080099d7a002200dc01b0ed220e4009805701ca1394949401b9072006c02bc005002604bc6af87ab0ca207ac92b8b9500673e640c0401b80362ac4019929280970dc40b240339362004c11786cd02c9006e00d80238026048a00dc7af12ae2fd4613800510721ebc4ae8b1b02be1b6c117812f00462adc31c803300e6012c45683b30035012e03988390db6170402981ef0ad6402c88c403380ee009e07b92568047257c41a88390d5e05941fd80670f2627240d48da08037495c013813b000a04bc08a82010f3e1084139809108ba13140348ccf08890066097815f00ca04940a380770a6e055a009c0050036004c011803300961eac00c404b825e30c40e540198026093c0cb835900460062019c01b002607b40f181748037004c01183590f5e2f744ab8bf512aa2e044af8835006605cc02b819d12ba250c6e482150e5e142c0098023033a0b840c483590222017c00d87ab0c1220141f7896922e6137c025401b832e093c89a801a80bf00c40cb824f226a30f4213898f1089015e009803302e6008c1ac87af12be20d44ae8b1b0312067437886f300960fbc31c81df19e5012e0098023033a0b840e38005070a49fc0b0814a8067012c019822f0046004c1ac87af12be20d44ae8b1b128625544ab8189033a071c002812f01a2067c2a48bf50c72348c5a4917319ce008422583010fe61efc43e83f70c4a04da025c6db0046075c1ac87af0066012c0098005025e03440cf858900be0652025c95517022f740098359004606740888197049e44d43f3876d003500ce011801306b20674018802d832e093c5f74013800a008c0168033016a012c1ac8d3d0f5e17044ab895517462e043e383b30026171454d806b00ae016e32580518f5606d2009c12f0062176400981130b72071431784f3029203c403b8127021e04d2025c033000a00b409781f507662fea019c033000a00b405a802300a206b40cd804b03ce182404a404b800a008c01680b500a245041ac87af12aa2e04025858900af369c5504051800a00b4244804b0f5618243c5404b800a008c01686db0026044405a803306b2015c45687af12ba2ec402d854912ae23ec16e895f106a233414780510dea0f3c2e88659107621d402580d305b201f466d8a5c80fb1ebc4aa8b8101510146011802d0cae0144562405b851e268454d8a4f079e1bd406f8cda80af0d6401181110b8a17242e587c313422a6c5278dad0dee0b844af8659106a21d40494033800a008c01686db016a04bc017809d03da03c40f881530cfa117c99c80e72232015a009c12f006217640e280130ba602c40a380f1021e12540a893e702420764133857f0cfa10e407340138bb204bc08985b900b618bc315814909da145c0a380f100ee004c093810f04c6061c152402d806601fc011802d015e0d6462187af0b8a01f44ab895d13422a6c54b8e4505c22fd45d1894317622c6c6e4865d26f2348c11b84931ff902be019807f005a08bc621807d804617142e485cb13422a6c54b866f1c8a0d644ab895d12aa33145fa8ba312862c6c57981191a4615ec0c583f70bb900b6011803300fe001409787650b8a01f40168359115a0ecc08492930f56182472d84a4805b01fc011807d03ae1b6c002802d00bf182402f407d80464504377903880bf1eac017804d016609f43ad884727be04b44ac402d80464a4c019807f004607fc2e2800503ae1b6c1fd8dad06b2019c4ab8955115a2fd45c083b3051e00b461e87eb0fce17d4397827d00fa450489a805e80fb00bc0eb817101661e7c0b381a722d2039c057807c8067001401180e11886008c018807f03fe07142ec8005025e17042e7811300b618bc31581b91a9a13b428b814700ee004c13183a925460b046d6895712aa2e040aa80fd2876)) (q (ReplayFast.packedGroup 6 0x164a01fc0090b8a30f4419897712ea1b6c67f80ad04fa1a2c3cf808a807b000400b817f0c7214c4011c3a3004500de00082d5025e05fc29880a101ea02f492b85e5025606140a8809f19ea1cbc0068c2b08421b5492481f28057000400b812f02fe18e4298822f01a20e8c011802b0bf217dc0218001001207e40bf8639044e03341b487890f2a21ec01b9067223d00de00880090df6030c8a583cf12d61a6448e8301026e2d2a015c009000207e42e28549045e18e461e883312ee25d437d86f9123a21545d180210602452c0c580290cc1008e00080090bb20094163808d001a26cc08f8974802f0004004801705aa008c0e8836d02fe14c4246853d07ea0eec6f7814511562e845d188b5118625dc5d98e0b0136167c4e040238002005c29e817f0a620444004800105aa12341fa83bb06aa37bc04f88ab17421d3445a88c30692382a00bc0010012005c091853d002605fc117802303a200ac29883f50776176401b803d06d200fc2e082490dca1d340d78844807f000400485d90a7a004c29883f50776044c2dc8fbb02623e646898e0b0b0e1b6c45a879f12ea01e201ec0010a8a056435085c10162092438482eb19a500ae0048011000207e4298853d07ea0eec31c86990b8a152477a8307060a09248c9896b12de1d343a785f911fa20d403687890f2a105c43d80c30896041c2b38137023a189200bc0010012008c0fc853d00260eec0bf86390a620d4c34c85d900560da401b80170b8209245d9874d12ca211445981911c15005e00080090bb214f410881130b723eec20a8131010215fc06a8d130f3e042c02286db0ea6005a01bc001001214f41dd8c3d232625d42e088b5057d00ae2a286a126b60134257843907d231742db402380020044004802b0a7a004c01181d10d5e14c41fa83bb02fe18e40d48e5906a6048c01b822706d200f426585f90bee1e5406185cb03621b9201ec001002205fc298853d07ea18e461e834f1afe25dc2a8854f174201ba01bc001002200241a985310a7a0fd41dd85450d42014c13d82eb0f1e1cbc1248c4b1a0a25d411188b51e0e00da015c0010a7a004c025802381ea034405e9257035615c490f81d4802700040048531011a00348ce401180020b32004c0010379001632680c68003004c00881a500ba00140048001002604bc6af8023039207ea011c001000a04ac01640038006076c3bb4011800a00240188001002604bc011802b002236b44ab8ba3007a0ecc0fd80fb027e10449ef91dd209a091a01ec7c9010a1f1a008c0130012008c008402b800a002402d80008047004c0918005001200040978d5f032607242b9891303f5006e0a3812900b100260098009034a01740048197002606941b88097002600240d2802b00010026011803d003600243d7895d1636250c4ab892f174600141c289bd265a2afc56289871a7a1f1c5819301194e44bc0b4905509b603a201ec01b001205aa00dc01b00ca00240e2801b0002004c002803d005a027415a812b0e1e3cec0b7807b02990076325812f00c204ac135931319e1006e004801d09ca006a00ec0090f5e25545c0800109ca192c00291f50fce00b43978cf08037004c2924009801215543d78001003601943d78955170216340098c89147d006e2aa876912ae2e8c32b8013000a04bc0128ef5076607ec07d83ab0b1a0fbc0238064801300243d7895517020004009800500360064188801d005b06a492c401d80ea043c0a1401b95420fec9b64019813a1a5410187170e4a03dc0a840098f5e257458d8013000207dc027864b0e06001418882cb02f2002455082470d2600fc063815d028e00e403b40098e0606dc07b810d021e4962000c0010026069402e80090002062400d801903ae084a00dc001031200240ce8013034a0dc43d7895d1636250c4ab892f17ea00141c2822f003206fc0eb825919ca2c0c59b8b49044641546668136803300040048057033a004c0d283710059002600480050c2a000400e81968013000407c8013034a0dc43d78955170200240b98013034a0dc40cb8189049e30f410f82b90bea3d746fa4009800a057c8ed80f9032e093c2b581a90fce3964397827d001d000600080310012004c002812f0032006c41c8edd1d5a02e43d78d3d0766255c4ae85c517ea250c035814f03ca197c0d1405f825e357c3d5856f0ca207aa00dc00900020014009812f1abe19443298b950622058a00cc0010c2a0012000c009003220e476e805f0002018c05c8d3d0f5e05a44ab895d12aa2fd45d1892f12862c6c5c08c27023219744a8857b0aea238c03392f726c62e1400d84d907fe0ff459a81771571019e52e8ac5286e2afa031c01301c5017e033805f00c5019e00c8edd107200240098069156e0324033406980c6006476e88390012004c7568067155e3b6c0554063803220e400480630026091c0ac85c11d5a34f2032c0132575018e009804b899e056407740198026006412a80eb003200240098255000a04bc2c780ed0352014c03a812b04d60c449f383a903fa063c97540198032012c02fc00900263ab402f88ad1a7a0a3c3d7895717ea309c4aa8b8112ba2c6c1e7806300364aea031c0130f09017e03193ac80970014012c12500c204ac135819880371fac32a4019800a002409781a91cb20b2c00c85c10ade15ac0078653061e) (ReplayFast.packedGroup 5 0x186c01c40158db6002c325809d03c602dc0b7867d0356357c004800500020044007800b08d21b6c0b781ab044e1bd437b853107461ce43f3897712ea33fc45a8049099e15a40fd8151076614f41998e0a8017001400880010012003c0bf81e10dde18e40188015070a005c0fc85c5075a31cc3e283030602112c229896b12da25943f9800b19fe250c49980411192224c4758d23082e006425e873119ca029200cc0090b8a15240609088802f00240078001000a05fc3778017058e1cc464382d503c2005409787ab010e03443048b9523be3e640c09256802f000400281e1002a04bc3d5805f1cfe05045ca91db03d603540194015800a0004004800f00220784018817f0dde14f41a98c4f07760fc4689801512d625b44b28d11123a33fc4a188b31692348c1c581c10f65000e00080050012119c36d80030265004e0ed81cc801f0014000824c801b00241dd83f302720e32002c9af00020024009801703f21714298829d0002004400b800f001a14c4325870303ee315c16a822b07460d540bc821f000a089c00c86d10e5e1d4c68287e703061e64181897719fe0ce200ccfbb2672091c01d857f0216007c06a4005801a003c38181f70c961a4c2a28909000a0574062814700ee0c4401c4017801a003c00c812f005a04ac087814e80270004298800f004a0b1c3208022801f000429e801300120004298853d07ea0eec006864b0e0607dc16a835506a637bc10f80f31a0900360008009002205fc31c85310056074401e802105aa2b74246836d001a07e42a485c50202003c1fd821f005215ec2ba87950132040c64d400f9e721d344bb897519fe23340478686801b00040bf853100420b540158017025e06a404f872f001a387400781d3012219443c0402180020024008803d0056005c0bf86390a621da401083a3006a0b1c046800d13662e7c162897712ea172c2ce88551746390c1818a170a5d00d60af800e8043000411781d1070a05fc31c853103f2048c1d180210bf217dc1b480090022171401485490f1202243ca889d01860eb488f803512d625bc22588fd106a159c08d816c80530ca40044021801200442e28549187a20cc4bb897512fa1bec37c88fd10aa2e8c4668021106a0c0402a914b17d6227401486590ace21b408d813d010605b2007d1db035215ac72c807709de4464007402b80020044004801702fe18e4298802b05aa2b74246803703f2040401e85490b8a0d541d1821f013e1cbc006874d007e033402185f90f2a15ec8a583cf12d6033c3724043800200242988c3d12ee25d45d080ad068e1e7c07f929c807f000431c8111091200fc2fc878911da))) (q (q (ReplayFast.packedGroup 4 0x192c04e867d26721b44a128529048e004c00193390016027401785b7001e000429887390b8213ec0a18248802700140008009001e004400181f90016195c244801702660b1c009864105aa07b40e88123003600c42a485c5075a1f14181830112d625b44b788fd126620d43538ca7097212cc3df85bf07ee159c4cd893d0375006e002800f0012000416387310c8204cc00181f90a620e8c5cf82c50b8217142588112802f001400080090016192c00b801986c60144000800f05aa087c1aa853107461ce405181dc802f002c325869b016e07a436d845b0356357c00ac00f00120004005800303f214c41d18739173e46742e2801d0a79000e000800f000a002400a8003058e002c00982d5014e078c39881330f5618245ca857d1f3211d469b8925174624bc9808e4b01b2095c1d98198802b003c0048001000a000c163800b00260b540538731026614c41d18b9f0b820122009c009000a000400782c7026641fa001c0050016000c00981ad036605740134013800a0024000800306c6002c165817908ce004a001c00b000600b403880d68007003c00280090002000c00581e30c96094c04e8531038a0e8c39c87e712ea2e8c024802d0b8217940ed807b0f96054429e400380020024002800b0db600541b18003016a006c0d683110366) (ReplayFast.packedGroup 3 0x340978011005e054c1bb815a8023000c0098246801b003c00080090022004c1138007000607e42e287c512da250c39e818d12ca22cc2a4853d06a6005c21e8d13001a073c32180ca802b0054003c0050012000400581330c96006400280090002002c099864b0db6004c00181f9013a19f499c80070062171436b825700a2005e00080090a7a0d4c1dd83f118ea2eca003c0050002003c008800900161b6c099864b013a19f422386f50dee1b7c0098227000607e429883a30e721f9c4bb897511fa33fc5d188cd1c62452c2ba85d111c6207c42d80170b8a162c0038566802f001400080090006004c00586db0266)) (q (ReplayFast.packedGroup 1 0x4004800f000e004c113800303f20b1c00d8731006217143e282d7048225aa006c0010012002c04e8007000607e400a80310a9217143e2896b11fa) (ReplayFast.packedGroup 0 0x280090002002c001864b002a003402883628007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466246 : (runProg 6 (evenMask 217) (s2466246,get4 s2466246 0) p2466246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h32 h44 h51 h52 h58 h59 h61 h64 h91 h96 h105 h107 h112 h115 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466246 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3260 u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z876,Z3981,Z876,Z876⟩,(R u27 Z1545 27),(R u112 Z2410 112)⟩,⟨⟨(R u7 Z294 7),Z3508,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1065 6),Z4088,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u107 Z1774 107),(R u51 Z2607 51)⟩,⟨⟨(R u27 Z477 27),Z3727,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1231 27) 57),Z1952,Z2778⟩,⟨⟨Z682,Z3897,Z682,Z682⟩,(R (R Z1424 u91 91) u96 96),(R (R u107 (R Z2219 u105 105) 107) u108 108),Z2897⟩⟩,⟨⟨⟨Z35,Z3319,Z35,Z35⟩,⟨(R u51 Z911 51),Z4007,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u32 Z1601 32),(R u112 Z2465 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3564,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1102 70),Z4122,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1838,Z2692⟩,⟨⟨Z556,Z3783,Z556,Z556⟩,(R Z1294 u58 58),(R u71 Z1999 71),Z2797⟩,⟨⟨(R u71 Z726 71),Z3917,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1465,Z2287,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3375,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z988,Z4028,Z988,Z988⟩,(R u65 Z1682 65),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u1 Z386 1),Z3615,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1144 71),Z4162,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1880,Z2727⟩,⟨⟨Z609,Z3828,Z609,Z609⟩,(R (R u27 Z1344 27) u59 59),Z2049,Z2815⟩,⟨⟨(R u1 Z798 1),Z3939,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,Z2329,Z3158⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3424,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1027 u5 5),Z4051,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1727,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z442,Z3654,Z442,Z442⟩,(R u32 Z1181 32),(R u6 Z1920 6),Z2756⟩,⟨⟨(R u6 Z647 6),Z3866,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1386 32),(R u44 Z2128 44),(R Z2854 u115 115)⟩,⟨⟨(R u65 Z837 65),Z3961,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1525,Z2363,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3292,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z3987,Z884,Z884⟩,Z1550,(R u112 (R u107 Z2414 107) 112)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3515,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1073 6),Z4106,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1799,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u107 Z504 107),Z3739,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1249 121),(R u7 Z1967 7),Z2783⟩,⟨⟨(R u7 Z694 7),Z3901,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1434,(R u44 Z2237 44),Z2904⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3325,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z4011,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R (R u32 Z1613 32) u64 64),(R u112 Z2477 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3572,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1113 7),Z4137,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1848,(R Z2696 u115 115)⟩,⟨⟨(R Z575 u108 108),Z3789,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1307,(R u71 Z2004 71),Z2803⟩,⟨⟨(R u71 Z732 71),Z3925,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1476 u125 125),(R Z2299 u61 61),(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨⟨Z162,Z3382,Z162,Z162⟩,⟨Z993,Z4032,Z993,Z993⟩,Z1696,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z405 65),Z3620,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),Z4166,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1889,Z2738⟩,⟨⟨Z616,Z3835,Z616,Z616⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2070 57),Z2820⟩,⟨⟨(R u1 Z806 1),Z3943,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1493 32),Z2337,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3443,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1037,Z4058,Z1037,Z1037⟩,Z1736,Z2570⟩,⟨⟨Z451,Z3668,Z451,Z451⟩,Z1196,(R u6 Z1925 6),Z2760⟩,⟨⟨(R u6 Z653 6),Z3875,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1390,Z2161,Z2859⟩,⟨⟨Z849,Z3969,Z849,Z849⟩,(R Z1530 u96 96),(R u112 Z2368 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u112 Z3298 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z3993,Z894,Z894⟩,Z1576,(R u107 Z2419 107)⟩,⟨⟨(R u71 Z308 71),Z3522,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1086 70),Z4111,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u44 Z1810 44),Z2684⟩,⟨⟨Z527,Z3754,Z527,Z527⟩,(R u121 Z1261 121),(R u7 Z1976 7),Z2787⟩,⟨⟨(R u7 Z701 7),Z3905,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),(R (R u44 (R Z2245 u43 43) 44) u48 48),Z2909⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3333,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z952,Z4015,Z952,Z952⟩,(R u1 Z1649 1),(R u112 Z2485 112)⟩,⟨⟨Z368,Z3579,Z368,Z368⟩,⟨(R u7 Z1122 7),Z4149,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,Z2703⟩,⟨⟨Z580,Z3805,Z580,Z580⟩,(R Z1318 u122 122),Z2017,(R u51 Z2807 51)⟩,⟨⟨(R u32 Z751 32),Z3931,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1480 u125 125),Z2306,Z3083⟩⟩,⟨⟨⟨Z189,Z3388,Z189,Z189⟩,⟨Z1001,Z4039,Z1001,Z1001⟩,Z1707,(R u121 Z2531 121)⟩,⟨⟨Z421,Z3633,Z421,Z421⟩,Z1158,(R Z1900 u69 69),(R Z2747 u125 125)⟩,⟨⟨Z625,Z3841,Z625,Z625⟩,(R u27 Z1378 27),(R u57 Z2083 57),Z2834⟩,⟨⟨(R u65 Z821 65),Z3947,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R Z2351 u48 48),Z3198⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3469,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1045,Z4062,Z1045,Z1045⟩,Z1744,Z2579⟩,⟨⟨Z459,Z3690,Z459,Z459⟩,(R Z1214 u96 96),(R u70 Z1940 70),Z2765⟩,⟨⟨(R u70 Z667 70),Z3880,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1394 32),(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z860,Z3973,Z860,Z860⟩,(R u32 (R u27 Z1535 27) 32),Z2374,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u112 Z3307 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z900 27),Z4001,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R Z1585 u91 91) u96 96),Z2424⟩,⟨⟨(R u71 Z312 71),Z3547,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1095 70),Z4118,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1828,Z2688⟩,⟨⟨Z538,Z3775,Z538,Z538⟩,Z1277,(R u71 Z1991 71),Z2792⟩,⟨⟨(R u71 Z717 71),Z3911,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1457,Z2278,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3352,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z977 u52 52),Z4021,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1670 65),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨(R u1 Z377 1),Z3596,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1129 7),Z4158,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1869,Z2713⟩,⟨⟨Z596,Z3817,Z596,Z596⟩,(R u27 Z1327 27),Z2040,(R u51 Z2811 51)⟩,⟨⟨(R u112 Z778 112),Z3935,(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1484 32),(R (R Z2325 u105 105) u125 125),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3413,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1013,Z4045,Z1013,Z1013⟩,Z1721,Z2548⟩,⟨⟨Z433,Z3644,Z433,Z433⟩,(R u32 Z1172 32),(R u6 Z1912 6),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z635 6),Z3860,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 (R u27 Z1382 27) 32),(R u44 Z2121 44),Z2841⟩,⟨⟨(R u65 Z830 65),Z3955,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1513,(R u112 Z2359 112),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3489,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1056 u69 69),Z4083,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u51 Z1752 51),(R Z2589 u122 122)⟩,⟨⟨Z468,Z3707,Z468,Z468⟩,(R u57 Z1223 57),(R u70 Z1947 70),Z2770⟩,⟨⟨(R u70 Z674 70),Z3884,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1417,(R u107 Z2215 107),Z2890⟩,⟨⟨Z870,Z3977,Z870,Z870⟩,(R u32 (R u27 Z1540 27) 32),Z2398,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3261 u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z878,Z3982,Z878,Z878⟩,(R u27 Z1546 27),(R u112 Z2411 112)⟩,⟨⟨(R u7 Z295 7),Z3509,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1067 6),Z4089,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u107 Z1777 107),(R u51 Z2610 51)⟩,⟨⟨(R u27 Z480 27),Z3733,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1232 27) 57),Z1958,Z2780⟩,⟨⟨Z686,Z3898,Z686,Z686⟩,(R (R Z1426 u91 91) u96 96),(R (R u107 (R Z2220 u105 105) 107) u108 108),Z2899⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3320,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4008,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R (R u32 Z1609 32) u64 64),(R u112 Z2469 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3566,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1103 70),Z4133,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1841,Z2693⟩,⟨⟨Z559,Z3784,Z559,Z559⟩,(R Z1295 u58 58),(R u71 Z2000 71),Z2800⟩,⟨⟨(R u71 Z727 71),Z3918,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1466,Z2289,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3376,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z989,Z4029,Z989,Z989⟩,(R u65 Z1685 65),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z391,Z3616,Z391,Z391⟩,⟨(R u71 Z1146 71),Z4163,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1883,Z2729⟩,⟨⟨Z610,Z3829,Z610,Z610⟩,(R (R u27 Z1345 27) u59 59),(R u112 Z2051 112),(R u51 Z2817 51)⟩,⟨⟨(R u1 Z800 1),Z3940,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1490,Z2334,Z3178⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3425,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1032,Z4052,Z1032,Z1032⟩,Z1730,(R Z2566 u58 58)⟩,⟨⟨Z443,Z3661,Z443,Z443⟩,Z1186,(R u6 Z1921 6),Z2757⟩,⟨⟨(R u6 Z648 6),Z3868,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1387 32),(R u44 Z2130 44),(R Z2855 u115 115)⟩,⟨⟨Z840,Z3962,Z840,Z840⟩,Z1526,Z2365,Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u112 Z3293 112),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z3988,Z886,Z886⟩,(R u27 Z1552 27),(R u112 (R u107 Z2415 107) 112)⟩,⟨⟨(R u71 Z301 71),Z3517,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1074 6),Z4108,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1800,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u107 Z507 107),Z3746,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1251 121),(R u7 Z1968 7),Z2784⟩,⟨⟨(R u7 Z695 7),Z3902,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u61 61),(R u44 Z2238 44),Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3327,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z949 u91 91) u115 115),Z4012,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,Z1640,(R u112 (R Z2482 u108 108) 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3574,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1116 7),Z4138,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1849 u108 108),(R Z2697 u115 115)⟩,⟨⟨(R Z577 u108 108),Z3792,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1309,Z2005,Z2804⟩,⟨⟨Z739,Z3926,Z739,Z739⟩,(R Z1477 u125 125),(R Z2301 u61 61),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨⟨Z163,Z3384,Z163,Z163⟩,⟨Z995,Z4034,Z995,Z995⟩,Z1701,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z408 65),Z3623,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1153 71),Z4167,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1890,Z2739⟩,⟨⟨Z618,Z3837,Z618,Z618⟩,Z1375,(R u57 Z2072 57),Z2821⟩,⟨⟨(R u1 Z808 1),Z3944,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1494 32),Z2339,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3445,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1039,Z4059,Z1039,Z1039⟩,Z1741,Z2571⟩,⟨⟨Z453,Z3670,Z453,Z453⟩,Z1202,Z1926,Z2761⟩,⟨⟨Z656,Z3876,Z656,Z656⟩,Z1391,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2862⟩,⟨⟨Z854,Z3970,Z854,Z854⟩,(R Z1531 u96 96),(R u112 Z2369 112),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3301,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z3994,Z895,Z895⟩,(R (R Z1581 u91 91) u96 96),(R u107 Z2420 107)⟩,⟨⟨(R u71 Z309 71),Z3524,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1089 70),Z4112,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1812,Z2685⟩,⟨⟨Z528,Z3756,Z528,Z528⟩,(R Z1263 u91 91),(R u7 Z1977 7),Z2788⟩,⟨⟨(R u7 Z704 7),Z3906,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),(R (R u44 (R Z2248 u43 43) 44) u48 48),Z2910⟩⟩,⟨⟨⟨Z88,Z3335,Z88,Z88⟩,⟨(R Z973 u52 52),Z4016,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1653 1),(R u112 (R Z2486 u108 108) 112)⟩,⟨⟨(R u1 Z370 1),Z3589,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1124 7),Z4150,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,Z2704⟩,⟨⟨Z583,Z3806,Z583,Z583⟩,(R Z1319 u122 122),Z2023,Z2808⟩,⟨⟨(R Z761 u48 48),Z3932,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1481,Z2311,Z3087⟩⟩,⟨⟨⟨Z190,Z3390,Z190,Z190⟩,⟨Z1002,Z4041,Z1002,Z1002⟩,Z1710,(R u121 Z2532 121)⟩,⟨⟨Z424,Z3635,Z424,Z424⟩,Z1163,(R Z1901 u69 69),(R Z2748 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3854,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1379 27),(R Z2086 u43 43),Z2835⟩,⟨⟨(R u65 Z824 65),Z3948,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,(R u112 Z2356 112),Z3199⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3470,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1048,Z4078,Z1048,Z1048⟩,Z1745,Z2580⟩,⟨⟨Z460,Z3691,Z460,Z460⟩,(R Z1215 u96 96),(R u70 Z1941 70),Z2766⟩,⟨⟨(R u70 Z668 70),Z3881,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1395,(R (R Z2168 u105 105) u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z863,Z3974,Z863,Z863⟩,(R u32 Z1537 32),Z2380,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3312 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z902 51),Z4002,(R u51 Z902 51),(R u51 Z902 51)⟩,(R Z1586 u91 91),(R u107 Z2425 107)⟩,⟨⟨(R u71 Z313 71),Z3548,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z4119,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1829,Z2689⟩,⟨⟨(R u44 Z540 44),Z3776,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1291 u58 58),(R u71 Z1993 71),Z2793⟩,⟨⟨(R u71 Z720 71),Z3912,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1459,Z2280,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3353,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z981,Z4023,Z981,Z981⟩,(R u65 Z1673 65),(R u57 Z2493 57)⟩,⟨⟨(R u1 Z379 1),Z3602,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1130 7),Z4159,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1874 u5 5),(R Z2721 u61 61)⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,(R u27 Z1333 27),(R u112 Z2042 112),(R u51 Z2812 51)⟩,⟨⟨(R Z786 u96 96),Z3936,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1485 32),(R Z2326 u125 125),(R (R Z3101 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3415,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1019,Z4046,Z1019,Z1019⟩,Z1722,Z2560⟩,⟨⟨Z434,Z3645,Z434,Z434⟩,(R u32 Z1174 32),(R u6 Z1914 6),Z2753⟩,⟨⟨(R u6 Z638 6),Z3861,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1383 27),Z2122,Z2846⟩,⟨⟨(R u65 Z832 65),Z3956,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1514,Z2360,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3491,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1057,Z4085,Z1057,Z1057⟩,(R u51 Z1758 51),(R Z2591 u122 122)⟩,⟨⟨Z469,Z3708,Z469,Z469⟩,(R u57 Z1225 57),(R u70 Z1949 70),Z2771⟩,⟨⟨(R u70 Z676 70),Z3885,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,(R u107 Z2216 107),Z2891⟩,⟨⟨Z872,Z3978,Z872,Z872⟩,(R u32 (R u27 Z1541 27) 32),(R (R Z2404 u43 43) u48 48),Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3263 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,Z3983,Z880,Z880⟩,(R u27 Z1547 27),(R u112 Z2412 112)⟩,⟨⟨(R u7 Z296 7),Z3510,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1069 6),Z4102,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u107 Z1783 107),(R u51 Z2613 51)⟩,⟨⟨(R u27 Z486 27),Z3735,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 Z1234 57),(R u7 Z1962 7),Z2781⟩,⟨⟨(R u7 Z688 7),Z3899,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,(R (R u107 Z2221 107) u108 108),Z2902⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3321,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4009,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R (R u32 Z1610 32) u64 64),(R u112 Z2471 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3568,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1105,Z4135,Z1105,Z1105⟩,(R Z1846 u108 108),(R Z2694 u115 115)⟩,⟨⟨Z564,Z3786,Z564,Z564⟩,Z1301,(R u71 Z2002 71),Z2801⟩,⟨⟨(R u71 Z729 71),Z3921,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2294,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z141,Z3378,Z141,Z141⟩,⟨Z990,Z4030,Z990,Z990⟩,(R Z1687 u105 105),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u65 Z396 65),Z3617,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1148 71),Z4164,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,Z2730⟩,⟨⟨Z612,Z3830,Z612,Z612⟩,(R (R u27 Z1346 27) u59 59),(R u112 Z2054 112),(R u51 Z2818 51)⟩,⟨⟨(R u1 Z802 1),Z3941,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1491,Z2335,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3427,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1034,Z4054,Z1034,Z1034⟩,Z1731,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z448,Z3663,Z448,Z448⟩,Z1190,(R u6 Z1923 6),Z2758⟩,⟨⟨(R u6 Z650 6),Z3873,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1388 32),(R u44 Z2132 44),(R Z2857 u115 115)⟩,⟨⟨Z845,Z3965,Z845,Z845⟩,(R Z1528 u96 96),(R u112 Z2366 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3295,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z3991,Z889,Z889⟩,(R u27 Z1553 27),(R u112 Z2416 112)⟩,⟨⟨(R u71 Z302 71),Z3519,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1076 6),Z4109,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1803,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u107 Z513 107),Z3749,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1252 121),(R u7 Z1971 7),Z2785⟩,⟨⟨(R u7 Z697 7),Z3903,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u61 61),(R u44 Z2239 44),Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3328,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z950 u91 91) u115 115),Z4013,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,(R u1 Z1644 1),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3575,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1118 7),Z4139,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1850 u108 108),(R Z2698 u115 115)⟩,⟨⟨(R Z578 u108 108),Z3801,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1312,Z2011,Z2805⟩,⟨⟨(R u32 Z742 32),Z3929,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1478 u125 125),(R Z2302 u61 61),Z3052⟩⟩,⟨⟨⟨Z187,Z3385,Z187,Z187⟩,⟨Z998,Z4036,Z998,Z998⟩,Z1704,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z411 65),Z3625,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1155 71),Z1892,Z2742⟩,⟨⟨Z619,Z3839,Z619,Z619⟩,(R u32 (R u27 Z1376 27) 32),(R u57 Z2074 57),(R u51 Z2823 51)⟩,⟨⟨(R u1 Z809 1),Z3945,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1496 32),Z2346,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3446,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1041,Z4060,Z1041,Z1041⟩,Z1742,Z2573⟩,⟨⟨Z454,Z3671,Z454,Z454⟩,(R Z1210 u96 96),(R u70 Z1935 70),Z2762⟩,⟨⟨(R u70 Z661 70),Z3877,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1392 32),(R (R Z2165 u105 105) u108 108),Z2863⟩,⟨⟨Z856,Z3971,Z856,Z856⟩,(R Z1533 u96 96),(R u112 Z2371 112),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u112 Z3302 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,Z3997,Z896,Z896⟩,(R (R Z1582 u91 91) u96 96),(R u107 Z2421 107)⟩,⟨⟨(R u71 Z310 71),Z3545,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1091 70),Z4114,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1822 u52 52),Z2686⟩,⟨⟨(R u44 Z534 44),Z3757,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1269,(R u7 Z1978 7),Z2790⟩,⟨⟨(R u7 Z706 7),Z3907,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1455,Z2276,Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3339,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z975 u52 52),Z4018,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1655 1),(R u112 (R Z2487 u108 108) 112)⟩,⟨⟨(R u1 Z373 1),Z3591,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1126 7),Z4151,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1864,Z2707⟩,⟨⟨Z584,Z3810,Z584,Z584⟩,(R Z1320 u122 122),(R Z2033 u48 48),Z2809⟩,⟨⟨(R u112 Z769 112),Z3933,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1482 32),Z2317,Z3096⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3403,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1003,Z4043,Z1003,Z1003⟩,Z1715,(R Z2537 u115 115)⟩,⟨⟨Z428,Z3641,Z428,Z428⟩,(R u32 Z1168 32),Z1905,(R Z2750 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3858,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 (R u27 Z1380 27) 32),Z2117,Z2836⟩,⟨⟨(R u65 Z826 65),Z3951,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1506,(R u112 Z2357 112),Z3200⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3472,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1051 u69 69),Z4079,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2583⟩,⟨⟨Z463,Z3696,Z463,Z463⟩,Z1216,(R u70 Z1944 70),Z2767⟩,⟨⟨(R u70 Z670 70),Z3882,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1415,(R (R Z2169 u108 108) u122 122),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z866,Z3975,Z866,Z866⟩,(R u32 Z1538 32),Z2382,Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 Z905 51),Z4005,(R u51 Z905 51),(R u51 Z905 51)⟩,(R u32 Z1589 32),(R u107 Z2427 107)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3550,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1099 70),Z4120,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1831,Z2690⟩,⟨⟨(R u44 Z543 44),Z3778,(R u44 Z543 44),(R u44 Z543 44)⟩,(R Z1292 u58 58),(R u71 Z1994 71),Z2794⟩,⟨⟨(R u71 Z721 71),Z3915,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1460,Z2281,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3372,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z984,Z4025,Z984,Z984⟩,(R u65 Z1676 65),(R u57 Z2496 57)⟩,⟨⟨(R u1 Z383 1),Z3613,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1139 71),Z4160,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1875 u5 5),(R Z2722 u61 61)⟩,⟨⟨(R Z601 u5 5),Z3826,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1336 27),(R u112 Z2045 112),(R u51 Z2813 51)⟩,⟨⟨Z792,Z3937,Z792,Z792⟩,Z1486,(R (R Z2327 u105 105) u125 125),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3417,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z4047,Z1022,Z1022⟩,Z1724,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z437,Z3649,Z437,Z437⟩,Z1176,(R u6 Z1915 6),Z2754⟩,⟨⟨(R u6 Z642 6),Z3862,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1384 27),Z2124,Z2847⟩,⟨⟨(R u65 Z834 65),Z3957,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1516,Z2361,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3495,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1060 6),Z4086,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1768 u43 43),(R Z2592 u122 122)⟩,⟨⟨Z472,Z3710,Z472,Z472⟩,(R u57 Z1226 57),(R u70 Z1950 70),Z2776⟩,⟨⟨(R u70 Z677 70),Z3886,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1422 u91 91) u96 96),(R (R u107 (R Z2217 u105 105) 107) u108 108),Z2892⟩,⟨⟨Z873,Z3979,Z873,Z873⟩,(R u32 Z1543 32),(R (R Z2407 u43 43) u48 48),(R Z3258 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3291,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z3984,Z882,Z882⟩,Z1549,(R u112 (R u107 Z2413 107) 112)⟩,⟨⟨(R u7 Z297 7),Z3512,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1071 6),Z4104,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1795 u115 115),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R Z496 u43 43),Z3737,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1235 57),(R u7 Z1965 7),Z2782⟩,⟨⟨(R u7 Z691 7),Z3900,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1430,(R u107 (R Z2222 u105 105) 107),Z2903⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3323,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z925,Z4010,Z925,Z925⟩,(R (R u32 Z1612 32) u64 64),(R u112 Z2475 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3570,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1110,Z4136,Z1110,Z1110⟩,(R Z1847 u108 108),(R Z2695 u115 115)⟩,⟨⟨Z565,Z3787,Z565,Z565⟩,Z1306,(R u71 Z2003 71),Z2802⟩,⟨⟨(R u71 Z730 71),Z3922,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1471,(R Z2297 u61 61),(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z161,Z3380,Z161,Z161⟩,⟨Z992,Z4031,Z992,Z992⟩,Z1693,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z399 65),Z3619,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1150 71),Z4165,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1886,Z2736⟩,⟨⟨Z613,Z3833,Z613,Z613⟩,(R (R u27 Z1347 27) u59 59),Z2060,(R u51 Z2819 51)⟩,⟨⟨(R u1 Z804 1),Z3942,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1492 32),Z2336,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3441,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1035,Z4056,Z1035,Z1035⟩,Z1733,Z2568⟩,⟨⟨Z450,Z3665,Z450,Z450⟩,Z1193,(R u6 Z1924 6),Z2759⟩,⟨⟨(R u6 Z651 6),Z3874,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R Z2142 u58 58),(R Z2858 u115 115)⟩,⟨⟨Z847,Z3966,Z847,Z847⟩,(R Z1529 u96 96),(R u112 Z2367 112),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u112 Z3296 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z3992,Z892,Z892⟩,Z1575,(R u112 Z2418 112)⟩,⟨⟨(R u71 Z303 71),Z3521,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1077 6),Z4110,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u44 Z1804 44),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z521 u91 91),Z3752,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u121 Z1260 121),(R u7 Z1973 7),Z2786⟩,⟨⟨(R u7 Z700 7),Z3904,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1452 u61 61),(R u44 Z2243 44),Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3331,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z951,Z4014,Z951,Z951⟩,(R u1 Z1647 1),(R u112 (R Z2484 u108 108) 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3577,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1120 7),Z4148,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1851 u108 108),Z2700⟩,⟨⟨(R Z579 u108 108),Z3803,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1317 u122 122),Z2014,Z2806⟩,⟨⟨(R u32 Z745 32),Z3930,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1479 u125 125),Z2304,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z188,Z3386,Z188,Z188⟩,⟨Z1000,Z4037,Z1000,Z1000⟩,Z1705,(R u121 Z2523 121)⟩,⟨⟨(R Z417 u105 105),Z3629,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1156 71),Z1895,Z2745⟩,⟨⟨Z622,Z3840,Z622,Z622⟩,(R u27 Z1377 27),(R u57 Z2081 57),(R u51 Z2824 51)⟩,⟨⟨(R u1 Z811 1),Z3946,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1497 32),Z2348,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3458,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1043,Z4061,Z1043,Z1043⟩,Z1743,Z2577⟩,⟨⟨Z457,Z3689,Z457,Z457⟩,(R Z1213 u96 96),(R u70 Z1938 70),Z2764⟩,⟨⟨(R u70 Z664 70),Z3879,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1393 32),(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z858,Z3972,Z858,Z858⟩,Z1534,Z2372,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u112 Z3304 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z3998,Z898,Z898⟩,(R (R Z1583 u91 91) u96 96),Z2422⟩,⟨⟨(R u71 Z311 71),Z3546,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1093 70),Z4116,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1826,Z2687⟩,⟨⟨(R u44 Z537 44),Z3763,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1274,(R u71 Z1988 71),Z2791⟩,⟨⟨(R u71 Z714 71),Z3908,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2277,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3341,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z976 u52 52),Z4020,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1661,Z2488⟩,⟨⟨(R u1 Z376 1),Z3593,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1127 7),Z4152,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1866,Z2710⟩,⟨⟨Z590,Z3816,Z590,Z590⟩,(R Z1321 u122 122),(R Z2035 u48 48),Z2810⟩,⟨⟨(R u112 Z772 112),Z3934,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1483 32),(R (R Z2323 u105 105) u125 125),(R (R Z3099 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3412,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,Z4044,Z1004,Z1004⟩,Z1716,Z2541⟩,⟨⟨Z431,Z3642,Z431,Z431⟩,Z1170,(R u6 Z1909 6),(R Z2751 u125 125)⟩,⟨⟨Z633,Z3859,Z633,Z633⟩,(R u32 (R u27 Z1381 27) 32),(R u44 Z2118 44),Z2840⟩,⟨⟨(R u65 Z828 65),Z3952,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1512,(R u112 Z2358 112),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3488,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1053 u69 69),Z4081,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u51 Z1749 51),(R Z2588 u122 122)⟩,⟨⟨Z466,Z3703,Z466,Z466⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1946 70),Z2768⟩,⟨⟨(R u70 Z673 70),Z3883,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1416,(R u107 Z2214 107),Z2886⟩,⟨⟨Z868,Z3976,Z868,Z868⟩,(R u32 (R u27 Z1539 27) 32),Z2396,Z3247⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3318,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 (R u27 Z907 27) 51),Z4006,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,(R u32 Z1598 32),(R u112 Z2464 112)⟩,⟨⟨Z315,Z3563,Z315,Z315⟩,⟨(R u70 Z1100 70),Z4121,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1837,Z2691⟩,⟨⟨Z554,Z3780,Z554,Z554⟩,(R Z1293 u58 58),(R u71 Z1997 71),Z2796⟩,⟨⟨(R u71 Z723 71),Z3916,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,Z2283,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3373,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z986,Z4027,Z986,Z986⟩,(R u65 Z1679 65),(R u57 Z2497 57)⟩,⟨⟨(R u1 Z385 1),Z3614,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u71 Z1142 71),Z4161,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1876 u5 5),(R Z2726 u61 61)⟩,⟨⟨(R Z602 u5 5),Z3827,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1339 27),(R u112 Z2048 112),Z2814⟩,⟨⟨(R u1 Z795 1),Z3938,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,(R (R Z2328 u105 105) u125 125),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3422,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1025 u5 5),Z4049,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1725,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z440,Z3651,Z440,Z440⟩,(R u32 Z1178 32),(R u6 Z1918 6),Z2755⟩,⟨⟨(R u6 Z644 6),Z3864,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1385 27),Z2126,(R Z2853 u115 115)⟩,⟨⟨(R u65 Z835 65),Z3958,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1517,Z2362,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3496,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u6 Z1063 6),Z4087,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1773,(R Z2593 u122 122)⟩,⟨⟨Z474,Z3725,Z474,Z474⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1951 70),Z2777⟩,⟨⟨(R u70 Z679 70),Z3896,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1423 u91 91) u96 96),(R (R u107 (R Z2218 u105 105) 107) u108 108),Z2896⟩,⟨⟨Z875,Z3980,Z875,Z875⟩,(R u32 Z1544 32),(R u112 (R u107 Z2409 107) 112),(R Z3259 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466246 ok2466246)
